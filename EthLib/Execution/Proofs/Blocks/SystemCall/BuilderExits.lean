module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderQueue
public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueStart
public import EthLib.Execution.Proofs.Blocks.SystemCall.AddPath

/-!
# Proofs: the builder exit contract of EIP-8282 does what its EIP describes

The contract keeps a queue of builder exits, and a fee that rises with its use.

Each operation of the EIP is a function here.

A theorem runs the code and shows that it computes that function.

The code is the 458 bytes built from the reference that [EIP-8282][eip-8282-ref] cites.

Source: [EIP-8282][eip-8282-exit], the exit requests and the system call.

[eip-8282-ref]: https://eips.ethereum.org/EIPS/eip-8282#reference-implementation
[eip-8282-exit]: https://eips.ethereum.org/EIPS/eip-8282#exit-requests
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BuilderExits

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue

/-! ## The contract -/

/-- The most requests that a block takes from the queue, 16, by EIP-8282. -/
def MAX_EXIT_REQUESTS_PER_BLOCK : Nat := 16

/-- The requests per block above which the fee rises, 2, by EIP-8282. -/
def TARGET_EXIT_REQUESTS_PER_BLOCK : Nat := 2

/-- The slots of each request in the queue: the caller, then the 48 bytes of the key in two. -/
def SLOTS_PER_REQUEST : Nat := 3

/-- The code of the contract as one number: its 458 bytes, the first byte highest. -/
def CODE_NUMBER : Nat :=
  0x3373ffffffffffffffffffffffffffffffff * 256 ^ 440 +
  0xfffffffe1460e1575f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffff * 256 ^ 400 +
  0xffffffff146101c65760015460028111605157506057565b60029003015b60119060018202600190 * 256 ^ 360 +
  0x5f5b5f821115607e57810190830284830290049160010191906063565b9093900492505050366030 * 256 ^ 320 +
  0x14609e57366101c657346101c6575f5260205ff35b34106101c65760015460010160015560035480 * 256 ^ 280 +
  0x6003026004013381556001015f35815560010160203590553360601b5f5260305f60143760445fa0 * 256 ^ 240 +
  0x600101600355005b6003546002548082038060101160f5575060105b5f5b81811461012d57828101 * 256 ^ 200 +
  0x60030260040181604402815460601b81526014018160010154815260200190600201549052600101 * 256 ^ 160 +
  0x60f7565b910180921461013f579060025561014a565b90505f6002555f6003555b36610198575f54 * 256 ^ 120 +
  0x600154817fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff146101 * 256 ^ 80 +
  0x865760028282011161018e575b50505f6101ba565b01600290036101ba565b7fffffffffffffffff * 256 ^ 40 +
  0xffffffffffffffffffffffffffffffffffffffffffffffff5b5f555f6001556044025ff35b5f5ffd

/-- The code of the builder exit contract, 458 bytes, built from the reference of EIP-8282. -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 458

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  decide +kernel

/-- The code is not a delegation indicator: it has 458 bytes, not 23. -/
theorem delegatedAddress_CODE {fork : EthLib.Base.Fork} : delegatedAddress fork CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, CODE,
    NatCode.size_ofNat, DELEGATION_SIZE]

/-! ## The operations -/

/-- The three words of a request from `caller` with the input `input`, as the queue holds them.

They are the caller, then the two words of the key, read big-endian with zeros past its end. -/
def requestWords (caller : Address) (input : ByteArray) : List U256 :=
  requestWordsOf 2 caller input

/-- The data of the log of a request: the 20 bytes of the caller, then the 48 bytes of the key. -/
def logData (caller : Address) (input : ByteArray) : ByteArray :=
  requestLog caller input

/-- The record of 68 bytes of the request at the index `index` of the queue, whose slots start at 4.

It is the source address, then the public key of the builder. -/
def record (read : U256 → U256) (index : U256) : ByteArray :=
  let slot := 4 + 3 * index
  -- The address is the last 20 bytes of the first slot, since the code stores the caller as a word.
  --
  -- The key is the 32 bytes of the second slot, then the first 16 bytes of the third.
  (wordBytes (read slot)).extract 12 32 ++ wordBytes (read (slot + 1)) ++
    (wordBytes (read (slot + 2))).extract 0 16

/-- The contract as a queue contract, with the code, the constants and the record of EIP-8282.

Its system call writes the excess of EIP-8282, which reads the input of the call. -/
def BUILDER_EXIT_REQUEST : QueueContract where
  entry := BUILDER_EXIT_CONTRACT
  type := Base.RequestType.builderExit
  code := CODE
  maxPerBlock := MAX_EXIT_REQUESTS_PER_BLOCK
  targetPerBlock := TARGET_EXIT_REQUESTS_PER_BLOCK
  minFee := MIN_REQUEST_FEE
  feeFraction := REQUEST_FEE_UPDATE_FRACTION
  inputSize := 48
  record := record
  mem := by simp [SYSTEM_CONTRACTS]
  kind_eq := rfl
  size_ne_zero := by simp [CODE, NatCode.size_ofNat]
  supported := supportedCode_CODE
  delegatedAddress_eq_none := fun _ => delegatedAddress_CODE
  fee := countedFee TARGET_EXIT_REQUESTS_PER_BLOCK
  after := afterSystemCall MAX_EXIT_REQUESTS_PER_BLOCK TARGET_EXIT_REQUESTS_PER_BLOCK

/-- The fee of the contract counts the requests of the block, as EIP-8282 says. -/
private theorem fee_BUILDER_EXIT_REQUEST (read : U256 → U256) :
    BUILDER_EXIT_REQUEST.fee read = countedFee TARGET_EXIT_REQUESTS_PER_BLOCK read := rfl

/-! ## The blocks of the code -/

/-- The number of the code in a balanced tree of runs, each power of 256 below `256^256`. -/
theorem CODE_NUMBER_eq :
    -- The number of the code equals the sum of runs below.
    CODE_NUMBER =
    -- The same 458 bytes, as runs of at most 32 bytes joined in a balanced tree of sums.
    ((((0x3373ffffffffffffffff * 256 ^ 32 +
    0xfffffffffffffffffffffffe1460e1575f54807fffffffffffffffffffffffff) * 256 ^ 64 +
    (0xffffffffffffffffffffffffffffffffffffffff146101c65760015460028111 * 256 ^ 32 +
    0x605157506057565b60029003015b601190600182026001905f5b5f821115607e)) * 256 ^ 128 +
    ((0x57810190830284830290049160010191906063565b9093900492505050366030 * 256 ^ 32 +
    0x14609e57366101c657346101c6575f5260205ff35b34106101c6576001546001) * 256 ^ 64 +
    (0x01600155600354806003026004013381556001015f3581556001016020359055 * 256 ^ 32 +
    0x3360601b5f5260305f60143760445fa0600101600355005b6003546002548082))) * 256 ^ 224 +
    (((0x038060101160f5575060105b5f5b81811461012d578281016003026004018160 * 256 ^ 32 +
    0x4402815460601b81526014018160010154815260200190600201549052600101) * 256 ^ 64 +
    (0x60f7565b910180921461013f579060025561014a565b90505f6002555f600355 * 256 ^ 32 +
    0x5b36610198575f54600154817fffffffffffffffffffffffffffffffffffffff)) * 256 ^ 96 +
    ((0xffffffffffffffffffffffffff146101865760028282011161018e575b50505f * 256 ^ 32 +
    0x6101ba565b01600290036101ba565b7fffffffffffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffff5b5f555f6001556044025ff35b5f5ffd))) := by
  decide +kernel

/-- The code starts with the check of its caller, and jumps to byte 225 for the system address. -/
theorem systemJumpCode_CODE : SystemJumpCode CODE 1 225 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  width_pos := by decide
  width_le := by decide
  system_lt := by decide
  byte0 := by evm_code [CODE, CODE_NUMBER_eq]
  byte1 := by evm_code [CODE, CODE_NUMBER_eq]
  push1 := by evm_code [CODE, CODE_NUMBER_eq]
  byte22 := by evm_code [CODE, CODE_NUMBER_eq]
  byte23 := by evm_code [CODE, CODE_NUMBER_eq]
  push23 := by evm_code [CODE, CODE_NUMBER_eq]
  jumpi := by evm_code [CODE, CODE_NUMBER_eq]
  dest_system := by evm_dest [CODE, CODE_NUMBER_eq]

/-- The code runs the loop of the fee from byte 91, 22 bytes after that of EIP-7002. -/
theorem feeLoopCode_CODE : FeeLoopCode CODE 22 :=
  FeeLoopCode.of_ofNat (by decide) (by decide) (by decide +kernel)
    (by evm_code [CODE_NUMBER_eq]) (by evm_code [CODE_NUMBER_eq])
    (by evm_dest [CODE_NUMBER_eq]) (by evm_dest [CODE_NUMBER_eq])

/-- The code runs the path of a call from another address, with a target of 2 and 48 bytes. -/
theorem builderFeeCode_CODE : BuilderFeeCode CODE 0 TARGET_EXIT_REQUESTS_PER_BLOCK 454 48 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  dest_lt := by decide
  byte := BuilderFeeCode.byte_ofNat (by decide +kernel)
  push29 := by evm_code [CODE, CODE_NUMBER_eq]
  push67 := by evm_code [CODE, CODE_NUMBER_eq]
  push88 := by evm_code [CODE, CODE_NUMBER_eq]
  push154 := by evm_code [CODE, CODE_NUMBER_eq]
  push70 := by evm_code [CODE, CODE_NUMBER_eq, TARGET_EXIT_REQUESTS_PER_BLOCK]
  push82 := by evm_code [CODE, CODE_NUMBER_eq, TARGET_EXIT_REQUESTS_PER_BLOCK]
  push136 := by evm_code [CODE, CODE_NUMBER_eq]
  target_lt := by decide
  size_lt := by decide
  push74 := by evm_code [CODE, CODE_NUMBER_eq]
  push78 := by evm_code [CODE, CODE_NUMBER_eq]
  push139 := by evm_code [CODE, CODE_NUMBER_eq]
  dest81 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest87 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest158 := by evm_dest [CODE, CODE_NUMBER_eq]
  loop := feeLoopCode_CODE
  push63 := by evm_code [CODE, CODE_NUMBER_eq]
  push143 := by evm_code [CODE, CODE_NUMBER_eq]
  push148 := by evm_code [CODE, CODE_NUMBER_eq]
  rev := {
    lt := by decide
    end_lt := by simp [CODE, NatCode.size_ofNat]
    dest := by evm_dest [CODE, CODE_NUMBER_eq]
    byte0 := by evm_code [CODE, CODE_NUMBER_eq]
    byte1 := by evm_code [CODE, CODE_NUMBER_eq]
    byte2 := by evm_code [CODE, CODE_NUMBER_eq]
    byte3 := by evm_code [CODE, CODE_NUMBER_eq] }

/-- From byte 165, the code adds a request of 2 input words, 48 bytes long. -/
theorem addPathCode_CODE : AddPathCode CODE 22 2 48 where
  two_le := by decide
  log_lt := by decide
  size_le := by simp [CODE, NatCode.size_ofNat]
  head := fun i h h1 h2 h3 => by
    obtain ⟨k, rfl⟩ : ∃ k, i = 143 + k := ⟨i - 143, by omega⟩
    rw [Nat.add_sub_cancel_left]
    simp only [← Nat.add_assoc, Nat.reduceAdd] at h ⊢
    exact getElem_of_holdsExcept (skip := [14]) (by decide +kernel) h (by omega)
      (by simp; omega)
  push156 := by evm_code [CODE, CODE_NUMBER_eq]
  word := fun j h1 h2 => absurd h2 (by omega)
  pushWord := fun j h1 h2 => absurd h2 (by omega)
  last := fun i h hi h1 =>
    getElem_of_holdsExcept (skip := [1]) (by decide +kernel) h hi (by simpa using h1)
  pushLast := by evm_code [CODE, CODE_NUMBER_eq]
  log := fun i h hi h1 h2 =>
    getElem_of_holdsExcept (skip := [7, 13]) (by decide +kernel) h hi
      (by simp; omega)
  pushSize := by evm_code [CODE, CODE_NUMBER_eq]
  pushLog := by evm_code [CODE, CODE_NUMBER_eq]

/-- The code starts its system call from byte 225, for at most 16 requests. -/
theorem dequeueStartCode_CODE : DequeueStartCode CODE 225 1 MAX_EXIT_REQUESTS_PER_BLOCK where
  size_le := by simp [CODE, NatCode.size_ofNat]
  width_pos := by decide
  width_le := by decide
  max_lt := by decide
  dest_lt := by decide
  before := DequeueStartCode.before_ofNat (by decide +kernel)
  pushOp := by evm_code [CODE, CODE_NUMBER_eq]
  after := DequeueStartCode.after_ofNat (by decide +kernel)
  push1 := by evm_code [CODE, CODE_NUMBER_eq]
  push4 := by evm_code [CODE, CODE_NUMBER_eq]
  pushMax := by evm_code [CODE, CODE_NUMBER_eq, MAX_EXIT_REQUESTS_PER_BLOCK]
  pushDest := by evm_code [CODE, CODE_NUMBER_eq]
  pushMax' := by evm_code [CODE, CODE_NUMBER_eq, MAX_EXIT_REQUESTS_PER_BLOCK]
  dest := by evm_dest [CODE, CODE_NUMBER_eq]

/-- The code ends its system call from byte 301, for a target of 2 and records of 68 bytes. -/
theorem builderTailCode_CODE : BuilderTailCode CODE 301 TARGET_EXIT_REQUESTS_PER_BLOCK 68 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  end_lt := by decide
  byte := BuilderTailCode.byte_ofNat (by decide +kernel)
  head := {
    size_le := by simp [CODE, NatCode.size_ofNat]
    end_lt := by decide
    byte := DequeueHeadCode.byte_ofNat (by decide +kernel)
    push11 := by evm_code [CODE, CODE_NUMBER_eq]
    push22 := by evm_code [CODE, CODE_NUMBER_eq]
    push26 := by evm_code [CODE, CODE_NUMBER_eq]
    push6 := by evm_code [CODE, CODE_NUMBER_eq]
    push14 := by evm_code [CODE, CODE_NUMBER_eq]
    dest18 := by evm_dest [CODE, CODE_NUMBER_eq]
    dest29 := by evm_dest [CODE, CODE_NUMBER_eq] }
  finish := {
    size_le := by simp [CODE, NatCode.size_ofNat]
    byte := DequeueEndCode.byte_ofNat (by decide +kernel)
    push4 := by evm_code [CODE, CODE_NUMBER_eq]
    push7 := by evm_code [CODE, CODE_NUMBER_eq] }
  push37 := by evm_code [CODE, CODE_NUMBER_eq]
  push41 := by evm_code [CODE, CODE_NUMBER_eq]
  push108 := by evm_code [CODE, CODE_NUMBER_eq]
  push31 := by evm_code [CODE, CODE_NUMBER_eq]
  push75 := by evm_code [CODE, CODE_NUMBER_eq]
  push85 := by evm_code [CODE, CODE_NUMBER_eq]
  push93 := by evm_code [CODE, CODE_NUMBER_eq]
  push103 := by evm_code [CODE, CODE_NUMBER_eq]
  dest89 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest97 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest107 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest141 := by evm_dest [CODE, CODE_NUMBER_eq]
  push79 := by evm_code [CODE, CODE_NUMBER_eq, TARGET_EXIT_REQUESTS_PER_BLOCK]
  push99 := by evm_code [CODE, CODE_NUMBER_eq, TARGET_EXIT_REQUESTS_PER_BLOCK]
  target_lt := by decide
  size_lt := by decide

/-! The proofs read the code only through the equation above, so it stays opaque. -/
attribute [local irreducible] CODE

/-! ## A call that adds no request -/

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- A call from another address passes the caller check for 21 gas, and goes on from byte 26. -/
private theorem user_start {Q : Evm fork Nat → Prop} (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hpure : message.txEnv.pure = false) (hgas : 21 ≤ gas)
    (next : Spec fork (At CODE message 26 [] .empty (gas - 21) state substate returnData) Q) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) Q := by
  have hc' := equal_SYSTEM_ADDRESS_of_ne hcaller
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  exact next

/-- A call from another address, whose input is not 48 bytes, gets the fee or reverts. -/
theorem spec_getFee
    -- The bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The input is not 48 bytes.
    (hsize : message.calldata.size ≠ 48)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        -- The excess is the stored one plus the requests of the block above the target of 2.
        (effectiveExcess TARGET_EXIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
        m)
    -- The frame has at least 4,521 gas, and 87 more for each of these steps.
    (hgas : 4521 + 87 * m ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the fee as a word or reverts with no output; its state reads as at the start.
      (Answer state (BUILDER_EXIT_REQUEST.getFeeResult (storageOf state message.currentTarget)
        message.calldata message.value)) := by
  refine user_start hcaller hpure (by omega) ?_
  have h := builderFeeCode_CODE.spec_getFee (message := message) (state := state)
    (substate := substate) (returnData := returnData) (gas := gas - 21) hfork hpure hsize hbound
    hfits
    (by omega)
  rwa [Nat.zero_add] at h

/-! ## A call that adds a request -/

/-- A call from another address with 48 bytes of input adds a request, as the EIP-8282 code does. -/
theorem spec_add
    -- The bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The input is the public key of the builder.
    (hsize : message.calldata.size = 48)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess TARGET_EXIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
        m)
    -- The frame has at least 200,000 gas, 1,000,000 from Glamsterdam, and 100 more per step.
    (hgas : 200000 * storageGasScale fork + 100 * m ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- When the value pays the fee, the frame adds the request of the caller and the key.
      if BUILDER_EXIT_REQUEST.pays (storageOf state message.currentTarget) message.value then
        -- It stores the request words at the tail of the queue, and logs the caller and the key.
        Added SLOTS_PER_REQUEST message.currentTarget (requestWords message.caller message.calldata)
          (logData message.caller message.calldata) state substate evm
      -- Otherwise it reverts with no output, and its state reads as the state it starts from.
      else Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  refine user_start hcaller hpure (by omega) ?_
  rw [show (26 : Nat) = 0 + 26 from rfl]
  refine builderFeeCode_CODE.spec_input hfork hpure hsize hfits (m := m) (by omega)
    (fun hinh evm h => ?_) fun hinh g ss hg hlogs => ?_
  · simp only [QueueContract.pays, paysFee, fee_BUILDER_EXIT_REQUEST, countedFee, hinh, ite_true]
    exact h
  · rw [Nat.zero_add]
    have hF : Fees.BlobBaseFee.fakeExponential MIN_REQUEST_FEE
        (effectiveExcess TARGET_EXIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
        REQUEST_FEE_UPDATE_FRACTION (by decide) < 2 ^ 256 := by
      obtain ⟨h1, h2, -, -⟩ := hfits hinh
      rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum h1]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h2
    have hpays : BUILDER_EXIT_REQUEST.pays (storageOf state message.currentTarget) message.value =
        decide (Fees.BlobBaseFee.fakeExponential MIN_REQUEST_FEE
          (effectiveExcess TARGET_EXIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
          REQUEST_FEE_UPDATE_FRACTION (by decide) ≤ message.value.toNat) := by
      simp only [QueueContract.pays, paysFee, fee_BUILDER_EXIT_REQUEST, countedFee, hinh,
        ite_false]
    rw [hpays]
    generalize Fees.BlobBaseFee.fakeExponential MIN_REQUEST_FEE
      (effectiveExcess TARGET_EXIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
      REQUEST_FEE_UPDATE_FRACTION (by decide) = F at hF ⊢
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    by_cases hp : F ≤ message.value.toNat
    · -- The value pays the fee: the code adds the request.
      have hlt : lessThan message.value (BitVec.ofNat 256 F) = 0 := by
        simp only [lessThan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF]
        rw [ite_eq_right_iff]
        intro h
        omega
      evm_step [CODE, CODE_NUMBER_eq]
      simp only [hp, decide_true, ite_true]
      have h := addPathCode_CODE.spec_add (message := message)
        (S := readExcessAndCount state message.currentTarget) (ss := ss)
        (returnData := returnData)
        (g := g - 19) hfork hstatic hpure hacc hsize (by omega)
      rw [show 22 + 143 = 165 from rfl] at h
      refine Spec.consequence h (fun _ h => h) ?_
      rintro evm ⟨⟨herr, hout, hw, hlog⟩, -⟩
      exact ⟨herr, hout, hw, by rw [hlog, hlogs]; rfl⟩
    · -- Otherwise the code reverts.
      have hlt : lessThan message.value (BitVec.ofNat 256 F) ≠ 0 := by
        simp only [lessThan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF]
        rw [ite_eq_left (by omega)]
        decide
      simp only [hp, decide_false]
      refine Spec.consequence (builderFeeCode_CODE.rev.jumpi hfork
        (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq]) hlt
        (by simp) (by omega)) (fun _ h => h) fun evm h => ?_
      exact h.of_readsAs
        (((TransactionState.ReadsAs.refl _).recordStorageRead _ _).recordStorageRead _ _)

/-- The rule of a call that adds a request holds under the state gas meter of EIP-8037. -/
theorem spec_add_covered
    -- The bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The input is the public key of the builder.
    (hsize : message.calldata.size = 48)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess TARGET_EXIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
        m)
    -- The frame has at least 200,000 gas, 1,000,000 from Glamsterdam, and 100 more per step.
    (hgas : 200000 * storageGasScale fork + 100 * m ≤ gas) :
    -- The run is under the state gas meter of EIP-8037, the meter of every fork from Glamsterdam.
    Spec (Meter := StateGasMeter) fork
      -- Its execution gas alone must cover `gas`, and the reservoir is not used.
      (Covered (At CODE message 0 [] .empty gas state substate returnData))
      -- It ends in a frame that follows a one-counter frame of the rule below.
      (Covered fun evm =>
        -- When the value pays the fee, the frame adds the request of the caller and the key.
        if BUILDER_EXIT_REQUEST.pays (storageOf state message.currentTarget) message.value then
          -- It stores the request words at the tail of the queue, and logs the caller and the key.
          Added SLOTS_PER_REQUEST message.currentTarget
            (requestWords message.caller message.calldata)
            (logData message.caller message.calldata) state substate evm
        -- Otherwise it reverts with no output, and its state reads as the state it starts from.
        else Answer state none evm) :=
  (spec_add (returnData := returnData) hfork hcaller hstatic hpure hacc hsize hfits hgas).covered
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary CODE)
      (start_of_supportedCode supportedCode_CODE)) fun _ => carried_of_added

/-! ## The system call -/

/-- A record has 68 bytes. -/
private theorem size_record (read : U256 → U256) (index : U256) :
    (record read index).size = 68 := by
  simp only [record, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- From the head of the loop at byte 247, one run writes the record `k` places after the head. -/
private theorem deq_body
    -- The storage, the state, the substate, the memory, the gas and the postcondition.
    {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The count `k` of records written so far is less than `c`.
    (hk : k < c)
    -- The count `c` of records to write is at most 16.
    (hc : c ≤ 16)
    -- The contract holds the storage `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the first `k` records from its start.
    (hM : Holds M 0 (taken record read k))
    -- The size of memory is a whole number of words.
    (hMs : M.size % 32 = 0)
    -- The frame has at least 9,000 gas.
    (hg : 9000 ≤ g)
    -- Every run on from the head of the loop at the next place that starts as below meets `Q`.
    (next : ∀ M' S' g' ss',
      -- Memory holds the first `k + 1` records from its start.
      Holds M' 0 (taken record read (k + 1)) →
      -- The size of memory is a whole number of words.
      M'.size % 32 = 0 →
      -- The contract keeps the storage `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code hashes stay.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- At most 9,000 gas is spent.
      g ≤ g' + 9000 →
      -- The stack holds `k + 1`, `c`, the head and `tail`.
      Spec fork (At CODE message 247 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail]
        M' g' S' ss' returnData) Q) :
    -- The run from byte 247, with `k`, `c`, the head and `tail` on the stack, meets `Q`.
    Spec fork (At CODE message 247 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S
      ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 68#256 (BitVec.ofNat 256 k)).toNat = 68 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 3#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 3 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  have hMk := hM.1
  rw [Nat.zero_add, size_taken size_record] at hMk
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  rw [hsl]
  generalize hgo : mul 68#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 3 * (read 2 + BitVec.ofNat 256 k) = sl
  evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) hpure fun g0 ss0 hg0 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  refine mstore_grow (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hMs hoff (by omega) (by omega) fun M₁ e₁ g₁ hM₁ hf₁ hs₁ hm₁ hg₁ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) hpure fun g2 ss2 hg2 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  have h20 : (add 20#256 off).toNat = 68 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  refine mstore_grow (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hm₁ h20 (by omega) (by omega) fun M₂ e₂ g3 hM₂ hf₂ hs₂ hm₂ hg3 => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER_eq])
    (by evm_code [CODE, CODE_NUMBER_eq]) (by omega) hpure fun g4 ss4 hg4 _ => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  have h52 : (add 32#256 (add 20#256 off)).toNat = 68 * k + 52 :=
    toNat_add_ofNat_of_lt h20 (by omega)
  refine mstore_grow (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hm₂ h52 (by omega) (by omega) fun M₃ e₃ g5 hM₃ hf₃ hs₃ hm₃ hg5 => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  simp only [storageOf_recordStorageRead, hread] at hM₁ hM₂ hM₃ ⊢
  have hR := holds_recordHead hM (size_taken size_record read k) hM₁ hM₂ hM₃ hf₁ hf₂ hf₃
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M₃ _ _ _ ?_ hm₃
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ (fun _ => rfl) (by omega))
  have e : record read (read 2 + BitVec.ofNat 256 k) = (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ (wordBytes (read (add 2#256 sl))).extract 0 16 := by
    simp only [record, hsl', add, BitVec.add_comm sl]
    rfl
  rw [taken_succ, e]
  exact hR

/-- At the head of the loop at byte 247, with all `c` records written, the loop leaves at 301. -/
private theorem deq_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At CODE message 301
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At CODE message 247 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g S ss
      returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  exact next _ (by omega)

/-- From byte 247, with memory empty, the code takes the requests and ends the system call. -/
private theorem deq_rest
    -- The state, the substate, the gas and the storage of the contract.
    {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not static.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The contract holds the storage `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The counters of `r` meet the bounds under which the code computes as the EIP.
    (hb : Bounded r)
    -- The input has fewer than `2^256` bytes.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The frame has at least 295,000 gas, five times that from Glamsterdam.
    (hg : 295000 * storageGasScale fork ≤ g) :
    -- The run from byte 247, with 0, the number taken, the head and the tail on the stack, stops.
    Spec fork (At CODE message 247 [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 16 r), r 2,
        r 3] .empty g S ss returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records of the requests taken, at most 16, from the head.
      evm.output = taken record r (numDequeued 16 r) ∧
      -- The contract holds the storage after the system call, and the rest of the state stays.
      WritesStorage message.currentTarget (afterSystemCall 16 2 message.calldata r) S
        evm.state ∧
      -- From Hegotá, it keeps the pending code hashes.
      (.hegota ≤ fork → evm.state.pendingCode = S.pendingCode) := by
  have hscale := one_le_storageGasScale fork
  have hc2 : numDequeued 16 r ≤ 16 := Nat.min_le_right _ _
  have hdg := deqGas_le 9000 hc2
  -- Memory holds the records so far, in whole words.
  refine deq_loop_pending 9000 (fun k M => Holds M 0 (taken record r k) ∧ M.size % 32 = 0)
    deq_exit
    (fun hk hread hM hg next => deq_body hfork hpure hk hc2 hread hM.1 hM.2 hg
      fun M' S' g' ss' h1 h2 hw hp hg' => next M' S' g' ss' ⟨h1, h2⟩ hw hp hg')
    (numDequeued 16 r) (by omega) hr ⟨holds_empty (Nat.le_refl _), rfl⟩ (by omega)
    fun M' S' g' ss' ⟨hM', _⟩ hw' hp' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc
  have hMs := hM'.1
  rw [Nat.zero_add, size_taken size_record] at hMs
  refine Spec.consequence (builderTailCode_CODE.spec_tail hfork hstatic hpure hacc'
    (funext hw'.1) hb
    hdata (by decide) hMs (by omega)) (fun _ h => h) fun evm ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, ?_, WritesStorage.trans hw' h3, fun hf => (h4 hf).trans (hp' hf)⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_record] at this
  exact this

/-- The system call takes the requests, then writes the excess of EIP-8282 and resets the count. -/
theorem spec_dequeue
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The counters of the storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf state message.currentTarget))
    -- The input has fewer than `2^256` bytes, so the size word of the EVM is its size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The one-counter frame has at least 300,000 gas before Glamsterdam and 1,500,000 from it.
    (hgas : 300000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records, of 68 bytes each, of at most 16 requests from the head.
      evm.output = dequeued MAX_EXIT_REQUESTS_PER_BLOCK record
        (storageOf state message.currentTarget) ∧
      -- The contract holds the storage after the take and the count reset; the rest stays.
      WritesStorage message.currentTarget
        -- An input sets the inhibitor; no input clears it or updates the excess as EIP-7002 does.
        (afterSystemCall MAX_EXIT_REQUESTS_PER_BLOCK TARGET_EXIT_REQUESTS_PER_BLOCK message.calldata
          (storageOf state message.currentTarget))
        state evm.state ∧
      -- From Hegotá, it keeps the pending code hashes.
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) :=
  BUILDER_EXIT_REQUEST.spec_dequeue (rest := 295000) systemJumpCode_CODE dequeueStartCode_CODE
    (fun _ _ _ _ hacc' hr hb hg => deq_rest hfork hstatic hpure hacc' hr hb hdata hg) hfork hcaller
    hpure hacc
    hbounded (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hgas)

/-- From Glamsterdam, the system call of a block to the contract takes its requests. -/
theorem systemCall_dequeue
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : State.BlockState} {data : ByteArray}
    -- The fork is Glamsterdam or later, and the call runs with the gas meter of that fork.
    (hfork : .glamsterdam ≤ fork)
    -- The account at the builder exit address must hold the code of EIP-8282.
    (hcode : (TransactionState.ofBlock block).getAccountCode BUILDER_EXIT_CONTRACT_ADDRESS =
        .ok CODE)
    -- The counters of its storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf (.ofBlock block) BUILDER_EXIT_CONTRACT_ADDRESS))
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds and returns the records of at most 16 requests.
    ∃ out, systemCall env block BUILDER_EXIT_CONTRACT_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- Its output is the records, of 68 bytes each, of at most 16 requests from the head.
      out.returnData = dequeued MAX_EXIT_REQUESTS_PER_BLOCK record
        (storageOf (.ofBlock block) BUILDER_EXIT_CONTRACT_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage BUILDER_EXIT_CONTRACT_ADDRESS
        (afterSystemCall MAX_EXIT_REQUESTS_PER_BLOCK TARGET_EXIT_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) BUILDER_EXIT_CONTRACT_ADDRESS))
        (.ofBlock block) out.postState :=
  SystemContract.systemCall_of_writesStorage (P := Bounded) _ _ (Nat.le_trans (by decide) hfork)
    (fun _ => supportedCode_CODE) hcode BUILDER_EXIT_REQUEST.size_ne_zero
    BUILDER_EXIT_REQUEST.addedAt BUILDER_EXIT_REQUEST.notVerifier
    delegatedAddress_CODE hbounded
    fun message state substate hcaller htarget hstatic _ hdata' hpure hgas hacc hread => by
      rw [← htarget, ← hdata']
      exact spec_dequeue (Nat.le_trans (by decide) hfork) hcaller hstatic hpure
        (htarget ▸ hacc) (htarget ▸ hread) (hdata' ▸ hdata)
        (by have := storageGasScale_le fork; simp only [hgas, SYSTEM_TRANSACTION_GAS]; omega)

end EthLib.Execution.Blocks.BuilderExits
