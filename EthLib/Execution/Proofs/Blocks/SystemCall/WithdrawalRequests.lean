module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.SystemCall.AmountBytes
public import EthLib.Execution.Proofs.Blocks.SystemCall.FeePath
public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueStart
public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueTail
public import EthLib.Execution.Proofs.Blocks.SystemCall.AddCost
public import EthLib.Execution.Proofs.Blocks.SystemCall.AddPath
public import EthLib.Execution.Proofs.Evm.Logic.MeterCost
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests.Record

/-!
# Proofs: the withdrawal request contract of EIP-7002 does what its EIP describes

The contract keeps a queue of withdrawal requests, and a fee that rises with its use.

Each operation of the EIP is a function here.

A theorem runs the code and shows that it computes that function.

The code is the 504 bytes of [EIP-7002][eip-7002-deployment], which its deployment installs.

Source: [EIP-7002][eip-7002-contract].

[eip-7002-deployment]: https://eips.ethereum.org/EIPS/eip-7002#deployment
[eip-7002-contract]: https://eips.ethereum.org/EIPS/eip-7002#withdrawal-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.WithdrawalRequests

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open GasCosts
open EthLib.Execution.Fees.BlobBaseFee (fakeExponential)

/-! ## The contract -/

/-- The most requests that a block takes from the queue, 16, by EIP-7002. -/
def MAX_WITHDRAWAL_REQUESTS_PER_BLOCK : Nat := 16

/-- The requests per block that keep the fee where it is, 2, by EIP-7002. -/
def TARGET_WITHDRAWAL_REQUESTS_PER_BLOCK : Nat := 2

/-- The fee at an excess of 0, 1 wei, by EIP-7002. -/
def MIN_WITHDRAWAL_REQUEST_FEE : Nat := 1

/-- The divisor of the excess in the exponent of the fee, 17, by EIP-7002. -/
def WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION : Nat := 17

/-- The slots of each request in the queue: the caller, then the 56 bytes of input in two. -/
def SLOTS_PER_REQUEST : Nat := 3

/-- The code of the contract as one number: its 504 bytes, the first byte highest.

The input of the deployment transaction of EIP-7002 is 45 bytes of constructor, then these bytes.

Here they come in twelve runs of 40 bytes, then a run of 24 bytes. -/
def CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe1460cb5760115f54807fffffffffffffffff * 256 ^ 464 +
  0xffffffffffffffffffffffffffffffffffffffffffffffff146101f457600182026001905f5b5f82 * 256 ^ 424 +
  0x111560685781019083028483029004916001019190604d565b909390049250505036603814608857 * 256 ^ 384 +
  0x366101f457346101f4575f5260205ff35b34106101f4576001546001016001556003548060030260 * 256 ^ 344 +
  0x04013381556001015f35815560010160203590553360601b5f5260385f601437604c5fa060010160 * 256 ^ 304 +
  0x0355005b6003546002548082038060101160df575060105b5f5b8181146101835782810160030260 * 256 ^ 264 +
  0x040181604c02815460601b8152601401816001015481526020019060020154807fffffffffffffff * 256 ^ 224 +
  0xffffffffffffffffff00000000000000000000000000000000168252906010019060401c90816038 * 256 ^ 184 +
  0x1c81600701538160301c81600601538160281c81600501538160201c81600401538160181c816003 * 256 ^ 144 +
  0x01538160101c81600201538160081c81600101535360010160e1565b910180921461019557906002 * 256 ^ 104 +
  0x556101a0565b90505f6002555f6003555b5f54807fffffffffffffffffffffffffffffffffffffff * 256 ^ 64 +
  0xffffffffffffffffffffffffff14156101cd57505f5b6001546002828201116101e25750505f6101 * 256 ^ 24 +
  0xe8565b01600290035b5f555f600155604c025ff35b5f5ffd

/-- The code of the withdrawal request contract, 504 bytes, by EIP-7002. -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 504

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  decide +kernel

/-! ## The operations -/

/-- The three words of a request from `caller` with the input `input`, as the queue holds them.

They are the caller, then the two words of the input, read big-endian with zeros past its end.

The last word holds the end of the public key, the amount big-endian, then 8 zero bytes. -/
def requestWords (caller : Address) (input : ByteArray) : List U256 :=
  requestWordsOf 2 caller input

/-- The data of the log of a request: the 20 bytes of the caller, then the input. -/
def logData (caller : Address) (input : ByteArray) : ByteArray :=
  requestLog caller input

/-- The record of 76 bytes of the request at the index `index`, counted from the start of the queue.

It is the source address, the public key of the validator, then the amount, little-endian. -/
def record (read : U256 → U256) (index : U256) : ByteArray :=
  let slot := 4 + 3 * index
  -- The address is the last 20 bytes of the first slot, since the code stores the caller as a word.
  --
  -- The pseudocode of the EIP slices bytes 0 to 20 instead.
  --
  -- The key starts with the 32 bytes of the second slot.
  (wordBytes (read slot)).extract 12 32 ++ wordBytes (read (slot + 1)) ++
    -- The key ends with the first 16 bytes of the third slot.
    (wordBytes (read (slot + 2))).extract 0 16 ++
    -- The amount is the next 8 bytes of the third slot, in reverse order.
    --
    -- A record ends with the amount as 8 bytes, little-endian, as the EIP encodes it.
    --
    -- The code keeps the amount big-endian in storage, and reverses its bytes to read a request.
    --
    -- The pseudocode of the EIP stores it little-endian, and reads it as it is.
    --
    -- So the third slot of a request differs from the pseudocode, but the records are the same.
    ⟨((wordBytes (read (slot + 2))).extract 16 24).data.reverse⟩

/-- The code is not a delegation indicator: it has 504 bytes, not 23. -/
theorem delegatedAddress_CODE {fork : EthLib.Base.Fork} : delegatedAddress fork CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, CODE,
    NatCode.size_ofNat, DELEGATION_SIZE]

/-- The contract as a queue contract, with the code, the constants and the record of EIP-7002. -/
def WITHDRAWAL_REQUEST : QueueContract where
  entry := WITHDRAWAL_REQUEST_CONTRACT
  type := Base.RequestType.withdrawal
  code := CODE
  maxPerBlock := MAX_WITHDRAWAL_REQUESTS_PER_BLOCK
  targetPerBlock := TARGET_WITHDRAWAL_REQUESTS_PER_BLOCK
  minFee := MIN_WITHDRAWAL_REQUEST_FEE
  feeFraction := WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION
  inputSize := 56
  record := record
  mem := by simp [SYSTEM_CONTRACTS]
  kind_eq := rfl
  size_ne_zero := by simp [CODE, NatCode.size_ofNat]
  supported := supportedCode_CODE
  delegatedAddress_eq_none := fun _ => delegatedAddress_CODE

/-- What a call with the input `input` and the value `value` gets, when it adds no request.

With no input and no value, it gets the fee as a word, or reverts while the inhibitor holds.

Any input of a size other than 0 or 56 bytes reverts, and so does a value with no input.

The EIP gives only the fee for no input; these reverts come from its code. -/
def getFeeResult (read : U256 → U256) (input : ByteArray) (value : U256) : Option U256 :=
  WITHDRAWAL_REQUEST.getFeeResult read input value

/-- A call with the value `value` pays the fee: the fee is defined and at most the value. -/
def pays (read : U256 → U256) (value : U256) : Bool :=
  WITHDRAWAL_REQUEST.pays read value

/-! ## The loop of the fee -/

/-- The number of the code in sixteen runs: 24 bytes, then fifteen runs of 32 bytes.

The runs nest in a balanced tree, so that each power of 256 stays below `256^256`. -/
theorem CODE_NUMBER_eq :
    -- The number of the code is this nested sum of its sixteen runs.
    CODE_NUMBER =
    (((0x3373fffffffffffffffffffffffffffffffffffffffe1460 * 256 ^ 32 +
    0xcb5760115f54807fffffffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 64 +
    (0xffffffffffffffff146101f457600182026001905f5b5f821115606857810190 * 256 ^ 32 +
    0x83028483029004916001019190604d565b909390049250505036603814608857)) * 256 ^ 160 +
    ((0x366101f457346101f4575f5260205ff35b34106101f457600154600101600155 * 256 ^ 32 +
    0x600354806003026004013381556001015f35815560010160203590553360601b) * 256 ^ 96 +
    (0x5f5260385f601437604c5fa0600101600355005b600354600254808203806010 * 256 ^ 64 +
    (0x1160df575060105b5f5b8181146101835782810160030260040181604c028154 * 256 ^ 32 +
    0x60601b8152601401816001015481526020019060020154807fffffffffffffff)))) * 256 ^ 224 +
    ((0xffffffffffffffffff0000000000000000000000000000000016825290601001 * 256 ^ 64 +
    (0x9060401c908160381c81600701538160301c81600601538160281c8160050153 * 256 ^ 32 +
    0x8160201c81600401538160181c81600301538160101c81600201538160081c81)) * 256 ^ 128 +
    ((0x600101535360010160e1565b910180921461019557906002556101a0565b9050 * 256 ^ 32 +
    0x5f6002555f6003555b5f54807fffffffffffffffffffffffffffffffffffffff) * 256 ^ 64 +
    (0xffffffffffffffffffffffffff14156101cd57505f5b60015460028282011161 * 256 ^ 32 +
    0x01e25750505f6101e8565b01600290035b5f555f600155604c025ff35b5f5ffd))) := by
  decide +kernel

/-- The code runs the loop of the fee from byte 69, as the consolidation request contract does. -/
theorem feeLoopCode_CODE : FeeLoopCode CODE 0 :=
  FeeLoopCode.of_ofNat (by decide) (by decide) (by decide +kernel)
    (by evm_code [CODE_NUMBER_eq]) (by evm_code [CODE_NUMBER_eq])
    (by evm_dest [CODE_NUMBER_eq]) (by evm_dest [CODE_NUMBER_eq])

/-- The code runs the path of a call from another address, with the constants of EIP-7002. -/
theorem feePathCode_CODE :
    FeePathCode CODE 0xcb WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION 500 56 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  byte := FeePathCode.byte_ofNat (by decide +kernel)
  push1 := by evm_code [CODE, CODE_NUMBER_eq]
  push31 := by evm_code [CODE, CODE_NUMBER_eq]
  push117 := by evm_code [CODE, CODE_NUMBER_eq]
  push132 := by evm_code [CODE, CODE_NUMBER_eq]
  push23 := by evm_code [CODE, CODE_NUMBER_eq]
  push26 := by evm_code [CODE, CODE_NUMBER_eq, WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION]
  push65 := by evm_code [CODE, CODE_NUMBER_eq]
  push114 := by evm_code [CODE, CODE_NUMBER_eq]
  system_lt := by decide
  fraction_lt := by decide
  size_lt := by decide
  dest_system := by evm_dest [CODE, CODE_NUMBER_eq]
  push121 := by evm_code [CODE, CODE_NUMBER_eq]
  push126 := by evm_code [CODE, CODE_NUMBER_eq]
  push139 := by evm_code [CODE, CODE_NUMBER_eq]
  loop := feeLoopCode_CODE
  dest136 := by evm_dest [CODE, CODE_NUMBER_eq]
  rev := {
    lt := by decide
    end_lt := by simp [CODE, NatCode.size_ofNat]
    dest := by evm_dest [CODE, CODE_NUMBER_eq]
    byte0 := by evm_code [CODE, CODE_NUMBER_eq]
    byte1 := by evm_code [CODE, CODE_NUMBER_eq]
    byte2 := by evm_code [CODE, CODE_NUMBER_eq]
    byte3 := by evm_code [CODE, CODE_NUMBER_eq] }

/-- The code starts its system call from byte 203, for at most 16 requests. -/
theorem dequeueStartCode_CODE : DequeueStartCode CODE 0xcb 1 MAX_WITHDRAWAL_REQUESTS_PER_BLOCK where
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
  pushMax := by evm_code [CODE, CODE_NUMBER_eq, MAX_WITHDRAWAL_REQUESTS_PER_BLOCK]
  pushDest := by evm_code [CODE, CODE_NUMBER_eq]
  pushMax' := by evm_code [CODE, CODE_NUMBER_eq, MAX_WITHDRAWAL_REQUESTS_PER_BLOCK]
  dest := by evm_dest [CODE, CODE_NUMBER_eq]

/-- The code ends its system call from byte 387, for a target of 2 and records of 76 bytes. -/
theorem dequeueTailCode_CODE : DequeueTailCode CODE 387 2 76 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  end_lt := by decide
  byte := DequeueTailCode.byte_ofNat (by decide +kernel)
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
  push33 := by evm_code [CODE, CODE_NUMBER_eq]
  push75 := by evm_code [CODE, CODE_NUMBER_eq]
  push68 := by evm_code [CODE, CODE_NUMBER_eq]
  push84 := by evm_code [CODE, CODE_NUMBER_eq]
  push91 := by evm_code [CODE, CODE_NUMBER_eq]
  dest74 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest95 := by evm_dest [CODE, CODE_NUMBER_eq]
  dest101 := by evm_dest [CODE, CODE_NUMBER_eq]
  push78 := by evm_code [CODE, CODE_NUMBER_eq]
  push97 := by evm_code [CODE, CODE_NUMBER_eq]
  target_lt := by decide
  size_lt := by decide

/-- From byte 143, the code adds a request of 2 input words, 56 bytes long. -/
theorem addPathCode_CODE : AddPathCode CODE 0 2 56 where
  two_le := by decide
  log_lt := by decide
  size_le := by simp [CODE, NatCode.size_ofNat]
  head := fun i h h1 h2 h3 => by
    simp only [Nat.zero_add] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, i = 143 + k := ⟨i - 143, by omega⟩
    rw [Nat.add_sub_cancel_left]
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

/-- The code writes the amount of a record little-endian from byte 317. -/
theorem amountBytesCode_CODE : AmountBytesCode CODE 317 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  byte := AmountBytesCode.byte_ofNat (by decide +kernel)

/-! The proofs read the code through the equation above, never by unfolding it.

The number of the code is a sum of terms with powers of 256 up to `256^464`.

Without the attribute, each step reduces these powers, and the step exceeds the recursion depth.

The attribute keeps the code opaque, so the steps read it only through the equation. -/
attribute [local irreducible] CODE

/-! ## A call that adds no request -/

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- A call from another address, whose input is not 56 bytes, gets the fee or reverts. -/
theorem spec_getFee
    -- A bound on the steps of the loop of the fee.
    {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input is not 56 bytes.
    (hsize : message.calldata.size ≠ 56)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_WITHDRAWAL_REQUEST_FEE WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The frame has at least 100,000 gas, and 100 more for each of these steps.
    (hgas : 100000 + 100 * m ≤ gas) :
    -- One counter meters the run; from Glamsterdam, a run with no error carries to the state meter.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- It returns the fee as a word or reverts with no output; its state reads as at the start.
      (Answer state (getFeeResult (storageOf state message.currentTarget) message.calldata
        message.value)) :=
  WITHDRAWAL_REQUEST.spec_getFee feePathCode_CODE (fun _ => rfl) rfl hfork hcaller hsize hpure
    hbound hfits (by omega)

/-! ## A call that adds a request -/

/-- A call from another address with 56 bytes of input adds a request, as the EIP-7002 code does. -/
theorem spec_add
    -- A bound on the steps of the loop of the fee.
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
    -- The input is the public key of the validator, then the amount as 8 bytes, big-endian.
    (hsize : message.calldata.size = 56)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_WITHDRAWAL_REQUEST_FEE WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The frame has at least 200,000 gas, 1,000,000 from Glamsterdam, and 100 more per step.
    (hgas : 200000 * storageGasScale fork + 100 * m ≤ gas) :
    -- A one-counter model, not EIP-8037; a revert or clean stop carries to the state gas meter.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- When the value pays the fee, the frame adds the request of the caller and the input.
      if pays (storageOf state message.currentTarget) message.value then
        -- It queues and logs the caller and the input, the amount big-endian unlike the pseudocode.
        Added SLOTS_PER_REQUEST message.currentTarget (requestWords message.caller message.calldata)
          (logData message.caller message.calldata) state substate evm
      -- Otherwise it reverts with no output, and its state reads as the state it starts from.
      else Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  refine WITHDRAWAL_REQUEST.spec_pay feePathCode_CODE (fun _ => rfl) rfl hfork hcaller hsize hpure
    hfits (by omega)
    fun _ g ss hg hlogs => Spec.consequence (addPathCode_CODE.spec_add
      (S := state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) hfork
      hstatic hpure hacc hsize (by omega)) (fun _ h => h) ?_
  rintro evm ⟨⟨herr, hout, hw, hlog⟩, -⟩
  exact ⟨herr, hout, hw, by rw [hlog, hlogs]; rfl⟩

/-- The rule of a call that adds a request holds under the state gas meter of EIP-8037. -/
theorem spec_add_covered
    -- A bound on the steps of the loop of the fee.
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
    -- The input is the public key of the validator, then the amount as 8 bytes, big-endian.
    (hsize : message.calldata.size = 56)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_WITHDRAWAL_REQUEST_FEE WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The frame has at least 200,000 gas, 1,000,000 from Glamsterdam, and 100 more per step.
    (hgas : 200000 * storageGasScale fork + 100 * m ≤ gas) :
    -- The meter is the state gas meter, the one of every fork from Glamsterdam.
    Spec (Meter := StateGasMeter) fork
      -- The start covers the one-counter start: execution gas alone covers `gas`, no reservoir.
      (Covered (At CODE message 0 [] .empty gas state substate returnData))
      -- The end covers a one-counter frame that meets the rule below.
      (Covered fun evm =>
        -- When the value pays the fee, that frame adds the request.
        if pays (storageOf state message.currentTarget) message.value then
          -- It queues the request words and logs the caller and the input.
          Added SLOTS_PER_REQUEST message.currentTarget
            (requestWords message.caller message.calldata)
            (logData message.caller message.calldata) state substate evm
        -- Otherwise it reverts with no output, and its state reads as the start.
        else Answer state none evm) :=
  (spec_add (returnData := returnData) hfork hcaller hstatic hpure hacc hsize hfits hgas).covered
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary CODE)
      (start_of_supportedCode supportedCode_CODE)) fun _ => carried_of_added

/-- From Shapella, a call that pays the fee adds its request, for at most the gas of the bound. -/
theorem costs_add
    -- A bound on the steps of the loop of the fee.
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
    -- The input is the public key of the validator, then the amount as 8 bytes, big-endian.
    (hsize : message.calldata.size = 56)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_WITHDRAWAL_REQUEST_FEE WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The value pays the fee.
    (hpays : pays (storageOf state message.currentTarget) message.value = true)
    -- The frame starts with at least the gas of the bound.
    (hgas : 2266 + 87 * m + 150000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Costs (Step fork) (At CODE message 0 [] .empty gas state substate returnData)
      -- The frame stops.
      (fun evm => evm.running = false ∧
        -- It holds the request words at the tail of the queue, and the log.
        Added SLOTS_PER_REQUEST message.currentTarget (requestWords message.caller message.calldata)
          (logData message.caller message.calldata) state substate evm)
      -- The bound is 2,266 plus 87 per step plus 150,000 for storage, 750,000 from Glamsterdam.
      (2266 + 87 * m + 150000 * storageGasScale fork) := by
  -- The request has two input words: five writes and one budget for the reads and the log.
  refine ((WITHDRAWAL_REQUEST.costs_add feePathCode_CODE addPathCode_CODE (fun _ => rfl) rfl hfork
    hcaller hstatic hpure hacc hsize hfits hpays (by omega)).mono (by omega)).consequence
    (fun _ h => h) fun _ h => h

/-- From Shapella, a call that pays the fee adds its request under the meter of EIP-8037. -/
theorem costs_add_covered
    -- A bound on the steps of the loop of the fee.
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
    -- The input is the public key of the validator, then the amount as 8 bytes, big-endian.
    (hsize : message.calldata.size = 56)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_WITHDRAWAL_REQUEST_FEE WITHDRAWAL_REQUEST_FEE_UPDATE_FRACTION
        (storageOf state message.currentTarget 0).toNat m)
    -- The value pays the fee.
    (hpays : pays (storageOf state message.currentTarget) message.value = true)
    -- The counter starts with at least the gas of the bound.
    (hgas : 2266 + 87 * m + 150000 * storageGasScale fork ≤ gas)
    -- A frame `high` under the state gas meter, the meter that counts gas from Glamsterdam.
    {high : Evm fork StateGasMeter}
    -- `high` covers the start under one counter: its execution gas alone covers it and fits a word.
    (covered : Covered (At CODE message 0 [] .empty gas state substate returnData) high) :
    -- The steps from `high` reach a frame `after`.
    ∃ after, Reaches (Step fork) high after ∧
      -- The frame `after` stops.
      after.running = false ∧
      -- It covers a frame with the request words at the tail of the queue and the log.
      Covered (Added SLOTS_PER_REQUEST message.currentTarget
        (requestWords message.caller message.calldata) (logData message.caller message.calldata)
        state substate) after ∧
      -- The execution gas and the reservoir of state gas drop, in sum, by at most the bound.
      high.gas.gasLeft + high.gas.reservoir ≤
        after.gas.gasLeft + after.gas.reservoir +
          (2266 + 87 * m + 150000 * storageGasScale fork) := by
  obtain ⟨after, reached, ⟨low, ⟨stopped, added⟩, follows, fits⟩, bound⟩ :=
    (costs_add hfork hcaller hstatic hpure hacc hsize hfits hpays hgas).covered
      (fun _ hat => hat.ready supportedCode_CODE (zero_boundary CODE)
        (start_of_supportedCode supportedCode_CODE))
      (fun _ h => ⟨h.1, .inl h.2.1⟩) covered
  refine ⟨after, reached, ?_, ⟨low, added, follows, fits⟩, bound⟩
  -- The frame under the state gas meter stops as the frame under one counter does.
  obtain ⟨_, -, rfl⟩ := follows
  exact stopped

/-! ## The system call -/

/-- A record has 76 bytes. -/
private theorem size_record (read : U256 → U256) (index : U256) :
    (record read index).size = 76 := by
  have hr : ∀ a : ByteArray, (⟨a.data.reverse⟩ : ByteArray).size = a.size := fun a => by
    simp [← ByteArray.size_data]
  simp only [record, ByteArray.size_append, ByteArray.size_extract, size_wordBytes, hr]
  decide

/-- From byte 308, the code writes the amount of a record, then goes back to the loop head. -/
private theorem deq_amount
    -- The state, the substate, memory, its bytes, gas, counts, the stack words and the goal.
    {S : TransactionState} {ss : Substate} {M R : ByteArray}
    {g k c : Nat} {v o r2 tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- Memory holds `R` from offset 0.
    (hR : Holds M 0 R)
    -- `R` has `76 * k + 68` bytes: `k` records of 76 bytes, then 68 bytes of the next.
    (hRs : R.size = 76 * k + 68)
    -- Memory has at least `76 * k + 76` bytes, the end of that record.
    (hM : 76 * k + 76 ≤ M.size)
    -- The word `o` is `76 * k + 52`, the offset of the third word of the record.
    (ho : o.toNat = 76 * k + 52)
    -- Fewer than 16 records come before.
    (hk : k < 16)
    -- The frame has at least 200 gas.
    (hg : 200 ≤ g)
    -- Take memory `M'` that holds `R`, then bytes 16 to 23 of the third word `v` reversed.
    (next : ∀ M' g', Holds M' 0 (R ++ ⟨((wordBytes v).extract 16 24).data.reverse⟩) →
      -- `M'` keeps the size of `M`.
      M'.size = M.size →
      -- The run spent at most 200 gas.
      g ≤ g' + 200 →
      -- From the head at byte 225, with `k + 1` records written, the code ends in `Q`.
      Spec fork (At CODE message 225 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, r2, tail] M'
        g' S ss returnData) Q) :
    -- Then the code from byte 308, with `v`, `o`, `k`, `c` and the rest stacked, ends in `Q`.
    Spec fork (At CODE message 308 [v, o, BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail] M g S
      ss returnData) Q := by
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  have h68 : (add 16#256 o).toNat = 76 * k + 68 := toNat_add_ofNat_of_lt ho (by omega)
  generalize add 16#256 o = o' at h68 ⊢
  -- The eight bytes of the amount, the low 8 bytes of the word shifted right by 64 bits.
  refine amountBytesCode_CODE.spec (Nat.le_trans (by decide) hfork) h68 (by omega) hR hRs
    (holds_empty (by omega)) (by simp) (by omega) fun M' hR' hs' => ?_
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  rw [extract_wordBytes_shr, ByteArray.append_empty] at hR'
  exact Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, r2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl (next M' _ hR' hs' (by omega))

/-- From the head of the loop at byte 225, one run writes the record `k` places after the head. -/
private theorem deq_body
    -- The storage, the state, the substate, memory, gas, the counts, the tail and the goal.
    {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false)
    -- Fewer than `c` records are written so far.
    (hk : k < c)
    -- The loop takes at most 16 records.
    (hc : c ≤ 16)
    -- The storage of the contract is `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the first `k` records from offset 0.
    (hM : Holds M 0 (taken record read k))
    -- Memory has whole words.
    (hMs : M.size % 32 = 0)
    -- The frame has at least 9,000 gas.
    (hg : 9000 ≤ g)
    -- Take memory `M'` grown to hold the first `k + 1` records.
    (next : ∀ M' S' g' ss', Holds M' 0 (taken record read (k + 1)) → M'.size % 32 = 0 →
      -- The state `S'` keeps the storage `read` at the contract, and the rest.
      WritesStorage message.currentTarget read S S' →
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) → g ≤ g' + 9000 →
      -- From the head at byte 225, with `k + 1` records written, the code ends in `Q`.
      Spec fork (At CODE message 225 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail]
        M' g' S' ss' returnData) Q) :
    -- Then the code from the head, with `k` records written, ends in `Q`.
    Spec fork (At CODE message 225 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S
      ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 76#256 (BitVec.ofNat 256 k)).toNat = 76 * k := by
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
  generalize hgo : mul 76#256 (BitVec.ofNat 256 k) = off at hoff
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
  have h20 : (add 20#256 off).toNat = 76 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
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
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  have h52 : (add 32#256 (add 20#256 off)).toNat = 76 * k + 52 :=
    toNat_add_ofNat_of_lt h20 (by omega)
  refine mstore_grow (by evm_code [CODE, CODE_NUMBER_eq]) (by evm_code [CODE, CODE_NUMBER_eq])
    hm₂ h52 (by omega) (by omega) fun M₃ e₃ g5 hM₃ hf₃ hs₃ hm₃ hg5 => ?_
  simp only [storageOf_recordStorageRead, hread] at hM₁ hM₂ hM₃ ⊢
  have hR := holds_head hM (size_taken size_record read k) hM₁ hM₂ hM₃ hf₁ hf₂ hf₃
  have hRs : (taken record read k ++ ((wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ (wordBytes (read (add 2#256 sl))).extract 0 16)).size =
      76 * k + 68 := by
    simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes,
      size_taken size_record]
    omega
  refine deq_amount hfork hR hRs (by omega) h52 (by omega) (by omega) fun M' g' hR' hs' hg' => ?_
  refine next M' _ g' _ ?_ (by rw [hs']; exact hm₃)
    ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl⟩ (fun _ => rfl) (by omega)
  have e : record read (read 2 + BitVec.ofNat 256 k) = (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ (wordBytes (read (add 2#256 sl))).extract 0 16 ++
      ⟨((wordBytes (read (add 2#256 sl))).extract 16 24).data.reverse⟩ := by
    simp only [record, hsl', add, BitVec.add_comm sl]
    rfl
  rw [taken_succ, e]
  rw [ByteArray.append_assoc] at hR'
  exact hR'

/-- At the head of the loop at byte 225, with all `c` records written, the loop leaves at 387. -/
private theorem deq_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At CODE message 387
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At CODE message 225 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g S ss
      returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  evm_step [CODE, CODE_NUMBER_eq]
  exact next _ (by omega)

/-- From the head of the loop at byte 225, the loop writes the records from request `k` up to `c`.

It leaves at byte 387, with the records of the first `c` requests in memory. -/
private theorem deq_loop {read : U256 → U256} {tail : U256} {c : Nat} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The message is not pure.
    (hpure : message.txEnv.pure = false)
    -- At most 16 requests are taken.
    (hc : c ≤ 16)
    -- The loop has `n` runs left.
    (n : Nat) :
    -- Take a state, a substate, a memory, a gas and a count `k`.
    ∀ {S : TransactionState} {ss : Substate} {M : ByteArray} {g k : Nat},
    -- The count `k` of records written so far is `n` below `c`.
    k + n = c →
    -- The storage of the contract is `read`.
    storageOf S message.currentTarget = read →
    -- Memory holds the first `k` records.
    Holds M 0 (taken record read k) →
    -- The size of memory is a multiple of 32.
    M.size % 32 = 0 →
    -- The frame has the gas of `n` runs and the exit.
    deqGas 9000 n ≤ g →
    -- The frame at byte 387, with all `c` records written, meets `Q`.
    (∀ M' S' g' ss',
      -- Memory holds all `c` records.
      Holds M' 0 (taken record read c) →
      -- The contract keeps the storage `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code is kept.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- At most the gas of `n` runs and the exit is spent.
      g ≤ g' + deqGas 9000 n →
      -- The frame at byte 387 meets `Q`.
      Spec fork (At CODE message 387 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, read 2, tail] M' g'
        S' ss' returnData) Q) →
    -- Then so does the frame at the head of the loop, at byte 225.
    Spec fork (At CODE message 225 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S
      ss returnData) Q := by
  induction n with
  | zero =>
    intro S ss M g k hk hread hM hMs hg next
    rw [Nat.add_zero] at hk
    subst hk
    simp only [deqGas] at hg next
    have heq : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 k) ≠ 0 := by simp [equal]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    evm_step [CODE, CODE_NUMBER_eq]
    exact next M S _ ss hM (hread ▸ WritesStorage.refl _ _) (fun _ => rfl)
      (by omega)
  | succ n ih =>
    intro S ss M g k hk hread hM hMs hg next
    simp only [deqGas] at hg next
    refine deq_body hfork hpure (by omega) hc hread hM hMs (by omega)
      fun M₁ S₁ g₁ ss₁ hM₁ hM₁s hw₁ hp₁ hg₁ =>
      ih (by omega) (funext hw₁.1) hM₁ hM₁s (by omega) fun M' S' g' ss' hM' hw' hp' hg' =>
        next M' S' g' ss' hM' (WritesStorage.trans hw₁ hw') (fun hf => (hp' hf).trans (hp₁ hf))
          (Nat.le_trans hg₁ (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hg' _))

/-- From the head of the loop at byte 225, with memory empty, the code takes the requests.

It returns their records, and holds the storage after the requests are taken. -/
private theorem deq_rest {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the contract is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The counters of `r` meet the bounds under which the code computes as the EIP.
    (hb : Bounded r)
    -- The budget is 265,000 gas before Glamsterdam and 1,325,000 from it.
    (hg : 265000 * storageGasScale fork ≤ g) :
    -- The frame starts at the head with 0, the count to take, the head and the tail stacked.
    Spec fork (At CODE message 225 [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 16 r), r 2,
        r 3] .empty g S ss returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records of the requests it takes.
      evm.output = taken record r (numDequeued 16 r) ∧
      -- The contract holds the storage after the take; other storage, accounts and codes stay.
      WritesStorage message.currentTarget (afterDequeue 16 2 r) S evm.state ∧
      (.hegota ≤ fork → evm.state.pendingCode = S.pendingCode) := by
  have hscale := one_le_storageGasScale fork
  have hc2 : numDequeued 16 r ≤ 16 := Nat.min_le_right _ _
  have hdg := deqGas_le 9000 hc2
  refine deq_loop hfork hpure hc2 (numDequeued 16 r) (by omega) hr (holds_empty (Nat.le_refl _)) rfl
    (by omega) fun M' S' g' ss' hM' hw' hp' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc
  have hMs := hM'.1
  rw [Nat.zero_add, size_taken size_record] at hMs
  refine Spec.consequence (dequeueTailCode_CODE.spec_head hfork hstatic hpure hacc'
    (funext hw'.1) hb
    (by decide) hMs
    (by omega)) (fun _ h => h) fun evm ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, ?_, WritesStorage.trans hw' h3, fun hf => (h4 hf).trans (hp' hf)⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_record] at this
  exact this

/-- A call from the system address takes requests from the queue, as EIP-7002 describes. -/
theorem spec_dequeue
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The counters of the storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf state message.currentTarget))
    -- The conservative one-counter budget is 300,000 gas before Glamsterdam and 1,500,000 from it.
    (hgas : 300000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records, of 76 bytes each, of at most 16 requests from the head.
      evm.output = dequeued MAX_WITHDRAWAL_REQUESTS_PER_BLOCK record
        (storageOf state message.currentTarget) ∧
      -- It takes the requests, resets the count, sets the excess for a target of 2, keeps the rest.
      WritesStorage message.currentTarget
        (afterDequeue MAX_WITHDRAWAL_REQUESTS_PER_BLOCK TARGET_WITHDRAWAL_REQUESTS_PER_BLOCK
          (storageOf state message.currentTarget))
      -- From Hegotá, it keeps the pending code hashes.
        state evm.state ∧
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) := by
  exact WITHDRAWAL_REQUEST.spec_dequeue (rest := 265000)
    feePathCode_CODE.systemJump dequeueStartCode_CODE
    (fun _ _ _ _ hacc' hr hb hg => deq_rest hfork hstatic hpure hacc' hr hb hg) hfork hcaller
    hpure hacc
    hbounded (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hgas)

/-- The withdrawal request address is not a precompile. -/
theorem addedAt_WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS :
    Precompiles.addedAt WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS.toU256.toNat = none :=
  WITHDRAWAL_REQUEST.addedAt

/-- From Shapella, the code takes the requests with 300,000 gas, scaled from Glamsterdam. -/
theorem dequeues (hfork : .shapella ≤ fork) : WITHDRAWAL_REQUEST.Dequeues fork 300000 :=
  fun _ _ _ _ hcaller hstatic hpure hacc hread hgas =>
    spec_dequeue hfork hcaller hstatic hpure hacc hread hgas

/-- From Pectra, the system call of a block to the contract takes its requests. -/
theorem systemCall_dequeue
    -- The block environment, the block state and the data of the call.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {data : ByteArray}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The account at the withdrawal request address must hold the code of EIP-7002.
    (hcode : (TransactionState.ofBlock block).getAccountCode WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE)
    -- The counters of its storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf (.ofBlock block) WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS)) :
    -- The call, with the gas meter of its fork and whatever its data, returns `out`.
    ∃ out, systemCall env block WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- It returns the records of at most 16 requests from the head.
      out.returnData = dequeued MAX_WITHDRAWAL_REQUESTS_PER_BLOCK record
        (storageOf (.ofBlock block) WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the take; other storage, accounts and codes stay.
      WritesStorage WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS
        (afterDequeue MAX_WITHDRAWAL_REQUESTS_PER_BLOCK TARGET_WITHDRAWAL_REQUESTS_PER_BLOCK
          (storageOf (.ofBlock block) WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState :=
  WITHDRAWAL_REQUEST.systemCall_dequeue (Nat.le_trans (by decide) hfork)
    (dequeues (Nat.le_trans (by decide) hfork))
    (by have := storageGasScale_le fork; simp only [SYSTEM_TRANSACTION_GAS]; omega)
    hcode hbounded

/-- Empty withdrawal request code rejects the request phase of a block from Pectra.

Reading the requests then fails with the empty-contract error.

This is the rejection that [EIP-7002][eip7002] requires.

[eip7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call -/
theorem readRequests_of_empty {env : BlockEnvironment fork} {body : BodyState}
    (hfork : .pectra ≤ fork)
    (hcode : (TransactionState.ofBlock body.blockState).getAccountCode
      WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS = .ok .empty) :
    readRequests env body = .error (.systemContractEmpty WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS) :=
  readRequests_of_empty_after (pre := []) (requestContracts_of_pectra hfork) rfl hcode

/-- No block request result succeeds when the withdrawal contract has no code.

This is the rejection required by [EIP-7002][eip7002].

[eip7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call -/
theorem blockRequests_ne_ok_of_empty {env : BlockEnvironment fork} {body : BodyState}
    {depositContract : Address} {logs : List Log} {result : RequestsOutput}
    (hfork : .pectra ≤ fork)
    (hcode : (TransactionState.ofBlock body.blockState).getAccountCode
      WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS = .ok .empty) :
    blockRequests depositContract env body logs ≠ .ok result :=
  blockRequests_ne_ok_of_readRequests_error hfork (readRequests_of_empty hfork hcode)

end EthLib.Execution.Blocks.WithdrawalRequests
