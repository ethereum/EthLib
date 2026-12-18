module

public import EthLib.Execution.Proofs.Blocks.SystemCall.AmountBytes
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderQueue
public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueStart
import EthLib.Execution.Proofs.Blocks.SystemCall.AddPath

/-!
# Proofs: the builder deposit contract of EIP-8282 does what its EIP describes

The contract keeps a queue of builder deposits, and a fee that rises with its use.

Each operation of the EIP is a function here.

A theorem runs the code and shows that it computes that function.

The code is the 628 bytes built from the reference that [EIP-8282][eip-8282-ref] cites.

Source: [EIP-8282][eip-8282-deposit], the deposit requests, and [its system call][eip-8282-call].

[eip-8282-ref]: https://eips.ethereum.org/EIPS/eip-8282#reference-implementation
[eip-8282-deposit]: https://eips.ethereum.org/EIPS/eip-8282#deposit-requests
[eip-8282-call]: https://eips.ethereum.org/EIPS/eip-8282#system-call
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BuilderDeposits

open EthLib.Base (Fork U256 Address GWEI_TO_WEI)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue

/-! ## The contract -/

/-- The most requests that a block takes from the queue, 64, by EIP-8282. -/
def MAX_DEPOSIT_REQUESTS_PER_BLOCK : Nat := 64

/-- The requests per block above which the fee rises, 8, by EIP-8282. -/
def TARGET_DEPOSIT_REQUESTS_PER_BLOCK : Nat := 8

/-- The least stake that a deposit credits, 1 ETH in wei, by EIP-8282. -/
def BUILDER_MIN_DEPOSIT : Nat := 10 ^ 18

/-- The size of the input of a deposit, and of its record, 184 bytes. -/
def INPUT_SIZE : Nat := 184

/-- The slots of each request in the queue: the 184 bytes of the input, in six words. -/
def SLOTS_PER_REQUEST : Nat := 6

/-- The code of the contract as one number: its 628 bytes, the first byte highest. -/
def CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe1461011c575f * 256 ^ 600 +
  0x54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1461027057 * 256 ^ 560 +
  0x60015460088111605257506058565b60089003015b601190600182026001905f5b5f821115607f57 * 256 ^ 520 +
  0x810190830284830290049160010191906064565b90939004925050503660b814609f573661027057 * 256 ^ 480 +
  0x34610270575f5260205ff35b8034106102705760383567ffffffffffffffff1680633b9aca001161 * 256 ^ 440 +
  0x027057633b9aca00029034031061027057600154600101600155600354806006026004015f358155 * 256 ^ 400 +
  0x600101602035815560010160403581556001016060358155600101608035815560010160a0359055 * 256 ^ 360 +
  0x60b85f5f3760b85fa0600101600355005b60035460025480820380604011610131575060405b5f5b * 256 ^ 320 +
  0x8181146101d7578281016006026004018160b8028154815260200181600101548152602001816002 * 256 ^ 280 +
  0x015480825260401c67ffffffffffffffff16816010018160381c81600701538160301c8160060153 * 256 ^ 240 +
  0x8160281c81600501538160201c81600401538160181c81600301538160101c81600201538160081c * 256 ^ 200 +
  0x81600101535360200181600301548152602001816004015481526020019060050154905260010161 * 256 ^ 160 +
  0x0133565b91018092146101e957906002556101f4565b90505f6002555f6003555b36610242575f54 * 256 ^ 120 +
  0x600154817fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff146102 * 256 ^ 80 +
  0x3057600882820111610238575b50505f610264565b0160089003610264565b7fffffffffffffffff * 256 ^ 40 +
  0xffffffffffffffffffffffffffffffffffffffffffffffff5b5f555f60015560b8025ff35b5f5ffd

/-- The code of the builder deposit contract, 628 bytes, built from the reference of EIP-8282. -/
def CODE : ByteArray := NatCode.ofNat CODE_NUMBER 628

/-- The opcode scan skips PUSH data and finds only instructions supported by both meters. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  decide +kernel

/-- The code is not a delegation indicator: it has 628 bytes, not 23. -/
theorem delegatedAddress_CODE {fork : EthLib.Base.Fork} : delegatedAddress fork CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, CODE,
    NatCode.size_ofNat, DELEGATION_SIZE]

/-! ## The operations -/

/-- The six words of a deposit with the input `input`, as the queue holds them.

They are the words of the input from byte 0, every 32 bytes, read big-endian.

Bytes past the end of the input read as zeros.

The third word holds the end of the credentials, the amount, then the start of the signature. -/
def requestWords (input : ByteArray) : List U256 :=
  (List.range SLOTS_PER_REQUEST).map fun j => loadWord input (32 * j) 32

/-- The amount of a deposit in gwei: bytes 80 to 88 of the input, big-endian. -/
def amount (input : ByteArray) : Nat :=
  -- The word at bytes 56 to 88, as the code reads it: its low 8 bytes are bytes 80 to 88.
  (loadWord input 56 32).toNat % 2 ^ 64

/-- A deposit with the storage `read`, the input `input` and the value `value` is accepted.

The inhibitor is not set, the stake is at least the minimum, and the value pays it and the fee. -/
def accepts (read : U256 → U256) (input : ByteArray) (value : U256) : Bool :=
  match countedFee TARGET_DEPOSIT_REQUESTS_PER_BLOCK read with
  | some f =>
    decide (BUILDER_MIN_DEPOSIT ≤ amount input * GWEI_TO_WEI ∧
      amount input * GWEI_TO_WEI + f ≤ value.toNat)
  | none => false

/-- The record of 184 bytes of the request at the index `index` of the queue.

Its six slots start at slot `4 + 6 * index`.

It is the input of the deposit, with its amount little-endian. -/
def record (read : U256 → U256) (index : U256) : ByteArray :=
  let slot := 4 + 6 * index
  -- The key and the start of the credentials fill the first two slots.
  wordBytes (read slot) ++ wordBytes (read (slot + 1)) ++
    -- The third slot holds the end of the credentials, the amount, and the start of the signature.
    (wordBytes (read (slot + 2))).extract 0 16 ++
    -- The record holds the amount as 8 bytes, little-endian, as the EIP encodes it.
    ⟨((wordBytes (read (slot + 2))).extract 16 24).data.reverse⟩ ++
    (wordBytes (read (slot + 2))).extract 24 32 ++
    -- The signature goes on in the last three slots, and ends 24 bytes into the sixth.
    wordBytes (read (slot + 3)) ++ wordBytes (read (slot + 4)) ++
    (wordBytes (read (slot + 5))).extract 0 24

/-- The contract as a queue contract, with the code, the constants and the record of EIP-8282.

Its system call updates the excess as EIP-8282 does, which depends on whether the input is empty. -/
def BUILDER_DEPOSIT_REQUEST : QueueContract where
  entry := BUILDER_DEPOSIT_CONTRACT
  type := Base.RequestType.builderDeposit
  code := CODE
  maxPerBlock := MAX_DEPOSIT_REQUESTS_PER_BLOCK
  targetPerBlock := TARGET_DEPOSIT_REQUESTS_PER_BLOCK
  minFee := MIN_REQUEST_FEE
  feeFraction := REQUEST_FEE_UPDATE_FRACTION
  inputSize := INPUT_SIZE
  record := record
  mem := by simp [SYSTEM_CONTRACTS]
  kind_eq := rfl
  size_ne_zero := by simp [CODE, NatCode.size_ofNat]
  supported := supportedCode_CODE
  delegatedAddress_eq_none := fun _ => delegatedAddress_CODE
  fee := countedFee TARGET_DEPOSIT_REQUESTS_PER_BLOCK
  after := afterSystemCall MAX_DEPOSIT_REQUESTS_PER_BLOCK TARGET_DEPOSIT_REQUESTS_PER_BLOCK

/-! ## The blocks of the code -/

/-- The number of the code in a balanced tree of runs, each power of 256 below `256^256`. -/
theorem CODE_NUMBER_eq :
    -- The number of the code equals the sum below.
    CODE_NUMBER =
    -- The runs of the code, the first byte highest, combined in a balanced tree.
    ((((0x3373ffffffffffffffffffffffffffffffffffff * 256 ^ 64 +
    (0xfffe1461011c575f54807fffffffffffffffffffffffffffffffffffffffffff * 256 ^ 32 +
    0xffffffffffffffffffffff146102705760015460088111605257506058565b60)) * 256 ^ 96 +
    (0x089003015b601190600182026001905f5b5f821115607f578101908302848302 * 256 ^ 64 +
    (0x90049160010191906064565b90939004925050503660b814609f573661027057 * 256 ^ 32 +
    0x34610270575f5260205ff35b8034106102705760383567ffffffffffffffff16))) * 256 ^ 224 +
    ((0x80633b9aca001161027057633b9aca0002903403106102705760015460010160 * 256 ^ 64 +
    (0x0155600354806006026004015f35815560010160203581556001016040358155 * 256 ^ 32 +
    0x6001016060358155600101608035815560010160a035905560b85f5f3760b85f)) * 256 ^ 128 +
    ((0xa0600101600355005b60035460025480820380604011610131575060405b5f5b * 256 ^ 32 +
    0x8181146101d7578281016006026004018160b802815481526020018160010154) * 256 ^ 64 +
    (0x8152602001816002015480825260401c67ffffffffffffffff16816010018160 * 256 ^ 32 +
    0x381c81600701538160301c81600601538160281c81600501538160201c816004)))) * 256 ^ 224 +
    ((0x01538160181c81600301538160101c81600201538160081c8160010153536020 * 256 ^ 64 +
    (0x0181600301548152602001816004015481526020019060050154905260010161 * 256 ^ 32 +
    0x0133565b91018092146101e957906002556101f4565b90505f6002555f600355)) * 256 ^ 128 +
    ((0x5b36610242575f54600154817fffffffffffffffffffffffffffffffffffffff * 256 ^ 32 +
    0xffffffffffffffffffffffffff1461023057600882820111610238575b50505f) * 256 ^ 64 +
    (0x610264565b0160089003610264565b7fffffffffffffffffffffffffffffffff * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffff5b5f555f60015560b8025ff35b5f5ffd)))) := by
  decide +kernel

/-- A byte of the code is the byte of its number, read without unfolding the code. -/
private theorem getElem_CODE (i : Nat) (h : i < CODE.size) :
    CODE[i] = NatCode.natByte CODE_NUMBER 628 i :=
  NatCode.getElem_ofNat CODE_NUMBER 628 i h

/-- The data of a PUSH in the code is that in the code of its number. -/
private theorem pushData_CODE (pc k : Nat) :
    pushData CODE pc k = pushData (NatCode.ofNat CODE_NUMBER 628) pc k :=
  rfl

/-- The jump destinations of the code are those of the code of its number. -/
private theorem validJumpDestinations_CODE :
    validJumpDestinations CODE = validJumpDestinations (NatCode.ofNat CODE_NUMBER 628) :=
  rfl

/-- The code has 628 bytes. -/
private theorem size_CODE : CODE.size = 628 :=
  NatCode.size_ofNat _ _

/-- Proves a fact about a byte or a PUSH of the code, by evaluation on its number.

An optional list gives more rewrite rules. -/
local syntax "code_fact" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| code_fact) => `(tactic| evm_code [getElem_CODE, pushData_CODE,
      validJumpDestinations_CODE, size_CODE, CODE_NUMBER_eq])
  | `(tactic| code_fact [$ls,*]) => `(tactic| evm_code [getElem_CODE, pushData_CODE,
      validJumpDestinations_CODE, size_CODE, CODE_NUMBER_eq, $ls,*])

/-- Proves that a position of the code is a jump destination, by the walk along its opcodes. -/
local macro "code_dest" : tactic => `(tactic| evm_dest [validJumpDestinations_CODE,
  CODE_NUMBER_eq])

/-- Runs one opcode of the code, read from its number. -/
local macro "code_step" : tactic => `(tactic| evm_step [getElem_CODE, pushData_CODE,
  validJumpDestinations_CODE, size_CODE, CODE_NUMBER_eq])

/-- The code starts with the check of its caller, and jumps to byte 284 for the system address.

Its PUSH of the jump destination has two bytes. -/
theorem systemJumpCode_CODE : SystemJumpCode CODE 2 284 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  width_pos := by decide
  width_le := by decide
  system_lt := by decide
  byte0 := by code_fact
  byte1 := by code_fact
  push1 := by code_fact
  byte22 := by code_fact
  byte23 := by code_fact
  push23 := by code_fact
  jumpi := by code_fact
  dest_system := by code_dest

/-- The code runs the loop of the fee from byte 92, 23 bytes after that of EIP-7002. -/
theorem feeLoopCode_CODE : FeeLoopCode CODE 23 :=
  FeeLoopCode.of_ofNat (by decide) (by decide) (by decide +kernel)
    (by evm_code [pushData_CODE, CODE_NUMBER_eq]) (by evm_code [pushData_CODE, CODE_NUMBER_eq])
    (by evm_dest [validJumpDestinations_CODE, CODE_NUMBER_eq])
    (by evm_dest [validJumpDestinations_CODE, CODE_NUMBER_eq])

/-- The code runs the path of a call from another address from byte 27, for inputs of 184 bytes.

The target is 8. -/
theorem builderFeeCode_CODE : BuilderFeeCode CODE 1 TARGET_DEPOSIT_REQUESTS_PER_BLOCK 624 184 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  dest_lt := by decide
  byte := BuilderFeeCode.byte_ofNat (by decide +kernel)
  push29 := by code_fact
  push67 := by code_fact
  push88 := by code_fact
  push154 := by code_fact
  push70 := by code_fact [TARGET_DEPOSIT_REQUESTS_PER_BLOCK]
  push82 := by code_fact [TARGET_DEPOSIT_REQUESTS_PER_BLOCK]
  push136 := by code_fact
  target_lt := by decide
  size_lt := by decide
  push74 := by code_fact
  push78 := by code_fact
  push139 := by code_fact
  dest81 := by code_dest
  dest87 := by code_dest
  dest158 := by code_dest
  loop := feeLoopCode_CODE
  push63 := by code_fact
  push143 := by code_fact
  push148 := by code_fact
  rev := {
    lt := by decide
    end_lt := by simp [CODE, NatCode.size_ofNat]
    dest := by code_dest
    byte0 := by code_fact
    byte1 := by code_fact
    byte2 := by code_fact
    byte3 := by code_fact }

/-- The code starts its system call from byte 284, for at most 64 requests.

Its PUSH of the jump destination has two bytes. -/
theorem dequeueStartCode_CODE : DequeueStartCode CODE 284 2 MAX_DEPOSIT_REQUESTS_PER_BLOCK where
  size_le := by simp [CODE, NatCode.size_ofNat]
  width_pos := by decide
  width_le := by decide
  max_lt := by decide
  dest_lt := by decide
  before := DequeueStartCode.before_ofNat (by decide +kernel)
  pushOp := by code_fact
  after := DequeueStartCode.after_ofNat (by decide +kernel)
  push1 := by code_fact
  push4 := by code_fact
  pushMax := by code_fact [MAX_DEPOSIT_REQUESTS_PER_BLOCK]
  pushDest := by code_fact
  pushMax' := by code_fact [MAX_DEPOSIT_REQUESTS_PER_BLOCK]
  dest := by code_dest

/-- The code ends its system call from byte 471, for a target of 8 and records of 184 bytes. -/
theorem builderTailCode_CODE : BuilderTailCode CODE 471 TARGET_DEPOSIT_REQUESTS_PER_BLOCK 184 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  end_lt := by decide
  byte := BuilderTailCode.byte_ofNat (by decide +kernel)
  head := {
    size_le := by simp [CODE, NatCode.size_ofNat]
    end_lt := by decide
    byte := DequeueHeadCode.byte_ofNat (by decide +kernel)
    push11 := by code_fact
    push22 := by code_fact
    push26 := by code_fact
    push6 := by code_fact
    push14 := by code_fact
    dest18 := by code_dest
    dest29 := by code_dest }
  finish := {
    size_le := by simp [CODE, NatCode.size_ofNat]
    byte := DequeueEndCode.byte_ofNat (by decide +kernel)
    push4 := by code_fact
    push7 := by code_fact }
  push37 := by code_fact
  push41 := by code_fact
  push108 := by code_fact
  push31 := by code_fact
  push75 := by code_fact
  push85 := by code_fact
  push93 := by code_fact
  push103 := by code_fact
  dest89 := by code_dest
  dest97 := by code_dest
  dest107 := by code_dest
  dest141 := by code_dest
  push79 := by code_fact [TARGET_DEPOSIT_REQUESTS_PER_BLOCK]
  push99 := by code_fact [TARGET_DEPOSIT_REQUESTS_PER_BLOCK]
  target_lt := by decide
  size_lt := by decide

/-- The code writes the amount of a record little-endian from byte 370. -/
theorem amountBytesCode_CODE : AmountBytesCode CODE 370 where
  size_le := by simp [CODE, NatCode.size_ofNat]
  byte := AmountBytesCode.byte_ofNat (by decide +kernel)

/-! The proofs read the code only through the facts above, so it stays opaque. -/
attribute [local irreducible] CODE

section Frame

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## A call that reads the fee -/

/-- A call from another address falls through the caller check for 21 gas, on to byte 27. -/
private theorem user_start {Q : Evm fork Nat → Prop} (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hpure : message.txEnv.pure = false) (hgas : 21 ≤ gas)
    (next : Spec fork (At CODE message 27 [] .empty (gas - 21) state substate returnData) Q) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) Q := by
  have hc' := equal_SYSTEM_ADDRESS_of_ne hcaller
  code_step
  code_step
  code_step
  code_step
  code_step
  exact next

/-- A call from another address, whose input is not 184 bytes, gets the fee or reverts. -/
theorem spec_getFee {m : Nat}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame is not pure: a proof frame halts on CALLER, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The input is not a deposit.
    (hsize : message.calldata.size ≠ INPUT_SIZE)
    -- The input has fewer than `2^256` bytes, so the size word of the EVM is its size.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess TARGET_DEPOSIT_REQUESTS_PER_BLOCK
          (storageOf state message.currentTarget)) m)
    -- The frame has at least 4,521 gas, and 87 more for each of these steps.
    (hgas : 4521 + 87 * m ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData)
      -- The frame returns the fee as a word or reverts with no output, as EIP-8282 describes.
      (Answer
        -- The state of the frame reads as `state`, the state it starts from.
        state
        -- The fee counts the requests of the block so far above the target of 8.
        (BUILDER_DEPOSIT_REQUEST.getFeeResult (storageOf state message.currentTarget)
          message.calldata message.value)) := by
  refine user_start hcaller hpure (by omega) ?_
  have h := builderFeeCode_CODE.spec_getFee (message := message) (state := state)
    (substate := substate) (returnData := returnData) (gas := gas - 21) hfork hpure hsize hbound
    hfits
    (by omega)
  exact h

/-! ## A call that adds a request -/

/-- From byte 159, with the fee `F`, the code checks the value and the amount of the deposit. -/
private theorem add_checks {S : TransactionState} {ss : Substate} {g F : Nat}
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The fee fits in a word.
    (hF : F < 2 ^ 256)
    -- The frame has at least 100 gas.
    (hg : 100 ≤ g)
    -- A check fails unless the stake is at least the minimum and the value pays it and the fee.
    (hrev : ¬ (BUILDER_MIN_DEPOSIT ≤ amount message.calldata * GWEI_TO_WEI ∧
      amount message.calldata * GWEI_TO_WEI + F ≤ message.value.toNat) →
      -- On a failed check, a revert with no output, whose state reads as `S`, meets `Q`.
      ∀ evm, Answer S none evm → Q evm)
    -- When the stake is at least the minimum and the value pays it and the fee, the code goes on.
    (next : BUILDER_MIN_DEPOSIT ≤ amount message.calldata * GWEI_TO_WEI →
      amount message.calldata * GWEI_TO_WEI + F ≤ message.value.toNat →
      -- The checks spent at most 100 gas.
      ∀ g', g ≤ g' + 100 →
      -- The code is at byte 205, with the stack and memory empty.
      Spec fork (At CODE message 205 [] .empty g' S ss returnData) Q) :
    -- Then the code from byte 159, with the fee alone on the stack, ends in `Q`.
    Spec fork (At CODE message 159 [BitVec.ofNat 256 F] .empty g S ss returnData) Q := by
  -- The value pays the fee.
  code_step
  code_step
  code_step
  code_step
  code_step
  by_cases hp : message.value.toNat < F
  · have hlt : lessThan message.value (BitVec.ofNat 256 F) ≠ 0 := by
      simp only [lessThan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF]
      rw [ite_eq_left (by omega)]
      decide
    exact Spec.consequence (builderFeeCode_CODE.rev.jumpi hfork (by code_fact) (by code_fact) hlt
      (by simp) (by omega)) (fun _ h => h) fun evm h => hrev (by omega) evm h
  have hlt : lessThan message.value (BitVec.ofNat 256 F) = 0 := by
    simp only [lessThan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF]
    rw [ite_eq_right_iff]
    intro h
    omega
  code_step
  -- The amount, the low 8 bytes of the word at byte 56 of the input.
  code_step
  code_step
  code_step
  code_step
  have hamt : (bitwiseAnd 18446744073709551615#256 (loadWord message.calldata 56 32)).toNat =
      amount message.calldata := by
    rw [toNat_bitwiseAnd, Nat.and_comm, amount]
    rw [show (18446744073709551615#256 : U256).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  generalize bitwiseAnd 18446744073709551615#256 (loadWord message.calldata 56 32) = a at hamt
  -- The stake is at least the minimum.
  code_step
  code_step
  code_step
  code_step
  have h9 : (1000000000#256 : U256).toNat = 1000000000 := rfl
  by_cases ha : a.toNat < 1000000000
  · have hgt : greaterThan 1000000000#256 a ≠ 0 := by
      simp only [greaterThan, h9, gt_iff_lt, ha, ↓reduceIte]
      decide
    refine Spec.consequence (builderFeeCode_CODE.rev.jumpi hfork (by code_fact) (by code_fact) hgt
      (by simp) (by omega)) (fun _ h => h) fun evm h => hrev (fun ⟨h1, _⟩ => ?_) evm h
    simp only [BUILDER_MIN_DEPOSIT, GWEI_TO_WEI, Nat.reducePow] at h1
    omega
  have hgt : greaterThan 1000000000#256 a = 0 := by
    simp only [greaterThan, h9, gt_iff_lt, ha, ↓reduceIte]
  code_step
  -- The value, less the fee, pays the stake, the amount in wei.
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  have ha64 : a.toNat < 2 ^ 64 := by rw [hamt, amount]; exact Nat.mod_lt _ (by decide)
  have hm : (mul 1000000000#256 a).toNat = amount message.calldata * 1000000000 := by
    simp only [mul, BitVec.toNat_mul, h9]
    rw [Nat.mod_eq_of_lt (by omega), hamt, Nat.mul_comm]
  have hs : (sub message.value (BitVec.ofNat 256 F)).toNat = message.value.toNat - F := by
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF]
    have := message.value.isLt
    omega
  by_cases hv : message.value.toNat - F < amount message.calldata * 1000000000
  · have hlt : lessThan (sub message.value (BitVec.ofNat 256 F)) (mul 1000000000#256 a) ≠ 0 := by
      simp only [lessThan, hm, hs, hv, ↓reduceIte]
      decide
    refine Spec.consequence (builderFeeCode_CODE.rev.jumpi hfork (by code_fact) (by code_fact) hlt
      (by simp) (by omega)) (fun _ h => h) fun evm h => hrev (fun ⟨_, h2⟩ => ?_) evm h
    simp only [GWEI_TO_WEI, Nat.reducePow] at h2
    omega
  have hlt : lessThan (sub message.value (BitVec.ofNat 256 F)) (mul 1000000000#256 a) = 0 := by
    simp only [lessThan, hm, hs, hv, ↓reduceIte]
  code_step
  refine next ?_ ?_ _ (by omega)
  · simp only [BUILDER_MIN_DEPOSIT, GWEI_TO_WEI, Nat.reducePow]
    omega
  · simp only [GWEI_TO_WEI, Nat.reducePow]
    omega

/-- From byte 205, the code counts the deposit, reads the tail, and stores the first word. -/
private theorem add_head {S : TransactionState} {ss : Substate} {g : Nat}
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The frame has at least 60,000 gas before Glamsterdam and 300,000 from it.
    (hgas : 60000 * storageGasScale fork ≤ g)
    -- With the count of the block up by one and word 0 stored, the code goes on.
    (next : ∀ S' g' ss', WritesStorage message.currentTarget
        (AddPathCode.addedPrefix SLOTS_PER_REQUEST (requestWords message.calldata)
          (storageOf S message.currentTarget) 1) S S' →
      -- The account of the contract still exists.
      (S'.getAccountOptional message.currentTarget).isSome = true →
      -- The code spent at most 50,000 gas, five times that from Glamsterdam.
      g ≤ g' + 50000 * storageGasScale fork →
      -- It adds no log.
      ss'.logs = ss.logs →
      -- It is at byte 228, with the slot of word 0, then the tail from slot 3, on the stack.
      Spec fork (At CODE message 228
        [4 + storageOf S message.currentTarget 3 * BitVec.ofNat 256 SLOTS_PER_REQUEST +
          BitVec.ofNat 256 0, storageOf S message.currentTarget 3] .empty g' S' ss' returnData) Q) :
    -- Then the code from byte 205, with the stack and memory empty, ends in `Q`.
    Spec fork (At CODE message 205 [] .empty g S ss returnData) Q := by
  have hscale := one_le_storageGasScale fork
  -- The count of the block grows by one.
  code_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) (by omega)
    hpure fun g0 ss0 hg0 hl0 => ?_
  code_step
  code_step
  code_step
  refine sstore_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) hstatic hacc
    (by omega) fun S1 hw1 hacc1 g1 ss1 hg1 hl1 => ?_
  have hw1 := WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) hw1
  -- The tail, and the slot of the first word.
  code_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) (by omega)
    hpure fun g2 ss2 hg2 hl2 => ?_
  have h3 : storageOf S1 message.currentTarget 3#256 = storageOf S message.currentTarget 3#256 := by
    rw [hw1.1]
    simp only [setSlot]
    rfl
  rw [h3]
  have hw2 := WritesStorage.trans hw1
    (WritesStorage.recordStorageRead _ S1 message.currentTarget (U256.toBeBytes 3#256))
  have e3 : storageOf S message.currentTarget 3 = storageOf S message.currentTarget 3#256 := rfl
  rw [e3] at next
  generalize ht : storageOf S message.currentTarget 3#256 = t at hw2 next ⊢
  code_step
  code_step
  code_step
  code_step
  code_step
  -- The first word of the input.
  code_step
  code_step
  code_step
  refine sstore_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) hstatic hacc1
    (by omega) fun S3 hw3 hacc3 g3 ss3 hg3 hl3 => ?_
  have hw3 := WritesStorage.trans hw2 hw3
  have hp : add 4#256 (mul 6#256 t) = 4 + t * BitVec.ofNat 256 SLOTS_PER_REQUEST +
      BitVec.ofNat 256 0 := by
    simp only [add, mul, SLOTS_PER_REQUEST]
    rw [BitVec.mul_comm]
    generalize t * BitVec.ofNat 256 6 = m
    bv_omega
  rw [hp]
  refine next S3 g3 ss3 ⟨fun slot => ?_, hw3.2.1, hw3.2.2.1, hw3.2.2.2⟩ hacc3 (by omega)
    (by rw [hl3, hl2, hl1, hl0])
  have e1 := funext hw1.1
  rw [hw3.1]
  change setSlot (storageOf S1 message.currentTarget) _ _ slot = _
  rw [e1, AddPathCode.addedPrefix_succ (by simp [requestWords, SLOTS_PER_REQUEST]),
    AddPathCode.addedPrefix_zero, ← ht]
  refine congrFun (setSlot_congr (setSlot_congr rfl rfl (BitVec.add_comm _ _)) ?_
    (by simp [requestWords])) slot
  simp only [add, mul, SLOTS_PER_REQUEST, BitVec.mul_comm (BitVec.ofNat 256 6)]
  rw [BitVec.add_zero]
  rfl

/-- One more slot past a slot of a request is the slot of the next word. -/
private theorem slot_succ (A : U256) (j : Nat) :
    add 1#256 (A + BitVec.ofNat 256 j) = A + BitVec.ofNat 256 (j + 1) := by
  simp only [add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm 1#256]

/-- A write of the word `k` of a deposit, after the first `k`, stores the first `k + 1`. -/
private theorem written_succ {S0 S S' : TransactionState} {k : Nat} {key v : U256}
    -- The state `S` is `S0` with the count of the block up by one and the first `k` words stored.
    (hw : WritesStorage message.currentTarget (AddPathCode.addedPrefix SLOTS_PER_REQUEST
      (requestWords message.calldata) (storageOf S0 message.currentTarget) k) S0 S)
    -- The state `S'` is `S` with `v` written to the slot `key`.
    (hw' : WritesStorage message.currentTarget
      (setSlot (storageOf S message.currentTarget) key v) S S')
    -- The word `k` is one of the six of a request.
    (hk : k < SLOTS_PER_REQUEST)
    -- The slot `key` is `k` past the first slot of the request at the tail of `S0`.
    (hkey : key = 4 + storageOf S0 message.currentTarget 3 *
      BitVec.ofNat 256 SLOTS_PER_REQUEST + BitVec.ofNat 256 k)
    -- The value `v` is the word of the input from byte `32 * k`.
    (hv : v = loadWord message.calldata (32 * k) 32) :
    -- Then `S'` is `S0` with the count up by one and the first `k + 1` words stored.
    WritesStorage message.currentTarget (AddPathCode.addedPrefix SLOTS_PER_REQUEST
      (requestWords message.calldata) (storageOf S0 message.currentTarget) (k + 1)) S0 S' := by
  rw [funext hw.1] at hw'
  rw [AddPathCode.addedPrefix_succ (by simpa [requestWords] using hk), ← hkey]
  have e : (requestWords message.calldata)[k]'(by simpa [requestWords] using hk) = v := by
    simp [requestWords, hv]
  rw [e]
  exact hw.trans hw'

/-- From byte `228 + 8 * j`, the code stores the word `j + 1` of the input, for `j` below 4. -/
private theorem add_word (j : Nat) {S0 S : TransactionState} {ss : Substate} {g : Nat}
    {t : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The word is one of the words 1 to 4.
    (hj : j < 4)
    -- The frame has at least 26,000 gas before Glamsterdam and 130,000 from it.
    (hgas : 26000 * storageGasScale fork ≤ g)
    -- The state `S` is `S0` with the count of the block up by one and the words 0 to `j` stored.
    (hw : WritesStorage message.currentTarget (AddPathCode.addedPrefix SLOTS_PER_REQUEST
      (requestWords message.calldata) (storageOf S0 message.currentTarget) (j + 1)) S0 S)
    -- With the count up by one and the words 0 to `j + 1` stored, the code goes on.
    (next : ∀ S' g' ss', WritesStorage message.currentTarget
        (AddPathCode.addedPrefix SLOTS_PER_REQUEST (requestWords message.calldata)
          (storageOf S0 message.currentTarget) (j + 2)) S0 S' →
      -- The account of the contract still exists.
      (S'.getAccountOptional message.currentTarget).isSome = true →
      -- The code spent at most 23,000 gas, five times that from Glamsterdam.
      g ≤ g' + 23000 * storageGasScale fork →
      -- It adds no log.
      ss'.logs = ss.logs →
      -- It is at byte `228 + 8 * (j + 1)`, with the slot of word `j + 1`, then `t`, on the stack.
      Spec fork (At CODE message (228 + 8 * (j + 1))
        [4 + storageOf S0 message.currentTarget 3 * BitVec.ofNat 256 SLOTS_PER_REQUEST +
          BitVec.ofNat 256 (j + 1), t] .empty g' S' ss' returnData) Q) :
    -- Then the code from byte `228 + 8 * j`, with the slot of word `j`, then `t`, ends in `Q`.
    Spec fork (At CODE message (228 + 8 * j)
      [4 + storageOf S0 message.currentTarget 3 * BitVec.ofNat 256 SLOTS_PER_REQUEST +
        BitVec.ofNat 256 j, t] .empty g S ss returnData) Q := by
  have hscale := one_le_storageGasScale fork
  -- The four words have the same bytes, but for the offset of the input, `32 * (j + 1)`.
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals
    code_step
    code_step
    rw [slot_succ]
    code_step
    code_step
    code_step
    refine sstore_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) hstatic hacc
      (by omega) fun S1 hw1 hacc1 g1 ss1 hg1 hl1 => ?_
    exact next S1 g1 ss1 (written_succ hw hw1 (by decide) rfl rfl) hacc1 (by omega) hl1

/-- From byte 260, the code stores the word 5 of the input, and keeps the tail. -/
private theorem add_last {S0 S : TransactionState} {ss : Substate} {g : Nat} {t : U256}
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The frame has at least 26,000 gas before Glamsterdam and 130,000 from it.
    (hgas : 26000 * storageGasScale fork ≤ g)
    -- The state `S` is `S0` with the count of the block up by one and the words 0 to 4 stored.
    (hw : WritesStorage message.currentTarget (AddPathCode.addedPrefix SLOTS_PER_REQUEST
      (requestWords message.calldata) (storageOf S0 message.currentTarget) 5) S0 S)
    -- With the count up by one and all six words stored, the code goes on.
    (next : ∀ S' g' ss', WritesStorage message.currentTarget
        (AddPathCode.addedPrefix SLOTS_PER_REQUEST (requestWords message.calldata)
          (storageOf S0 message.currentTarget) 6) S0 S' →
      -- The account of the contract still exists.
      (S'.getAccountOptional message.currentTarget).isSome = true →
      -- The code spent at most 23,000 gas, five times that from Glamsterdam.
      g ≤ g' + 23000 * storageGasScale fork →
      -- It adds no log.
      ss'.logs = ss.logs →
      -- It is at byte 268, with `t` alone on the stack.
      Spec fork (At CODE message 268 [t] .empty g' S' ss' returnData) Q) :
    -- Then the code from byte 260, with the slot of word 4, then `t`, on the stack, ends in `Q`.
    Spec fork (At CODE message 260
      [4 + storageOf S0 message.currentTarget 3 * BitVec.ofNat 256 SLOTS_PER_REQUEST +
        BitVec.ofNat 256 4, t] .empty g S ss returnData) Q := by
  have hscale := one_le_storageGasScale fork
  code_step
  code_step
  rw [slot_succ]
  code_step
  code_step
  code_step
  refine sstore_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) hstatic hacc
    (by omega) fun S1 hw1 hacc1 g1 ss1 hg1 hl1 => ?_
  exact next S1 g1 ss1 (written_succ hw hw1 (by decide) rfl rfl) hacc1 (by omega) hl1

/-- From byte 268, the code logs the input, moves the tail by one, and stops. -/
private theorem add_log {S : TransactionState} {ss : Substate} {g : Nat} {t : U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The input is a deposit, 184 bytes.
    (hsize : message.calldata.size = INPUT_SIZE)
    -- The frame has at least 30,000 gas before Glamsterdam and 150,000 from it.
    (hgas : 30000 * storageGasScale fork ≤ g) :
    -- The code runs from byte 268, with `t` alone on the stack and memory empty.
    Spec fork (At CODE message 268 [t] .empty g S ss returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns no output.
      evm.output = .empty ∧
      -- Its storage is that of `S` with the tail in slot 3 set to `t + 1`.
      WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) 3 (t + 1)) S evm.state ∧
      -- It adds one log of the input from the contract, with no topic.
      evm.substate.logs = ss.logs.push
        { address := message.currentTarget, topics := [], data := message.calldata } := by
  have hscale := one_le_storageGasScale fork
  -- The copy of the input to memory, which grows to 192 bytes.
  code_step
  code_step
  code_step
  have hext : extendMemory ByteArray.empty.size [((0 : U256), 184#256)] = ⟨18, 192⟩ := by
    rw [ByteArray.size_empty, extendMemory_of_lt (by decide) (by decide) (by decide)]
    rfl
  have hwc : wordCount (184#256 : U256).toNat = 6 := rfl
  have hg30 : 30000 ≤ g := Nat.le_trans (Nat.le_mul_of_pos_right _ hscale) hgas
  refine Triple.seq (calldatacopy (by code_fact) (by code_fact)
    (by rw [hext, hwc]; dsimp only; omega)) ?_
  rw [hext, hwc]
  dsimp only
  have hb : (⟨(bufferRead message.calldata (0 : U256).toNat (184#256 : U256).toNat).toArray⟩ :
      ByteArray) = message.calldata := by
    rw [show (184#256 : U256).toNat = message.calldata.size by rw [hsize]; rfl,
      show (0 : U256).toNat = 0 from rfl, bufferRead_zero_size]
  rw [hb, show BitVec.toNat (0 : U256) = 0 from rfl]
  have hMs : (memoryWrite (memoryExtend ByteArray.empty 192) 0 message.calldata).size = 192 := by
    rw [size_memoryWrite (by rw [size_memoryExtend, hsize]; decide), size_memoryExtend]
    rfl
  have hM : memoryReadBytes (memoryWrite (memoryExtend ByteArray.empty 192) 0 message.calldata) 0
      184 = message.calldata := by
    have h := memoryReadBytes_memoryWrite (memory := memoryExtend ByteArray.empty 192)
      (start := 0) (value := message.calldata) (by rw [size_memoryExtend, hsize]; decide)
    rwa [hsize] at h
  generalize memoryWrite (memoryExtend ByteArray.empty 192) 0 message.calldata = M at hMs hM
  -- The log of the input.
  code_step
  code_step
  have hle : extendMemory M.size [((0 : U256), 184#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hMs]; decide)
  refine Triple.seq (Logic.log (n := 0) (words := []) (rest := [t]) rfl (by code_fact)
    (by code_fact) (by decide) hstatic (by
      rw [hle]
      simp only [logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
        GasCosts.OPCODE_LOG_TOPIC, show (184#256 : U256).toNat = 184 from rfl, Fin.val_zero]
      omega)) ?_
  rw [hle]
  dsimp only
  rw [memoryExtend_zero]
  simp only [show BitVec.toNat (0 : U256) = 0 from rfl, show (184#256 : U256).toNat = 184 from rfl,
    hM, List.map_nil, logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
    GasCosts.OPCODE_LOG_TOPIC, Fin.val_zero, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]
  -- The tail grows by one, and the frame stops.
  code_step
  code_step
  code_step
  refine sstore_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) hstatic hacc
    (by omega) fun S2 hw2 _ g2 ss2 hg2 hlog2 => ?_
  refine Spec.consequence (stop (by code_fact) (by code_fact)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, hss⟩
  refine ⟨by simpa using herr, hout, ?_, ?_⟩
  · rw [hst, show t + 1 = add 1#256 t from BitVec.add_comm _ _]
    exact hw2
  · rw [hss, hlog2]

/-- A call from another address with 184 bytes of input adds a deposit, as EIP-8282 does. -/
theorem spec_add {m : Nat}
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
    -- The input is a deposit.
    (hsize : message.calldata.size = INPUT_SIZE)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess TARGET_DEPOSIT_REQUESTS_PER_BLOCK
          (storageOf state message.currentTarget)) m)
    -- The frame has at least 300,000 gas before Glamsterdam and 1,500,000 from it.
    (hgas : 300000 * storageGasScale fork +
      -- The frame has 100 more gas for each step of the loop of the fee.
      100 * m ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- When the deposit is accepted, the frame queues the input.
      if accepts (storageOf state message.currentTarget) message.calldata message.value then
        -- It counts the request, stores its six words at the tail, moves the tail, and logs it.
        Added SLOTS_PER_REQUEST message.currentTarget (requestWords message.calldata)
          message.calldata state substate evm
      -- Otherwise it reverts with no output, and its state reads as the state it starts from.
      else Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  refine user_start hcaller hpure (by omega) ?_
  rw [show (27 : Nat) = 1 + 26 from rfl]
  refine builderFeeCode_CODE.spec_input hfork hpure hsize hfits (m := m) (by omega)
    (fun hinh evm h => ?_) fun hinh g ss hg hlogs => ?_
  · -- While the inhibitor holds, no deposit is accepted.
    simp only [accepts, countedFee, hinh, ite_true, Bool.false_eq_true, ite_false]
    exact h
  · rw [show 1 + 158 = 159 from rfl]
    have hF : Fees.BlobBaseFee.fakeExponential MIN_REQUEST_FEE
        (effectiveExcess TARGET_DEPOSIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
        REQUEST_FEE_UPDATE_FRACTION (by decide) < 2 ^ 256 := by
      obtain ⟨h1, h2, -, -⟩ := hfits hinh
      rw [Fees.BlobBaseFee.fakeExponential_eq_partialSum h1]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h2
    have hacc' : accepts (storageOf state message.currentTarget) message.calldata message.value =
        decide (BUILDER_MIN_DEPOSIT ≤ amount message.calldata * GWEI_TO_WEI ∧
          amount message.calldata * GWEI_TO_WEI + Fees.BlobBaseFee.fakeExponential MIN_REQUEST_FEE
            (effectiveExcess TARGET_DEPOSIT_REQUESTS_PER_BLOCK
              (storageOf state message.currentTarget))
            REQUEST_FEE_UPDATE_FRACTION (by decide) ≤ message.value.toNat) := by
      simp only [accepts, countedFee, hinh, ite_false]
    rw [hacc']
    generalize Fees.BlobBaseFee.fakeExponential MIN_REQUEST_FEE
      (effectiveExcess TARGET_DEPOSIT_REQUESTS_PER_BLOCK (storageOf state message.currentTarget))
      REQUEST_FEE_UPDATE_FRACTION (by decide) = F at hF ⊢
    refine add_checks hfork hF (by omega) (fun hn evm h => ?_) fun h1 h2 g1 hg1 => ?_
    · -- A deposit that is not accepted reverts.
      simp only [hn, decide_false, Bool.false_eq_true, ite_false]
      exact h.of_readsAs
        (((TransactionState.ReadsAs.refl _).recordStorageRead _ _).recordStorageRead _ _)
    -- An accepted deposit is stored and logged.
    simp only [h1, h2, and_self, decide_true, ite_true]
    refine add_head hfork hstatic hpure hacc (by omega) fun S1 g2 ss1 hw1 hacc1 hg2 hl1 => ?_
    -- The words 1 to 4, then the word 5.
    refine add_word 0 hfork hstatic hacc1 (by decide) (by omega) hw1
      fun S2 g3 ss2 hw2 hacc2 hg3 hl2 => ?_
    refine add_word 1 hfork hstatic hacc2 (by decide) (by omega) hw2
      fun S3 g4 ss3 hw3 hacc3 hg4 hl3 => ?_
    refine add_word 2 hfork hstatic hacc3 (by decide) (by omega) hw3
      fun S4 g5 ss4 hw4 hacc4 hg5 hl4 => ?_
    refine add_word 3 hfork hstatic hacc4 (by decide) (by omega) hw4
      fun S5 g6 ss5 hw5 hacc5 hg6 hl5 => ?_
    refine add_last hfork hstatic hacc5 (by omega) hw5 fun S6 g7 ss6 hw6 hacc6 hg7 hl6 => ?_
    refine Spec.consequence (add_log hfork hstatic hacc6 hsize (by omega)) (fun _ h => h) ?_
    rintro evm ⟨herr, hout, hw7, hlog⟩
    refine ⟨herr, hout, ?_, by rw [hlog, hl6, hl5, hl4, hl3, hl2, hl1, hlogs]⟩
    rw [funext hw6.1] at hw7
    rw [AddPathCode.afterAdd_eq,
      show (requestWords message.calldata).length = 6 by simp [requestWords, SLOTS_PER_REQUEST]]
    exact hw6.trans hw7

/-- The rule of a call that adds a deposit holds under the state gas meter of EIP-8037. -/
theorem spec_add_covered {m : Nat}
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
    -- The input is a deposit.
    (hsize : message.calldata.size = INPUT_SIZE)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess TARGET_DEPOSIT_REQUESTS_PER_BLOCK
          (storageOf state message.currentTarget)) m)
    -- The frame has at least 300,000 gas before Glamsterdam and 1,500,000 from it.
    (hgas : 300000 * storageGasScale fork +
      -- The frame has 100 more gas for each step of the loop of the fee.
      100 * m ≤ gas) :
    -- The frame runs under the meter of every fork from Glamsterdam.
    Spec (Meter := StateGasMeter) fork
      -- Its execution gas alone covers `gas`, and the reservoir is not used.
      (Covered (At CODE message 0 [] .empty gas state substate returnData))
      (Covered fun evm =>
        -- When the deposit is accepted, the frame stores and logs the input.
        if accepts (storageOf state message.currentTarget) message.calldata message.value then
          Added SLOTS_PER_REQUEST message.currentTarget (requestWords message.calldata)
            message.calldata state substate evm
        -- Otherwise it reverts with no output, and its state reads as the state it starts from.
        else Answer state none evm) :=
  (spec_add (returnData := returnData) hfork hcaller hstatic hpure hacc hsize hfits hgas).covered
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary CODE)
      (start_of_supportedCode supportedCode_CODE)) fun _ => carried_of_added

/-- The record of the request that a call adds is its input, with the amount little-endian. -/
theorem record_afterAdd {input : ByteArray} {read : U256 → U256}
    -- The input is a deposit.
    (hsize : input.size = INPUT_SIZE)
    -- The slots of the request at the tail lie below `2^256`, so none of them wraps onto slot 3.
    (hslots : 4 + SLOTS_PER_REQUEST * ((read 3).toNat + 1) ≤ 2 ^ 256) :
    -- The record of the request at the old tail, in the storage after the call adds it.
    record (afterAdd SLOTS_PER_REQUEST (requestWords input) read) (read 3) =
      -- The input up to the amount, the amount reversed, and the rest of the input.
      input.extract 0 80 ++ ⟨(input.extract 80 88).data.reverse⟩ ++ input.extract 88 184 := by
  -- No slot of the request is slot 3, which the call writes last.
  have h3 : ∀ k, k < 6 → 4 + read 3 * 6#256 + BitVec.ofNat 256 k ≠ 3 := by
    intro k hk h
    simp only [SLOTS_PER_REQUEST] at hslots
    have := congrArg BitVec.toNat h
    have h6 : (6#256).toNat = 6 := rfl
    have h4 : (4 : U256).toNat = 4 := rfl
    have h3 : (3 : U256).toNat = 3 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, h6, h4, h3, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (read 3).toNat * 6 < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega : 4 + (read 3).toNat * 6 < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega : 4 + (read 3).toNat * 6 + k < 2 ^ 256)] at this
    omega
  simp only [record, afterAdd, requestWords, SLOTS_PER_REQUEST, List.range_succ, setSlot]
  have h0 := h3 0 (by decide)
  have h1 := h3 1 (by decide)
  have h2 := h3 2 (by decide)
  have h3' := h3 3 (by decide)
  have h4 := h3 4 (by decide)
  have h5 := h3 5 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0 h1 h2 h3' h4 h5
  rw [show (6 : U256) * read 3 = read 3 * 6#256 from BitVec.mul_comm _ _]
  generalize 4 + read 3 * 6#256 = A at h0 h1 h2 h3' h4 h5 ⊢
  -- Each slot of the request holds its word of the input.
  simp only [BitVec.ofNat_eq_ofNat, h0, ↓reduceIte, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, List.map_nil,
    List.zipIdx_cons, Nat.zero_add, Nat.reduceAdd, List.zipIdx_nil, List.foldl_cons,
    BitVec.add_zero, List.foldl_nil, setSlot, BitVec.self_eq_add_right, BitVec.reduceEq,
    BitVec.one_eq_zero_iff, reduceCtorEq, h1, BitVec.add_right_inj, h2, ByteArray.data_extract,
    h3', h4, h5]
  -- The bytes of each word are the bytes of the input that it reads.
  have hw : ∀ s, s + 32 ≤ input.size →
      wordBytes (loadWord input s 32) = input.extract s (s + 32) := fun s h => by
    have e := ByteArray.extract_zero_size (b := wordBytes (loadWord input s 32))
    rw [size_wordBytes] at e
    rw [← e, extract_wordBytes_loadWord (Nat.le_refl _) h]
  simp only [INPUT_SIZE] at hsize
  rw [hw 0 (by omega), hw 32 (by omega), hw 64 (by omega), hw 96 (by omega), hw 128 (by omega),
    extract_wordBytes_loadWord (by decide) (by omega)]
  simp [ByteArray.extract_extract, ByteArray.append_assoc]

/-! ## The system call -/

/-- A record has 184 bytes. -/
private theorem size_record (read : U256 → U256) (index : U256) :
    (record read index).size = 184 := by
  have hr : ∀ a : ByteArray, (⟨a.data.reverse⟩ : ByteArray).size = a.size := fun a => by
    simp [← ByteArray.size_data]
  simp only [record, ByteArray.size_append, ByteArray.size_extract, size_wordBytes, hr]
  decide

/-- What memory holds after `k` records: the records, in whole words up to byte `184 * k + 7`. -/
private def Taken (read : U256 → U256) (k : Nat) (M : ByteArray) : Prop :=
  Holds M 0 (taken record read k) ∧ M.size % 32 = 0 ∧ M.size ≤ (184 * k + 39) / 32 * 32

/-- A word is its bytes below `a`, then its bytes from `a`. -/
private theorem wordBytes_eq_extract (v : U256) {a : Nat} (ha : a ≤ 32) :
    wordBytes v = (wordBytes v).extract 0 a ++ (wordBytes v).extract a 32 := by
  rw [← ByteArray.extract_eq_extract_append_extract a (Nat.zero_le _) ha,
    show (32 : Nat) = (wordBytes v).size from (size_wordBytes v).symm,
    ByteArray.extract_zero_size]

/-- The mask of the low 64 bits keeps each of the low eight bytes of a number. -/
private theorem byte_and (a k : Nat) (hk : k ≤ 7) :
    UInt8.ofNat ((a &&& 18446744073709551615) / 256 ^ k) = UInt8.ofNat (a / 256 ^ k) := by
  rw [show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul],
    show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

/-- The mask of the low 64 bits keeps the low 8 bytes of a word. -/
private theorem extract_and_mask (y : U256) :
    (wordBytes (bitwiseAnd 18446744073709551615#256 y)).extract 24 32 =
      (wordBytes y).extract 24 32 := by
  rw [extract_wordBytes_low, extract_wordBytes_low, toNat_bitwiseAnd,
    show (18446744073709551615#256 : U256).toNat = 18446744073709551615 from rfl, Nat.and_comm,
    byte_and _ 7 (by decide), byte_and _ 6 (by decide), byte_and _ 5 (by decide),
    byte_and _ 4 (by decide), byte_and _ 3 (by decide), byte_and _ 2 (by decide),
    byte_and _ 1 (by decide), byte_and _ 0 (by decide)]

/-- From byte 353, the code writes the amount of a record little-endian, over bytes 80 to 88. -/
private theorem deq_amount {S : TransactionState} {ss : Substate} {M P : ByteArray}
    {g n : Nat} {v o : U256} {rest : List U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- Memory holds `P` from offset 0, then the third word `v` of the record.
    (hP : Holds M 0 (P ++ wordBytes v))
    -- The bytes `P` number `n`, so the word `v` starts at offset `n`.
    (hPs : P.size = n)
    -- The word `o` on the stack is the offset `n`.
    (ho : o.toNat = n)
    -- The offset `n + 96` fits in a word, so no offset of the step wraps.
    (hn : n + 96 < 2 ^ 256)
    -- At most 8 words lie below on the stack, so it stays within its limit.
    (hrest : rest.length ≤ 8)
    -- The frame has at least 200 gas.
    (hg : 200 ≤ g)
    -- When memory `M'` holds `P`, then `v` with its bytes 16 to 24 reversed, the code goes on.
    (next : ∀ M' g', Holds M' 0 (P ++ ((wordBytes v).extract 0 16 ++
        ⟨((wordBytes v).extract 16 24).data.reverse⟩ ++ (wordBytes v).extract 24 32)) →
      -- Memory keeps its size.
      M'.size = M.size →
      -- The step spent at most 200 gas.
      g ≤ g' + 200 →
      -- The code is at byte 434, with `o` above `rest` on the stack.
      Spec fork (At CODE message 434 (o :: rest) M' g' S ss returnData) Q) :
    -- Then the code from byte 353, with `v` and `o` above `rest` on the stack, ends in `Q`.
    Spec fork (At CODE message 353 (v :: o :: rest) M g S ss returnData) Q := by
  -- Memory holds `P` and bytes 0 to 16 of `v` below the amount, and bytes 24 to 32 above it.
  rw [wordBytes_eq_extract v (a := 16) (by decide),
    ByteArray.extract_eq_extract_append_extract (a := wordBytes v) (i := 16) (k := 32) 24
      (by decide) (by decide), ← ByteArray.append_assoc] at hP
  have hRs : (P ++ (wordBytes v).extract 0 16).size = n + 16 := by
    simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes, hPs]
    omega
  have hD : Holds M (n + 16 + 8) ((wordBytes v).extract 24 32) := by
    have h := hP.right.right
    simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes, hPs,
      Nat.zero_add] at h
    exact h
  -- The amount, the low 8 bytes of the word shifted right by 64 bits, and its offset.
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  have hp : (add 16#256 o).toNat = n + 16 := toNat_add_ofNat_of_lt ho (by omega)
  generalize add 16#256 o = p at hp ⊢
  refine amountBytesCode_CODE.spec (Nat.le_trans (by decide) hfork) hp (by omega) hP.left hRs hD
    (by simp only [List.length_cons]; omega) (by omega) fun M' hM' hs' => ?_
  -- The eight bytes are those of the amount, in reverse order, before the last 8 of the word.
  rw [extract_and_mask, extract_wordBytes_shr] at hM'
  refine next M' _ ?_ hs' (by omega)
  simpa only [ByteArray.append_assoc] using hM'

/-- From byte 307, before the end, the code computes the slot and the offset of record `k`. -/
private theorem deq_head {S : TransactionState} {ss : Substate} {M : ByteArray} {g k c : Nat}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hk : k < c) (hc : c ≤ 64) (hg : 60 ≤ g)
    (next : ∀ g' off, off.toNat = 184 * k → g ≤ g' + 60 →
      Spec fork (At CODE message 328 (off :: (4 + 6 * (r2 + BitVec.ofNat 256 k)) ::
        [BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail]) M g' S ss returnData) Q) :
    Spec fork (At CODE message 307 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail] M g S
      ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 184#256 (BitVec.ofNat 256 k)).toNat = 184 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 6#256 (add (BitVec.ofNat 256 k) r2)) =
      4 + 6 * (r2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  rw [hsl]
  exact next _ _ hoff (by omega)

/-- From byte `pc`, the code appends the word of the slot `j` past `sl` to memory at `off`.

Its 10 bytes are DUP2, PUSH1 `j`, ADD, SLOAD, DUP2, MSTORE, PUSH1 32 and ADD.

They load the slot, write its word at `off`, and move the offset one word on. -/
private theorem deq_word (j : Nat) {pc : Nat} {read : U256 → U256} {S : TransactionState}
    {ss : Substate} {M R : ByteArray} {g t : Nat} {off sl : U256} {rest : List U256}
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The code holds these bytes for the slots 1, 3 and 4, from the bytes 335, 437 and 447.
    (hpc : pc = 335 ∧ j = 1 ∨ pc = 437 ∧ j = 3 ∨ pc = 447 ∧ j = 4)
    -- Memory holds `R` from offset 0.
    (hR : Holds M 0 R)
    -- The word `off` is the offset `t`.
    (hoff : off.toNat = t)
    -- The bytes `R` number `t`, so the word goes right after them.
    (hRt : R.size = t)
    -- Memory has whole words.
    (hmod : M.size % 32 = 0)
    -- Memory has fewer than 16,384 bytes.
    (hs : M.size < 16384)
    -- The storage of the contract reads as `read`.
    (hread : storageOf S message.currentTarget = read)
    -- At most 8 words lie below on the stack, so it stays within its limit.
    (hrest : rest.length ≤ 8)
    -- The frame has at least 2,200 gas.
    (hg : 2200 ≤ g)
    -- When memory `M'` holds `R`, then the word of the slot, the code goes on.
    (next : ∀ M' S' g' ss', Holds M' 0 (R ++ wordBytes (read (add (BitVec.ofNat 256 j) sl))) →
      -- Memory grows, if it must, to cover the word written, in whole words.
      M'.size = max M.size ((t + 63) / 32 * 32) →
      -- It still has whole words.
      M'.size % 32 = 0 →
      -- The storage still reads as `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code hashes stay.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The code spent at most 2,200 gas.
      g ≤ g' + 2200 →
      -- It is at byte `pc + 10`, with the offset of the next word above `sl` and `rest`.
      Spec fork (At CODE message (pc + 10) (add 32#256 off :: sl :: rest) M' g' S' ss'
        returnData) Q) :
    -- Then the code from byte `pc`, with `off` and `sl` above `rest`, ends in `Q`.
    Spec fork (At CODE message pc (off :: sl :: rest) M g S ss returnData) Q := by
  -- The three blocks differ only in the slot `j`.
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hpc
  all_goals
    code_step
    code_step
    code_step
    refine sload_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) (by omega)
      hpure fun g0 ss0 hg0 _ => ?_
    code_step
    refine mstore_append (by code_fact) (by code_fact) hR hoff hRt hmod hs (by omega)
      fun M₁ g₁ hR₁ hs₁ hm₁ hg₁ => ?_
    code_step
    code_step
    rw [hread] at hR₁
    exact next M₁ _ _ _ hR₁ hs₁ hm₁
      ⟨fun _ => congrFun hread _, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
      (by omega)

/-- From byte 328, the code writes the first three words of record `k`. -/
private theorem deq_words {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {off sl tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The record is one of the first 64.
    (hc : k < 64)
    -- The offset `off` is `184 * k`, the end of the records before it.
    (hoff : off.toNat = 184 * k)
    -- The storage of the contract reads as `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the first `k` records, in whole words.
    (hM : Taken read k M)
    -- The frame has at least 7,000 gas.
    (hg : 7000 ≤ g)
    -- When memory `M'` holds the `k` records, then the words of slots `sl` to `sl + 2`, it goes on.
    (next : ∀ M' S' g' ss' o, Holds M' 0 (taken record read k ++ wordBytes (read sl) ++
        wordBytes (read (add 1#256 sl)) ++ wordBytes (read (add 2#256 sl))) →
      -- Memory has whole words.
      M'.size % 32 = 0 →
      -- It ends by the whole word that holds byte `184 * k + 95`.
      M'.size ≤ (184 * k + 127) / 32 * 32 →
      -- The word `o` is the offset `184 * k + 64` of the third word.
      o.toNat = 184 * k + 64 →
      -- The storage still reads as `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code hashes stay.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The code spent at most 7,000 gas.
      g ≤ g' + 7000 →
      -- It is at byte 353, with the third word, `o`, `sl`, `k`, `c`, the head and `tail`.
      Spec fork (At CODE message 353 (read (add 2#256 sl) :: o :: sl :: BitVec.ofNat 256 k ::
        [BitVec.ofNat 256 c, read 2, tail]) M' g' S' ss' returnData) Q) :
    -- Then the code from byte 328, with `off`, `sl`, `k`, `c`, the head and `tail`, ends in `Q`.
    Spec fork (At CODE message 328 (off :: sl :: BitVec.ofNat 256 k ::
      [BitVec.ofNat 256 c, read 2, tail]) M g S ss returnData) Q := by
  obtain ⟨hR, hmod, hsz⟩ := hM
  have hRs := size_taken size_record read k
  have hMk := hR.1
  rw [Nat.zero_add, hRs] at hMk
  -- The first word of the record.
  code_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) (by omega)
    hpure fun g0 ss0 hg0 _ => ?_
  code_step
  refine mstore_append (by code_fact) (by code_fact) hR hoff hRs hmod (by omega) (by omega)
    fun M₁ g₁ hR₁ hs₁ hm₁ hg₁ => ?_
  code_step
  code_step
  rw [hread] at hR₁
  -- The second word.
  have h32 : (add 32#256 off).toNat = 184 * k + 32 := toNat_add_ofNat_of_lt hoff (by omega)
  refine deq_word 1 hfork hpure (.inl ⟨rfl, rfl⟩) hR₁ h32
    (by simp only [ByteArray.size_append, size_wordBytes, hRs]) hm₁ (by omega) hread (by simp)
    (by omega) fun M₂ S₂ g₃ ss₂ hR₂ hs₂ hm₂ hw₂ hp₂ hg₃ => ?_
  -- The third word, which holds the amount.
  code_step
  code_step
  code_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) (by omega)
    hpure fun g4 ss4 hg4 _ => ?_
  code_step
  code_step
  have h64 : (add 32#256 (add 32#256 off)).toNat = 184 * k + 64 :=
    toNat_add_ofNat_of_lt h32 (by omega)
  refine mstore_append (by code_fact) (by code_fact) hR₂ h64
    (by simp only [ByteArray.size_append, size_wordBytes, hRs]) hm₂ (by omega) (by omega)
    fun M₃ g5 hR₃ hs₃ hm₃ hg5 => ?_
  rw [funext hw₂.1] at hR₃ ⊢
  refine next M₃ _ g5 _ _ hR₃ hm₃ (by omega) h64 ?_ (fun hf => hp₂ hf) (by omega)
  exact hw₂.trans ⟨fun _ => hw₂.1 _, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- From byte 447, the code writes the last two words of record `k` and goes back to 307. -/
private theorem deq_last {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M P : ByteArray} {g k c : Nat} {o sl tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The record is one of the first 64.
    (hk : k < 64)
    -- The word `o` is the offset `184 * k + 128` of the fifth word.
    (ho : o.toNat = 184 * k + 128)
    -- Memory holds `P` from offset 0.
    (hR : Holds M 0 P)
    -- The bytes `P` number `184 * k + 128`: the `k` records, then four words of the next.
    (hPs : P.size = 184 * k + 128)
    -- Memory has whole words.
    (hmod : M.size % 32 = 0)
    -- It ends by the whole word that holds byte `184 * k + 127`.
    (hsz : M.size ≤ (184 * k + 159) / 32 * 32)
    -- The storage of the contract reads as `read`.
    (hread : storageOf S message.currentTarget = read)
    -- The frame has at least 5,000 gas.
    (hg : 5000 ≤ g)
    -- When memory `M'` holds `P`, then the words of slots `sl + 4` and `sl + 5`, it goes on.
    (next : ∀ M' S' g' ss', Holds M' 0 (P ++ wordBytes (read (add 4#256 sl)) ++
        wordBytes (read (add 5#256 sl))) →
      -- Memory has whole words.
      M'.size % 32 = 0 →
      -- It ends by the whole word that holds byte `184 * k + 191`.
      M'.size ≤ (184 * k + 223) / 32 * 32 →
      -- The storage still reads as `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code hashes stay.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The code spent at most 5,000 gas.
      g ≤ g' + 5000 →
      -- It is back at byte 307, with `k + 1`, `c`, the head and `tail` on the stack.
      Spec fork (At CODE message 307 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail]
        M' g' S' ss' returnData) Q) :
    -- Then the code from byte 447, with `o`, `sl`, `k`, `c`, the head and `tail`, ends in `Q`.
    Spec fork (At CODE message 447 (o :: sl :: BitVec.ofNat 256 k ::
      [BitVec.ofNat 256 c, read 2, tail]) M g S ss returnData) Q := by
  have hMk := hR.1
  rw [Nat.zero_add, hPs] at hMk
  -- The fifth word.
  refine deq_word 4 hfork hpure (.inr (.inr ⟨rfl, rfl⟩)) hR ho hPs hmod (by omega) hread
    (by simp)
    (by omega) fun M₁ S₁ g₁ ss₁ hR₁ hs₁ hm₁ hw₁ hp₁ hg₁ => ?_
  -- The sixth word.
  code_step
  code_step
  code_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by code_fact) (by code_fact) (by omega)
    hpure fun g4 ss4 hg4 _ => ?_
  code_step
  have h160 : (add 32#256 o).toNat = 184 * k + 160 := toNat_add_ofNat_of_lt ho (by omega)
  refine mstore_append (by code_fact) (by code_fact) hR₁ h160
    (by simp only [ByteArray.size_append, size_wordBytes, hPs]) hm₁ (by omega) (by omega)
    fun M₂ g5 hR₂ hs₂ hm₂ hg5 => ?_
  -- The count goes up by one, and the code jumps back to the head of the loop.
  code_step
  code_step
  code_step
  code_step
  rw [funext hw₁.1] at hR₂
  have hs : M₂.size ≤ (184 * k + 223) / 32 * 32 := by omega
  clear hs₁ hs₂ hsz hmod
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M₂ _ _ _ hR₂ hm₂ hs
      (hw₁.trans ⟨fun _ => hw₁.1 _, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩)
      (fun hf => hp₁ hf) (by omega))

/-- From byte 434, the code writes the last three words of record `k` and goes back to 307. -/
private theorem deq_next {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M P : ByteArray} {g k c : Nat} {o sl tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The record is one of the first 64.
    (hk : k < 64)
    -- The word `o` is the offset `184 * k + 64` of the third word.
    (ho : o.toNat = 184 * k + 64)
    -- Memory holds `P` from offset 0.
    (hR : Holds M 0 P)
    -- The bytes `P` number `184 * k + 96`: the `k` records, then three words of the next.
    (hPs : P.size = 184 * k + 96)
    -- Memory has whole words.
    (hmod : M.size % 32 = 0)
    -- It ends by the whole word that holds byte `184 * k + 95`.
    (hsz : M.size ≤ (184 * k + 127) / 32 * 32)
    -- The storage of the contract reads as `read`.
    (hread : storageOf S message.currentTarget = read)
    -- The frame has at least 7,500 gas.
    (hg : 7500 ≤ g)
    -- When memory `M'` holds `P`, then the words of slots `sl + 3` to `sl + 5`, the code goes on.
    (next : ∀ M' S' g' ss', Holds M' 0 (P ++ wordBytes (read (add 3#256 sl)) ++
        wordBytes (read (add 4#256 sl)) ++ wordBytes (read (add 5#256 sl))) →
      -- Memory has whole words.
      M'.size % 32 = 0 →
      -- It ends by the whole word that holds byte `184 * k + 191`.
      M'.size ≤ (184 * k + 223) / 32 * 32 →
      -- The storage still reads as `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code hashes stay.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The code spent at most 7,500 gas.
      g ≤ g' + 7500 →
      -- It is back at byte 307, with `k + 1`, `c`, the head and `tail` on the stack.
      Spec fork (At CODE message 307 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail]
        M' g' S' ss' returnData) Q) :
    -- Then the code from byte 434, with `o`, `sl`, `k`, `c`, the head and `tail`, ends in `Q`.
    Spec fork (At CODE message 434 (o :: sl :: BitVec.ofNat 256 k ::
      [BitVec.ofNat 256 c, read 2, tail]) M g S ss returnData) Q := by
  have hMk := hR.1
  rw [Nat.zero_add, hPs] at hMk
  -- The fourth word.
  code_step
  code_step
  have h96 : (add 32#256 o).toNat = 184 * k + 96 := toNat_add_ofNat_of_lt ho (by omega)
  refine deq_word 3 hfork hpure (.inr (.inl ⟨rfl, rfl⟩)) hR h96 hPs hmod (by omega) hread
    (by simp)
    (by omega) fun M₁ S₁ g₁ ss₁ hR₁ hs₁ hm₁ hw₁ hp₁ hg₁ => ?_
  -- The fifth and the sixth words.
  have h128 : (add 32#256 (add 32#256 o)).toNat = 184 * k + 128 :=
    toNat_add_ofNat_of_lt h96 (by omega)
  refine deq_last hfork hpure hk h128 hR₁
    (by simp only [ByteArray.size_append, size_wordBytes, hPs])
    hm₁ (by omega) (funext hw₁.1) (by omega)
    fun M₂ S₂ g₂ ss₂ hR₂ hm₂ hs₂ hw₂ hp₂ hg₂ => ?_
  exact next M₂ S₂ g₂ ss₂ (by simpa only [ByteArray.append_assoc] using hR₂) hm₂ hs₂
    (hw₁.trans hw₂) (fun hf => (hp₂ hf).trans (hp₁ hf)) (by omega)

/-- From the head of the loop at byte 307, one run writes the record `k` places after the head. -/
private theorem deq_body {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The loop has written `k` records, fewer than its `c`.
    (hk : k < c)
    -- The loop writes at most 64 records.
    (hc : c ≤ 64)
    -- The storage of the contract reads as `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the first `k` records, in whole words.
    (hM : Taken read k M)
    -- The frame has at least 15,000 gas.
    (hg : 15000 ≤ g)
    -- When memory `M'` holds the first `k + 1` records, in whole words, the code goes on.
    (next : ∀ M' S' g' ss', Taken read (k + 1) M' →
      -- The storage still reads as `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- From Hegotá, the pending code hashes stay.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The code spent at most 15,000 gas.
      g ≤ g' + 15000 →
      -- It is back at byte 307, with `k + 1`, `c`, the head and `tail` on the stack.
      Spec fork (At CODE message 307 [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail]
        M' g' S' ss' returnData) Q) :
    -- Then the code from byte 307, with `k`, `c`, the head and `tail` on the stack, ends in `Q`.
    Spec fork (At CODE message 307 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S
      ss returnData) Q := by
  have hRs := size_taken size_record read k
  refine deq_head hk hc (by omega) fun g₁ off hoff hg₁ => ?_
  refine deq_words hfork hpure (by omega) hoff hread hM (by omega)
    fun M₃ S₃ g₃ ss₃ o hR₃ hm₃ hs₃ ho hw₃ hp₃ hg₃ => ?_
  have hP3 : (taken record read k ++ wordBytes (read (4 + 6 * (read 2 + BitVec.ofNat 256 k))) ++
      wordBytes (read (add 1#256 (4 + 6 * (read 2 + BitVec.ofNat 256 k))))).size =
      184 * k + 64 := by
    simp only [ByteArray.size_append, size_wordBytes, hRs]
  refine deq_amount (rest := [_, _, _, _, _]) hfork hR₃ hP3 ho (by omega) (by simp) (by omega)
    fun M₄ g₄ hR₄ hs₄ hg₄ => ?_
  refine deq_next hfork hpure (by omega) ho hR₄ ?_ (hs₄ ▸ hm₃) (hs₄ ▸ hs₃)
    (funext hw₃.1)
    (by omega)
    fun M₅ S₅ g₅ ss₅ hR₅ hm₅ hs₅ hw₅ hp₅ hg₅ => ?_
  · have hr : ∀ a : ByteArray, (⟨a.data.reverse⟩ : ByteArray).size = a.size := fun a => by
      simp [← ByteArray.size_data]
    simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes, hRs, hr]
    omega
  refine next M₅ S₅ g₅ ss₅ ⟨?_, hm₅, ?_⟩ (hw₃.trans hw₅)
    (fun hf => (hp₅ hf).trans (hp₃ hf)) (by omega)
  · -- The last word holds the end of the signature, then bytes past the record.
    generalize hsl : 4 + 6 * (read 2 + BitVec.ofNat 256 k) = sl at hR₅
    rw [wordBytes_eq_extract (read (add 5#256 sl)) (a := 24) (by decide),
      ← ByteArray.append_assoc] at hR₅
    have h := hR₅.left
    simp only [add, BitVec.add_comm _ sl] at h
    rw [taken_succ]
    simp only [record, hsl, ByteArray.append_assoc] at h ⊢
    exact h
  · omega

/-- At the head of the loop at byte 307, with all `c` records written, the loop leaves at 471. -/
private theorem deq_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At CODE message 471
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At CODE message 307 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g S ss
      returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  code_step
  code_step
  code_step
  code_step
  code_step
  code_step
  exact next _ (by omega)

/-- From byte 307, with memory empty, the code takes the requests and ends the system call. -/
private theorem deq_rest {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The frame is not pure: a proof frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the contract reads as `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The counters of the storage meet the bounds under which the code computes as the EIP.
    (hb : Bounded r)
    -- The input has fewer than `2^256` bytes, so the size word of the EVM is its size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The frame has at least 1,100,000 gas before Glamsterdam and 5,500,000 from it.
    (hg : 1100000 * storageGasScale fork ≤ g) :
    -- The code runs from byte 307, with 0, the number of requests to take, the head and the tail.
    Spec fork (At CODE message 307 [BitVec.ofNat 256 0,
        BitVec.ofNat 256 (numDequeued MAX_DEPOSIT_REQUESTS_PER_BLOCK r), r 2, r 3] .empty g S ss
        returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records of the requests it takes, from the head.
      evm.output = taken record r (numDequeued MAX_DEPOSIT_REQUESTS_PER_BLOCK r) ∧
      -- The storage of the contract is that after the system call, and the rest of the state stays.
      WritesStorage message.currentTarget
        (afterSystemCall MAX_DEPOSIT_REQUESTS_PER_BLOCK TARGET_DEPOSIT_REQUESTS_PER_BLOCK
          message.calldata r) S evm.state ∧
      -- From Hegotá, it keeps the pending code hashes.
      (.hegota ≤ fork → evm.state.pendingCode = S.pendingCode) := by
  have hscale := one_le_storageGasScale fork
  have hc2 : numDequeued MAX_DEPOSIT_REQUESTS_PER_BLOCK r ≤ 64 := Nat.min_le_right _ _
  have hdg := deqGas_le 15000 hc2
  -- Memory holds the records so far, in whole words.
  refine deq_loop_pending 15000 (Taken r) deq_exit
    (fun hk hread hM hg next => deq_body hfork hpure hk hc2 hread hM hg next)
    (numDequeued MAX_DEPOSIT_REQUESTS_PER_BLOCK r) (by omega) hr
    ⟨holds_empty (Nat.le_refl _), rfl, Nat.zero_le _⟩ (by omega)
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
    -- The one-counter frame has at least 2,000,000 gas before Glamsterdam and 10,000,000 from it.
    (hgas : 2000000 * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records, of 184 bytes each, of at most 64 requests from the head.
      evm.output = dequeued MAX_DEPOSIT_REQUESTS_PER_BLOCK record
        (storageOf state message.currentTarget) ∧
      -- The state holds the storage after the requests are taken and the count reset.
      WritesStorage message.currentTarget
        -- The new storage takes the requests, then a non-empty input sets the inhibitor.
        (afterSystemCall MAX_DEPOSIT_REQUESTS_PER_BLOCK TARGET_DEPOSIT_REQUESTS_PER_BLOCK
          -- With an empty input, a set inhibitor is cleared, or else the excess is updated.
          message.calldata (storageOf state message.currentTarget))
        -- The state keeps the storage of every other account, the accounts and the codes.
        state evm.state ∧
      -- From Hegotá, it keeps the pending code hashes.
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) :=
  BUILDER_DEPOSIT_REQUEST.spec_dequeue (rest := 1100000) systemJumpCode_CODE
    dequeueStartCode_CODE
    (fun _ _ _ _ hacc' hr hb hg => deq_rest hfork hstatic hpure hacc' hr hb hdata hg) hfork hcaller
    hpure hacc hbounded (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) hgas)

end Frame

/-- From Glamsterdam, the system call of a block to the contract takes its requests. -/
theorem systemCall_dequeue {fork : Fork} {env : BlockEnvironment fork}
    {block : State.BlockState} {data : ByteArray}
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The account at the builder deposit address holds the code of EIP-8282.
    (hcode : (TransactionState.ofBlock block).getAccountCode BUILDER_DEPOSIT_CONTRACT_ADDRESS =
        .ok CODE)
    -- The counters of its storage meet the bounds under which the code computes as the EIP.
    (hbounded : Bounded (storageOf (.ofBlock block) BUILDER_DEPOSIT_CONTRACT_ADDRESS))
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds.
    ∃ out, systemCall env block BUILDER_DEPOSIT_CONTRACT_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- It returns the records of at most 64 requests from the head.
      out.returnData = dequeued MAX_DEPOSIT_REQUESTS_PER_BLOCK record
        (storageOf (.ofBlock block) BUILDER_DEPOSIT_CONTRACT_ADDRESS) ∧
      -- The storage of the contract is then the storage after the call with that data.
      WritesStorage BUILDER_DEPOSIT_CONTRACT_ADDRESS
        (afterSystemCall MAX_DEPOSIT_REQUESTS_PER_BLOCK TARGET_DEPOSIT_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) BUILDER_DEPOSIT_CONTRACT_ADDRESS))
        -- The call keeps the storage of every other account, the accounts and the codes.
        (.ofBlock block) out.postState :=
  SystemContract.systemCall_of_writesStorage (P := Bounded) _ _ (Nat.le_trans (by decide) hfork)
    (fun _ => supportedCode_CODE) hcode BUILDER_DEPOSIT_REQUEST.size_ne_zero
    BUILDER_DEPOSIT_REQUEST.addedAt BUILDER_DEPOSIT_REQUEST.notVerifier
    delegatedAddress_CODE hbounded
    fun message state substate hcaller htarget hstatic _ hdata' hpure hgas hacc hread => by
      rw [← htarget, ← hdata']
      exact spec_dequeue (Nat.le_trans (by decide) hfork) hcaller hstatic hpure
        (htarget ▸ hacc) (htarget ▸ hread) (hdata' ▸ hdata)
        (by have := storageGasScale_le fork; simp only [hgas, SYSTEM_TRANSACTION_GAS]; omega)

end EthLib.Execution.Blocks.BuilderDeposits
