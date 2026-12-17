module

public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueTail

/-!
# Proofs: what the builder request contracts of EIP-8282 share

The builder deposit and exit contracts keep the queue and the counters of EIP-7002.

They differ from it in two rules.

The fee of a call counts the requests of the block so far above the target.

A system call with input sets the inhibitor, and one with no input clears it.

The lemmas here also run the bytes that the codes of both contracts share, at any offset.

Source: [EIP-8282][eip-8282-fee], its fee and its system call.

[eip-8282-fee]: https://eips.ethereum.org/EIPS/eip-8282#request-fee
-/

@[expose] public section

namespace EthLib.Execution.Blocks.BuilderQueue

open EthLib.Base (U256)
open EthLib.Execution.Fees.BlobBaseFee (fakeExponential)
open EthLib.Execution.Blocks.RequestQueue

/-- The fee at an excess of 0, 1 wei, by EIP-8282. -/
def MIN_REQUEST_FEE : Nat := 1

/-- The divisor of the excess in the exponent of the fee, 17, by EIP-8282. -/
def REQUEST_FEE_UPDATE_FRACTION : Nat := 17

/-- The excess of a call: the stored excess, plus the requests of the block above the target. -/
def effectiveExcess (target : Nat) (read : U256 → U256) : Nat :=
  (read 0).toNat + ((read 1).toNat - target)

/-- The fee to add a request with the storage `read`, or none while the inhibitor holds. -/
def fee (target : Nat) (read : U256 → U256) : Option Nat :=
  if read 0 = EXCESS_INHIBITOR then none
  else some (fakeExponential MIN_REQUEST_FEE (effectiveExcess target read)
    REQUEST_FEE_UPDATE_FRACTION (by decide))

/-- What a call with the input `input` and the value `value` gets, when it adds no request.

With no input and no value, it gets the fee as a word, or none while the inhibitor holds. -/
def getFeeResult (target : Nat) (read : U256 → U256) (input : ByteArray) (value : U256) :
    Option U256 :=
  if input.size = 0 ∧ value = 0 then (fee target read).map (BitVec.ofNat 256) else none

/-- A call with the value `value` pays the fee: the fee is defined and at most the value. -/
def pays (target : Nat) (read : U256 → U256) (value : U256) : Bool :=
  match fee target read with
  | some f => decide (f ≤ value.toNat)
  | none => false

/-- The excess after the system call with the input `input`, for a target of `target`.

An input sets the inhibitor, and no input clears it.

Otherwise the excess is that of EIP-7002. -/
def nextExcess (target : Nat) (input : ByteArray) (read : U256 → U256) : U256 :=
  if input.size ≠ 0 then EXCESS_INHIBITOR
  else if read 0 = EXCESS_INHIBITOR then 0
  else BitVec.ofNat 256 (newExcess target (read 0) (read 1))

/-- The storage after the system call with the input `input`, from the storage `read`.

The call takes at most `max` requests, as in EIP-7002, then writes the excess above. -/
def afterSystemCall (max target : Nat) (input : ByteArray) (read : U256 → U256) : U256 → U256 :=
  setSlot (afterDequeue max target read) 0 (nextExcess target input read)

/-! ## The fee path of the code -/

section BuilderFee

open EthLib.Base (Fork)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Fees.BlobBaseFee (accum)

/-- An excess whose loop of the fee fits in words is below `2^256`. -/
theorem lt_of_feeFits {x m : Nat} (h : FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION x m) :
    x < 2 ^ 256 := by
  obtain ⟨h1, -, -, h4⟩ := h
  cases m with
  | zero => simp [accum, MIN_REQUEST_FEE, REQUEST_FEE_UPDATE_FRACTION] at h1
  | succ m =>
    have := h4 0 (by omega)
    simp only [accum, MIN_REQUEST_FEE, REQUEST_FEE_UPDATE_FRACTION] at this
    omega

/-- Bytes 26 to 158 of the code of both contracts, the first byte highest, 0 at each constant. -/
def BUILDER_FEE_NUMBER : Nat :=
  0x5f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff14610000 * 256 ^ 93 +
  0x5760015460008111600057506000565b60009003015b601190600182026001905f5b5f8211156000 * 256 ^ 53 +
  0x57810190830284830290049160010191906000565b90939004925050503660001460005736610000 * 256 ^ 13 +
  0x5734610000575f5260205ff35b

/-- A code runs the path of a call from another address from byte `o + 26` to byte `o + 158`. -/
structure BuilderFeeCode (code : ByteArray) (o target revert size : Nat) : Prop where
  -- The bytes lie inside the code, and each jump destination of one byte fits in it.
  size_le : o + 159 ≤ code.size
  dest_lt : o + 158 < 256
  byte : ∀ i (h : o + i < code.size), 26 ≤ i → i < 159 → i ≠ 64 → i ≠ 65 → i ≠ 71 → i ≠ 75 →
    i ≠ 79 → i ≠ 83 → i ≠ 105 → i ≠ 124 → i ≠ 137 → i ≠ 140 → i ≠ 144 → i ≠ 145 → i ≠ 149 →
    i ≠ 150 → code[o + i] = NatCode.natByte BUILDER_FEE_NUMBER 133 (i - 26)
  -- The inhibitor, the slot 1, the fraction 17 and the size 32 of the word of the fee.
  push29 : pushData code (o + 29) 32 = BitVec.ofNat 256 (2 ^ 256 - 1)
  push67 : pushData code (o + 67) 1 = BitVec.ofNat 256 1
  push88 : pushData code (o + 88) 1 = BitVec.ofNat 256 17
  push154 : pushData code (o + 154) 1 = BitVec.ofNat 256 32
  -- The target twice, and the size of the input.
  push70 : pushData code (o + 70) 1 = BitVec.ofNat 256 target
  push82 : pushData code (o + 82) 1 = BitVec.ofNat 256 target
  push136 : pushData code (o + 136) 1 = BitVec.ofNat 256 size
  target_lt : target < 256
  size_lt : size < 256
  -- The jumps land at `o` plus 81, 87 and 158.
  push74 : pushData code (o + 74) 1 = BitVec.ofNat 256 (o + 81)
  push78 : pushData code (o + 78) 1 = BitVec.ofNat 256 (o + 87)
  push139 : pushData code (o + 139) 1 = BitVec.ofNat 256 (o + 158)
  dest81 : isValidJumpDest (validJumpDestinations code) (o + 81) = true
  dest87 : isValidJumpDest (validJumpDestinations code) (o + 87) = true
  dest158 : isValidJumpDest (validJumpDestinations code) (o + 158) = true
  -- The loop of the fee runs from byte `o + 91`.
  loop : FeeLoopCode code (o + 22)
  -- Three jumps to `revert`, where JUMPDEST, PUSH0, PUSH0 and REVERT revert with no output.
  push63 : pushData code (o + 63) 2 = BitVec.ofNat 256 revert
  push143 : pushData code (o + 143) 2 = BitVec.ofNat 256 revert
  push148 : pushData code (o + 148) 2 = BitVec.ofNat 256 revert
  revert_lt : revert < 2 ^ 16
  revert_end : revert + 3 < code.size
  dest_revert : isValidJumpDest (validJumpDestinations code) revert = true
  revert0 : code[revert]'(by omega) = 0x5b
  revert1 : code[revert + 1]'(by omega) = 0x5f
  revert2 : code[revert + 1 + 1]'(by omega) = 0x5f
  revert3 : code[revert + 1 + 2]'(by omega) = 0xfd

/-- The state after the reads of slot 0, then slot 1, of the contract at `target`. -/
abbrev readTwo (S : TransactionState) (target : EthLib.Base.Address) : TransactionState :=
  (S.recordStorageRead target (U256.toBeBytes 0)).recordStorageRead target (U256.toBeBytes 1)

namespace BuilderFeeCode

/-- The positions of the constants in the path, counted from byte `o`. -/
def CONSTANTS : List Nat := [38, 39, 45, 49, 53, 57, 79, 98, 111, 114, 118, 119, 123, 124]

/-- A code stored as a number holds the bytes of the path, except at the constants, by a check. -/
theorem byte_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len (o + 26) BUILDER_FEE_NUMBER 133 CONSTANTS = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), 26 ≤ i → i < 159 → i ≠ 64 → i ≠ 65 →
      i ≠ 71 → i ≠ 75 → i ≠ 79 → i ≠ 83 → i ≠ 105 → i ≠ 124 → i ≠ 137 → i ≠ 140 → i ≠ 144 →
      i ≠ 145 → i ≠ 149 → i ≠ 150 →
      (NatCode.ofNat n len)[o + i] = NatCode.natByte BUILDER_FEE_NUMBER 133 (i - 26) := by
  intro i h h0 hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  obtain ⟨k, rfl⟩ : ∃ k, i = 26 + k := ⟨i - 26, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have := getElem_of_holdsExcept hcheck (i := k) (by rw [NatCode.size_ofNat] at h ⊢; omega)
    (by omega) (by simp [CONSTANTS]; omega)
  simpa only [Nat.add_assoc] using this

variable {code : ByteArray} {o target revert size : Nat}
  (hc : BuilderFeeCode code o target revert size)
  {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

include hc

/-- A jump destination of one byte of the path, as a word, gives back its position. -/
theorem toNat_dest {k : Nat} (hk : k ≤ 158) : (BitVec.ofNat 256 (o + k)).toNat = o + k := by
  have := hc.dest_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- From `revert`, the code reverts with no output and keeps the state. -/
theorem revert_run {stack : List U256} (hfork : .shapella ≤ fork) (hstack : stack.length ≤ 6)
    (hgas : 10 ≤ gas) :
    Spec fork (At code message revert stack .empty gas state substate returnData)
      (Answer state none) := by
  have := hc.revert_end
  refine Triple.seq (jumpdest (by omega) hc.revert0 (by omega)) ?_
  exact revertEmpty hfork (by omega) hc.revert1 hc.revert2 hc.revert3
    (by simp only [STACK_LIMIT]; omega) (by omega)

/-- JUMPI to `revert`, on a condition that is not 0, reverts with no output. -/
theorem jumpi_revert {pc : Nat} {condition : U256} {rest : List U256} (hfork : .shapella ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x57) (hcond : condition ≠ 0)
    (hstack : rest.length ≤ 6) (hgas : 20 ≤ gas) :
    Spec fork (At code message pc (BitVec.ofNat 256 revert :: condition :: rest) .empty gas state
      substate returnData) (Answer state none) := by
  have hr : (BitVec.ofNat 256 revert).toNat = revert := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.revert_lt; omega)]
  refine Triple.seq (jumpi_taken hlt hbyte (by omega) hcond (by rw [hr]; exact hc.dest_revert))
    ?_
  rw [hr]
  exact hc.revert_run hfork hstack (by omega)

set_option hygiene false in
/-- Runs one step of the path, from the facts of `hc` and `hl`. -/
local macro "fee_step" : tactic => `(tactic| evm_step [hc.byte, hl, hc.push29, hc.push67,
  hc.push88, hc.push154, hc.push70, hc.push82, hc.push136, hc.push74, hc.push78, hc.push139,
  hc.push63, hc.push143, hc.push148, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff,
  not_false_eq_true, BUILDER_FEE_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte of the path, from the facts of `hc` and `hl`. -/
local macro "fee_code" : tactic => `(tactic| evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff,
  Nat.reduceLeDiff, not_false_eq_true, BUILDER_FEE_NUMBER, Nat.add_assoc])

/-- From byte `o + 87`, with the excess `e`, the code reaches byte `o + 135` with the fee. -/
theorem fee_loop {S : TransactionState} {ss : Substate} {e m g : Nat} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork)
    (hfits : FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION e m) (hg : 75 + 87 * m ≤ g)
    (next : ∀ g', g - (75 + 87 * m) ≤ g' →
      Spec fork (At code message (o + 135) [BitVec.ofNat 256 (fakeExponential MIN_REQUEST_FEE e
        REQUEST_FEE_UPDATE_FRACTION (by decide))] .empty g' S ss returnData) Q) :
    Spec fork (At code message (o + 87) [BitVec.ofNat 256 e] .empty g S ss returnData) Q := by
  have hl : ∀ i, i < 159 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have he : (BitVec.ofNat 256 e).toNat = e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_feeFits hfits)]
  fee_step
  fee_step
  fee_step
  have hf : FeeFits 1 17 (BitVec.ofNat 256 e).toNat m := by rw [he]; exact hfits
  have h := feeLoop (o := o + 22) (memory := .empty) (state := S) (substate := ss)
    (returnData := returnData) (message := message) (g := g - 7) hfork hc.loop (by decide) hf
    (by omega)
  rw [show o + 22 + 69 = o + 91 by omega, show o + 22 + 113 = o + 135 by omega] at h
  refine Triple.seq h ?_
  rintro evm ⟨g', hg', hat⟩
  rw [he] at hat
  exact next g' (by omega) evm hat

/-- A call from another address reaches byte `o + 135` with the fee, or reverts on the inhibitor. -/
theorem spec_fee {m : Nat} {Q : Evm fork Nat → Prop} (hfork : .shapella ≤ fork)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess target (storageOf state message.currentTarget)) m)
    (hgas : 4400 + 87 * m ≤ gas)
    -- The revert while the inhibitor holds meets `Q`.
    (hrev : storageOf state message.currentTarget 0 = EXCESS_INHIBITOR →
      ∀ evm, Answer state none evm → Q evm)
    -- So does every run on from byte `o + 135`, with the fee alone on the stack.
    (hcont : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR → ∀ g ss,
      gas - (4400 + 87 * m) ≤ g → ss.logs = substate.logs →
      Spec fork (At code message (o + 135)
        [BitVec.ofNat 256 (fakeExponential MIN_REQUEST_FEE
          (effectiveExcess target (storageOf state message.currentTarget))
          REQUEST_FEE_UPDATE_FRACTION (by decide))]
        .empty g (readTwo state message.currentTarget) ss returnData) Q) :
    Spec fork (At code message (o + 26) [] .empty gas state substate returnData) Q := by
  have hl : ∀ i, i < 159 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have ht := hc.target_lt
  fee_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by fee_code) (by fee_code) (by omega)
    fun g₁ ss₁ hg₁ hl₁ => ?_
  generalize hr : storageOf state message.currentTarget = r at hfits hrev hcont
  fee_step
  fee_step
  have hw : BitVec.ofNat 256 (2 ^ 256 - 1) = EXCESS_INHIBITOR := rfl
  fee_step
  fee_step
  by_cases hinh : r 0 = EXCESS_INHIBITOR
  · have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1)) (r 0) ≠ 0 := by
      simp only [equal, hw]
      rw [ite_eq_left hinh.symm]
      decide
    simp only [Nat.reducePow, Nat.reduceSub] at hz
    refine Spec.consequence (hc.jumpi_revert hfork (hl 66 (by decide)) (by fee_code) hz
      (by simp) (by omega)) (fun _ h => h) fun evm h => ?_
    exact hrev hinh evm (h.of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _))
  · have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1)) (r 0) = 0 := by
      rw [equal, ite_eq_right_iff, hw]
      exact fun e => absurd e.symm hinh
    simp only [Nat.reducePow, Nat.reduceSub] at hz
    fee_step
    fee_step
    refine sload_then (Nat.le_trans (by decide) hfork) (by fee_code) (by fee_code) (by omega)
      fun g₂ ss₂ hg₂ hl₂ => ?_
    simp only [storageOf_recordStorageRead, hr]
    fee_step
    fee_step
    fee_step
    fee_step
    have hlt := lt_of_feeFits (hfits hinh)
    unfold effectiveExcess at hlt hcont
    have ht' : target < 2 ^ 256 := by omega
    by_cases hgt : target < (r 1#256).toNat
    · -- The block has more requests than the target: the excess grows by the difference.
      have hz : greaterThan (r 1#256) (BitVec.ofNat 256 target) ≠ 0 := by
        simp [greaterThan, Nat.mod_eq_of_lt ht', hgt]
      refine Triple.seq (jumpi_taken (hl 76 (by decide)) (by fee_code) (by omega) hz
        (by rw [hc.toNat_dest (by decide)]; exact hc.dest81)) ?_
      rw [hc.toNat_dest (by decide)]
      fee_step
      fee_step
      fee_step
      fee_step
      fee_step
      have he : add (sub (r 1#256) (BitVec.ofNat 256 target)) (r 0) =
          BitVec.ofNat 256 ((r 0).toNat + ((r 1#256).toNat - target)) := by
        simp only [add, sub]
        bv_omega
      rw [he]
      exact hc.fee_loop hfork (hfits hinh) (by omega) fun g' hg' =>
        hcont hinh g' _ (by omega) (hl₂.trans hl₁)
    · -- Otherwise the excess stays.
      have hz : greaterThan (r 1#256) (BitVec.ofNat 256 target) = 0 := by
        simp [greaterThan, Nat.mod_eq_of_lt ht', hgt]
      fee_step
      fee_step
      fee_step
      refine Triple.seq (jump (hl 80 (by decide)) (by fee_code) (by omega)
        (by rw [hc.toNat_dest (by decide)]; exact hc.dest87)) ?_
      rw [hc.toNat_dest (by decide)]
      have he : r 0 = BitVec.ofNat 256 ((r 0).toNat + ((r 1#256).toNat - target)) := by
        rw [show (r 1#256).toNat - target = 0 by omega, Nat.add_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      rw [he]
      exact hc.fee_loop hfork (hfits hinh) (by omega) fun g' hg' =>
        hcont hinh g' _ (by omega) (hl₂.trans hl₁)

/-- A call from another address, whose input is not `size` bytes, gets the fee or reverts. -/
theorem spec_getFee {m : Nat} (hfork : .shapella ≤ fork) (hsize : message.data.size ≠ size)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.data.size < 2 ^ 256)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess target (storageOf state message.currentTarget)) m)
    (hgas : 4500 + 87 * m ≤ gas) :
    Spec fork (At code message (o + 26) [] .empty gas state substate returnData)
      -- The frame returns the fee as a word or reverts with no output.
      --
      -- Its state reads as the state it starts from.
      (Answer state (getFeeResult target (storageOf state message.currentTarget) message.data
        message.value)) := by
  have hl : ∀ i, i < 159 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have hsz := hc.size_lt
  have hs : equal (BitVec.ofNat 256 size) (BitVec.ofNat 256 message.data.size) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound,
      Nat.mod_eq_of_lt (by omega : size < 2 ^ 256)] at this
    omega
  refine hc.spec_fee hfork hfits (by omega) (fun hinh evm h => ?_) (fun hinh g ss hg _ => ?_)
  · simp only [getFeeResult, fee, hinh, ite_true, Option.map_none, ite_self]
    exact h
  · have hread : ∀ result (evm : Evm fork Nat),
        Answer (readTwo state message.currentTarget) result evm → Answer state result evm :=
      fun _ _ h => h.of_readsAs
        (((TransactionState.ReadsAs.refl _).recordStorageRead _ _).recordStorageRead _ _)
    fee_step
    fee_step
    fee_step
    fee_step
    fee_step
    fee_step
    fee_step
    by_cases h0 : message.data.size = 0
    · have hz : BitVec.ofNat 256 message.data.size = 0 := by rw [h0]; rfl
      fee_step
      fee_step
      fee_step
      by_cases hv : message.value = 0
      · fee_step
        refine Spec.consequence (returnWord hfork (by fee_code) (by fee_code) (by fee_code)
          (by fee_code) (by fee_code) (by fee_code) (by fee_code) ?_) (fun _ h => h)
          fun evm h => ?_
        · omega
        · simp only [getFeeResult, fee, hinh, ite_false, h0, hv, and_self, ite_true,
            Option.map_some]
          exact hread _ _ h
      · refine Spec.consequence (hc.jumpi_revert hfork (hl 151 (by decide)) (by fee_code) hv
          (by simp) (by omega)) (fun _ h => h) fun evm h => ?_
        simp only [getFeeResult, hv, and_false, ite_false]
        exact hread _ _ h
    · have hnz : BitVec.ofNat 256 message.data.size ≠ 0 := by
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at this
        exact h0 this
      refine Spec.consequence (hc.jumpi_revert hfork (hl 146 (by decide)) (by fee_code) hnz
        (by simp) (by omega)) (fun _ h => h) fun evm h => ?_
      simp only [getFeeResult, h0, false_and, ite_false]
      exact hread _ _ h

/-- A call from another address with `size` bytes of input reaches byte `o + 158` with the fee. -/
theorem spec_input {m : Nat} {Q : Evm fork Nat → Prop} (hfork : .shapella ≤ fork)
    (hsize : message.data.size = size)
    -- The loop of the fee stops within `m` steps with no overflow, unless the inhibitor holds.
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess target (storageOf state message.currentTarget)) m)
    (hgas : 4500 + 87 * m ≤ gas)
    -- The revert while the inhibitor holds meets `Q`.
    (hrev : storageOf state message.currentTarget 0 = EXCESS_INHIBITOR →
      ∀ evm, Answer state none evm → Q evm)
    -- So does every run on from byte `o + 158`, with the fee alone on the stack.
    (hnext : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR → ∀ g ss,
      gas - (4500 + 87 * m) ≤ g → ss.logs = substate.logs →
      Spec fork (At code message (o + 158)
        [BitVec.ofNat 256 (fakeExponential MIN_REQUEST_FEE
          (effectiveExcess target (storageOf state message.currentTarget))
          REQUEST_FEE_UPDATE_FRACTION (by decide))]
        .empty g (readTwo state message.currentTarget) ss returnData) Q) :
    Spec fork (At code message (o + 26) [] .empty gas state substate returnData) Q := by
  have hl : ∀ i, i < 159 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have hz : equal (BitVec.ofNat 256 size) (BitVec.ofNat 256 message.data.size) ≠ 0 := by
    rw [hsize]
    simp [equal]
  refine hc.spec_fee hfork hfits (by omega) hrev fun hinh g ss hg hlogs => ?_
  fee_step
  fee_step
  fee_step
  fee_step
  refine Triple.seq (jumpi_taken (hl 141 (by decide)) (by fee_code) (by omega) hz
    (by rw [hc.toNat_dest (by decide)]; exact hc.dest158)) ?_
  rw [hc.toNat_dest (by decide)]
  exact hnext hinh _ ss (by omega) hlogs

end BuilderFeeCode

end BuilderFee

/-! ## The end of the system call in the code -/

section BuilderTail

open EthLib.Base (Fork)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract

/-- The head move, the write of the excess and the reset of the count give the storage after. -/
theorem afterSystemCall_eq (max target : Nat) (input : ByteArray) (r : U256 → U256) :
    setSlot (setSlot (afterHead r (numDequeued max r)) 0 (nextExcess target input r)) 1 0 =
      afterSystemCall max target input r := by
  rw [afterSystemCall, ← deq_store max target r (afterHead r (numDequeued max r)) rfl]
  funext slot
  simp only [setSlot]
  by_cases h0 : slot = 0#256
  · subst h0
    simp
  · by_cases h1 : slot = 1#256 <;> simp [h0, h1]

/-- Bytes 29 to 152 of the end of the system call, from the head move, 0 at each constant. -/
def BUILDER_TAIL_NUMBER : Nat :=
  0x5b36610000575f54600154817fffffffffffffffffffffffffffffffffffffffffffffffffffffff * 256 ^ 84 +
  0xffffffffff1461000057600082820111610000575b50505f610000565b0160009003610000565b7f * 256 ^ 44 +
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5b5f555f60015560 * 256 ^ 4 +
  0x00025ff3

/-- A code ends its system call from `o`, for the target `target` and records of `size` bytes. -/
structure BuilderTailCode (code : ByteArray) (o target size : Nat) : Prop where
  -- The bytes lie inside the code, and each jump destination fits in two bytes.
  size_le : o + 153 ≤ code.size
  end_lt : o + 153 < 2 ^ 16
  byte : ∀ i (h : o + i < code.size), 29 ≤ i → i < 153 → i ≠ 32 → i ≠ 33 → i ≠ 76 → i ≠ 77 →
    i ≠ 80 → i ≠ 86 → i ≠ 87 → i ≠ 94 → i ≠ 95 → i ≠ 100 → i ≠ 104 → i ≠ 105 → i ≠ 149 →
    code[o + i] = NatCode.natByte BUILDER_TAIL_NUMBER 124 (i - 29)
  -- The first 30 bytes move the head of the queue.
  head : DequeueHeadCode code o
  -- The slot 1 twice and the inhibitor twice.
  push37 : pushData code (o + 37) 1 = BitVec.ofNat 256 1
  push145 : pushData code (o + 145) 1 = BitVec.ofNat 256 1
  push41 : pushData code (o + 41) 32 = BitVec.ofNat 256 (2 ^ 256 - 1)
  push108 : pushData code (o + 108) 32 = BitVec.ofNat 256 (2 ^ 256 - 1)
  -- The jumps land at `o` plus 89, 97, 107 and 141.
  push31 : pushData code (o + 31) 2 = BitVec.ofNat 256 (o + 107)
  push75 : pushData code (o + 75) 2 = BitVec.ofNat 256 (o + 89)
  push85 : pushData code (o + 85) 2 = BitVec.ofNat 256 (o + 97)
  push93 : pushData code (o + 93) 2 = BitVec.ofNat 256 (o + 141)
  push103 : pushData code (o + 103) 2 = BitVec.ofNat 256 (o + 141)
  dest89 : isValidJumpDest (validJumpDestinations code) (o + 89) = true
  dest97 : isValidJumpDest (validJumpDestinations code) (o + 97) = true
  dest107 : isValidJumpDest (validJumpDestinations code) (o + 107) = true
  dest141 : isValidJumpDest (validJumpDestinations code) (o + 141) = true
  -- The target twice, and the size of a record, each one byte.
  push79 : pushData code (o + 79) 1 = BitVec.ofNat 256 target
  push99 : pushData code (o + 99) 1 = BitVec.ofNat 256 target
  push148 : pushData code (o + 148) 1 = BitVec.ofNat 256 size
  target_lt : target < 256
  size_lt : size < 256

namespace BuilderTailCode

/-- The positions of the constants in the end, counted from byte `o + 29`. -/
def CONSTANTS : List Nat := [3, 4, 47, 48, 51, 57, 58, 65, 66, 71, 75, 76, 120]

/-- A code stored as a number holds the end, except at the constants, when the check passes. -/
theorem byte_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len (o + 29) BUILDER_TAIL_NUMBER 124 CONSTANTS = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), 29 ≤ i → i < 153 → i ≠ 32 → i ≠ 33 →
      i ≠ 76 → i ≠ 77 → i ≠ 80 → i ≠ 86 → i ≠ 87 → i ≠ 94 → i ≠ 95 → i ≠ 100 → i ≠ 104 →
      i ≠ 105 → i ≠ 149 →
      (NatCode.ofNat n len)[o + i] = NatCode.natByte BUILDER_TAIL_NUMBER 124 (i - 29) := by
  intro i h h0 hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨k, rfl⟩ : ∃ k, i = 29 + k := ⟨i - 29, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have := getElem_of_holdsExcept hcheck (i := k) (by rw [NatCode.size_ofNat] at h ⊢; omega)
    (by omega) (by simp [CONSTANTS]; omega)
  simpa only [Nat.add_assoc] using this

variable {code : ByteArray} {o target size : Nat} (hc : BuilderTailCode code o target size)
  {fork : Fork} {message : Message fork} {returnData : ByteArray}

include hc

/-- A jump destination of the end, as a word, gives back its position. -/
theorem toNat_dest {k : Nat} (hk : k ≤ 153) : (BitVec.ofNat 256 (o + k)).toNat = o + k := by
  have := hc.end_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option hygiene false in
/-- Runs one step of the end, reading its bytes from the facts of `hc` and `hl`. -/
local macro "tail_step" : tactic => `(tactic| evm_step [hc.byte, hl, hc.push37, hc.push145,
  hc.push41, hc.push108, hc.push31, hc.push75, hc.push85, hc.push93, hc.push103, hc.push79,
  hc.push99, hc.push148, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true,
  BUILDER_TAIL_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte of the end, from the facts of `hc` and `hl`. -/
local macro "tail_code" : tactic => `(tactic| evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff,
  Nat.reduceLeDiff, not_false_eq_true, BUILDER_TAIL_NUMBER, Nat.add_assoc])

/-- From `o + 141`, the code writes the excess `v`, resets the count, and returns the records. -/
theorem spec_store {S : TransactionState} {ss : Substate} {M : ByteArray} {g : Nat}
    {v x : U256} (hfork : .shapella ≤ fork)
    (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- Memory holds the records, `size` bytes for each of the `x` requests taken.
    (hM : (mul (BitVec.ofNat 256 size) x).toNat ≤ M.size)
    (hg : 50000 * storageGasScale fork ≤ g) :
    Spec fork (At code message (o + 141) [v, x] M g S ss returnData)
      (Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        (setSlot (setSlot (storageOf S message.currentTarget) 0 v) 1 0) S) := by
  have hl : ∀ i, i < 153 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have hscale := one_le_storageGasScale fork
  tail_step
  tail_step
  refine sstore_then (Nat.le_trans (by decide) hfork) (by tail_code) (by tail_code) hstatic hacc
    (by omega) fun S₁ hw₁ hacc₁ g₁ ss₁ hg₁ _ => ?_
  tail_step
  tail_step
  refine sstore_then (Nat.le_trans (by decide) hfork) (by tail_code) (by tail_code) hstatic hacc₁
    (by omega) fun S₂ hw₂ _ g₂ ss₂ hg₂ _ => ?_
  tail_step
  tail_step
  tail_step
  have hle : extendMemory M.size [((0 : U256), mul (BitVec.ofNat 256 size) x)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by simpa using hM)
  refine Spec.consequence («return» (by tail_code) (by tail_code)
    (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨by simpa using herr, ?_, ?_⟩
  · rw [hout, hle]
    dsimp only
    rw [memoryExtend_zero]
    rfl
  · rw [hst]
    have hw := WritesStorage.trans hw₁ hw₂
    rw [show storageOf S₁ message.currentTarget = _ from funext hw₁.1] at hw
    exact hw

/-- From `o + 29`, the code writes the excess of EIP-8282, resets the count, and returns records. -/
theorem spec_excess {S : TransactionState} {ss : Substate} {M : ByteArray} {g : Nat}
    {x : U256} (hfork : .shapella ≤ fork)
    (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hb : previousExcess (storageOf S message.currentTarget 0) +
      (storageOf S message.currentTarget 1).toNat < 2 ^ 256)
    (hdata : message.data.size < 2 ^ 256)
    (hM : (mul (BitVec.ofNat 256 size) x).toNat ≤ M.size)
    (hg : 60000 * storageGasScale fork ≤ g) :
    Spec fork (At code message (o + 29) [x] M g S ss returnData)
      (Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        (setSlot (setSlot (storageOf S message.currentTarget) 0
          (nextExcess target message.data (storageOf S message.currentTarget))) 1 0) S) := by
  have hl : ∀ i, i < 153 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have hscale := one_le_storageGasScale fork
  have ht := hc.target_lt
  generalize hr : storageOf S message.currentTarget = r at hb ⊢
  tail_step
  tail_step
  tail_step
  by_cases h0 : message.data.size = 0
  · -- With no input, the code reads the excess and the count.
    have hz : BitVec.ofNat 256 message.data.size = 0 := by rw [h0]; rfl
    tail_step
    tail_step
    refine sload_then (Nat.le_trans (by decide) hfork) (by tail_code) (by tail_code) (by omega)
      fun g₁ ss₁ hg₁ _ => ?_
    tail_step
    refine sload_then (Nat.le_trans (by decide) hfork) (by tail_code) (by tail_code) (by omega)
      fun g₂ ss₂ hg₂ _ => ?_
    simp only [storageOf_recordStorageRead, hr]
    have hacc₂ : (((S.recordStorageRead message.currentTarget (U256.toBeBytes 0)
        ).recordStorageRead message.currentTarget (U256.toBeBytes 1#256)).getAccountOptional
        message.currentTarget).isSome = true := hacc
    have hr₂ : storageOf ((S.recordStorageRead message.currentTarget (U256.toBeBytes 0)
        ).recordStorageRead message.currentTarget (U256.toBeBytes 1#256))
        message.currentTarget = r := hr
    -- The two reads keep the storage and the rest of the state.
    have post : ∀ v, ∀ evm : Evm fork Nat, Returned message.currentTarget M
        (mul (BitVec.ofNat 256 size) x).toNat (setSlot (setSlot r 0 v) 1 0)
        ((S.recordStorageRead message.currentTarget (U256.toBeBytes 0)).recordStorageRead
          message.currentTarget (U256.toBeBytes 1#256)) evm →
        Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
          (setSlot (setSlot r 0 v) 1 0) S evm :=
      fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, WritesStorage.trans (WritesStorage.trans
        (WritesStorage.recordStorageRead _ _ _ _) (WritesStorage.recordStorageRead _ _ _ _)) h3⟩
    have hw : BitVec.ofNat 256 (2 ^ 256 - 1) = EXCESS_INHIBITOR := rfl
    tail_step
    tail_step
    tail_step
    tail_step
    by_cases hinh : r 0 = EXCESS_INHIBITOR
    · -- The inhibitor holds: the excess goes back to 0.
      have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1)) (r 0) ≠ 0 := by
        simp only [equal, hw]
        rw [ite_eq_left hinh.symm]
        decide
      simp only [Nat.reducePow, Nat.reduceSub] at hz
      refine Triple.seq (jumpi_taken (hl 78 (by decide)) (by tail_code) (by omega) hz
        (by rw [hc.toNat_dest (by decide)]; exact hc.dest89)) ?_
      rw [hc.toNat_dest (by decide)]
      tail_step
      tail_step
      tail_step
      tail_step
      tail_step
      refine Triple.seq (jump (hl 96 (by decide)) (by tail_code) (by omega)
        (by rw [hc.toNat_dest (by decide)]; exact hc.dest141)) ?_
      rw [hc.toNat_dest (by decide)]
      have hv : nextExcess target message.data r = 0 := by
        simp only [nextExcess, h0, ne_eq, not_true_eq_false, ite_false, hinh, ite_true]
      rw [hv]
      refine Spec.consequence (hc.spec_store hfork hstatic hacc₂ hM (by omega)) (fun _ h => h) ?_
      rw [hr₂]
      exact post _
    · -- Otherwise the excess is that of EIP-7002.
      have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1)) (r 0) = 0 := by
        rw [equal, ite_eq_right_iff, hw]
        exact fun e => absurd e.symm hinh
      simp only [Nat.reducePow, Nat.reduceSub] at hz
      have hp : previousExcess (r 0) = (r 0).toNat := by
        unfold previousExcess
        rw [ite_eq_right hinh]
      have hb' : (r 0).toNat + (r 1#256).toNat < 2 ^ 256 := by
        rw [hp] at hb
        exact hb
      have hs : add (r 1#256) (r 0) = BitVec.ofNat 256 ((r 0).toNat + (r 1#256).toNat) := by
        simp only [add]
        bv_omega
      have hv : nextExcess target message.data r = BitVec.ofNat 256
          (if (r 0).toNat + (r 1#256).toNat > target then
            (r 0).toNat + (r 1#256).toNat - target else 0) := by
        simp only [nextExcess, h0, ne_eq, not_true_eq_false, ite_false, hinh, newExcess, hp]
        rfl
      rw [hv]
      have ht' : target < 2 ^ 256 := by omega
      tail_step
      tail_step
      tail_step
      tail_step
      tail_step
      rw [hs]
      tail_step
      tail_step
      by_cases hgt : (r 0).toNat + (r 1#256).toNat > target
      · have hz' : greaterThan (BitVec.ofNat 256 ((r 0).toNat + (r 1#256).toNat))
            (BitVec.ofNat 256 target) ≠ 0 := by
          rw [greaterThan, ite_eq_left (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt ht']; exact hgt)]
          decide
        refine Triple.seq (jumpi_taken (hl 88 (by decide)) (by tail_code) (by omega) hz'
          (by rw [hc.toNat_dest (by decide)]; exact hc.dest97)) ?_
        rw [hc.toNat_dest (by decide)]
        tail_step
        tail_step
        rw [hs]
        tail_step
        tail_step
        tail_step
        tail_step
        refine Triple.seq (jump (hl 106 (by decide)) (by tail_code) (by omega)
          (by rw [hc.toNat_dest (by decide)]; exact hc.dest141)) ?_
        rw [hc.toNat_dest (by decide)]
        have hsub : sub (BitVec.ofNat 256 ((r 0).toNat + (r 1#256).toNat))
            (BitVec.ofNat 256 target) =
            BitVec.ofNat 256 ((r 0).toNat + (r 1#256).toNat - target) := by
          apply BitVec.eq_of_toNat_eq
          simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb',
            Nat.mod_eq_of_lt ht']
          omega
        rw [hsub, ite_eq_left hgt]
        refine Spec.consequence (hc.spec_store hfork hstatic hacc₂ hM (by omega)) (fun _ h => h)
          ?_
        rw [hr₂]
        exact post _
      · have hz' : greaterThan (BitVec.ofNat 256 ((r 0).toNat + (r 1#256).toNat))
            (BitVec.ofNat 256 target) = 0 := by
          rw [greaterThan, ite_eq_right (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt ht']; exact hgt)]
        tail_step
        tail_step
        tail_step
        tail_step
        tail_step
        tail_step
        refine Triple.seq (jump (hl 96 (by decide)) (by tail_code) (by omega)
          (by rw [hc.toNat_dest (by decide)]; exact hc.dest141)) ?_
        rw [hc.toNat_dest (by decide), ite_eq_right hgt]
        refine Spec.consequence (hc.spec_store hfork hstatic hacc₂ hM (by omega)) (fun _ h => h)
          ?_
        rw [hr₂]
        exact post _
  · -- An input sets the inhibitor.
    have hnz : BitVec.ofNat 256 message.data.size ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at this
      exact h0 this
    refine Triple.seq (jumpi_taken (hl 34 (by decide)) (by tail_code) (by omega) hnz
      (by rw [hc.toNat_dest (by decide)]; exact hc.dest107)) ?_
    rw [hc.toNat_dest (by decide)]
    tail_step
    tail_step
    have hv : nextExcess target message.data r = BitVec.ofNat 256 (2 ^ 256 - 1) := by
      simp only [nextExcess, ne_eq, h0, not_false_eq_true, ite_true]
      rfl
    simp only [Nat.reducePow, Nat.reduceSub] at hv
    rw [hv, ← hr]
    exact hc.spec_store hfork hstatic hacc hM (by omega)

/-- From `o`, the code moves the head, writes the excess, and returns the records in memory. -/
theorem spec_tail {S : TransactionState} {ss : Substate} {M : ByteArray} {g max : Nat}
    {r : U256 → U256} (hfork : .shapella ≤ fork)
    (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hr : storageOf S message.currentTarget = r) (hb : Bounded r)
    -- The input has fewer than `2^256` bytes, so that its size is a word.
    (hdata : message.data.size < 2 ^ 256)
    -- The records of the most requests that a block takes fit in a word.
    (hmax : size * max < 2 ^ 256)
    (hMs : size * numDequeued max r ≤ M.size) (hg : 110000 * storageGasScale fork ≤ g) :
    Spec fork (At code message o [BitVec.ofNat 256 (numDequeued max r),
        BitVec.ofNat 256 (numDequeued max r), r 2, r 3] M g S ss returnData)
      (Returned message.currentTarget M (size * numDequeued max r)
        (afterSystemCall max target message.data r) S) := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨hht, hex⟩ := hb
  have hc2 : numDequeued max r ≤ max := Nat.min_le_right _ _
  have hle : (r 2).toNat + numDequeued max r ≤ (r 3).toNat := by
    unfold numDequeued
    have h : Nat.min ((r 3).toNat - (r 2).toNat) max ≤ (r 3).toNat - (r 2).toNat :=
      Nat.min_le_left _ _
    omega
  have hsz := hc.size_lt
  rw [← afterSystemCall_eq]
  generalize hc' : numDequeued max r = c at hc2 hle hMs ⊢
  have hcm : size * c < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left size hc2) hmax
  have hmul : (mul (BitVec.ofNat 256 size) (BitVec.ofNat 256 c)).toNat = size * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega : size < 2 ^ 256)]
    exact Nat.mod_eq_of_lt hcm
  have hM : (mul (BitVec.ofNat 256 size) (BitVec.ofNat 256 c)).toNat ≤ M.size := by
    rw [hmul]; exact hMs
  -- The move of the head keeps the excess and the count.
  refine hc.head.move_then hfork hstatic hacc hr hle (by omega)
    fun S' g' ss' hw hacc' hg' _ => ?_
  have eF : storageOf S' message.currentTarget = afterHead r c := funext hw.1
  have h0 : afterHead r c 0 = r 0 := by unfold afterHead; split <;> simp [setSlot]
  have h1 : afterHead r c 1 = r 1 := by unfold afterHead; split <;> simp [setSlot]
  have hn : nextExcess target message.data (afterHead r c) = nextExcess target message.data r := by
    simp only [nextExcess, h0, h1]
  refine Spec.consequence (hc.spec_excess hfork hstatic hacc'
    (by rw [eF, h0, h1]; exact hex) hdata hM (by omega)) (fun _ h => h) fun evm h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [h2, hmul], ?_⟩
  rw [eF, hn] at h3
  exact WritesStorage.trans hw h3

end BuilderTailCode

end BuilderTail

end EthLib.Execution.Blocks.BuilderQueue
