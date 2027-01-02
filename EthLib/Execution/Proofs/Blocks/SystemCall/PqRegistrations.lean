module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue
public import EthLib.Execution.Blocks.PqRegistrationPredeploys
public import EthLib.Execution.Blocks.PqRegistrationQueues
import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderQueue

/-!
# Proofs: the system calls of the PQ registration contracts of EIP-8483

From Hegotá, the [system call][eip] to each registration contract succeeds under three conditions.

The contract must hold the [sys-asm][sys-asm] code that EthLib installs.

This code matches the [validator][validator] or [builder][builder] bytecode in EIP-8483.

The queue head must not exceed the tail, and the call data must have fewer than `2^256` bytes.

Each call dequeues and returns up to 1,024 [validator][eip-v] or [builder][eip-b] records.

[sys-asm]: https://github.com/ethereum/sys-asm/tree/38c6ece09e771256d8b7d6bef545c100f5d2a792/bytecode
[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#system-call
[validator]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#bytecode
[builder]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-contract-bytecode
[eip-v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#validators
[eip-b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builders
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE
  VALIDATOR_CODE_NUMBER BUILDER_CODE_NUMBER)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue (deq_loop_invariant)

/-! ## The codes as numbers -/

/-- The bytes of a number, most significant first, are the code stored as that number. -/
private theorem toBE_eq_ofNat (n x : Nat) :
    (⟨(EthLib.Base.ByteOrder.toBE n x).toArray⟩ : ByteArray) = NatCode.ofNat x n := by
  apply ByteArray.ext
  apply Array.ext
  · simp [NatCode.ofNat]
  · intro i h1 h2
    simp only [Vector.size_toArray] at h1
    simp only [NatCode.ofNat, Array.getElem_ofFn, NatCode.natByte, ite_eq_left h1]
    simp only [Vector.getElem_toArray]
    simp only [EthLib.Base.ByteOrder.toBE_eq_reverse_toLE, Vector.getElem_reverse,
      EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]

/-- The code of validators, stored as one number. -/
theorem validatorCode_eq_ofNat : VALIDATOR_CODE = NatCode.ofNat VALIDATOR_CODE_NUMBER 570 :=
  toBE_eq_ofNat 570 VALIDATOR_CODE_NUMBER

/-- The number of the code of validators, as runs of at most 32 bytes in a balanced tree. -/
theorem validatorCodeNumber_eq : VALIDATOR_CODE_NUMBER =
    -- The number, in runs of 32 bytes.
    (((((0x3373fffffffffffffffffffffffffffffffffffffffe1461017a * 256 ^ 32 +
    0x575f547fffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffff14610236576601c6bf526340003661095a14606b5736608014610124) * 256 ^ 96 +
    ((0x57366102365734610236575f5260205ff35b3410610236576030351561023657 * 256 ^ 32 +
    0x7f2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed85894) * 256 ^ 32 +
    0x975f524660205260585f60403760985f2060e45263de8f50a160e01b5f526060)) * 256 ^ 160 +
    (((0x60045260c0602452610120604452602860645260286030608437602860c45261 * 256 ^ 32 +
    0x08d8610124526108d860826101443760205f610a245f730435cdb9d078c10dd7) * 256 ^ 32 +
    0xbf49838f916c1a260c84835afa153d602018175f516001181761023657608035) * 256 ^ 64 +
    (0x60f01c60f01b610133565b341061023657603035610236575f5b600354806005 * 256 ^ 32 +
    0x026004019133178255906001015f358155600101602035815560010160403581))) * 256 ^ 224 +
    (((0x5560010160603590553360601b5f5260825f60143760965fa060010160035500 * 256 ^ 32 +
    0x5b600354600254808203806104001161019157506104005b5f5b8181146101e4) * 256 ^ 64 +
    (0x578281016005026004018160960281548060601b825281609401526014018160 * 256 ^ 32 +
    0x0101548152602001816002015481526020018160030154815260200190600401)) * 256 ^ 96 +
    ((0x549052600101610193565b91018092146101f65790600255610201565b90505f * 256 ^ 32 +
    0x6002555f6003555b3661020c575f61022e565b7fffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffffffffffff5b5f556096025ff35b5f5ffd))) := by
  decide +kernel

/-- The code of builders, stored as one number. -/
theorem builderCode_eq_ofNat : BUILDER_CODE = NatCode.ofNat BUILDER_CODE_NUMBER 504 :=
  toBE_eq_ofNat 504 BUILDER_CODE_NUMBER

/-- The number of the code of builders, as runs of at most 32 bytes in a balanced tree. -/
theorem builderCodeNumber_eq : BUILDER_CODE_NUMBER =
    -- The number, in runs of 32 bytes.
    (((((0x3373fffffffffffffffffffffffffffffffffffffffe1461 * 256 ^ 32 +
    0x0148575f547fffffffffffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffff146101f4576601c6bf526340003661093014606357366101f457) * 256 ^ 64 +
    (0x346101f4575f5260205ff35b34106101f4577f2fe199f0484c92004a7143682f * 256 ^ 32 +
    0xc0a7d76126031eb8591245f6db46fed85894975f524660205260585f60403760)) * 256 ^ 128 +
    ((0x985f2060e45263de8f50a160e01b5f52606060045260c0602452610120604452 * 256 ^ 32 +
    0x602860645260286030608437602860c4526108d8610124526108d86058610144) * 256 ^ 64 +
    (0x3760205f610a245f730435cdb9d078c10dd7bf49838f916c1a260c84835afa15 * 256 ^ 32 +
    0x3d602018175f51600118176101f457600354806004026004013381556001015f))) * 256 ^ 224 +
    (((0x358155600101602035815560010160403560401c60401b90553360601b5f5260 * 256 ^ 32 +
    0x585f601437606c5fa0600101600355005b600354600254808203806104001161) * 256 ^ 64 +
    (0x015f57506104005b5f5b8181146101a25782810160040260040181606c028154 * 256 ^ 32 +
    0x60601b8152601401816001015481526020018160020154815260200190600301)) * 256 ^ 96 +
    ((0x549052600101610161565b91018092146101b457906002556101bf565b90505f * 256 ^ 32 +
    0x6002555f6003555b366101ca575f6101ec565b7fffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffffffffffff5b5f55606c025ff35b5f5ffd))) := by
  decide +kernel
/-- Runs one step of the validator code. -/
local macro "validator_step" : tactic =>
  `(tactic| evm_step [validatorCode_eq_ofNat, validatorCodeNumber_eq])

/-- Proves a fact about a byte of the validator code. -/
local macro "validator_code" : tactic =>
  `(tactic| evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq])

/-- Runs one step of the builder code. -/
local macro "builder_step" : tactic =>
  `(tactic| evm_step [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- Proves a fact about a byte of the builder code. -/
local macro "builder_code" : tactic =>
  `(tactic| evm_code [builderCode_eq_ofNat, builderCodeNumber_eq])

/-! ## The records and the storage after the call -/

/-- The 150-byte record of the validator request at `index`, from its five slots.

It is the caller, the BLS key, the PQ data, then the 2-byte sweep threshold. -/
def validatorRecord (read : U256 → U256) (index : U256) : ByteArray :=
  (wordBytes (read (4 + 5 * index))).extract 12 32 ++ wordBytes (read (4 + 5 * index + 1)) ++
    wordBytes (read (4 + 5 * index + 2)) ++ wordBytes (read (4 + 5 * index + 3)) ++
    wordBytes (read (4 + 5 * index + 4)) ++ (wordBytes (read (4 + 5 * index))).extract 0 2

/-- The 108-byte record of the builder request at `index`, from its four slots.

It is the caller, the BLS key, then the 40-byte leanXMSS key. -/
def builderRecord (read : U256 → U256) (index : U256) : ByteArray :=
  (wordBytes (read (4 + 4 * index))).extract 12 32 ++ wordBytes (read (4 + 4 * index + 1)) ++
    wordBytes (read (4 + 4 * index + 2)) ++ (wordBytes (read (4 + 4 * index + 3))).extract 0 24

/-- A validator record has 150 bytes. -/
theorem size_validatorRecord (read : U256 → U256) (index : U256) :
    (validatorRecord read index).size = 150 := by
  simp only [validatorRecord, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- A builder record has 108 bytes. -/
theorem size_builderRecord (read : U256 → U256) (index : U256) :
    (builderRecord read index).size = 108 := by
  simp only [builderRecord, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- The storage after the system call of a block, from the storage `read`.

The head moves past at most `max` requests; when that empties the queue, head and tail go to 0.

Slot 0 then holds the inhibitor when the call has an input, and 0 otherwise. -/
def afterSystemCall (max : Nat) (input : ByteArray) (read : U256 → U256) : U256 → U256 :=
  setSlot (afterHead read (numDequeued max read)) 0
    (if input.size = 0 then 0 else EXCESS_INHIBITOR)

/-- The consecutive storage slots read in the first `n` runs, with 256-bit arithmetic. -/
def loopSlots (width : Nat) (head : U256) (n : Nat) : List U256 :=
  (List.range (width * n)).map fun i => BitVec.ofNat 256 (4 + width * head.toNat + i)

/-- A registration dequeue accesses the inhibitor, head, tail and the records it takes.

See [EIP-8483, Block access list size][size].

[size]: https://github.com/ethereum/EIPs/blob/d2bd6d427490825147734314238257fd69b8e35e/EIPS/eip-8483.md#block-access-list-size -/
def dequeueSlots (width : Nat) (r : U256 → U256) : List U256 :=
  0 :: 2 :: 3 :: loopSlots width (r 2) (numDequeued 1024 r)

/-- One more record extends the list by one group of slots, even at wraparound. -/
private theorem loopSlots_succ (width : Nat) (head : U256) (k : Nat) :
    loopSlots width head (k + 1) = loopSlots width head k ++
      (List.range width).map fun i =>
        add (BitVec.ofNat 256 i) (4 + BitVec.ofNat 256 width * (head + BitVec.ofNat 256 k)) := by
  rw [loopSlots, Nat.mul_succ, List.range_add, List.map_append, List.map_map, loopSlots]
  congr 1
  apply List.map_congr_left
  intro i _
  change BitVec.ofNat 256 (4 + width * head.toNat + (width * k + i)) = _
  rw [← Nat.add_assoc, Nat.add_comm _ i, Nat.add_assoc 4, ← Nat.mul_add]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, add]
  rfl

/-- Head and tail writes repeat keys that the count already read. -/
private theorem dequeue_accesses
    -- The address, successive states, record width and initial storage.
    {a : Address} {s t u v : TransactionState} {width : Nat} {r : U256 → U256}
    -- The count reads the tail and head.
    (h : AddsKeys a [3, 2] s t)
    -- The loop reads just the slots of the records taken.
    (loop : AddsKeys a (loopSlots width (r 2) (numDequeued 1024 r)) t u)
    -- The final writes touch the counters and the inhibitor.
    (tail : AddsKeys a ((if (r 2).toNat + numDequeued 1024 r = (r 3).toNat then [2, 3]
      else [2]) ++ [0]) u v) :
    -- Each key counts once.
    AddsKeys a (dequeueSlots width r) s v := by
  apply ((h.trans loop).trans tail).congr
  intro k
  unfold dequeueSlots
  split <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil] <;> grind

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

/-! ## The start and the end of the call -/

/-- At the loop head at byte 0x193, with the counter at `c`, the loop leaves at 0x1e4. -/
private theorem validator_loop_exit {M : ByteArray} {g c : Nat} {S : TransactionState}
    {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At VALIDATOR_CODE message 0x1e4
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At VALIDATOR_CODE message 0x193 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail]
      M g S ss returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  exact next _ (by omega)

/-- From byte 0, a system call reaches the validator loop head at byte 0x193. -/
private theorem validator_start {gas : Nat} {state : TransactionState} {substate : Substate}
    {r : U256 → U256}
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, and the caller is the system address.
    (hfork : .shapella ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame is not pure.
    (hpure : message.txEnv.pure = false)
    -- The storage of the contract is `r`, and the head of the queue is not past the tail.
    (hr : storageOf state message.currentTarget = r) (hq : (r 2).toNat ≤ (r 3).toNat)
    -- The frame has at least 5,000 gas.
    (hgas : 5000 ≤ gas)
    -- From the loop head at 0x193, with 0, the count, the head and the tail, the code ends in `Q`.
    (next : ∀ S' ss' g', WritesStorage message.currentTarget r state S' →
      -- Computing the count reads the tail and the head.
      AddsKeys message.currentTarget [3, 2] state S' →
      -- The new state keeps the contract storage, the rest, and from Hegotá the pending codes.
      (.hegota ≤ fork → S'.pendingCode = state.pendingCode) → gas ≤ g' + 5000 →
      -- The loop starts with no record written, on at most 5,000 gas less.
      Spec fork (At VALIDATOR_CODE message 0x193 [BitVec.ofNat 256 0,
        BitVec.ofNat 256 (numDequeued 1024 r), r 2, r 3] .empty g' S' ss' returnData) Q) :
    -- Then the code from byte 0 ends in `Q`.
    Spec fork (At VALIDATOR_CODE message 0 [] .empty gas state substate returnData) Q := by
  validator_step
  validator_step
  validator_step
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  validator_step
  validator_step
  validator_step
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g₁ ss₁ hg₁ _ => ?_
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g₂ ss₂ hg₂ _ => ?_
  simp only [storageOf_recordStorageRead, hr]
  have hsubv : sub (r 3#256) (r 2#256) = BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat) := by
    show sub (r 3) (r 2) = _
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (r 2).isLt
    have := (r 3).isLt
    rw [Nat.mod_eq_of_lt (by omega : (r 3).toNat - (r 2).toNat < 2 ^ 256)]
    rw [show 2 ^ 256 - (r 2).toNat + (r 3).toNat =
      ((r 3).toNat - (r 2).toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  validator_step
  validator_step
  validator_step
  rw [hsubv]
  validator_step
  validator_step
  validator_step
  validator_step
  have hw : WritesStorage message.currentTarget r state
      ((state.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)).recordStorageRead
        message.currentTarget (U256.toBeBytes 2#256)) := by
    rw [← hr]
    exact WritesStorage.trans
      (WritesStorage.recordStorageRead message.currentTarget state message.currentTarget
        (U256.toBeBytes 3#256))
      (WritesStorage.recordStorageRead message.currentTarget _ message.currentTarget
        (U256.toBeBytes 2#256))
  have hd256 : (r 3).toNat - (r 2).toNat < 2 ^ 256 := by have := (r 3).isLt; omega
  by_cases hd' : (r 3).toNat - (r 2).toNat < 1024
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) ≠ 0 := by
      have hlt : (1024#256).toNat >
          (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256]
        omega
      rw [greaterThan, ite_eq_left hlt]
      decide
    have hn : numDequeued 1024 r = (r 3).toNat - (r 2).toNat :=
      Nat.min_eq_left (by omega)
    evm_step [validatorCode_eq_ofNat, validatorCodeNumber_eq, hz]
    validator_step
    validator_step
    rw [← hn]
    exact next _ ss₂ _ hw ((AddsKeys.read _ 3 state).trans (AddsKeys.read _ 2 _))
      (fun _ => rfl) (by omega)
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) = 0 := by
      rw [greaterThan, ite_eq_right_iff]
      intro h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256] at h
      omega
    have hn : numDequeued 1024 r = 1024 := Nat.min_eq_right (by omega)
    evm_step [validatorCode_eq_ofNat, validatorCodeNumber_eq, hz]
    validator_step
    validator_step
    validator_step
    validator_step
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 1024 r),
      r 2, r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact next _ ss₂ _ hw ((AddsKeys.read _ 3 state).trans (AddsKeys.read _ 2 _))
      (fun _ => rfl) (by omega)

/-- At the loop head at byte 0x161, with the counter at `c`, the loop leaves at 0x1a2. -/
private theorem builder_loop_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At BUILDER_CODE message 0x1a2
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At BUILDER_CODE message 0x161 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail]
      M g S ss returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  exact next _ (by omega)

/-- From byte 0, a system call reaches the builder loop head at byte 0x161. -/
private theorem builder_start {gas : Nat} {state : TransactionState} {substate : Substate}
    {r : U256 → U256}
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, and the caller is the system address.
    (hfork : .shapella ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame is not pure.
    (hpure : message.txEnv.pure = false)
    -- The storage of the contract is `r`, and the head of the queue is not past the tail.
    (hr : storageOf state message.currentTarget = r) (hq : (r 2).toNat ≤ (r 3).toNat)
    -- The frame has at least 5,000 gas.
    (hgas : 5000 ≤ gas)
    -- From the loop head at 0x161, with 0, the count, the head and the tail, the code ends in `Q`.
    (next : ∀ S' ss' g', WritesStorage message.currentTarget r state S' →
      -- Computing the count reads the tail and the head.
      AddsKeys message.currentTarget [3, 2] state S' →
      -- The new state keeps the contract storage, the rest, and from Hegotá the pending codes.
      (.hegota ≤ fork → S'.pendingCode = state.pendingCode) → gas ≤ g' + 5000 →
      -- The loop starts with no record written, on at most 5,000 gas less.
      Spec fork (At BUILDER_CODE message 0x161 [BitVec.ofNat 256 0,
        BitVec.ofNat 256 (numDequeued 1024 r), r 2, r 3] .empty g' S' ss' returnData) Q) :
    -- Then the code from byte 0 ends in `Q`.
    Spec fork (At BUILDER_CODE message 0 [] .empty gas state substate returnData) Q := by
  builder_step
  builder_step
  builder_step
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  builder_step
  builder_step
  builder_step
  builder_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) (by omega) hpure fun g₁ ss₁ hg₁ _ => ?_
  builder_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) (by omega) hpure fun g₂ ss₂ hg₂ _ => ?_
  simp only [storageOf_recordStorageRead, hr]
  have hsubv : sub (r 3#256) (r 2#256) = BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat) := by
    show sub (r 3) (r 2) = _
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (r 2).isLt
    have := (r 3).isLt
    rw [Nat.mod_eq_of_lt (by omega : (r 3).toNat - (r 2).toNat < 2 ^ 256)]
    rw [show 2 ^ 256 - (r 2).toNat + (r 3).toNat =
      ((r 3).toNat - (r 2).toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  builder_step
  builder_step
  builder_step
  rw [hsubv]
  builder_step
  builder_step
  builder_step
  builder_step
  have hw : WritesStorage message.currentTarget r state
      ((state.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)).recordStorageRead
        message.currentTarget (U256.toBeBytes 2#256)) := by
    rw [← hr]
    exact WritesStorage.trans
      (WritesStorage.recordStorageRead message.currentTarget state message.currentTarget
        (U256.toBeBytes 3#256))
      (WritesStorage.recordStorageRead message.currentTarget _ message.currentTarget
        (U256.toBeBytes 2#256))
  have hd256 : (r 3).toNat - (r 2).toNat < 2 ^ 256 := by have := (r 3).isLt; omega
  by_cases hd' : (r 3).toNat - (r 2).toNat < 1024
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) ≠ 0 := by
      have hlt : (1024#256).toNat >
          (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256]
        omega
      rw [greaterThan, ite_eq_left hlt]
      decide
    have hn : numDequeued 1024 r = (r 3).toNat - (r 2).toNat :=
      Nat.min_eq_left (by omega)
    evm_step [builderCode_eq_ofNat, builderCodeNumber_eq, hz]
    builder_step
    builder_step
    rw [← hn]
    exact next _ ss₂ _ hw ((AddsKeys.read _ 3 state).trans (AddsKeys.read _ 2 _))
      (fun _ => rfl) (by omega)
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) = 0 := by
      rw [greaterThan, ite_eq_right_iff]
      intro h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256] at h
      omega
    have hn : numDequeued 1024 r = 1024 := Nat.min_eq_right (by omega)
    evm_step [builderCode_eq_ofNat, builderCodeNumber_eq, hz]
    builder_step
    builder_step
    builder_step
    builder_step
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 1024 r),
      r 2, r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact next _ ss₂ _ hw ((AddsKeys.read _ 3 state).trans (AddsKeys.read _ 2 _))
      (fun _ => rfl) (by omega)

/-- The validator code holds the move of the head at byte 0x1e4. -/
private theorem dequeueHeadCode_validator : DequeueHeadCode VALIDATOR_CODE 0x1e4 := by
  rw [validatorCode_eq_ofNat]
  exact {
    size_le := by simp [NatCode.size_ofNat]
    end_lt := by decide
    byte := DequeueHeadCode.byte_ofNat (by decide +kernel)
    push11 := by evm_code [validatorCodeNumber_eq]
    push22 := by evm_code [validatorCodeNumber_eq]
    push26 := by evm_code [validatorCodeNumber_eq]
    push6 := by evm_code [validatorCodeNumber_eq]
    push14 := by evm_code [validatorCodeNumber_eq]
    dest18 := by evm_dest [validatorCodeNumber_eq]
    dest29 := by evm_dest [validatorCodeNumber_eq] }

/-- From byte 0x22e of the validator code, the call stores slot 0 and returns the records. -/
private theorem validator_end {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {v : U256}
    -- The fork is Shapella or later, and the frame may change the state.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- At most 1,024 records of 150 bytes each are in memory.
    (hc : c ≤ 1024) (hMs : 150 * c ≤ M.size)
    -- The frame has at least 50,000 gas, scaled from Glamsterdam.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- From byte 0x22e, the code stores `v` in slot 0 and returns the records.
    Spec fork (At VALIDATOR_CODE message 0x22e [v, BitVec.ofNat 256 c] M g S ss returnData)
      fun evm => Returned message.currentTarget M (150 * c)
        (setSlot (storageOf S message.currentTarget) 0 v) S evm ∧
        -- The implicit read counts even if the inhibitor stays at zero.
        AddsKeys message.currentTarget [0] S evm.state := by
  have hscale := one_le_storageGasScale fork
  validator_step
  validator_step
  refine sstore_then_accesses (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) hstatic hacc (by omega)
    fun S₁ hw₁ keys hp₁ hacc₁ g₁ ss₁ hg₁ _ => ?_
  validator_step
  validator_step
  validator_step
  have hmul : (mul (BitVec.ofNat 256 150) (BitVec.ofNat 256 c)).toNat = 150 * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega : 150 < 2 ^ 256)]
    exact Nat.mod_eq_of_lt (by omega)
  have hle : extendMemory M.size [((0 : U256), mul (BitVec.ofNat 256 150) (BitVec.ofNat 256 c))]
      = ⟨0, 0⟩ := extendMemory_of_le (by rw [hmul]; simpa using hMs)
  refine Spec.consequence («return» (by validator_code)
    (by validator_code) (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨⟨by simpa using herr, ?_, ?_, fun _ => by rw [hst, hp₁]⟩, by rw [hst]; exact keys⟩
  · rw [hout, hle]
    dsimp only
    rw [memoryExtend_zero, hmul]
    rfl
  · rw [hst]
    exact hw₁

/-- From byte 0x1e4 of the validator code, the call moves the head, sets slot 0 and returns. -/
private theorem validator_tail {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- The fork is Shapella or later, and the frame may change the state.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the contract is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The `c` records taken from the head do not pass the tail, and `c` is at most 1,024.
    (hle : (r 2).toNat + c ≤ (r 3).toNat) (hc : c ≤ 1024)
    -- The input has fewer than `2^256` bytes.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The 150-byte records of the `c` requests are in memory.
    (hMs : 150 * c ≤ M.size)
    -- The frame has at least 110,000 gas, scaled from Glamsterdam.
    (hg : 110000 * storageGasScale fork ≤ g) :
    -- From byte 0x1e4, the code moves the head, sets slot 0 and returns the records.
    Spec fork (At VALIDATOR_CODE message 0x1e4 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3]
      M g S ss returnData)
      fun evm => Returned message.currentTarget M (150 * c)
        (setSlot (afterHead r c) 0
          (if message.calldata.size = 0 then 0 else EXCESS_INHIBITOR)) S evm ∧
        -- The call writes the head, the tail on reset, and the inhibitor.
        AddsKeys message.currentTarget
          ((if (r 2).toNat + c = (r 3).toNat then [2, 3] else [2]) ++ [0]) S evm.state := by
  have hscale := one_le_storageGasScale fork
  refine dequeueHeadCode_validator.move_then_accesses hfork hstatic hacc hr hle (by omega)
    fun S' g' ss' hw moved hp hacc' hg' _ => ?_
  have eF : storageOf S' message.currentTarget = afterHead r c := funext hw.1
  show Spec fork (At VALIDATOR_CODE message 0x201 _ _ _ _ _ _) _
  validator_step
  validator_step
  validator_step
  by_cases h0 : message.calldata.size = 0
  · have hz : BitVec.ofNat 256 message.calldata.size = 0 := by rw [h0]; rfl
    validator_step
    validator_step
    validator_step
    validator_step
    refine Spec.consequence (validator_end hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨⟨h1, h2, h3, h4⟩, last⟩
    refine ⟨⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩, moved.trans last⟩
    rw [eF] at h3
    rw [ite_eq_left h0]
    exact WritesStorage.trans hw h3
  · have hnz : BitVec.ofNat 256 message.calldata.size ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at this
      exact h0 this
    validator_step
    validator_step
    validator_step
    refine Spec.consequence (validator_end hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨⟨h1, h2, h3, h4⟩, last⟩
    refine ⟨⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩, moved.trans last⟩
    rw [eF] at h3
    rw [ite_eq_right h0]
    exact WritesStorage.trans hw h3

/-- The builder code holds the move of the head at byte 0x1a2. -/
private theorem dequeueHeadCode_builder : DequeueHeadCode BUILDER_CODE 0x1a2 := by
  rw [builderCode_eq_ofNat]
  exact {
    size_le := by simp [NatCode.size_ofNat]
    end_lt := by decide
    byte := DequeueHeadCode.byte_ofNat (by decide +kernel)
    push11 := by evm_code [builderCodeNumber_eq]
    push22 := by evm_code [builderCodeNumber_eq]
    push26 := by evm_code [builderCodeNumber_eq]
    push6 := by evm_code [builderCodeNumber_eq]
    push14 := by evm_code [builderCodeNumber_eq]
    dest18 := by evm_dest [builderCodeNumber_eq]
    dest29 := by evm_dest [builderCodeNumber_eq] }

/-- From byte 0x1ec of the builder code, the call stores slot 0 and returns the records. -/
private theorem builder_end {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {v : U256}
    -- The fork is Shapella or later, and the frame may change the state.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- At most 1,024 records of 108 bytes each are in memory.
    (hc : c ≤ 1024) (hMs : 108 * c ≤ M.size)
    -- The frame has at least 50,000 gas, scaled from Glamsterdam.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- From byte 0x1ec, the code stores `v` in slot 0 and returns the records.
    Spec fork (At BUILDER_CODE message 0x1ec [v, BitVec.ofNat 256 c] M g S ss returnData)
      fun evm => Returned message.currentTarget M (108 * c)
        (setSlot (storageOf S message.currentTarget) 0 v) S evm ∧
        -- The implicit read counts even if the inhibitor stays at zero.
        AddsKeys message.currentTarget [0] S evm.state := by
  have hscale := one_le_storageGasScale fork
  builder_step
  builder_step
  refine sstore_then_accesses (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) hstatic hacc (by omega)
    fun S₁ hw₁ keys hp₁ hacc₁ g₁ ss₁ hg₁ _ => ?_
  builder_step
  builder_step
  builder_step
  have hmul : (mul (BitVec.ofNat 256 108) (BitVec.ofNat 256 c)).toNat = 108 * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega : 108 < 2 ^ 256)]
    exact Nat.mod_eq_of_lt (by omega)
  have hle : extendMemory M.size [((0 : U256), mul (BitVec.ofNat 256 108) (BitVec.ofNat 256 c))]
      = ⟨0, 0⟩ := extendMemory_of_le (by rw [hmul]; simpa using hMs)
  refine Spec.consequence («return» (by builder_code)
    (by builder_code) (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨⟨by simpa using herr, ?_, ?_, fun _ => by rw [hst, hp₁]⟩, by rw [hst]; exact keys⟩
  · rw [hout, hle]
    dsimp only
    rw [memoryExtend_zero, hmul]
    rfl
  · rw [hst]
    exact hw₁

/-- From byte 0x1a2 of the builder code, the call moves the head, sets slot 0 and returns. -/
private theorem builder_tail {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- The fork is Shapella or later, and the frame may change the state.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the contract is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The `c` records taken from the head do not pass the tail, and `c` is at most 1,024.
    (hle : (r 2).toNat + c ≤ (r 3).toNat) (hc : c ≤ 1024)
    -- The input has fewer than `2^256` bytes.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The 108-byte records of the `c` requests are in memory.
    (hMs : 108 * c ≤ M.size)
    -- The frame has at least 110,000 gas, scaled from Glamsterdam.
    (hg : 110000 * storageGasScale fork ≤ g) :
    -- From byte 0x1a2, the code moves the head, sets slot 0 and returns the records.
    Spec fork (At BUILDER_CODE message 0x1a2 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3]
      M g S ss returnData)
      fun evm => Returned message.currentTarget M (108 * c)
        (setSlot (afterHead r c) 0
          (if message.calldata.size = 0 then 0 else EXCESS_INHIBITOR)) S evm ∧
        -- The call writes the head, the tail on reset, and the inhibitor.
        AddsKeys message.currentTarget
          ((if (r 2).toNat + c = (r 3).toNat then [2, 3] else [2]) ++ [0]) S evm.state := by
  have hscale := one_le_storageGasScale fork
  refine dequeueHeadCode_builder.move_then_accesses hfork hstatic hacc hr hle (by omega)
    fun S' g' ss' hw moved hp hacc' hg' _ => ?_
  have eF : storageOf S' message.currentTarget = afterHead r c := funext hw.1
  show Spec fork (At BUILDER_CODE message 0x1bf _ _ _ _ _ _) _
  builder_step
  builder_step
  builder_step
  by_cases h0 : message.calldata.size = 0
  · have hz : BitVec.ofNat 256 message.calldata.size = 0 := by rw [h0]; rfl
    builder_step
    builder_step
    builder_step
    builder_step
    refine Spec.consequence (builder_end hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨⟨h1, h2, h3, h4⟩, last⟩
    refine ⟨⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩, moved.trans last⟩
    rw [eF] at h3
    rw [ite_eq_left h0]
    exact WritesStorage.trans hw h3
  · have hnz : BitVec.ofNat 256 message.calldata.size ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at this
      exact h0 this
    builder_step
    builder_step
    builder_step
    refine Spec.consequence (builder_end hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨⟨h1, h2, h3, h4⟩, last⟩
    refine ⟨⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩, moved.trans last⟩
    rw [eF] at h3
    rw [ite_eq_right h0]
    exact WritesStorage.trans hw h3

/-! ## Memory -/

/-- Growing word-aligned memory by at most six words up to 160,000 bytes costs at most 147 gas. -/
private theorem extendMemory_cost_le_of_growth {size : Nat} {start : U256} (hmod : size % 32 = 0)
    (hgrow : start.toNat + 32 ≤ size + 192) (hend : start.toNat + 32 ≤ 160000) :
    (extendMemory size [(start, 32)]).cost ≤ 147 := by
  by_cases h : size < start.toNat + (32 : U256).toNat
  · rw [extendMemory_of_lt hmod (by decide) h]
    have h32 : (32 : U256).toNat = 32 := rfl
    rw [h32] at h ⊢
    show memoryGasCost (ceil32 (start.toNat + 32)) - memoryGasCost size ≤ 147
    rw [memoryGasCost_ceil32, memoryGasCost_eq, memoryGasCost_eq, wordCount_eq, wordCount_eq]
    have h1 : (start.toNat + 32 + 31) / 32 ≤ size / 32 + 6 := by omega
    have h2 : (start.toNat + 32 + 31) / 32 ≤ 5000 := by omega
    have h0 : (size + 31) / 32 = size / 32 := by omega
    rw [h0]
    generalize (start.toNat + 32 + 31) / 32 = v at h1 h2 ⊢
    generalize size / 32 = w at h1 h2 ⊢
    have hsq : v * v ≤ w * w + 12 * w + 36 := by
      have := Nat.mul_le_mul h1 h1
      have e : (w + 6) * (w + 6) = w * w + 12 * w + 36 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    generalize v * v = V at hsq ⊢
    generalize w * w = W at hsq ⊢
    omega
  · rw [extendMemory_of_le (by omega)]
    decide

/-- MSTORE of a word that grows memory by at most six words, to at most 160,000 bytes. -/
private theorem mstore_grow_words {code : ByteArray} {pc t : Nat} {start value : U256}
    {rest : List U256} {M : ByteArray} {gas : Nat} {S : TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    -- The byte at `pc` is MSTORE, and memory has whole words.
    (hlt : pc < code.size) (hbyte : code[pc] = 0x52) (hmod : M.size % 32 = 0)
    -- The word goes at `t`, at most six words past memory and by byte 160,000.
    (ht : start.toNat = t) (hgrow : t + 32 ≤ M.size + 192) (hend : t + 32 ≤ 160000)
    -- The frame has at least 150 gas.
    (hgas : 150 ≤ gas)
    -- Take memory `M'`: `M` grown by `e` bytes, with the word written at `t`.
    (next : ∀ M' e g', M' = memoryWrite (memoryExtend M e) t (wordBytes value) →
      -- The grown memory holds the word; `M'` ends at the word rounded up to a word, or at `M`.
      t + 32 ≤ M.size + e → M'.size = max M.size (ceil32 (t + 32)) → M'.size % 32 = 0 →
      -- The step spent at most 150 gas, and from `pc + 1` the code ends in `Q`.
      gas ≤ g' + 150 →
      Spec fork (At code message (pc + 1) rest M' g' S ss returnData) Q) :
    -- Then the code from `pc` ends in `Q`.
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have hcost := extendMemory_cost_le_of_growth (size := M.size) hmod (ht ▸ hgrow) (ht ▸ hend)
  refine Triple.seq (mstore hlt hbyte (by omega)) ?_
  have hsz := size_memoryExtend_extendMemory (memory := M) (start := start) (length := 32) hmod
    (by decide)
  rw [size_memoryExtend] at hsz
  have hc := ceil32_mod (start.toNat + (32 : U256).toNat)
  have hl := le_ceil32 (start.toNat + (32 : U256).toNat)
  have h32 : (32 : U256).toNat = 32 := rfl
  rw [ht]
  rw [h32, ht] at hsz hc hl
  have hfit : t + 32 ≤ M.size + (extendMemory M.size [(start, 32)]).expandBy := by
    rw [hsz]
    omega
  have hs := size_memoryWrite
    (memory := memoryExtend M (extendMemory M.size [(start, 32)]).expandBy) (start := t)
    (value := wordBytes value) (by rw [size_memoryExtend, size_wordBytes]; exact hfit)
  rw [size_memoryExtend] at hs
  refine next _ _ _ rfl hfit (by rw [hs, hsz]) ?_ (by omega)
  rw [hs, hsz]
  omega

/-- Growth then a write before a range keeps the bytes of the range. -/
private theorem holds_extend_write_before {M bytes value : ByteArray} {s t e : Nat}
    (h : Holds M s bytes)
    (hfit : t + value.size ≤ M.size + e) (hd : t + value.size ≤ s) :
    Holds (memoryWrite (memoryExtend M e) t value) s bytes :=
  (h.memoryExtend e).memoryWrite_of_disjoint (by rw [size_memoryExtend]; exact hfit) (.inr hd)

/-- The six writes of a validator record, after the bytes `pre` from offset 0. -/
private theorem holds_validatorRecord
    {M M₁ M₂ M₃ M₄ M₅ M₆ pre : ByteArray} {off e₁ e₂ e₃ e₄ e₅ e₆ : Nat}
    {v₀ v₁ v₂ v₃ v₄ : U256}
    -- Memory holds `pre` from offset 0, and `pre` has `off` bytes.
    (hpre : Holds M 0 pre) (hoff : pre.size = off)
    -- The first write puts the first slot, shifted left by 12 bytes, at `off`: the caller leads.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- The second write puts the first slot at `off + 148`, so its top 2 bytes end the record.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 148) (wordBytes v₀))
    -- The third write puts the second slot at `off + 20`.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 20) (wordBytes v₁))
    -- The fourth write puts the third slot at `off + 52`.
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 52) (wordBytes v₂))
    -- The fifth write puts the fourth slot at `off + 84`.
    (hM₅ : M₅ = memoryWrite (memoryExtend M₄ e₅) (off + 84) (wordBytes v₃))
    -- The sixth write puts the fifth slot at `off + 116`.
    (hM₆ : M₆ = memoryWrite (memoryExtend M₅ e₆) (off + 116) (wordBytes v₄))
    -- The first two writes fit in the memory after their growth.
    (h₁ : off + 32 ≤ M.size + e₁) (h₂ : off + 148 + 32 ≤ M₁.size + e₂)
    -- So do the third and the fourth.
    (h₃ : off + 20 + 32 ≤ M₂.size + e₃) (h₄ : off + 52 + 32 ≤ M₃.size + e₄)
    -- So do the fifth and the sixth.
    (h₅ : off + 84 + 32 ≤ M₄.size + e₅) (h₆ : off + 116 + 32 ≤ M₅.size + e₆) :
    -- Memory then holds `pre`, then the record.
    Holds M₆ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      wordBytes v₃ ++ wordBytes v₄ ++ (wordBytes v₀).extract 0 2)) := by
  have s := size_wordBytes
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; exact h₁
  have w₂ : off + 148 + (wordBytes v₀).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 20 + (wordBytes v₁).size ≤ M₂.size + e₃ := by rw [s]; omega
  have w₄ : off + 52 + (wordBytes v₂).size ≤ M₃.size + e₄ := by rw [s]; omega
  have w₅ : off + 84 + (wordBytes v₃).size ≤ M₄.size + e₅ := by rw [s]; omega
  have w₆ : off + 116 + (wordBytes v₄).size ≤ M₅.size + e₆ := by rw [s]; omega
  have hA₁ : Holds M₁ off ((wordBytes v₀).extract 12 32) := by
    have hw := hM₁ ▸ holds_extend_write w₁
    have hfit : off + ((wordBytes v₀).extract 12 32).size ≤ M₁.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_wordBytes_shl v₀ (by omega),
      EthLib.Base.byteAtOrZero_extract, s, ite_eq_left (by omega)]
  have hsA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  have hT₂ : Holds M₂ (off + 148) ((wordBytes v₀).extract 0 2) := by
    have hw := hM₂ ▸ holds_extend_write w₂
    have hfit : off + 148 + ((wordBytes v₀).extract 0 2).size ≤ M₂.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), EthLib.Base.byteAtOrZero_extract, s,
      ite_eq_left (by omega), Nat.zero_add]
  have hT₆ : Holds M₆ (off + 148) ((wordBytes v₀).extract 0 2) :=
    hM₆ ▸ holds_extend_write_before (hM₅ ▸ holds_extend_write_before
      (hM₄ ▸ holds_extend_write_before
      (hM₃ ▸ holds_extend_write_before hT₂ w₃ (by rw [s]; omega)) w₄ (by rw [s]; omega)) w₅
      (by rw [s]; omega)) w₆ (by rw [s]; omega)
  have hA₆ : Holds M₆ off ((wordBytes v₀).extract 12 32) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write (hM₄ ▸ Holds.extend_write
      (hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write hA₁ w₂ (by omega)) w₃ (by omega)) w₄
      (by omega)) w₅ (by omega)) w₆ (by omega)
  have hB₆ : Holds M₆ (off + 20) (wordBytes v₁) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write (hM₄ ▸ Holds.extend_write
      (hM₃ ▸ holds_extend_write w₃) w₄ (by rw [s]; omega)) w₅ (by rw [s]; omega)) w₆
      (by rw [s]; omega)
  have hC₆ : Holds M₆ (off + 52) (wordBytes v₂) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write (hM₄ ▸ holds_extend_write w₄) w₅
      (by rw [s]; omega)) w₆ (by rw [s]; omega)
  have hD₆ : Holds M₆ (off + 84) (wordBytes v₃) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ holds_extend_write w₅) w₆ (by rw [s]; omega)
  have hE₆ : Holds M₆ (off + 116) (wordBytes v₄) := hM₆ ▸ holds_extend_write w₆
  have hP₆ : Holds M₆ 0 pre := hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write
    (hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write
      (hM₁ ▸ Holds.extend_write hpre w₁ (by omega)) w₂ (by omega)) w₃ (by omega)) w₄ (by omega))
    w₅ (by omega)) w₆ (by omega)
  have hR := ((((Holds.append hA₆ (by rw [hsA]; exact hB₆)).append
    (by rw [ByteArray.size_append, hsA, s]; exact hC₆)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, hsA, s]; exact hD₆)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, hsA, s];
        exact hE₆)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
          ByteArray.size_append, hsA, s]; exact hT₆)
  exact Holds.append hP₆ (by rw [Nat.zero_add, hoff]; exact hR)

/-- `max A (ceil32 x)` is at least `A` and at most any bound `B` of `A` and `x + 31`. -/
private theorem size_max_ceil32_between {n A x B : Nat} (h : n = max A (ceil32 x))
    (hA : A ≤ B) (hx : x + 31 ≤ B) :
    A ≤ n ∧ n ≤ B := by
  have hc := ceil32_le (value := x) (bound := 32 * ((x + 31) / 32)) (by omega) (by omega)
  rcases Nat.le_total A (ceil32 x) with h' | h'
  · rw [Nat.max_eq_right h'] at h
    omega
  · rw [Nat.max_eq_left h'] at h
    omega

/-- From byte 0x1b5 of the validator code, four words are written and the loop advances. -/
private theorem validator_body_rest {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {off sl tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, the frame is not pure, and `k` is below 1,024.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false) (hk : k < 1024)
    -- The storage is `read`, and the record goes at `150 * k`.
    (hread : storageOf S message.currentTarget = read) (hoff : off.toNat = 150 * k)
    -- Memory has whole words, and ends between that record and 211 bytes past its start.
    (hMs : M.size % 32 = 0) (hlo : 150 * k ≤ M.size) (hhi : M.size ≤ 150 * k + 211)
    -- The frame has at least 9,100 gas.
    (hg : 9100 ≤ g)
    -- After the four writes of the next slots, the code goes on from the loop head.
    (next : ∀ M₃ M₄ M₅ M₆ e₃ e₄ e₅ e₆ S' g' ss',
      -- The writes put the four slots at `20`, `52`, `84` and `116` bytes into the record.
      M₃ = memoryWrite (memoryExtend M e₃) (150 * k + 20) (wordBytes (read (add 1#256 sl))) →
      M₄ = memoryWrite (memoryExtend M₃ e₄) (150 * k + 52) (wordBytes (read (add 2#256 sl))) →
      M₅ = memoryWrite (memoryExtend M₄ e₅) (150 * k + 84) (wordBytes (read (add 3#256 sl))) →
      M₆ = memoryWrite (memoryExtend M₅ e₆) (150 * k + 116) (wordBytes (read (add 4#256 sl))) →
      -- Each write fits in the memory after its growth.
      150 * k + 20 + 32 ≤ M.size + e₃ → 150 * k + 52 + 32 ≤ M₃.size + e₄ →
      150 * k + 84 + 32 ≤ M₄.size + e₅ → 150 * k + 116 + 32 ≤ M₅.size + e₆ →
      -- Memory keeps whole words, grows, and ends at most 211 bytes past the record.
      M₆.size % 32 = 0 → M.size ≤ M₆.size → M₆.size ≤ 150 * k + 211 →
      -- The new state keeps the contract storage, the rest, and from Hegotá the pending codes.
      WritesStorage message.currentTarget read S S' →
      -- The four remaining loads read consecutive slots after the first.
      AddsKeys message.currentTarget
        [add 1#256 sl, add 2#256 sl, add 3#256 sl, add 4#256 sl] S S' →
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The writes spent at most 9,100 gas, and from the loop head the code ends in `Q`.
      g ≤ g' + 9100 →
      Spec fork (At VALIDATOR_CODE message 0x193
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M₆ g' S' ss' returnData) Q) :
    -- Then the code from byte 0x1b5 ends in `Q`.
    Spec fork (At VALIDATOR_CODE message 0x1b5 [off, sl, BitVec.ofNat 256 k, BitVec.ofNat 256 c,
      read 2, tail] M g S ss returnData) Q := by
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g2 ss2 hg2 _ => ?_
  simp only [hread]
  validator_step
  have h20 : (add 20#256 off).toNat = 150 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  generalize add 20#256 off = o20 at h20 ⊢
  refine mstore_grow_words (by validator_code) (by validator_code)
    hMs h20 (by omega) (by omega) (by omega) fun M3 e3 gm3 hM3 hf3 hs3 hm3 hgm3 => ?_
  have hb3 := size_max_ceil32_between (B := 150 * k + 211) hs3 (by omega) (by omega)
  have G3 : g ≤ gm3 + 2268 := by omega
  clear hg2 hgm3
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g4 ss4 hg4 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  validator_step
  have h52 : (add 32#256 o20).toNat = 150 * k + 52 :=
    toNat_add_ofNat_of_lt h20 (by omega)
  generalize add 32#256 o20 = o52 at h52 ⊢
  refine mstore_grow_words (by validator_code) (by validator_code)
    hm3 h52 (by omega) (by omega) (by omega) fun M4 e4 gm4 hM4 hf4 hs4 hm4 hgm4 => ?_
  have hb4 := size_max_ceil32_between (B := 150 * k + 211) hs4 (by omega) (by omega)
  have G4 : g ≤ gm4 + 4536 := by omega
  clear hg4 hgm4 G3
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g6 ss6 hg6 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  validator_step
  have h84 : (add 32#256 o52).toNat = 150 * k + 84 :=
    toNat_add_ofNat_of_lt h52 (by omega)
  generalize add 32#256 o52 = o84 at h84 ⊢
  refine mstore_grow_words (by validator_code) (by validator_code)
    hm4 h84 (by omega) (by omega) (by omega) fun M5 e5 gm5 hM5 hf5 hs5 hm5 hgm5 => ?_
  have hb5 := size_max_ceil32_between (B := 150 * k + 211) hs5 (by omega) (by omega)
  have G5 : g ≤ gm5 + 6804 := by omega
  clear hg6 hgm5 G4
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g8 ss8 hg8 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  validator_step
  have h116 : (add 32#256 o84).toNat = 150 * k + 116 :=
    toNat_add_ofNat_of_lt h84 (by omega)
  generalize add 32#256 o84 = o116 at h116 ⊢
  refine mstore_grow_words (by validator_code) (by validator_code)
    hm5 h116 (by omega) (by omega) (by omega) fun M6 e6 gm6 hM6 hf6 hs6 hm6 hgm6 => ?_
  have hb6 := size_max_ceil32_between (B := 150 * k + 211) hs6 (by omega) (by omega)
  have G6 : g ≤ gm6 + 9072 := by omega
  clear hg8 hgm6 G5
  validator_step
  validator_step
  validator_step
  validator_step
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M3 M4 M5 M6 e3 e4 e5 e6 _ _ _ hM3 hM4 hM5 hM6 hf3 hf4 hf5 hf6 hm6 (by omega) (by omega)
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩
      ((((AddsKeys.read _ (add 1#256 sl) S).trans (AddsKeys.read _ (add 2#256 sl) _)).trans
        (AddsKeys.read _ (add 3#256 sl) _)).trans (AddsKeys.read _ (add 4#256 sl) _))
      (fun _ => rfl) (by omega))

/-- From the loop head at byte 0x193, one run writes the record `k` places after the head. -/
private theorem validator_body {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, and the frame is not pure.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false)
    -- The run is the `k`-th of `c`, and `c` is at most 1,024.
    (hk : k < c) (hc : c ≤ 1024)
    -- The storage of the contract is `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the first `k` records, in whole words.
    (hM : Holds M 0 (taken validatorRecord read k)) (hMs : M.size % 32 = 0)
    -- Memory ends at most 192 bytes past those records, and the frame has at least 12,000 gas.
    (hMb : M.size ≤ 150 * k + 192) (hg : 12000 ≤ g)
    -- From the loop head with `k + 1`, with one more record in memory, the code ends in `Q`.
    (next : ∀ M' S' g' ss',
      Holds M' 0 (taken validatorRecord read (k + 1)) → M'.size % 32 = 0 →
      -- Memory still ends at most 192 bytes past the records.
      M'.size ≤ 150 * (k + 1) + 192 →
      -- The new state keeps the contract storage, the rest, and from Hegotá the pending codes.
      WritesStorage message.currentTarget read S S' →
      -- The loop reads just the 5 consecutive slots of this record.
      AddsKeys message.currentTarget ((List.range 5).map fun i =>
        add (BitVec.ofNat 256 i) (4 + 5 * (read 2 + BitVec.ofNat 256 k))) S S' →
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The run spent at most 12,000 gas.
      g ≤ g' + 12000 →
      Spec fork (At VALIDATOR_CODE message 0x193
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M' g' S' ss' returnData) Q) :
    -- Then the code from the loop head with `k` ends in `Q`.
    Spec fork (At VALIDATOR_CODE message 0x193
      [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M g S ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 150#256 (BitVec.ofNat 256 k)).toNat = 150 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 5#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 5 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  have hMk := hM.1
  rw [Nat.zero_add, size_taken size_validatorRecord] at hMk
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  rw [hsl]
  generalize hgo : mul 150#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 5 * (read 2 + BitVec.ofNat 256 k) = sl
  validator_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by validator_code)
    (by validator_code) (by omega) hpure fun g0 ss0 hg0 _ => ?_
  validator_step
  validator_step
  validator_step
  validator_step
  refine mstore_grow_words (by validator_code) (by validator_code)
    hMs hoff (by omega) (by omega) (by omega) fun M1 e1 gm1 hM1 hf1 hs1 hm1 hgm1 => ?_
  have hb1 := size_max_ceil32_between (B := 150 * k + 211) hs1 (by omega) (by omega)
  validator_step
  validator_step
  validator_step
  have h148 : (add 148#256 off).toNat = 150 * k + 148 := toNat_add_ofNat_of_lt hoff (by omega)
  refine mstore_grow_words (by validator_code) (by validator_code)
    hm1 h148 (by omega) (by omega) (by omega) fun M2 e2 gm2 hM2 hf2 hs2 hm2 hgm2 => ?_
  have hb2 := size_max_ceil32_between (B := 150 * k + 211) hs2 (by omega) (by omega)
  have hread₁ : storageOf (S.recordStorageRead message.currentTarget (U256.toBeBytes sl))
      message.currentTarget = read := by
    funext x
    simp [hread, storageOf_recordStorageRead]
  simp only [hread] at hM1 hM2
  refine validator_body_rest hfork hpure (by omega) hread₁ hoff hm2 (by omega) (by omega) (by omega)
    fun M3 M4 M5 M6 e3 e4 e5 e6 S' g' ss' hM3 hM4 hM5 hM6 hf3 hf4 hf5 hf6
      hm6 hl6 hu6 hw keys hp hg' => ?_
  have hR := holds_validatorRecord hM (size_taken size_validatorRecord read k)
    hM1 hM2 hM3 hM4 hM5 hM6
    hf1 hf2 hf3 hf4 hf5 hf6
  have e : validatorRecord read (read 2 + BitVec.ofNat 256 k) =
      (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ wordBytes (read (add 2#256 sl)) ++
      wordBytes (read (add 3#256 sl)) ++ wordBytes (read (add 4#256 sl)) ++
      (wordBytes (read sl)).extract 0 2 := by
    simp only [validatorRecord, hsl', add, BitVec.add_comm sl]
    rfl
  have hw₀ : WritesStorage message.currentTarget read S
      (S.recordStorageRead message.currentTarget (U256.toBeBytes sl)) :=
    ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  refine next M6 S' g' ss' ?_ hm6 (by omega) (WritesStorage.trans hw₀ hw) ?_
    (fun hf => hp hf) (by omega)
  · rw [taken_succ, e]
    exact hR
  · rw [hsl', show List.range 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.map_cons, List.map_nil, add, BitVec.zero_add]
    exact (AddsKeys.read _ sl S).trans keys

/-- The four writes of a builder record, after the bytes `pre` from offset 0. -/
private theorem holds_builderRecord
    {M M₁ M₂ M₃ M₄ pre : ByteArray} {off e₁ e₂ e₃ e₄ : Nat} {v₀ v₁ v₂ v₃ : U256}
    -- Memory holds `pre` from offset 0, and `pre` has `off` bytes.
    (hpre : Holds M 0 pre) (hoff : pre.size = off)
    -- The first write puts the caller, shifted left by 12 bytes, at `off`.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- The second write puts the second slot at `off + 20`.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 20) (wordBytes v₁))
    -- The third write puts the third slot at `off + 52`.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 52) (wordBytes v₂))
    -- The fourth write puts the fourth slot at `off + 84`.
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 84) (wordBytes v₃))
    -- The first two writes fit in the memory after their growth.
    (h₁ : off + 32 ≤ M.size + e₁) (h₂ : off + 20 + 32 ≤ M₁.size + e₂)
    -- So do the third and the fourth.
    (h₃ : off + 52 + 32 ≤ M₂.size + e₃) (h₄ : off + 84 + 32 ≤ M₃.size + e₄) :
    -- Memory then holds `pre`, then the record.
    Holds M₄ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      (wordBytes v₃).extract 0 24)) := by
  have s := size_wordBytes
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; exact h₁
  have w₂ : off + 20 + (wordBytes v₁).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 52 + (wordBytes v₂).size ≤ M₂.size + e₃ := by rw [s]; omega
  have w₄ : off + 84 + (wordBytes v₃).size ≤ M₃.size + e₄ := by rw [s]; omega
  have hA₁ : Holds M₁ off ((wordBytes v₀).extract 12 32) := by
    have hw := hM₁ ▸ holds_extend_write w₁
    have hfit : off + ((wordBytes v₀).extract 12 32).size ≤ M₁.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_wordBytes_shl v₀ (by omega),
      EthLib.Base.byteAtOrZero_extract, s, ite_eq_left (by omega)]
  have hsA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  have hA₄ : Holds M₄ off ((wordBytes v₀).extract 12 32) :=
    hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write hA₁ w₂
      (by omega)) w₃ (by omega)) w₄ (by omega)
  have hB₄ : Holds M₄ (off + 20) (wordBytes v₁) :=
    hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write (hM₂ ▸ holds_extend_write w₂) w₃
      (by rw [s]; omega)) w₄ (by rw [s]; omega)
  have hC₄ : Holds M₄ (off + 52) (wordBytes v₂) :=
    hM₄ ▸ Holds.extend_write (hM₃ ▸ holds_extend_write w₃) w₄ (by rw [s]; omega)
  have hD₄ : Holds M₄ (off + 84) ((wordBytes v₃).extract 0 24) := by
    have hw := hM₄ ▸ holds_extend_write w₄
    have hfit : off + 84 + ((wordBytes v₃).extract 0 24).size ≤ M₄.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), EthLib.Base.byteAtOrZero_extract, s,
      ite_eq_left (by omega), Nat.zero_add]
  have hP₄ : Holds M₄ 0 pre := hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write
    (hM₂ ▸ Holds.extend_write (hM₁ ▸ Holds.extend_write hpre w₁ (by omega)) w₂ (by omega)) w₃
    (by omega)) w₄ (by omega)
  have hR := ((Holds.append hA₄ (by rw [hsA]; exact hB₄)).append
    (by rw [ByteArray.size_append, hsA, s]; exact hC₄)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, hsA, s]; exact hD₄)
  exact Holds.append hP₄ (by rw [Nat.zero_add, hoff]; exact hR)

/-- From the loop head at byte 0x161, one run writes the record `k` places after the head. -/
private theorem builder_body {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later, and the frame is not pure.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false)
    -- The run is the `k`-th of `c`, and `c` is at most 1,024.
    (hk : k < c) (hc : c ≤ 1024)
    -- The storage of the contract is `read`.
    (hread : storageOf S message.currentTarget = read)
    -- Memory holds the first `k` records, in whole words.
    (hM : Holds M 0 (taken builderRecord read k)) (hMs : M.size % 32 = 0)
    -- Memory ends at most 192 bytes past those records, and the frame has at least 12,000 gas.
    (hMb : M.size ≤ 108 * k + 192) (hg : 12000 ≤ g)
    -- From the loop head with `k + 1`, with one more record in memory, the code ends in `Q`.
    (next : ∀ M' S' g' ss',
      Holds M' 0 (taken builderRecord read (k + 1)) → M'.size % 32 = 0 →
      -- Memory still ends at most 192 bytes past the records.
      M'.size ≤ 108 * (k + 1) + 192 →
      -- The new state keeps the contract storage, the rest, and from Hegotá the pending codes.
      WritesStorage message.currentTarget read S S' →
      -- The loop reads just the 4 consecutive slots of this record.
      AddsKeys message.currentTarget ((List.range 4).map fun i =>
        add (BitVec.ofNat 256 i) (4 + 4 * (read 2 + BitVec.ofNat 256 k))) S S' →
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      -- The run spent at most 12,000 gas.
      g ≤ g' + 12000 →
      Spec fork (At BUILDER_CODE message 0x161
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M' g' S' ss' returnData) Q) :
    -- Then the code from the loop head with `k` ends in `Q`.
    Spec fork (At BUILDER_CODE message 0x161 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M g S ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 108#256 (BitVec.ofNat 256 k)).toNat = 108 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 4#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 4 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  have hMk := hM.1
  rw [Nat.zero_add, size_taken size_builderRecord] at hMk
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  rw [hsl]
  generalize hgo : mul 108#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 4 * (read 2 + BitVec.ofNat 256 k) = sl
  builder_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) (by omega) hpure fun g0 ss0 hg0 _ => ?_
  builder_step
  builder_step
  builder_step
  refine mstore_grow_words (by builder_code) (by builder_code)
    hMs hoff (by omega) (by omega) (by omega) fun M1 e1 gm1 hM1 hf1 hs1 hm1 hgm1 => ?_
  have hb1 := size_max_ceil32_between (B := 108 * k + 192) hs1 (by omega) (by omega)
  have G1 : g ≤ gm1 + 2400 := by omega
  clear hg0 hgm1
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) (by omega) hpure fun g2 ss2 hg2 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  builder_step
  have h20 : (add 20#256 off).toNat = 108 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  generalize add 20#256 off = o20 at h20 ⊢
  refine mstore_grow_words (by builder_code) (by builder_code)
    hm1 h20 (by omega) (by omega) (by omega) fun M2 e2 gm2 hM2 hf2 hs2 hm2 hgm2 => ?_
  have hb2 := size_max_ceil32_between (B := 108 * k + 192) hs2 (by omega) (by omega)
  have G2 : g ≤ gm2 + 4700 := by omega
  clear hg2 hgm2 G1
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) (by omega) hpure fun g4 ss4 hg4 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  builder_step
  have h52 : (add 32#256 o20).toNat = 108 * k + 52 := toNat_add_ofNat_of_lt h20 (by omega)
  generalize add 32#256 o20 = o52 at h52 ⊢
  refine mstore_grow_words (by builder_code) (by builder_code)
    hm2 h52 (by omega) (by omega) (by omega) fun M3 e3 gm3 hM3 hf3 hs3 hm3 hgm3 => ?_
  have hb3 := size_max_ceil32_between (B := 108 * k + 192) hs3 (by omega) (by omega)
  have G3 : g ≤ gm3 + 7000 := by omega
  clear hg4 hgm3 G2
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by builder_code)
    (by builder_code) (by omega) hpure fun g6 ss6 hg6 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  builder_step
  have h84 : (add 32#256 o52).toNat = 108 * k + 84 := toNat_add_ofNat_of_lt h52 (by omega)
  generalize add 32#256 o52 = o84 at h84 ⊢
  refine mstore_grow_words (by builder_code) (by builder_code)
    hm3 h84 (by omega) (by omega) (by omega) fun M4 e4 gm4 hM4 hf4 hs4 hm4 hgm4 => ?_
  have hb4 := size_max_ceil32_between (B := 108 * k + 192) hs4 (by omega) (by omega)
  have G4 : g ≤ gm4 + 9300 := by omega
  clear hg6 hgm4 G3
  builder_step
  builder_step
  builder_step
  builder_step
  simp only [hread] at hM1 hM2 hM3 hM4
  have hR := holds_builderRecord hM (size_taken size_builderRecord read k)
    hM1 hM2 hM3 hM4 hf1 hf2 hf3 hf4
  have e : builderRecord read (read 2 + BitVec.ofNat 256 k) = (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ wordBytes (read (add 2#256 sl)) ++
      (wordBytes (read (add 3#256 sl))).extract 0 24 := by
    simp only [builderRecord, hsl', add, BitVec.add_comm sl]
    rfl
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M4 _ _ _ ?_ hm4 (by omega)
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ ?_ (fun _ => rfl) (by omega))
  · rw [taken_succ, e]
    exact hR
  · rw [hsl', show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, add, BitVec.zero_add]
    exact (((AddsKeys.read _ sl S).trans (AddsKeys.read _ (add 1#256 sl) _)).trans
      (AddsKeys.read _ (add 2#256 sl) _)).trans (AddsKeys.read _ (add 3#256 sl) _)

/-! ## The frames of the system call -/

/-- What the frame of a system call to the validator code ends with. -/
private theorem spec_validator_dequeue {gas : Nat} {state : TransactionState} {substate : Substate}
    -- The fork is Hegotá or later, and the caller is the system address.
    (hfork : .hegota ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state, and it is not pure.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The head of the queue is not past the tail.
    (hq : (storageOf state message.currentTarget 2).toNat ≤
      (storageOf state message.currentTarget 3).toNat)
    -- The input has fewer than `2^256` bytes, and the frame has at least 20,000,000 gas.
    (hdata : message.calldata.size < 2 ^ 256) (hgas : 20000000 ≤ gas) :
    -- From byte 0, the frame ends with no error.
    Spec fork (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty) fun evm =>
      evm.error = none ∧
      -- It returns the records of at most 1,024 requests from the head.
      evm.output = taken validatorRecord (storageOf state message.currentTarget)
        (numDequeued 1024 (storageOf state message.currentTarget)) ∧
      -- The contract holds the storage after the call, and the rest stays.
      WritesStorage message.currentTarget
        (afterSystemCall 1024 message.calldata (storageOf state message.currentTarget))
        state evm.state ∧
      -- The keys are the three metadata slots and the slots of the dequeued records.
      AddsKeys message.currentTarget (dequeueSlots 5 (storageOf state message.currentTarget))
        state evm.state ∧
      -- From Hegotá, it keeps the pending code hashes.
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) := by
  have hsh : Fork.shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hscale := storageGasScale_le fork
  generalize hr : storageOf state message.currentTarget = r at hq ⊢
  have hc : numDequeued 1024 r ≤ 1024 := Nat.min_le_right _ _
  have hle : (r 2).toNat + numDequeued 1024 r ≤ (r 3).toNat := by
    have : numDequeued 1024 r ≤ (r 3).toNat - (r 2).toNat := Nat.min_le_left _ _
    omega
  have hdg := deqGas_le 12000 hc
  refine validator_start hsh hcaller hpure hr hq (by omega) fun S₁ ss₁ g₁ hw₁ start hp₁ hg₁ => ?_
  have hacc₁ : (S₁.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw₁.2.2.1]; exact hacc
  refine deq_loop_invariant 12000
    (fun k M S => Holds M 0 (taken validatorRecord r k) ∧ M.size % 32 = 0 ∧
      M.size ≤ 150 * k + 192 ∧ AddsKeys message.currentTarget (loopSlots 5 (r 2) k) S₁ S)
    validator_loop_exit
    (fun hk hread hM hg next => validator_body hsh hpure hk hc hread hM.1 hM.2.1 hM.2.2.1 hg
      fun M' S' g' ss' h1 h2 h3 hw keys hp hg' =>
        next M' S' g' ss' ⟨h1, h2, h3, by rw [loopSlots_succ]; exact hM.2.2.2.trans keys⟩
          hw hp hg')
    (numDequeued 1024 r) (by omega) (funext hw₁.1)
    ⟨holds_empty (Nat.le_refl _), rfl, by simp, AddsKeys.refl _ _⟩
    (by omega) fun M' S' g' ss' ⟨hM', _, _, loop⟩ hw' hp' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc₁
  have hMs := hM'.1
  rw [Nat.zero_add, size_taken size_validatorRecord r] at hMs
  refine Spec.consequence (validator_tail hsh hstatic hacc' (funext (fun s => (hw'.1 s).trans
    (hw₁.1 s).symm ▸ (hw₁.1 s))) hle hc hdata hMs (by omega)) (fun _ h => h) ?_
  rintro evm ⟨⟨h1, h2, h3, h4⟩, last⟩
  refine ⟨h1, ?_, WritesStorage.trans hw₁ (WritesStorage.trans hw' h3),
    dequeue_accesses start loop last,
    fun hf => (h4 hf).trans ((hp' hf).trans (hp₁ hf))⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_validatorRecord] at this
  exact this

/-- What the frame of a system call to the builder code ends with. -/
private theorem spec_builder_dequeue {gas : Nat} {state : TransactionState} {substate : Substate}
    -- The fork is Hegotá or later, and the caller is the system address.
    (hfork : .hegota ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state, and it is not pure.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The head of the queue is not past the tail.
    (hq : (storageOf state message.currentTarget 2).toNat ≤
      (storageOf state message.currentTarget 3).toNat)
    -- The input has fewer than `2^256` bytes, and the frame has at least 20,000,000 gas.
    (hdata : message.calldata.size < 2 ^ 256) (hgas : 20000000 ≤ gas) :
    -- From byte 0, the frame ends with no error.
    Spec fork (At BUILDER_CODE message 0 [] .empty gas state substate .empty) fun evm =>
      evm.error = none ∧
      -- It returns the records of at most 1,024 requests from the head.
      evm.output = taken builderRecord (storageOf state message.currentTarget)
        (numDequeued 1024 (storageOf state message.currentTarget)) ∧
      -- The contract holds the storage after the call, and the rest stays.
      WritesStorage message.currentTarget
        (afterSystemCall 1024 message.calldata (storageOf state message.currentTarget))
        state evm.state ∧
      -- The keys are the three metadata slots and the slots of the dequeued records.
      AddsKeys message.currentTarget (dequeueSlots 4 (storageOf state message.currentTarget))
        state evm.state ∧
      -- From Hegotá, it keeps the pending code hashes.
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) := by
  have hsh : Fork.shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hscale := storageGasScale_le fork
  generalize hr : storageOf state message.currentTarget = r at hq ⊢
  have hc : numDequeued 1024 r ≤ 1024 := Nat.min_le_right _ _
  have hle : (r 2).toNat + numDequeued 1024 r ≤ (r 3).toNat := by
    have : numDequeued 1024 r ≤ (r 3).toNat - (r 2).toNat := Nat.min_le_left _ _
    omega
  have hdg := deqGas_le 12000 hc
  refine builder_start hsh hcaller hpure hr hq (by omega) fun S₁ ss₁ g₁ hw₁ start hp₁ hg₁ => ?_
  have hacc₁ : (S₁.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw₁.2.2.1]; exact hacc
  refine deq_loop_invariant 12000
    (fun k M S => Holds M 0 (taken builderRecord r k) ∧ M.size % 32 = 0 ∧
      M.size ≤ 108 * k + 192 ∧ AddsKeys message.currentTarget (loopSlots 4 (r 2) k) S₁ S)
    builder_loop_exit
    (fun hk hread hM hg next => builder_body hsh hpure hk hc hread hM.1 hM.2.1 hM.2.2.1 hg
      fun M' S' g' ss' h1 h2 h3 hw keys hp hg' =>
        next M' S' g' ss' ⟨h1, h2, h3, by rw [loopSlots_succ]; exact hM.2.2.2.trans keys⟩
          hw hp hg')
    (numDequeued 1024 r) (by omega) (funext hw₁.1)
    ⟨holds_empty (Nat.le_refl _), rfl, by simp, AddsKeys.refl _ _⟩
    (by omega) fun M' S' g' ss' ⟨hM', _, _, loop⟩ hw' hp' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc₁
  have hMs := hM'.1
  rw [Nat.zero_add, size_taken size_builderRecord r] at hMs
  refine Spec.consequence (builder_tail hsh hstatic hacc' (funext (fun s => (hw'.1 s).trans
    (hw₁.1 s).symm ▸ (hw₁.1 s))) hle hc hdata hMs (by omega)) (fun _ h => h) ?_
  rintro evm ⟨⟨h1, h2, h3, h4⟩, last⟩
  refine ⟨h1, ?_, WritesStorage.trans hw₁ (WritesStorage.trans hw' h3),
    dequeue_accesses start loop last,
    fun hf => (h4 hf).trans ((hp' hf).trans (hp₁ hf))⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_builderRecord] at this
  exact this

/-! ## The system calls of a block -/

/-- The 20,000,000 gas that the frame needs fits in the gas of a system call. -/
private theorem frameGas_le {message : Message fork}
    (hgas : message.gas = SYSTEM_TRANSACTION_GAS) : 20000000 ≤ message.gas := by
  rw [hgas]; decide

/-- The validator contract is in the table of system contracts. -/
private theorem validatorContract_mem : VALIDATOR_PQ_REGISTRATION_CONTRACT ∈ SYSTEM_CONTRACTS := by
  simp [SYSTEM_CONTRACTS]

/-- The builder contract is in the table of system contracts. -/
private theorem builderContract_mem : BUILDER_PQ_REGISTRATION_CONTRACT ∈ SYSTEM_CONTRACTS := by
  simp [SYSTEM_CONTRACTS]

/-- The validator code passes the opcode check. -/
theorem supportedCode_validator : SupportedCode VALIDATOR_CODE = true := by
  -- Scan the bytes of the number directly, skipping the data of each PUSH.
  simp only [validatorCode_eq_ofNat, SupportedCode, opcodePositions, NatCode.size_ofNat,
    NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The validator code is not a delegation indicator. -/
private theorem delegatedAddress_validator : delegatedAddress fork VALIDATOR_CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation,
    validatorCode_eq_ofNat, NatCode.size_ofNat, DELEGATION_SIZE]

/-- The builder code passes the opcode check. -/
theorem supportedCode_builder : SupportedCode BUILDER_CODE = true := by
  -- Scan the bytes of the number directly, skipping the data of each PUSH.
  simp only [builderCode_eq_ofNat, SupportedCode, opcodePositions, NatCode.size_ofNat,
    NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The builder code is not a delegation indicator. -/
private theorem delegatedAddress_builder : delegatedAddress fork BUILDER_CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation,
    builderCode_eq_ofNat, NatCode.size_ofNat, DELEGATION_SIZE]

/-- The validator call takes its requests and records the slots it accesses. -/
theorem systemCall_dequeue_validator_accesses
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The account at the validator registration address holds the code that EthLib installs.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok VALIDATOR_CODE)
    -- The head of its queue is not past the tail.
    (hq : (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 2).toNat ≤
      (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 3).toNat)
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds.
    ∃ out, systemCall env block VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- Its output is the records, of 150 bytes each, of at most 1,024 requests from the head.
      out.returnData = dequeued MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK validatorRecord
        (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState ∧
      -- The access record starts with the read of the contract.
      AddsKeys VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (dequeueSlots 5
          (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        ((TransactionState.ofBlock block).recordAccountRead
          VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) out.postState :=
  systemCall_of_spec (Q := fun S post out =>
    let a := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    let r := storageOf S a
    out = taken validatorRecord r (numDequeued 1024 r) ∧
      WritesStorage a (afterSystemCall 1024 data r) S post ∧
      AddsKeys a (dequeueSlots 5 r) S post)
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_validator) hcode
    (by simp [VALIDATOR_CODE]) (addedAt_of_mem_SYSTEM_CONTRACTS validatorContract_mem)
    (isProtocolVerifier_of_mem_SYSTEM_CONTRACTS validatorContract_mem)
    delegatedAddress_validator
    fun message state substate hcaller htarget hstatic _ hdata' hpure hgas hacc hstate => by
      have hP : (storageOf state VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 2).toNat ≤
          (storageOf state VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 3).toNat := by
        subst state
        exact hq
      rw [← htarget, ← hdata']
      refine Spec.consequence (spec_validator_dequeue hfork hcaller hstatic hpure
        (htarget ▸ hacc) (htarget ▸ hP) (hdata' ▸ hdata) (frameGas_le hgas)) (fun _ h => h) ?_
      exact fun _ ⟨err, bytes, writes, keys, pending⟩ => ⟨err, ⟨bytes, writes, keys⟩, pending⟩

/-- From Hegotá, the system call of a block to the validator contract takes its requests. -/
theorem systemCall_dequeue_validator
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The account at the validator registration address holds the code that EthLib installs.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok VALIDATOR_CODE)
    -- The head of its queue is not past the tail.
    (hq : (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 2).toNat ≤
      (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 3).toNat)
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds.
    ∃ out, systemCall env block VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- Its output is the records, of 150 bytes each, of at most 1,024 requests from the head.
      out.returnData = dequeued MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK validatorRecord
        (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState := by
  obtain ⟨out, ran, err, data, writes, _⟩ :=
    systemCall_dequeue_validator_accesses (env := env) hfork hcode hq hdata
  exact ⟨out, ran, err, data, writes⟩

/-- The builder call takes its requests and records the slots it accesses. -/
theorem systemCall_dequeue_builder_accesses
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The account at the builder registration address holds the code that EthLib installs.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok BUILDER_CODE)
    -- The head of its queue is not past the tail.
    (hq : (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 2).toNat ≤
      (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 3).toNat)
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds.
    ∃ out, systemCall env block BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- Its output is the records, of 108 bytes each, of at most 1,024 requests from the head.
      out.returnData = dequeued MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK builderRecord
        (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState ∧
      -- The access record starts with the read of the contract.
      AddsKeys BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (dequeueSlots 4
          (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        ((TransactionState.ofBlock block).recordAccountRead
          BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) out.postState :=
  systemCall_of_spec (Q := fun S post out =>
    let a := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    let r := storageOf S a
    out = taken builderRecord r (numDequeued 1024 r) ∧
      WritesStorage a (afterSystemCall 1024 data r) S post ∧
      AddsKeys a (dequeueSlots 4 r) S post)
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_builder) hcode
    (by simp [BUILDER_CODE]) (addedAt_of_mem_SYSTEM_CONTRACTS builderContract_mem)
    (isProtocolVerifier_of_mem_SYSTEM_CONTRACTS builderContract_mem)
    delegatedAddress_builder
    fun message state substate hcaller htarget hstatic _ hdata' hpure hgas hacc hstate => by
      have hP : (storageOf state BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 2).toNat ≤
          (storageOf state BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 3).toNat := by
        subst state
        exact hq
      rw [← htarget, ← hdata']
      refine Spec.consequence (spec_builder_dequeue hfork hcaller hstatic hpure
        (htarget ▸ hacc) (htarget ▸ hP) (hdata' ▸ hdata) (frameGas_le hgas)) (fun _ h => h) ?_
      exact fun _ ⟨err, bytes, writes, keys, pending⟩ => ⟨err, ⟨bytes, writes, keys⟩, pending⟩

/-- From Hegotá, the system call of a block to the builder contract takes its requests. -/
theorem systemCall_dequeue_builder
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The account at the builder registration address holds the code that EthLib installs.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok BUILDER_CODE)
    -- The head of its queue is not past the tail.
    (hq : (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 2).toNat ≤
      (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS 3).toNat)
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds.
    ∃ out, systemCall env block BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      -- It ends with no error.
      out.error = none ∧
      -- Its output is the records, of 108 bytes each, of at most 1,024 requests from the head.
      out.returnData = dequeued MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK builderRecord
        (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState := by
  obtain ⟨out, ran, err, data, writes, _⟩ :=
    systemCall_dequeue_builder_accesses (env := env) hfork hcode hq hdata
  exact ⟨out, ran, err, data, writes⟩

end EthLib.Execution.Blocks.PqRegistrations
