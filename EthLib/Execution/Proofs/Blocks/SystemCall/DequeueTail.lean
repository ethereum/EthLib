module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# Proofs: the end of the system call of a request contract

The codes of EIP-7002 and EIP-7251 end their system call with the same 113 bytes, at two offsets.

Those bytes move the head of the queue, update the excess, reset the count and return the records.

The lemmas here run them once, for every code that holds them at any offset.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.RequestQueue

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract

/-- The 113 bytes of the end of the system call, the first byte highest, with 0 at each constant. -/
def DEQUEUE_TAIL_NUMBER : Nat :=
  0x5b91018092146100005790600255610000565b90505f6002555f6003555b5f54807fffffffffffff * 256 ^ 73 +
  0xffffffffffffffffffffffffffffffffffffffffffffffffffff141561000057505f5b6001546000 * 256 ^ 33 +
  0x828201116100005750505f610000565b01600090035b5f555f6001556000025ff3

/-- The first 30 bytes of the end of the system call, the first byte highest, 0 at each constant.

They move the head of the queue, or empty it. -/
def DEQUEUE_HEAD_NUMBER : Nat := 0x5b91018092146100005790600255610000565b90505f6002555f6003555b

/-- A code holds the move of the head of the queue from the offset `o`, up to `o + 29`. -/
structure DequeueHeadCode (code : ByteArray) (o : Nat) : Prop where
  -- The bytes lie inside the code, and each jump destination fits in two bytes.
  size_le : o + 30 ≤ code.size
  end_lt : o + 30 < 2 ^ 16
  byte : ∀ i (h : o + i < code.size), i < 30 → i ≠ 7 → i ≠ 8 → i ≠ 15 → i ≠ 16 →
    code[o + i] = NatCode.natByte DEQUEUE_HEAD_NUMBER 30 i
  -- The slot 2 twice and the slot 3.
  --
  -- The bytes fix them; the step tactic reads them as words.
  push11 : pushData code (o + 11) 1 = BitVec.ofNat 256 2
  push22 : pushData code (o + 22) 1 = BitVec.ofNat 256 2
  push26 : pushData code (o + 26) 1 = BitVec.ofNat 256 3
  -- The jumps land at `o + 18` and `o + 29`.
  push6 : pushData code (o + 6) 2 = BitVec.ofNat 256 (o + 18)
  push14 : pushData code (o + 14) 2 = BitVec.ofNat 256 (o + 29)
  dest18 : isValidJumpDest (validJumpDestinations code) (o + 18) = true
  dest29 : isValidJumpDest (validJumpDestinations code) (o + 29) = true

namespace DequeueHeadCode

/-- The positions of the constants in the move of the head. -/
def CONSTANTS : List Nat := [7, 8, 15, 16]

/-- A code stored as a number holds the move, except at the constants, when the check passes. -/
theorem byte_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len o DEQUEUE_HEAD_NUMBER 30 CONSTANTS = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), i < 30 → i ≠ 7 → i ≠ 8 → i ≠ 15 → i ≠ 16 →
      (NatCode.ofNat n len)[o + i] = NatCode.natByte DEQUEUE_HEAD_NUMBER 30 i := by
  intro i h hi h1 h2 h3 h4
  exact getElem_of_holdsExcept hcheck h hi (by simp [CONSTANTS]; omega)

variable {code : ByteArray} {o : Nat} (hc : DequeueHeadCode code o)
  {fork : Fork} {message : Message fork} {returnData : ByteArray}

include hc

/-- A jump destination of the move, as a word, gives back its position. -/
theorem toNat_dest {k : Nat} (hk : k ≤ 30) : (BitVec.ofNat 256 (o + k)).toNat = o + k := by
  have := hc.end_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option hygiene false in
/-- Runs one step of the move, reading its bytes from the facts of `hc` and `hl`. -/
local macro "head_step" : tactic => `(tactic| evm_step [hc.byte, hl, hc.push11, hc.push22,
  hc.push26, hc.push6, hc.push14, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
  DEQUEUE_HEAD_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte of the move, from the facts of `hc` and `hl`. -/
local macro "head_code" : tactic => `(tactic| evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff,
  not_false_eq_true, DEQUEUE_HEAD_NUMBER, Nat.add_assoc])

/-- Moving the head writes slot 2 and, exactly when the queue empties, slot 3. -/
theorem move_then_accesses
    -- The state, the substate, the memory, the gas, the count `c` and the storage `r`.
    {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- The property `Q` of the frame that the code reaches.
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the current target is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The head does not move past the tail.
    (hle : (r 2).toNat + c ≤ (r 3).toNat)
    -- The gas is at least 50,000, five times that from Glamsterdam.
    (hg : 50000 * storageGasScale fork ≤ g)
    -- The code reaches `Q` from every frame that the move can leave at `o + 29`.
    (next : ∀ S' g' ss',
      -- The contract holds the storage after the head moves, and the rest of the state stays.
      WritesStorage message.currentTarget (afterHead r c) S S' →
      -- A reset writes both pointers, and a partial dequeue writes only the head.
      AddsKeys message.currentTarget (if (r 2).toNat + c = (r 3).toNat then [2, 3] else [2]) S S' →
      -- The pending code hashes are those before the move.
      S'.pendingCode = S.pendingCode →
      -- The account of the current target still exists.
      (S'.getAccountOptional message.currentTarget).isSome = true →
      -- The move spent at most 50,000 gas, five times that from Glamsterdam.
      g ≤ g' + 50000 * storageGasScale fork →
      -- The logs are those before the move.
      ss'.logs = ss.logs →
      -- Such a frame holds `c` alone on the stack.
      Spec fork (At code message (o + 29) [BitVec.ofNat 256 c] M g' S' ss' returnData) Q) :
    -- From `o`, with `c` twice, the head and the tail on the stack, the code reaches `Q`.
    Spec fork (At code message o [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3] M g S ss
      returnData) Q := by
  have hl : ∀ i, i < 30 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have hscale := one_le_storageGasScale fork
  have hnh : add (r 2) (BitVec.ofNat 256 c) = BitVec.ofNat 256 ((r 2).toNat + c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega)]
  change Spec fork (At code message (o + 0) _ _ _ _ _ _) _
  head_step
  head_step
  head_step
  rw [hnh]
  iterate 4 head_step
  have heqv : r 3 = BitVec.ofNat 256 ((r 2).toNat + c) ↔ (r 2).toNat + c = (r 3).toNat := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · intro e
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases hnt : (r 2).toNat + c = (r 3).toNat
  · -- The head reaches the tail: the JUMPI lands at `o + 18`, which empties the queue.
    have hz : equal (r 3) (BitVec.ofNat 256 ((r 2).toNat + c)) ≠ 0 := by
      rw [equal, ite_eq_left (heqv.mpr hnt)]
      decide
    refine Triple.seq (jumpi_taken (hl 9 (by decide)) (by head_code) (by omega) hz
      (by rw [hc.toNat_dest (by decide)]; exact hc.dest18)) ?_
    rw [hc.toNat_dest (by decide)]
    iterate 5 head_step
    refine sstore_then_accesses (Nat.le_trans (by decide) hfork) (by head_code) (by head_code)
      hstatic hacc (by omega) fun S₁ hw₁ keys1 hp₁ hacc₁ g₁ ss₁ hg₁ hl₁ => ?_
    head_step
    head_step
    refine sstore_then_accesses (Nat.le_trans (by decide) hfork) (by head_code) (by head_code)
      hstatic hacc₁ (by omega) fun S₂ hw₂ keys2 hp₂ hacc₂ g₂ ss₂ hg₂ hl₂ => ?_
    have hw := WritesStorage.trans hw₁ hw₂
    rw [show setSlot (storageOf S₁ message.currentTarget) 3#256 0 = afterHead r c by
      rw [funext hw₁.1, hr, afterHead, ite_eq_left hnt]; rfl] at hw
    exact next S₂ g₂ ss₂ hw (by rw [ite_eq_left hnt]; exact keys1.trans keys2)
      (by rw [hp₂, hp₁]) hacc₂ (by omega) (by rw [hl₂, hl₁])
  · -- Otherwise the head moves past the requests, and the JUMP lands at `o + 29`.
    have hz : equal (r 3) (BitVec.ofNat 256 ((r 2).toNat + c)) = 0 := by
      simp only [equal]
      rw [ite_eq_right_iff]
      exact fun e => absurd (heqv.mp e) hnt
    head_step
    head_step
    head_step
    refine sstore_then_accesses (Nat.le_trans (by decide) hfork) (by head_code) (by head_code)
      hstatic hacc (by omega) fun S₁ hw₁ keys1 hp₁ hacc₁ g₁ ss₁ hg₁ hl₁ => ?_
    head_step
    refine Triple.seq (jump (hl 17 (by decide)) (by head_code) (by omega)
      (by rw [hc.toNat_dest (by decide)]; exact hc.dest29)) ?_
    rw [hc.toNat_dest (by decide)]
    have hw : WritesStorage message.currentTarget (afterHead r c) S S₁ := by
      rw [show afterHead r c = setSlot (storageOf S message.currentTarget) 2#256
        (BitVec.ofNat 256 ((r 2).toNat + c)) by rw [hr, afterHead, ite_eq_right hnt]; rfl]
      exact hw₁
    exact next S₁ _ ss₁ hw (by rw [ite_eq_right hnt]; exact keys1) hp₁ hacc₁ (by omega) hl₁

/-- From `o`, the code moves the head of the queue, and keeps the pending code hashes. -/
theorem move_then_pending
    -- The state, the substate, the memory, the gas, the count `c` and the storage `r`.
    {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- The property `Q` of the frame that the code reaches.
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the current target is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The head does not move past the tail.
    (hle : (r 2).toNat + c ≤ (r 3).toNat)
    -- The gas is at least 50,000, five times that from Glamsterdam.
    (hg : 50000 * storageGasScale fork ≤ g)
    -- The code reaches `Q` from every frame that the move can leave at `o + 29`.
    (next : ∀ S' g' ss',
      -- The contract holds the storage after the head moves, and the rest of the state stays.
      WritesStorage message.currentTarget (afterHead r c) S S' →
      -- The pending code hashes are those before the move.
      S'.pendingCode = S.pendingCode →
      -- The account of the current target still exists.
      (S'.getAccountOptional message.currentTarget).isSome = true →
      -- The move spent at most 50,000 gas, five times that from Glamsterdam.
      g ≤ g' + 50000 * storageGasScale fork →
      -- The logs are those before the move.
      ss'.logs = ss.logs →
      -- Such a frame holds `c` alone on the stack.
      Spec fork (At code message (o + 29) [BitVec.ofNat 256 c] M g' S' ss' returnData) Q) :
    -- From `o`, with `c` twice, the head and the tail on the stack, the code reaches `Q`.
    Spec fork (At code message o [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3] M g S ss
      returnData) Q :=
  hc.move_then_accesses hfork hstatic hacc hr hle hg fun S' g' ss' hw _ => next S' g' ss' hw

/-- From `o`, the code moves the head of the queue past `c` requests, or empties the queue. -/
theorem move_then
    -- The state, the substate, the memory, the gas, the count `c` and the storage `r`.
    {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- The property `Q` of the frame that the code reaches.
    {Q : Evm fork Nat → Prop}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the current target is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The head does not move past the tail.
    (hle : (r 2).toNat + c ≤ (r 3).toNat)
    -- The gas is at least 50,000, five times that from Glamsterdam.
    (hg : 50000 * storageGasScale fork ≤ g)
    -- The code reaches `Q` from every frame that the move can leave at `o + 29`.
    (next : ∀ S' g' ss',
      -- The contract holds the storage after the head moves, and the rest of the state stays.
      WritesStorage message.currentTarget (afterHead r c) S S' →
      -- The account of the current target still exists.
      (S'.getAccountOptional message.currentTarget).isSome = true →
      -- The move spent at most 50,000 gas, five times that from Glamsterdam.
      g ≤ g' + 50000 * storageGasScale fork →
      -- The logs are those before the move.
      ss'.logs = ss.logs →
      -- Such a frame holds `c` alone on the stack.
      Spec fork (At code message (o + 29) [BitVec.ofNat 256 c] M g' S' ss' returnData) Q) :
    -- From `o`, with `c` twice, the head and the tail on the stack, the code reaches `Q`.
    Spec fork (At code message o [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3] M g S ss
      returnData) Q :=
  hc.move_then_pending hfork hstatic hacc hr hle hg fun S' g' ss' hw _ hacc' hg' hl =>
    next S' g' ss' hw hacc' hg' hl

end DequeueHeadCode

/-- The last 12 bytes of the system call, the first byte highest, 0 at the size of a record.

They write the excess, reset the count, and return the records. -/
def DEQUEUE_END_NUMBER : Nat := 0x5b5f555f6001556000025ff3

/-- A code holds the last 12 bytes of the system call from the offset `o`, for records of `size`. -/
structure DequeueEndCode (code : ByteArray) (o size : Nat) : Prop where
  size_le : o + 12 ≤ code.size
  byte : ∀ i (h : o + i < code.size), i < 12 → i ≠ 8 →
    code[o + i] = NatCode.natByte DEQUEUE_END_NUMBER 12 i
  -- The slot 1, and the size `size` of a record.
  push4 : pushData code (o + 4) 1 = BitVec.ofNat 256 1
  push7 : pushData code (o + 7) 1 = BitVec.ofNat 256 size

namespace DequeueEndCode

/-- A code stored as a number holds the last bytes, but the size, when the check passes. -/
theorem byte_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len o DEQUEUE_END_NUMBER 12 [8] = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), i < 12 → i ≠ 8 →
      (NatCode.ofNat n len)[o + i] = NatCode.natByte DEQUEUE_END_NUMBER 12 i := by
  intro i h hi h1
  exact getElem_of_holdsExcept hcheck h hi (by simpa using h1)

variable {code : ByteArray} {o size : Nat} (hc : DequeueEndCode code o size)
  {fork : Fork} {message : Message fork} {returnData : ByteArray}

include hc

set_option hygiene false in
/-- Runs one step of the last bytes, reading them from the facts of `hc` and `hl`. -/
local macro "end_step" : tactic => `(tactic| evm_step [hc.byte, hl, hc.push4, hc.push7, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, DEQUEUE_END_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte of the last bytes, from the facts of `hc` and `hl`. -/
local macro "end_code" : tactic => `(tactic| evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff,
  not_false_eq_true, DEQUEUE_END_NUMBER, Nat.add_assoc])

/-- From `o`, the code writes the excess `v`, resets the count, and returns the records. -/
theorem spec
    -- The state, the substate, the memory, the gas, the excess `v` and the count `x` taken.
    {S : TransactionState} {ss : Substate} {M : ByteArray} {g : Nat}
    {v x : U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The memory has room for `size` bytes for each of the `x` requests taken.
    (hM : (mul (BitVec.ofNat 256 size) x).toNat ≤ M.size)
    -- The gas is at least 50,000, five times that from Glamsterdam.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- From `o`, with `v` and `x` on the stack, the code stops.
    Spec fork (At code message o [v, x] M g S ss returnData)
      -- It has no error and returns `size * x` bytes of memory, the product modulo `2^256`.
      (Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        -- The storage holds `v` at slot 0 and 0 at slot 1, and the state keeps the rest.
        --
        -- From Hegotá, it keeps the pending code hashes.
        (setSlot (setSlot (storageOf S message.currentTarget) 0 v) 1 0) S) := by
  have hl : ∀ i, i < 12 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  have hscale := one_le_storageGasScale fork
  change Spec fork (At code message (o + 0) _ _ _ _ _ _) _
  end_step
  end_step
  refine sstore_then_pending (Nat.le_trans (by decide) hfork) (by end_code) (by end_code)
    hstatic hacc (by omega) fun S₁ hw₁ hp₁ hacc₁ g₁ ss₁ hg₁ _ => ?_
  end_step
  end_step
  refine sstore_then_pending (Nat.le_trans (by decide) hfork) (by end_code) (by end_code)
    hstatic hacc₁ (by omega) fun S₂ hw₂ hp₂ _ g₂ ss₂ hg₂ _ => ?_
  end_step
  end_step
  end_step
  have hle : extendMemory M.size [((0 : U256), mul (BitVec.ofNat 256 size) x)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by simpa using hM)
  refine Spec.consequence («return» (by end_code) (by end_code)
    (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨by simpa using herr, ?_, ?_, fun _ => by rw [hst, hp₂, hp₁]⟩
  · rw [hout, hle]
    dsimp only
    rw [memoryExtend_zero]
    rfl
  · rw [hst]
    have hw := WritesStorage.trans hw₁ hw₂
    rw [show storageOf S₁ message.currentTarget = _ from funext hw₁.1] at hw
    exact hw

end DequeueEndCode

/-- A code holds the end of the system call from the offset `o`. -/
structure DequeueTailCode (code : ByteArray) (o target size : Nat) : Prop where
  -- The bytes lie inside the code, and each jump destination fits in two bytes.
  size_le : o + 113 ≤ code.size
  end_lt : o + 113 < 2 ^ 16
  byte : ∀ i (h : o + i < code.size), i < 113 → i ≠ 7 → i ≠ 8 → i ≠ 15 → i ≠ 16 → i ≠ 69 →
    i ≠ 70 → i ≠ 79 → i ≠ 85 → i ≠ 86 → i ≠ 92 → i ≠ 93 → i ≠ 98 → i ≠ 109 →
    code[o + i] = NatCode.natByte DEQUEUE_TAIL_NUMBER 113 i
  -- The first 30 bytes move the head of the queue.
  head : DequeueHeadCode code o
  -- The last 12 bytes write the excess, reset the count, and return the records.
  finish : DequeueEndCode code (o + 101) size
  -- The inhibitor, and the slot 1.
  --
  -- The bytes fix them; the step tactic reads them as words.
  push33 : pushData code (o + 33) 32 = BitVec.ofNat 256 (2 ^ 256 - 1)
  push75 : pushData code (o + 75) 1 = BitVec.ofNat 256 1
  -- The other jumps land at `o` plus 74, 95 and 101.
  push68 : pushData code (o + 68) 2 = BitVec.ofNat 256 (o + 74)
  push84 : pushData code (o + 84) 2 = BitVec.ofNat 256 (o + 95)
  push91 : pushData code (o + 91) 2 = BitVec.ofNat 256 (o + 101)
  dest74 : isValidJumpDest (validJumpDestinations code) (o + 74) = true
  dest95 : isValidJumpDest (validJumpDestinations code) (o + 95) = true
  dest101 : isValidJumpDest (validJumpDestinations code) (o + 101) = true
  -- The target `target` of requests per block, twice, and the size `size` of a record.
  --
  -- Each is one byte.
  push78 : pushData code (o + 78) 1 = BitVec.ofNat 256 target
  push97 : pushData code (o + 97) 1 = BitVec.ofNat 256 target
  target_lt : target < 256
  size_lt : size < 256

namespace DequeueTailCode

/-- The positions of the constants in the end of the system call. -/
def CONSTANTS : List Nat := [7, 8, 15, 16, 69, 70, 79, 85, 86, 92, 93, 98, 109]

/-- A code stored as a number holds the end, except at the constants, when the check passes. -/
theorem byte_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len o DEQUEUE_TAIL_NUMBER 113 CONSTANTS = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), i < 113 → i ≠ 7 → i ≠ 8 → i ≠ 15 →
      i ≠ 16 → i ≠ 69 → i ≠ 70 → i ≠ 79 → i ≠ 85 → i ≠ 86 → i ≠ 92 → i ≠ 93 → i ≠ 98 →
      i ≠ 109 → (NatCode.ofNat n len)[o + i] = NatCode.natByte DEQUEUE_TAIL_NUMBER 113 i := by
  intro i h hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact getElem_of_holdsExcept hcheck h hi (by simp [CONSTANTS]; omega)

variable {code : ByteArray} {o target size : Nat} (hc : DequeueTailCode code o target size)
  {fork : Fork} {message : Message fork} {returnData : ByteArray}

include hc

/-- Each byte of the end lies inside the code. -/
theorem lt_size {i : Nat} (hi : i < 113) : o + i < code.size := by
  have := hc.size_le
  omega

/-- A jump destination of the end, as a word, gives back its position. -/
theorem toNat_dest {k : Nat} (hk : k ≤ 113) : (BitVec.ofNat 256 (o + k)).toNat = o + k := by
  have := hc.end_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- JUMPI to a destination of the end, on a condition that is not 0, lands there for 10 gas. -/
theorem jumpi_to {pc k : Nat} {condition : U256} {rest : List U256} {memory : ByteArray}
    {gas : Nat} {state : TransactionState} {substate : Substate} (hk : k ≤ 113)
    (hdest : isValidJumpDest (validJumpDestinations code) (o + k) = true)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x57) (hcond : condition ≠ 0) (hgas : 10 ≤ gas) :
    Hoare fork (At code message pc (BitVec.ofNat 256 (o + k) :: condition :: rest) memory gas
        state substate returnData)
      (At code message (o + k) rest memory (gas - 10) state substate returnData) := by
  have h := jumpi_taken (fork := fork) (message := message) (memory := memory) (state := state)
    (substate := substate) (returnData := returnData) (rest := rest) hlt hbyte hgas hcond
    (by rw [hc.toNat_dest hk]; exact hdest)
  rw [hc.toNat_dest hk] at h
  exact h

/-- JUMP to a destination of the end lands there for 8 gas. -/
theorem jump_to {pc k : Nat} {rest : List U256} {memory : ByteArray} {gas : Nat}
    {state : TransactionState} {substate : Substate} (hk : k ≤ 113)
    (hdest : isValidJumpDest (validJumpDestinations code) (o + k) = true)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x56) (hgas : 8 ≤ gas) :
    Hoare fork (At code message pc (BitVec.ofNat 256 (o + k) :: rest) memory gas state substate
        returnData)
      (At code message (o + k) rest memory (gas - 8) state substate returnData) := by
  have h := jump (fork := fork) (message := message) (memory := memory) (state := state)
    (substate := substate) (returnData := returnData) (rest := rest) hlt hbyte hgas
    (by rw [hc.toNat_dest hk]; exact hdest)
  rw [hc.toNat_dest hk] at h
  exact h

set_option hygiene false in
/-- Runs one step of the end, reading its bytes from the facts of `hc` and `hl`. -/
local macro "tail_step" : tactic => `(tactic| evm_step [hc.byte, hl, hc.push33, hc.push75,
  hc.push68, hc.push84, hc.push91, hc.push78, hc.push97, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, DEQUEUE_TAIL_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte of the end, from the facts of `hc` and `hl`. -/
local macro "tail_code" : tactic => `(tactic| evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff,
  not_false_eq_true, DEQUEUE_TAIL_NUMBER, Nat.add_assoc])

/-- From `o + 74`, the code computes the new excess from the previous excess `p` and the count.

The previous excess plus the count is below `2^256`. -/
theorem spec_count {S : TransactionState} {ss : Substate} {M : ByteArray} {g p : Nat}
    {x : U256} (hfork : .shapella ≤ fork)
    (hstatic : message.isStatic = false)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The previous excess plus the count of the block in slot 1 is less than `2^256`.
    (hp : p + (storageOf S message.currentTarget 1#256).toNat < 2 ^ 256)
    -- The memory has room for `size` bytes for each of the `x` requests taken.
    (hM : (mul (BitVec.ofNat 256 size) x).toNat ≤ M.size)
    -- The gas is at least 60,000, five times that from Glamsterdam.
    (hg : 60000 * storageGasScale fork ≤ g) :
    -- From `o + 74`, with `p` and `x` on the stack, the code stops.
    Spec fork (At code message (o + 74) [BitVec.ofNat 256 p, x] M g S ss returnData)
      -- It has no error and returns `size * x` bytes of memory, the product modulo `2^256`.
      (Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        -- The storage holds the new excess at slot 0 and 0 at slot 1, and the state keeps the rest.
        (setSlot (setSlot (storageOf S message.currentTarget) 0
          -- The new excess is `p` plus the count less the target, or 0 when that is not positive.
          (BitVec.ofNat 256 (if p + (storageOf S message.currentTarget 1#256).toNat > target then
            p + (storageOf S message.currentTarget 1#256).toNat - target else 0))) 1 0) S) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun _ h => hc.lt_size h
  have hscale := one_le_storageGasScale fork
  have ht := hc.target_lt
  generalize hn : (storageOf S message.currentTarget 1#256).toNat = n at hp
  have hs : add (storageOf S message.currentTarget 1#256) (BitVec.ofNat 256 p) =
      BitVec.ofNat 256 (p + n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat, hn]
    have hp' : p < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_add_right p n) hp
    rw [Nat.mod_eq_of_lt hp', Nat.add_comm, Nat.mod_eq_of_lt hp]
  tail_step
  tail_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by tail_code) (by tail_code) (by omega)
    hpure
    fun g₁ ss₁ hg₁ _ => ?_
  have hacc₁ : ((S.recordStorageRead message.currentTarget (U256.toBeBytes 1#256)
      ).getAccountOptional message.currentTarget).isSome = true := hacc
  iterate 4 tail_step
  rw [hs]
  have hsub : target ≤ p + n → sub (BitVec.ofNat 256 (p + n)) (BitVec.ofNat 256 target) =
      BitVec.ofNat 256 (p + n - target) := by
    intro h2
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt (by omega : target < 2 ^ 256)]
    omega
  have post : ∀ v, ∀ evm : Evm fork Nat, Returned message.currentTarget M
      (mul (BitVec.ofNat 256 size) x).toNat
      (setSlot (setSlot (storageOf S message.currentTarget) 0 v) 1 0)
      (S.recordStorageRead message.currentTarget (U256.toBeBytes 1#256)) evm →
      Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        (setSlot (setSlot (storageOf S message.currentTarget) 0 v) 1 0) S evm :=
    fun _ _ ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) h3, h4⟩
  by_cases hgt : p + n > target
  · have hz : greaterThan (BitVec.ofNat 256 (p + n)) (BitVec.ofNat 256 target) ≠ 0 := by
      simp [greaterThan, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega : target < 2 ^ 256),
        hgt]
    tail_step
    tail_step
    refine Triple.seq (hc.jumpi_to (k := 95) (by decide) hc.dest95 (by tail_code)
      (by tail_code) hz (by omega)) ?_
    tail_step
    tail_step
    rw [hs]
    tail_step
    tail_step
    tail_step
    rw [hsub (by omega)]
    simp only [hgt, ite_true]
    exact Spec.consequence (hc.finish.spec hfork hstatic hacc₁ hM (by omega)) (fun _ h => h)
      (post _)
  · have hz : greaterThan (BitVec.ofNat 256 (p + n)) (BitVec.ofNat 256 target) = 0 := by
      simp [greaterThan, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega : target < 2 ^ 256),
        hgt]
    iterate 7 tail_step
    refine Triple.seq (hc.jump_to (k := 101) (by decide) hc.dest101 (by tail_code)
      (by tail_code) (by omega)) ?_
    simp only [hgt, ite_false]
    exact Spec.consequence (hc.finish.spec hfork hstatic hacc₁ hM (by omega)) (fun _ h => h)
      (post _)

/-- From `o + 29`, the code updates the excess for the target per block, and resets the count. -/
theorem spec_excess
    -- The state, the substate, the memory, the gas and the count `x` of requests taken.
    {S : TransactionState} {ss : Substate} {M : ByteArray} {g : Nat}
    {x : U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The previous excess plus the count of the block in slot 1 is less than `2^256`.
    (hb : previousExcess (storageOf S message.currentTarget 0) +
      (storageOf S message.currentTarget 1#256).toNat < 2 ^ 256)
    -- The memory has room for `size` bytes for each of the `x` requests taken.
    (hM : (mul (BitVec.ofNat 256 size) x).toNat ≤ M.size)
    -- The gas is at least 70,000, five times that from Glamsterdam.
    (hg : 70000 * storageGasScale fork ≤ g) :
    -- From `o + 29`, with `x` alone on the stack, the code stops.
    Spec fork (At code message (o + 29) [x] M g S ss returnData)
      -- It has no error, and returns `size` bytes of memory for each request taken.
      (Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        -- The storage holds the new excess at slot 0 and 0 at slot 1, and the state keeps the rest.
        (setSlot (setSlot (storageOf S message.currentTarget) 0
          (BitVec.ofNat 256 (newExcess target (storageOf S message.currentTarget 0)
            (storageOf S message.currentTarget 1)))) 1 0) S) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun _ h => hc.lt_size h
  have hscale := one_le_storageGasScale fork
  tail_step
  tail_step
  refine sload_then (Nat.le_trans (by decide) hfork) (by tail_code) (by tail_code) (by omega)
    hpure
    fun g₁ ss₁ hg₁ _ => ?_
  have hacc₁ : ((S.recordStorageRead message.currentTarget (U256.toBeBytes 0)).getAccountOptional
      message.currentTarget).isSome = true := hacc
  have post : ∀ evm : Evm fork Nat, Returned message.currentTarget M
      (mul (BitVec.ofNat 256 size) x).toNat
      (setSlot (setSlot (storageOf S message.currentTarget) 0
        (BitVec.ofNat 256 (newExcess target (storageOf S message.currentTarget 0)
          (storageOf S message.currentTarget 1)))) 1 0)
      (S.recordStorageRead message.currentTarget (U256.toBeBytes 0)) evm →
      Returned message.currentTarget M (mul (BitVec.ofNat 256 size) x).toNat
        (setSlot (setSlot (storageOf S message.currentTarget) 0
          (BitVec.ofNat 256 (newExcess target (storageOf S message.currentTarget 0)
            (storageOf S message.currentTarget 1)))) 1 0) S evm :=
    fun _ ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) h3, h4⟩
  have hw : BitVec.ofNat 256 (2 ^ 256 - 1) = EXCESS_INHIBITOR := rfl
  by_cases hinh : storageOf S message.currentTarget 0 = EXCESS_INHIBITOR
  · have hz : isZero (equal (BitVec.ofNat 256 (2 ^ 256 - 1))
        (storageOf S message.currentTarget 0)) = 0 := by
      rw [hinh, ← hw]
      decide
    simp only [Nat.reducePow, Nat.reduceSub] at hz
    iterate 8 tail_step
    have hp : previousExcess (storageOf S message.currentTarget 0) = 0 := by
      unfold previousExcess
      rw [ite_eq_left hinh]
    rw [hp] at hb
    refine Spec.consequence (hc.spec_count (p := 0) hfork hstatic hpure hacc₁ hb hM (by omega))
      (fun _ h => h) fun evm h => post evm ?_
    unfold newExcess
    rw [hp]
    exact h
  · have hz : isZero (equal (BitVec.ofNat 256 (2 ^ 256 - 1))
        (storageOf S message.currentTarget 0)) ≠ 0 := by
      have hne : BitVec.ofNat 256 (2 ^ 256 - 1) ≠ storageOf S message.currentTarget 0 :=
        fun e => hinh (e.symm.trans hw)
      rw [equal, ite_eq_right hne, isZero, ite_eq_left rfl]
      decide
    simp only [Nat.reducePow, Nat.reduceSub] at hz
    iterate 5 tail_step
    refine Triple.seq (hc.jumpi_to (k := 74) (by decide) hc.dest74 (by tail_code)
      (by tail_code) hz (by omega)) ?_
    have hp : previousExcess (storageOf S message.currentTarget 0) =
        (storageOf S message.currentTarget 0).toNat := by
      unfold previousExcess
      rw [ite_eq_right hinh]
    rw [hp] at hb
    refine Spec.reshape (s' := [BitVec.ofNat 256 (storageOf S message.currentTarget 0).toNat, x])
      (by simp) rfl rfl ?_
    refine Spec.consequence (hc.spec_count hfork hstatic hpure hacc₁ hb hM (by omega))
      (fun _ h => h) fun evm h => post evm ?_
    unfold newExcess
    rw [hp]
    exact h

/-- From `o`, the code moves the head of the queue, or empties it, then updates the excess. -/
theorem spec_head
    -- The state, the substate, the memory, the gas, the most requests `max` and the storage `r`.
    {S : TransactionState} {ss : Substate} {M : ByteArray} {g max : Nat}
    {r : U256 → U256}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- The account of the current target exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The storage of the current target is `r`.
    (hr : storageOf S message.currentTarget = r)
    -- The head is not past the tail, and the previous excess plus the count fits in a word.
    (hb : Bounded r)
    -- The records of the most requests that a block takes fit in a word.
    (hmax : size * max < 2 ^ 256)
    -- The memory has room for the records of the requests that the block takes.
    (hMs : size * numDequeued max r ≤ M.size)
    -- The gas is at least 120,000, five times that from Glamsterdam.
    (hg : 120000 * storageGasScale fork ≤ g) :
    -- From `o`, with the count taken twice, the head and the tail on the stack, the code stops.
    Spec fork (At code message o [BitVec.ofNat 256 (numDequeued max r),
        BitVec.ofNat 256 (numDequeued max r), r 2, r 3] M g S ss returnData)
      -- It returns `size` bytes of memory per request taken, and holds the storage after the call.
      (Returned message.currentTarget M (size * numDequeued max r) (afterDequeue max target r)
        S) := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨hht, hex⟩ := hb
  have hc2 : numDequeued max r ≤ max := Nat.min_le_right _ _
  have hle : (r 2).toNat + numDequeued max r ≤ (r 3).toNat := by
    unfold numDequeued
    have h : Nat.min ((r 3).toNat - (r 2).toNat) max ≤ (r 3).toNat - (r 2).toNat :=
      Nat.min_le_left _ _
    omega
  have hsz := hc.size_lt
  generalize hc' : numDequeued max r = c at hc2 hle hMs ⊢
  have hcm : size * c < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left size hc2) hmax
  have hmul : (mul (BitVec.ofNat 256 size) (BitVec.ofNat 256 c)).toNat = size * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega : size < 2 ^ 256)]
    exact Nat.mod_eq_of_lt hcm
  have hM : (mul (BitVec.ofNat 256 size) (BitVec.ofNat 256 c)).toNat ≤ M.size := by
    rw [hmul]; exact hMs
  -- The move of the head keeps the excess and the count.
  refine hc.head.move_then_pending hfork hstatic hacc hr hle (by omega)
    fun S' g' ss' hw hp hacc' hg' _ => ?_
  have eF : storageOf S' message.currentTarget = afterHead r c := funext hw.1
  have h0 : afterHead r c 0 = r 0 := by unfold afterHead; split <;> simp [setSlot]
  have h1 : afterHead r c 1#256 = r 1 := by unfold afterHead; split <;> simp [setSlot]
  refine Spec.consequence (hc.spec_excess hfork hstatic hpure hacc'
    (by rw [eF, h0, h1]; exact hex) hM (by omega)) (fun _ h => h) fun evm h => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by rw [h2, hmul], ?_, fun hf => by rw [h4 hf, hp]⟩
  have hw' := WritesStorage.trans hw h3
  rw [eF, deq_store max target r (afterHead r c) (by rw [hc']; rfl)] at hw'
  exact hw'

end DequeueTailCode

end EthLib.Execution.Blocks.RequestQueue
