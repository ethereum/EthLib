module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Fees.BlobBaseFee
public import EthLib.Execution.Proofs.Evm.Instructions.Arithmetic
public import EthLib.Execution.Proofs.Evm.Instructions.Bitwise
public import EthLib.Execution.Proofs.Evm.Logic.Log

/-!
# Proofs: what the request contracts share

The withdrawal request contract of [EIP-7002][eip-7002] keeps a queue of requests in its storage.

The consolidation request contract of [EIP-7251][eip-7251] keeps one as well.

Both keep the same four counters in the first four slots of their storage.

The EIPs compute on integers, and the code computes on words of 256 bits.

The two agree while no value reaches `2^256`.

The bounds that a theorem needs on the counters and on the fee come as hypotheses.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#withdrawal-request-contract
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#consolidation-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.RequestQueue

open EthLib.Base (U256)
open EthLib.Execution.Fees.BlobBaseFee (accum partialSum fakeExponential partialSum_le_of_le)

/-! ## The fee -/

/-- The excess that blocks any request before the first system call, `2^256 - 1`.

It is `EXCESS_INHIBITOR` of [EIP-7002][eip-7002] and of [EIP-7251][eip-7251].

[EIP-8282][eip-8282] calls the same value `INHIBITOR`.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#configuration
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer
[eip-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#constants -/
def EXCESS_INHIBITOR : U256 := BitVec.allOnes 256

/-- The fee to add a request at the excess `excess`, or none while the inhibitor holds.

It approximates `factor * e^(excess / fraction)` by the integer loop of `fake_exponential`.

A call from another address with no input and no value gets this fee. -/
def getFee (factor fraction : Nat) (hfraction : 0 < fraction) (excess : U256) : Option Nat :=
  if excess = EXCESS_INHIBITOR then none
  -- The fraction is positive, as the EIP divides by it.
  else some (fakeExponential factor excess.toNat fraction hfraction)

/-- What a call with the input `input` and the value `value` gets, when it adds no request.

With no input and no value, it gets the fee `fee` as a word, or none while the inhibitor holds. -/
def feeResult (fee : Option Nat) (input : ByteArray) (value : U256) : Option U256 :=
  if input.size = 0 ∧ value = 0 then fee.map (BitVec.ofNat 256) else none

/-- A call with the value `value` pays the fee `fee`: the fee is defined and at most the value. -/
def paysFee (fee : Option Nat) (value : U256) : Bool :=
  match fee with
  | some f => decide (f ≤ value.toNat)
  | none => false

/-- The loop of the fee stops within `m` steps, and computes on words with no overflow.

The loop of the code fixes the factor at 1. -/
def FeeFits (factor fraction excess m : Nat) : Prop :=
  -- Its accumulator is 0 at step `m`, and the sum of the accumulators before it is below `2^256`.
  accum factor excess fraction m = 0 ∧ partialSum factor excess fraction m < 2 ^ 256 ∧
    -- `fraction * (m + 1)`, which bounds every divisor of the loop, is below `2^256` too.
    --
    -- Each product of an accumulator before step `m` and the excess is below `2^256`.
    fraction * (m + 1) < 2 ^ 256 ∧ ∀ k < m, accum factor excess fraction k * excess < 2 ^ 256

/-- An excess whose loop of the fee fits in words is below `2^256`.

The factor and the fraction are positive, so the first accumulator is positive.

Its product with the excess is below `2^256`. -/
theorem lt_of_feeFits {factor fraction x m : Nat} (hfactor : 0 < factor) (hfraction : 0 < fraction)
    (h : FeeFits factor fraction x m) : x < 2 ^ 256 := by
  obtain ⟨h1, -, -, h4⟩ := h
  have hpos : 0 < accum factor x fraction 0 := Nat.mul_pos hfactor hfraction
  cases m with
  -- The loop cannot stop at step 0, since its first accumulator is not 0.
  | zero => omega
  | succ m =>
    have := h4 0 (by omega)
    have := Nat.le_mul_of_pos_left x hpos
    omega

/-! ## The storage

The first four slots hold the counters of the queue:

- slot 0 holds the excess of requests;
- slot 1 holds the number of requests added in the block;
- slots 2 and 3 hold the indices of the head and the tail of the queue.

The requests follow from slot 4, each in a fixed number of slots.
-/

/-- The storage `read` with the word `value` at the slot `key`.

As in the code, each slot and each value written to it is a word, modulo `2^256`. -/
def setSlot (read : U256 → U256) (key value : U256) (slot : U256) : U256 :=
  if slot = key then value else read slot

/-- The excess that the next fee starts from: the excess word, or 0 while the inhibitor holds. -/
def previousExcess (excess : U256) : Nat :=
  if excess = EXCESS_INHIBITOR then 0 else excess.toNat

/-- The excess after a block with `count` requests, for a target of `target` per block.

It is the previous excess plus the count, less the target, or 0 when that is not positive. -/
def newExcess (target : Nat) (excess count : U256) : Nat :=
  if previousExcess excess + count.toNat > target then
    previousExcess excess + count.toNat - target
  else 0

/-- The number of requests that a block takes from the queue: at most `max`.

It is 0 when the head is past the tail, where the code instead takes `max`. -/
def numDequeued (max : Nat) (read : U256 → U256) : Nat :=
  Nat.min ((read 3).toNat - (read 2).toNat) max

/-- The storage after a request of the words `words` is added, from the storage `read`.

A call adds a request when its input is a request and its value is at least the fee.

The writes come in this order, as in the EIP. -/
def afterAdd (size : Nat) (words : List U256) (read : U256 → U256) : U256 → U256 :=
  -- The request at the tail starts from slot 4, `size` slots per request.
  let start := 4 + read 3 * BitVec.ofNat 256 size
  -- The count of the block grows by one.
  let counted := setSlot read 1 (read 1 + 1)
  -- The words go to the slots of that request.
  let stored := (words.zipIdx.foldl fun r (word, j) => setSlot r (start + BitVec.ofNat 256 j) word)
    counted
  -- The tail then grows by one.
  setSlot stored 3 (read 3 + 1)

/-- The storage after the system call of a block, from the storage `read`.

The call takes at most `max` requests from the head, with a target of `target` per block. -/
def afterDequeue (max target : Nat) (read : U256 → U256) (slot : U256) : U256 :=
  let head := (read 2).toNat
  let tail := (read 3).toNat
  let next := head + numDequeued max read
  -- The excess is the new excess of the block.
  if slot = 0 then BitVec.ofNat 256 (newExcess target (read 0) (read 1))
  -- The count of the block is 0.
  else if slot = 1 then 0
  -- When the call empties the queue, the head and the tail go back to 0.
  --
  -- Otherwise the head moves past the requests it took.
  else if slot = 2 then (if next = tail then 0 else BitVec.ofNat 256 next)
  else if slot = 3 then (if next = tail then 0 else read 3)
  -- Every other slot keeps its word.
  else read slot

/-- The storage after the head of the queue moves past `count` requests, from the storage `read`.

When the head reaches the tail, the queue is empty, and the head and the tail go back to 0. -/
def afterHead (read : U256 → U256) (count : Nat) : U256 → U256 :=
  if (read 2).toNat + count = (read 3).toNat then setSlot (setSlot read 2 0) 3 0
  else setSlot read 2 (BitVec.ofNat 256 ((read 2).toNat + count))

/-- The writes of the system call give the storage after the requests are taken.

The head and the tail go back to 0 when the queue empties, and the head moves on otherwise.

Then the excess is updated and the count reset. -/
theorem deq_store (max target : Nat) (r : U256 → U256) (F : U256 → U256)
    (hF : F = if (r 2).toNat + numDequeued max r = (r 3).toNat then setSlot (setSlot r 2 0) 3 0
      else setSlot r 2 (BitVec.ofNat 256 ((r 2).toNat + numDequeued max r))) :
    setSlot (setSlot F 0 (BitVec.ofNat 256 (newExcess target (F 0) (F 1)))) 1 0 =
      afterDequeue max target r := by
  funext slot
  subst hF
  by_cases h : (r 2).toNat + numDequeued max r = (r 3).toNat
  · simp only [h, ite_true, setSlot, afterDequeue]
    by_cases h1 : slot = 1
    · simp [h1]
    · by_cases h0 : slot = 0
      · simp [h0]
      · by_cases h2 : slot = 2
        · simp [h2]
        · by_cases h3 : slot = 3
          · simp [h3]
          · simp_all
  · simp only [h, ite_false, setSlot, afterDequeue]
    by_cases h1 : slot = 1
    · simp [h1]
    · by_cases h0 : slot = 0
      · simp [h0]
      · by_cases h2 : slot = 2
        · simp [h2]
        · by_cases h3 : slot = 3
          · simp [h3]
          · simp_all

/-- The records of the first `k` requests from the head, in the order of the queue.

The record of a request is `record` of the storage `read` and its index in the queue. -/
def taken (record : (U256 → U256) → U256 → ByteArray) (read : U256 → U256) (k : Nat) :
    ByteArray :=
  (List.range k).foldl (fun acc i => acc ++ record read (read 2 + BitVec.ofNat 256 i)) .empty

/-- The requests that the system call of a block returns, from the storage `read`.

They are the records of the at most `max` requests that the block takes from the head. -/
def dequeued (max : Nat) (record : (U256 → U256) → U256 → ByteArray) (read : U256 → U256) :
    ByteArray :=
  taken record read (numDequeued max read)

/-- The counters meet the bounds under which the code computes as the EIP.

The head of the queue is not past its tail.

The previous excess plus the count of the block is below `2^256`. -/
def Bounded (read : U256 → U256) : Prop :=
  (read 2).toNat ≤ (read 3).toNat ∧ previousExcess (read 0) + (read 1).toNat < 2 ^ 256

/-- The records of the first `k + 1` requests from the head.

They are the records of the first `k`, then the record of request `k`. -/
theorem taken_succ (record : (U256 → U256) → U256 → ByteArray) (read : U256 → U256) (k : Nat) :
    taken record read (k + 1) =
      taken record read k ++ record read (read 2 + BitVec.ofNat 256 k) := by
  rw [taken, taken, List.range_succ, List.foldl_append]
  rfl

/-- The records of `k` requests have `size * k` bytes, when each record has `size` bytes. -/
theorem size_taken {record : (U256 → U256) → U256 → ByteArray} {size : Nat}
    (h : ∀ read index, (record read index).size = size) (read : U256 → U256) (k : Nat) :
    (taken record read k).size = size * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [taken_succ, ByteArray.size_append, ih, h, Nat.mul_succ]

/-! ## Records between the head and the tail -/

section Records

variable {width : Nat} {words : List U256} {read : U256 → U256}

/-- The first slot of request `i`, in natural numbers before conversion to a word. -/
def firstSlot (width i : Nat) : Nat := 4 + i * width

private theorem slot_eq (width : Nat) (tail : U256) (j : Nat) :
    4 + tail * BitVec.ofNat 256 width + BitVec.ofNat 256 j =
      BitVec.ofNat 256 (firstSlot width tail.toNat + j) := by
  simp only [firstSlot, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rfl

-- The remaining writes start at offset `j` in the new record.
private def writeWords (start j : Nat) (ws : List U256) (r : U256 → U256) :=
  (ws.zipIdx j).foldl (fun s (word, k) =>
    setSlot s (BitVec.ofNat 256 (start + k)) word) r

private theorem writeWords_before {start j : Nat} {slot : U256}
    (hfit : start + j + words.length ≤ 2 ^ 256) (hlt : slot.toNat < start + j) :
    writeWords start j words read slot = read slot := by
  induction words generalizing j read with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at hfit
    have hne : slot ≠ BitVec.ofNat 256 (start + j) := by
      intro h
      rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
      omega
    rw [show writeWords start j (w :: ws) read =
      writeWords start (j + 1) ws (setSlot read (BitVec.ofNat 256 (start + j)) w) by rfl,
      ih (by omega) (by omega), setSlot, ite_eq_right hne]

private theorem writeWords_at {start j k : Nat}
    (hfit : start + j + words.length ≤ 2 ^ 256) (hk : k < words.length) :
    writeWords start j words read (BitVec.ofNat 256 (start + j + k)) = words[k] := by
  induction words generalizing j read k with
  | nil => contradiction
  | cons w ws ih =>
    simp only [List.length_cons] at hfit
    rw [show writeWords start j (w :: ws) read =
      writeWords start (j + 1) ws (setSlot read (BitVec.ofNat 256 (start + j)) w) by rfl]
    cases k with
    | zero =>
      -- Later words cannot overwrite this one.
      rw [writeWords_before (by omega) (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)]
      simp [setSlot]
    | succ k =>
      rw [show start + j + (k + 1) = start + (j + 1) + k by omega,
        ih (by omega) (by simpa using hk), List.getElem_cons_succ]

private theorem afterAdd_eq_words :
    afterAdd width words read =
      setSlot (writeWords (firstSlot width (read 3).toNat) 0 words
        (setSlot read 1 (read 1 + 1))) 3 (read 3 + 1) := by
  simp only [afterAdd, slot_eq, writeWords]

/-- The new request occupies the old tail, even if a drained queue left words there. -/
theorem afterAdd_word {j : Nat} (hlen : words.length = width)
    (hfit : firstSlot width (read 3).toNat + width ≤ 2 ^ 256) (hj : j < words.length) :
    afterAdd width words read (4 + read 3 * BitVec.ofNat 256 width + BitVec.ofNat 256 j) =
      words[j] := by
  have h4 : 4 ≤ firstSlot width (read 3).toNat := Nat.le_add_right _ _
  rw [afterAdd_eq_words, slot_eq, setSlot, ite_eq_right]
  · exact writeWords_at (by omega) hj
  · intro h
    have he := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he
    change _ = 3 at he
    omega

/-- Reading a record uses only the slots of that record. -/
def ReadsRecord (width : Nat) (record : (U256 → U256) → U256 → ByteArray) : Prop :=
  ∀ (r s : U256 → U256) (i : Nat),
    (∀ j, j < width → r (BitVec.ofNat 256 (firstSlot width i + j)) =
      s (BitVec.ofNat 256 (firstSlot width i + j))) →
    record r (BitVec.ofNat 256 i) = record s (BitVec.ofNat 256 i)

/-- The live records, oldest first, excluding any words left behind after a drain. -/
def pending (record : (U256 → U256) → U256 → ByteArray) (r : U256 → U256) : List ByteArray :=
  (List.range ((r 3).toNat - (r 2).toNat)).map fun k =>
    record r (BitVec.ofNat 256 ((r 2).toNat + k))

variable {record : (U256 → U256) → U256 → ByteArray}

private theorem slot_lt {i tail j : Nat} (hi : i < tail) (hj : j < width) :
    firstSlot width i + j < firstSlot width tail := by
  have h := Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at h
  unfold firstSlot
  omega

/-- An addition keeps all live records and appends the record at the old tail. -/
theorem pending_afterAdd
    -- Each record reads only its own words.
    (locality : ReadsRecord width record)
    -- The new record fills one or more slots.
    (hw : 0 < width) (hlen : words.length = width)
    -- The head has not passed the tail.
    (horder : (read 2).toNat ≤ (read 3).toNat)
    -- All slots up to and including the new record fit.
    (hfit : firstSlot width (read 3).toNat + width ≤ 2 ^ 256) :
    -- The old records stay in order.
    pending record (afterAdd width words read) = pending record read ++
      -- The last record is the only new one.
      [record (afterAdd width words read) (read 3)] := by
  have h4 : 4 ≤ firstSlot width (read 3).toNat := Nat.le_add_right _ _
  have keep (slot : U256) (h : slot.toNat < firstSlot width (read 3).toNat)
      (h1 : slot ≠ 1) (h3 : slot ≠ 3) :
      afterAdd width words read slot = read slot := by
    rw [afterAdd_eq_words, setSlot, ite_eq_right h3, writeWords_before (by omega) (by omega),
      setSlot, ite_eq_right h1]
  have head := keep 2 (by change 2 < _; omega) (by decide) (by decide)
  have tail : (afterAdd width words read 3).toNat = (read 3).toNat + 1 := by
    have := Nat.le_mul_of_pos_right (read 3).toNat hw
    unfold firstSlot at hfit
    rw [afterAdd_eq_words, setSlot, ite_eq_left rfl, BitVec.toNat_add,
      show (1 : U256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [pending, pending, head, tail, Nat.succ_sub horder, List.range_succ,
    List.map_append, List.map_singleton, Nat.add_sub_of_le horder]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 1
  apply List.map_congr_left
  intro k hk
  apply locality
  intro j hj
  have h := slot_lt (tail := (read 3).toNat) (i := (read 2).toNat + k)
    (by have := List.mem_range.mp hk; omega) hj
  have hb : 4 ≤ firstSlot width ((read 2).toNat + k) := Nat.le_add_right _ _
  apply keep
  · rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  all_goals
    intro e
    have he := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he
    simp only [BitVec.reduceToNat] at he
    omega

/-- The bytes that the system call returns concatenate the oldest records up to the limit. -/
theorem dequeued_eq_take (max : Nat) :
    dequeued max record read =
      ((pending record read).take max).foldl (· ++ ·) ByteArray.empty := by
  rw [pending, ← List.map_take, List.take_range, List.foldl_map, Nat.min_comm]
  simp only [dequeued, taken, numDequeued, BitVec.ofNat_add, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- Only the undelivered suffix remains live, even when both queue pointers reset. -/
theorem pending_afterDequeue
    -- The limit and target of the contract.
    (max target : Nat)
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The head has not passed the tail.
    (horder : (read 2).toNat ≤ (read 3).toNat)
    -- The slots of every live record fit.
    (hfit : firstSlot width (read 3).toNat ≤ 2 ^ 256) :
    -- The records still in storage start after the returned prefix.
    pending record (afterDequeue max target read) = (pending record read).drop max := by
  let next := (read 2).toNat + numDequeued max read
  have hmin : next = (read 2).toNat + min ((read 3).toNat - (read 2).toNat) max := rfl
  have hn : next ≤ (read 3).toNat := by omega
  have head : afterDequeue max target read 2 =
      if next = (read 3).toNat then 0 else BitVec.ofNat 256 next := by
    simp [afterDequeue, next]
  have tail : afterDequeue max target read 3 =
      if next = (read 3).toNat then 0 else read 3 := by
    simp [afterDequeue, next]
  unfold pending
  rw [head, tail]
  by_cases drain : next = (read 3).toNat
  · rw [ite_eq_left drain, ite_eq_left drain, List.drop_eq_nil_of_le]
    · rfl
    · simp only [List.length_map, List.length_range]
      omega
  -- With records left, the head advances by the full limit and the tail stays.
  have he : next = (read 2).toNat + max := by omega
  rw [ite_eq_right drain, ite_eq_right drain, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := (read 3).isLt; omega)]
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_map, List.length_range]
    omega
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range, ← Nat.add_assoc, ← he]
  apply locality
  intro j hj
  have h := slot_lt (tail := (read 3).toNat) (i := next + i) (by omega) hj
  have hb : 4 ≤ firstSlot width (next + i) := Nat.le_add_right _ _
  -- All four counter writes are below this slot.
  have h4 : 4 ≤ (BitVec.ofNat 256 (firstSlot width (next + i) + j)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [afterDequeue]
  repeat' split
  all_goals first | rfl | (rename_i e; rw [e] at h4; exact absurd h4 (by decide))

end Records

/-! ## Blocks of a code stored as a number -/

section Blocks

open EthLib.Execution.Evm.Logic

/-- Whether the code stored in `n`, of `len` bytes, holds `width` bytes of `number` from `o`.

It skips the positions in `skip`, which hold constants. -/
def holdsExcept (n len o number width : Nat) (skip : List Nat) : Bool :=
  (List.range width).all fun i =>
    skip.contains i || NatCode.natByte n len (o + i) == NatCode.natByte number width i

/-- When the check passes, the code holds the bytes outside the skipped positions. -/
theorem getElem_of_holdsExcept {n len o number width : Nat} {skip : List Nat}
    (hcheck : holdsExcept n len o number width skip = true) {i : Nat}
    (h : o + i < (NatCode.ofNat n len).size) (hi : i < width) (hs : i ∉ skip) :
    (NatCode.ofNat n len)[o + i] = NatCode.natByte number width i := by
  rw [NatCode.getElem_ofNat]
  simp only [holdsExcept, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hcheck
  rcases hcheck i hi with hm | he
  · exact absurd hm hs
  · exact he

end Blocks

/-! ## A tactic for the records of a code -/

section RecordFields

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

/-- Proves every open field of a record of facts about a code `c` stored as one number.

The caller first proves each fact about all the bytes of a range, and proves or opens inner records.

A goal that no branch proves fails, with the error of `bytes`. -/
scoped syntax "queue_fields " ident " (" tacticSeq ")" " (" tacticSeq ")" : tactic

macro_rules
  | `(tactic| queue_fields $c ($bytes) ($dest)) => `(tactic| all_goals first
      -- A bound with `<` or `≤` follows from the size of `c`, or by `decide`.
      | ((first | show _ < _ | show _ ≤ _)
         first | (simp [$c:ident, NatCode.size_ofNat]; done) | decide)
      -- A jump destination goes to `dest`.
      | (with_reducible show isValidJumpDest _ _ = true; ($dest))
      -- Every other goal, such as a byte or a PUSH, goes to `bytes`.
      | ($bytes))

end RecordFields

/-! ## The caller check in the code -/

section SystemJump

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

/-- A code starts with the check of its caller, and jumps to `system` for the system address.

Its first bytes are CALLER, PUSH20 of the system address, and EQ.

A PUSH of `w` bytes then gives `system`, and a JUMPI at byte `24 + w` jumps there. -/
structure SystemJumpCode (code : ByteArray) (w system : Nat) : Prop where
  -- The bytes lie inside the code, the PUSH has 1 to 32 bytes, and `system` fits in two bytes.
  size_le : 25 + w ≤ code.size
  width_pos : 0 < w
  width_le : w ≤ 32
  system_lt : system < 2 ^ 16
  byte0 : code[0]'(by omega) = 0x33
  byte1 : code[1]'(by omega) = 0x73
  push1 : pushData code 1 20 = BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe
  byte22 : code[22]'(by omega) = 0x14
  -- The PUSH of `w` bytes, with the word `system`.
  byte23 : code[23]'(by omega) = UInt8.ofNat (0x5f + w)
  push23 : pushData code 23 w = BitVec.ofNat 256 system
  jumpi : code[24 + w]'(by omega) = 0x57
  -- The byte `system` is a valid jump destination.
  dest_system : isValidJumpDest (validJumpDestinations code) system = true

end SystemJump

/-! ## The revert in the code -/

section Revert

open EthLib.Base (Fork)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer revertEmpty)

/-- A code reverts from `revert`: JUMPDEST, PUSH0, PUSH0 and REVERT, where a jump may land. -/
structure RevertCode (code : ByteArray) (revert : Nat) : Prop where
  -- The four bytes lie inside the code, and `revert` fits in two bytes.
  lt : revert < 2 ^ 16
  end_lt : revert + 3 < code.size
  dest : isValidJumpDest (validJumpDestinations code) revert = true
  byte0 : code[revert]'(by omega) = 0x5b
  byte1 : code[revert + 1]'(by omega) = 0x5f
  byte2 : code[revert + 1 + 1]'(by omega) = 0x5f
  byte3 : code[revert + 1 + 2]'(by omega) = 0xfd

namespace RevertCode

variable {code : ByteArray} {revert : Nat} (hc : RevertCode code revert)
  {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

include hc

/-- From `revert`, the code reverts with no output and keeps the state. -/
theorem run {stack : List U256} (hfork : .shapella ≤ fork) (hstack : stack.length ≤ 6)
    (hgas : 10 ≤ gas) :
    Spec fork (At code message revert stack .empty gas state substate returnData)
      (Answer state none) := by
  have := hc.end_lt
  refine Triple.seq (jumpdest (by omega) hc.byte0 (by omega)) ?_
  exact revertEmpty hfork (by omega) hc.byte1 hc.byte2 hc.byte3
    (by simp only [STACK_LIMIT]; omega) (by omega)

/-- JUMPI to `revert`, on a condition that is not 0, reverts with no output. -/
theorem jumpi {pc : Nat} {condition : U256} {rest : List U256} (hfork : .shapella ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x57) (hcond : condition ≠ 0)
    (hstack : rest.length ≤ 6) (hgas : 20 ≤ gas) :
    Spec fork (At code message pc (BitVec.ofNat 256 revert :: condition :: rest) .empty gas state
      substate returnData) (Answer state none) := by
  have hr : (BitVec.ofNat 256 revert).toNat = revert := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.lt; omega)]
  refine Triple.seq (jumpi_taken hlt hbyte (by omega) hcond (by rw [hr]; exact hc.dest)) ?_
  rw [hr]
  exact hc.run hfork hstack (by omega)

end RevertCode

end Revert

/-! ## The loop of the fee in the code -/

section FeeLoop

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Fees.BlobBaseFee (fakeExponential_eq_partialSum)

/-- The 44 bytes of the loop of the fee, the first byte highest.

They start the accumulator, run the loop of the fee, and leave the fee on the stack.

Bytes 14 and 33 hold its two jump destinations, here for a loop from byte 69. -/
def FEE_LOOP_NUMBER : Nat :=
  0x600182026001905f5b5f82111560685781019083028483029004916001019190604d565b9093900492505050

/-- A code runs the loop of the fee from byte `o + 69` to byte `o + 112`.

The EIP-7002 and EIP-7251 contracts hold it at `o = 0`, and the builder exit contract at 22.

Its bytes there are those of the loop, but for two jump destinations, which move by `o`. -/
structure FeeLoopCode (code : ByteArray) (o : Nat) : Prop where
  -- The bytes lie inside the code, and each jump destination fits in one byte.
  size : o + 113 ≤ code.size
  dest_lt : o + 104 < 256
  byte : ∀ i (h : o + i < code.size), 69 ≤ i → i < 113 → i ≠ 83 → i ≠ 102 →
    code[o + i] = NatCode.natByte FEE_LOOP_NUMBER 44 (i - 69)
  -- The word 1 three times, and the jump destinations `o + 104` and `o + 77`.
  push69 : pushData code (o + 69) 1 = BitVec.ofNat 256 1
  push73 : pushData code (o + 73) 1 = BitVec.ofNat 256 1
  push82 : pushData code (o + 82) 1 = BitVec.ofNat 256 (o + 104)
  push96 : pushData code (o + 96) 1 = BitVec.ofNat 256 1
  push101 : pushData code (o + 101) 1 = BitVec.ofNat 256 (o + 77)
  -- Bytes `o + 77` and `o + 104` are valid jump destinations.
  dest77 : isValidJumpDest (validJumpDestinations code) (o + 77) = true
  dest104 : isValidJumpDest (validJumpDestinations code) (o + 104) = true

/-- The data of a PUSH1 in a code stored as a number is the next byte of the number. -/
private theorem pushData_one_ofNat {n size pc b : Nat} (h : pc + 1 < size)
    (hb : NatCode.natByte n size (pc + 1) = UInt8.ofNat b) (hb' : b < 256) :
    pushData (NatCode.ofNat n size) pc 1 = BitVec.ofNat 256 b := by
  rw [NatCode.pushData_ofNat n size pc 1 h]
  simp only [NatCode.natByte, h, ↓reduceIte] at hb
  have := congrArg UInt8.toNat hb
  simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_eq_of_lt hb'] at this
  rw [Nat.pow_one, this]

/-- A code stored as a number runs the loop of the fee from byte `o + 69`, by a check of its bytes.

The check skips the two jump destinations, which the two pushes give. -/
theorem FeeLoopCode.of_ofNat {n size o : Nat} (hsize : o + 113 ≤ size) (hdest : o + 104 < 256)
    (hcheck : holdsExcept n size (o + 69) FEE_LOOP_NUMBER 44 [14, 33] = true)
    (h82 : pushData (NatCode.ofNat n size) (o + 82) 1 = BitVec.ofNat 256 (o + 104))
    (h101 : pushData (NatCode.ofNat n size) (o + 101) 1 = BitVec.ofNat 256 (o + 77))
    (h77 : isValidJumpDest (validJumpDestinations (NatCode.ofNat n size)) (o + 77) = true)
    (h104 : isValidJumpDest (validJumpDestinations (NatCode.ofNat n size)) (o + 104) = true) :
    FeeLoopCode (NatCode.ofNat n size) o := by
  -- The check gives each byte of the loop but the two jump destinations.
  have hb : ∀ i, i < 44 → i ≠ 14 → i ≠ 33 →
      NatCode.natByte n size (o + 69 + i) = NatCode.natByte FEE_LOOP_NUMBER 44 i := by
    intro i hi h1 h2
    have := getElem_of_holdsExcept hcheck (i := i) (by rw [NatCode.size_ofNat]; omega) hi
      (by simp; omega)
    rwa [NatCode.getElem_ofNat] at this
  refine ⟨by rw [NatCode.size_ofNat]; exact hsize, hdest, fun i h h1 h2 h3 h4 => ?_,
    pushData_one_ofNat (by omega) (hb 1 (by decide) (by decide) (by decide)) (by decide),
    pushData_one_ofNat (by omega) (by rw [show o + 73 + 1 = o + 69 + 5 by omega,
      hb 5 (by decide) (by decide) (by decide)]; rfl) (by decide), h82,
    pushData_one_ofNat (by omega) (by rw [show o + 96 + 1 = o + 69 + 28 by omega,
      hb 28 (by decide) (by decide) (by decide)]; rfl) (by decide), h101, h77, h104⟩
  rw [NatCode.getElem_ofNat, ← hb (i - 69) (by omega) (by omega) (by omega),
    show o + 69 + (i - 69) = o + i by omega]

variable {fork : EthLib.Base.Fork} {code : ByteArray} {o : Nat} {message : Message fork}
  {memory : ByteArray} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option hygiene false in
/-- Runs one step of the loop of the fee, from the facts of `hc` and `hl`. -/
local macro "loop_step" : tactic => `(tactic| evm_step [hc.byte, hl, hc.push69, hc.push73,
  hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff,
  not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte of the loop of the fee, from the facts of `hc` and `hl`. -/
local macro "loop_code" : tactic => `(tactic| evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff,
  Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc])

/-- A jump destination of the loop, as a word, gives back its position. -/
private theorem FeeLoopCode.toNat_dest (hc : FeeLoopCode code o) {k : Nat} (hk : k ≤ 104) :
    (BitVec.ofNat 256 (o + k)).toNat = o + k := by
  have := hc.dest_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- At the head of the loop at byte `o + 77`, an accumulator of 0 leaves the loop. -/
theorem feeLoop_exit
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The code runs the loop of the fee from byte `o + 69`.
    (hc : FeeLoopCode code o)
    -- The excess `x`, the fraction `d`, the step `j` and the gas `g`.
    {x : U256} {d j g : Nat}
    -- The fraction is positive.
    (hpos : 0 < d)
    -- The accumulator at step `j` is 0.
    (hacc : accum 1 x.toNat d j = 0)
    -- The sum of the first `j` accumulators is less than `2^256`.
    (hps : partialSum 1 x.toNat d j < 2 ^ 256)
    -- The fraction is less than `2^256`.
    (hd : d < 2 ^ 256)
    -- The frame has at least 49 gas.
    (hg : 49 ≤ g) :
    -- The frame starts at the head with the sum, the accumulator, `j + 1`, `x` and `d` stacked.
    Hoare fork (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d j),
        BitVec.ofNat 256 (accum 1 x.toNat d j), BitVec.ofNat 256 (j + 1), x, BitVec.ofNat 256 d]
        memory g state substate returnData)
      -- It divides the sum by the fraction and reaches byte `o + 113` with the fee, for 49 gas.
      (At code message (o + 113) [BitVec.ofNat 256 (fakeExponential 1 x.toNat d hpos)] memory
        (g - 49) state substate returnData) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun i h => by have := hc.size; omega
  rw [hacc]
  iterate 6 loop_step
  -- The accumulator is 0, so the JUMPI at byte `o + 84` lands at `o + 104`.
  refine Triple.seq (jumpi_taken (hl 84 (by decide)) (by loop_code) (by omega) (by decide)
    (by rw [hc.toNat_dest (by decide)]; exact hc.dest104)) ?_
  rw [hc.toNat_dest (by decide)]
  iterate 9 loop_step
  refine reshape ?_ rfl rfl
  rw [fakeExponential_eq_partialSum hacc, div_ofNat hps hd]

/-- At the head of the loop at byte `o + 77`, a run of the loop adds the accumulator to the sum. -/
theorem feeLoop_body
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The code runs the loop of the fee from byte `o + 69`.
    (hc : FeeLoopCode code o)
    -- The excess `x`, the fraction `d`, the step `j` and the gas `g`.
    {x : U256} {d j g : Nat}
    -- The accumulator at step `j` is not 0.
    (hacc : accum 1 x.toNat d j ≠ 0)
    -- The product of that accumulator and the excess is less than `2^256`.
    (hmul : accum 1 x.toNat d j * x.toNat < 2 ^ 256)
    -- The sum of the first `j + 1` accumulators is less than `2^256`.
    (hps : partialSum 1 x.toNat d (j + 1) < 2 ^ 256)
    -- The divisor, the fraction times `j + 1`, is less than `2^256`.
    (hd : d * (j + 1) < 2 ^ 256)
    -- The frame has at least 87 gas.
    (hg : 87 ≤ g) :
    -- The frame starts at the head with the sum, the accumulator, `j + 1`, `x` and `d` stacked.
    Hoare fork (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d j),
        BitVec.ofNat 256 (accum 1 x.toNat d j), BitVec.ofNat 256 (j + 1), x, BitVec.ofNat 256 d]
        memory g state substate returnData)
      -- It comes back to the head with the stack of step `j + 1`, for 87 gas.
      (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d (j + 1)),
        BitVec.ofNat 256 (accum 1 x.toNat d (j + 1)), BitVec.ofNat 256 (j + 1 + 1), x,
        BitVec.ofNat 256 d] memory (g - 87) state substate returnData) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun i h => by have := hc.size; omega
  have ha : accum 1 x.toNat d j < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hps
  have hz : isZero (greaterThan (BitVec.ofNat 256 (accum 1 x.toNat d j)) 0) = 0 := by
    simp [isZero, greaterThan, Nat.mod_eq_of_lt ha, Nat.pos_of_ne_zero hacc]
  iterate 23 loop_step
  -- The JUMP at byte `o + 103` goes back to the head at `o + 77`.
  refine Triple.seq (jump (hl 103 (by decide)) (by loop_code) (by omega)
    (by rw [hc.toNat_dest (by decide)]; exact hc.dest77)) ?_
  rw [hc.toNat_dest (by decide)]
  have e1 : mul x (BitVec.ofNat 256 (accum 1 x.toNat d j)) =
      BitVec.ofNat 256 (accum 1 x.toNat d j * x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mul_comm]
  have e2 : mul (BitVec.ofNat 256 (j + 1)) (BitVec.ofNat 256 d) =
      BitVec.ofNat 256 (d * (j + 1)) := by
    rw [mul, BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  refine reshape ?_ rfl (by omega)
  rw [e1, e2, div_ofNat hmul hd, add, add, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
    Nat.add_comm (accum _ _ _ _), Nat.add_comm 1 (j + 1)]
  rfl

/-- From the head of the loop at byte `o + 77`, after `j` of the `m` steps, the loop ends. -/
theorem feeLoop_head
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The code runs the loop of the fee from byte `o + 69`.
    (hc : FeeLoopCode code o)
    -- The excess `x`, the fraction `d` and the step count `m`.
    {x : U256} {d m : Nat}
    -- The fraction is positive.
    (hpos : 0 < d)
    -- The loop of the fee stops within `m` steps and computes on words with no overflow.
    (hfits : FeeFits 1 d x.toNat m)
    -- The number `n` of steps left.
    (n : Nat) :
    -- Take a step `j` with `n` steps left and a gas `g` of at least 49 plus 87 per step left.
    ∀ j g, j + n = m → 49 + 87 * n ≤ g →
    -- The frame starts at the head with the sum, the accumulator, `j + 1`, `x` and `d` stacked.
    Hoare fork (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d j),
        BitVec.ofNat 256 (accum 1 x.toNat d j), BitVec.ofNat 256 (j + 1), x, BitVec.ofNat 256 d]
        memory g state substate returnData)
      -- It reaches byte `o + 113` with the fee, for at most 49 gas plus 87 per step left.
      (fun evm => ∃ g', g - (49 + 87 * n) ≤ g' ∧ At code message (o + 113)
        [BitVec.ofNat 256 (fakeExponential 1 x.toNat d hpos)] memory g' state substate returnData
          evm) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hfits
  have hd : d < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right d (Nat.succ_pos m)) hf3
  intro j g hj hg
  have hcost : ∀ k, Triple.loopCost (fun _ => 87) k = 87 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Triple.loopCost, ih]; omega
  -- The invariant is at the head after `m - k` runs, or at the end when the loop left early.
  refine Triple.consequence (Triple.loop_gas (S := Step fork)
    (I := fun k g evm => k ≤ n ∧ (At code message (o + 77)
        [BitVec.ofNat 256 (partialSum 1 x.toNat d (m - k)),
          BitVec.ofNat 256 (accum 1 x.toNat d (m - k)), BitVec.ofNat 256 (m - k + 1), x,
          BitVec.ofNat 256 d] memory g state substate returnData evm ∨
      ∃ g', g ≤ g' + (87 * k + 49) ∧ At code message (o + 113)
        [BitVec.ofNat 256 (fakeExponential 1 x.toNat d hpos)] memory g' state substate returnData
          evm))
    (Q := fun g evm => ∃ g', g ≤ g' ∧ At code message (o + 113)
      [BitVec.ofNat 256 (fakeExponential 1 x.toNat d hpos)] memory g' state substate returnData evm)
    (cost := fun _ => 87) (exitCost := 49) ?body ?exit n g (by rw [hcost]; omega))
    ?pre ?post
  · intro k g hk evm ⟨hkn, h⟩
    rcases h with h | ⟨g', hg', h⟩
    · by_cases hacc : accum 1 x.toNat d (m - (k + 1)) = 0
      · obtain ⟨after, hr, hq⟩ := feeLoop_exit hfork hc hpos hacc
          (Nat.lt_of_le_of_lt (partialSum_le_of_le (by omega)) hf2) hd (by omega) evm h
        exact ⟨after, hr, by omega, Or.inr ⟨_, by omega, hq⟩⟩
      · obtain ⟨mid, hr, hq⟩ := feeLoop_body hfork hc hacc (hf4 _ (by omega))
          (Nat.lt_of_le_of_lt (partialSum_le_of_le (by omega)) hf2)
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (by omega)) hf3) (by omega) evm h
        exact ⟨mid, hr, by omega, Or.inl (by rw [show m - k = m - (k + 1) + 1 by omega]; exact hq)⟩
    · exact ⟨evm, .refl evm, by omega, Or.inr ⟨g', by omega, h⟩⟩
  · intro g hg evm ⟨_, h⟩
    rcases h with h | ⟨g', hg', h⟩
    · rw [Nat.sub_zero] at h
      obtain ⟨after, hr, hq⟩ := feeLoop_exit hfork hc hpos hf1 hf2 hd hg evm h
      exact ⟨after, hr, _, Nat.le_refl _, hq⟩
    · exact ⟨evm, .refl evm, g', by omega, h⟩
  · exact fun evm h => ⟨Nat.le_refl _, Or.inl (by rw [show m - n = j by omega]; exact h)⟩
  · intro evm ⟨g', hg', h⟩
    refine ⟨g', ?_, h⟩
    simp only [hcost] at hg'
    omega

/-- From byte `o + 69`, the code computes the fee of the excess `x`, with the fraction `d`.

The loop of the fee stops within `m` steps with no overflow.

The run reaches byte `o + 113` with the fee alone on the stack.

It pays at most 68 gas, and 87 more for each step. -/
theorem feeLoop (hfork : .shapella ≤ fork) (hc : FeeLoopCode code o) {x : U256} {d m g : Nat}
    (hpos : 0 < d) (hfits : FeeFits 1 d x.toNat m) (hg : 68 + 87 * m ≤ g) :
    Hoare fork (At code message (o + 69) [x, BitVec.ofNat 256 d] memory g state substate
        returnData)
      (fun evm => ∃ g', g - (68 + 87 * m) ≤ g' ∧ At code message (o + 113)
        [BitVec.ofNat 256 (fakeExponential 1 x.toNat d hpos)] memory g' state substate returnData
          evm) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun i h => by have := hc.size; omega
  iterate 6 loop_step
  have e : mul (BitVec.ofNat 256 d) 1#256 = BitVec.ofNat 256 (accum 1 x.toNat d 0) := by
    rw [mul, BitVec.ofNat_mul_ofNat, accum, Nat.mul_comm]
  refine Triple.seq (reshape (s' := [BitVec.ofNat 256 (partialSum 1 x.toNat d 0),
    BitVec.ofNat 256 (accum 1 x.toNat d 0), BitVec.ofNat 256 (0 + 1), x, BitVec.ofNat 256 d])
    (by rw [e]; rfl) rfl rfl) ?_
  exact Triple.consequence (feeLoop_head hfork hc hpos hfits m 0 _ (by omega) (by omega))
    (fun _ h => h) fun _ ⟨g', hg', h⟩ => ⟨g', by omega, h⟩

end FeeLoop

/-! ## Writes of the storage in the code -/

section Writes

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage sloadPrice_le)

variable {fork : EthLib.Base.Fork} {code : ByteArray} {message : Message fork}
  {memory : ByteArray} {substate : Substate} {returnData : ByteArray}

/-- From Berlin, SSTORE writes `new` at the slot `key` with a conservative one-counter budget. -/
theorem sstore_writes
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The counter, the slot, the word, the rest of the stack, the gas and the state.
    {pc : Nat}
    {key new : U256} {rest : List U256} {gas : Nat} {S : State.TransactionState}
    -- The counter `pc` is within the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The budget is 25,000 gas before Glamsterdam and 125,000 from Glamsterdam.
    (hgas : 25000 * storageGasScale fork ≤ gas) :
    -- Some state `S'` changes one slot; other storage, the accounts and the codes stay.
    ∃ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' ∧
      -- It keeps the words of storage from before the transaction.
      S'.getStorageOriginal = S.getStorageOriginal ∧
      -- From `pc`, with `key` and `new` above `rest`, the SSTORE step leads to a frame as below.
      Hoare fork (At code message pc (key :: new :: rest) memory gas S substate returnData)
        -- It pays at most 22,100 gas before Glamsterdam and 110,500 from it.
        fun evm => ∃ g ss, gas ≤ g + 22100 * storageGasScale fork ∧
          -- It keeps the logs.
          ss.logs = substate.logs ∧
          -- The frame is at `pc + 1` with `rest` on the stack and the state `S'`.
          At code message (pc + 1) rest memory g S' ss returnData evm := by
  have hscale := one_le_storageGasScale fork
  have hcost := sstoreTotalCost_le hfork
    (S.getStorageOriginal message.currentTarget (U256.toBeBytes key))
    (S.getStorage message.currentTarget (U256.toBeBytes key)) new
    (AccessKind.of (U256.toBeBytes key) (substate.accessedStorageKeys.getD message.currentTarget ∅))
  obtain ⟨S', hs, ho, horig, ha, hc, -, h⟩ := sstore_of_account (code := code) (pc := pc)
    (gas := gas) (rest := rest) (key := key) (new := new) (memory := memory)
    (substate := substate) (returnData := returnData) hfork hlt hbyte hstatic rfl
    (by simp only [GasCosts.CALL_STIPEND]; omega) (by omega) hacc
  refine ⟨S', ⟨fun slot => ?_, fun o k hne => ho o k (.inl hne), ha, hc⟩, horig,
    Triple.consequence h (fun _ h => h) fun evm h => by
      refine ⟨_, _, ?_, ?_, h⟩
      · omega
      · rfl⟩
  unfold storageOf setSlot
  by_cases hk : slot = key
  · subst hk
    simp only [ite_true]
    exact hs
  · simp only [hk, ite_false]
    exact ho _ _ (.inr fun e => hk (U256.toBeBytes_inj e))

/-- SSTORE of `new` at the slot `key`, followed by a specification from the frame after it. -/
theorem sstore_then
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The counter, the slot, the word, the rest of the stack, the gas, the state and the goal.
    {pc : Nat}
    {key new : U256} {rest : List U256} {gas : Nat} {S : State.TransactionState}
    {Q : Evm fork Nat → Prop}
    -- The counter `pc` is within the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The scaled write budget is 25,000 gas before Glamsterdam and 125,000 from it.
    (hgas : 25000 * storageGasScale fork ≤ gas)
    -- Take each state `S'` that writes the slot and keeps the rest.
    (next : ∀ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' →
      -- The account of the contract still exists in `S'`.
      (S'.getAccountOptional message.currentTarget).isSome = true → ∀ g ss,
      -- The step paid at most 22,100 gas before Glamsterdam and 110,500 from it.
      gas ≤ g + 22100 * storageGasScale fork →
      -- The step kept the logs.
      ss.logs = substate.logs →
      -- From `pc + 1`, with `rest` on the stack and the state `S'`, the code ends in `Q`.
      Spec fork (At code message (pc + 1) rest memory g S' ss returnData) Q) :
    -- Then the code from `pc`, with `key` and `new` above `rest` on the stack, ends in `Q`.
    Spec fork (At code message pc (key :: new :: rest) memory gas S substate returnData) Q := by
  obtain ⟨S', hw, -, h⟩ := sstore_writes (rest := rest) (memory := memory) (substate := substate)
    (returnData := returnData) hfork hlt hbyte hstatic hacc hgas
  exact Triple.seq h (Triple.of_gas_logs fun g ss hg hl =>
    next S' hw (by rw [hw.2.2.1]; exact hacc) g ss hg hl)

/-- From Berlin, SLOAD of the slot `key`, followed by a specification from the frame after it.

It pushes the word of the slot, records the read, and pays at most 2,100 gas. -/
theorem sload_then (hfork : .berlin ≤ fork) {pc : Nat} {key : U256} {rest : List U256}
    {gas : Nat} {S : State.TransactionState} {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x54) (hgas : 2100 ≤ gas)
    (next : ∀ g ss, gas ≤ g + 2100 → ss.logs = substate.logs →
      Spec fork (At code message (pc + 1) (storageOf S message.currentTarget key :: rest) memory g
        (S.recordStorageRead message.currentTarget (U256.toBeBytes key)) ss returnData) Q) :
    Spec fork (At code message pc (key :: rest) memory gas S substate returnData) Q := by
  have hp := sloadPrice_le (AccessKind.of (U256.toBeBytes key)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  exact Triple.seq (sload hfork hlt hbyte rfl (Nat.le_trans hp hgas))
    (next _ _ (by omega) rfl)

/-- MSTORE of a word at the offset `t`, where memory of `s` bytes grows by `e` for 3 gas.

It is followed by a specification from the frame after it, with the new memory named. -/
theorem mstore_then {pc s t e : Nat} {start value : U256} {rest : List U256} {gas : Nat}
    {S : State.TransactionState} {Q : Evm fork Nat → Prop} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (hs : memory.size = s) (ht : start.toNat = t)
    (hext : extendMemory s [(start, 32)] = ⟨3, e⟩) (hfit : t + 32 ≤ s + e) (hgas : 6 ≤ gas)
    (next : ∀ M, M = memoryWrite (memoryExtend memory e) t (wordBytes value) → M.size = s + e →
      Spec fork (At code message (pc + 1) rest M (gas - 6) S substate returnData) Q) :
    Spec fork (At code message pc (start :: value :: rest) memory gas S substate returnData) Q := by
  have h := mstore (start := start) (value := value) (rest := rest) (memory := memory)
    (gas := gas) (state := S) (substate := substate) (returnData := returnData)
    (message := message) hlt hbyte (by rw [hs, hext]; omega)
  rw [hs, hext, ht] at h
  refine Triple.seq h (next _ rfl ?_)
  rw [size_memoryWrite (by rw [size_memoryExtend, size_wordBytes, hs]; exact hfit),
    size_memoryExtend, hs]

/-- Growth of memory to at most 1,248 bytes costs at most 197 gas.

So the MSTORE that grows it costs at most 200. -/
theorem extendMemory_cost_le {size : Nat} {start : U256} (hmod : size % 32 = 0)
    (hend : start.toNat + 32 ≤ 1248) : (extendMemory size [(start, 32)]).cost ≤ 197 := by
  by_cases h : size < start.toNat + (32 : U256).toNat
  · rw [extendMemory_of_lt hmod (by decide) h]
    have hw : wordCount (ceil32 (start.toNat + (32 : U256).toNat)) ≤ 39 :=
      wordCount_le (ceil32_le (by decide) (by simpa using hend))
    have hsq := Nat.pow_le_pow_left hw 2
    simp only [memoryGasCost, GasCosts.MEMORY_PER_WORD]
    omega
  · rw [extendMemory_of_le (by omega)]
    decide

/-- MSTORE of a word that ends by byte 1,248, then a specification from the frame after it. -/
theorem mstore_grow
    -- The code, the counter, the offset, the word, the stack, memory, gas, states and the goal.
    {code : ByteArray} {pc t : Nat} {start value : U256}
    {rest : List U256} {M : ByteArray} {gas : Nat} {S : State.TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    -- The counter `pc` is within the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is MSTORE.
    (hbyte : code[pc] = 0x52)
    -- Memory has whole words.
    (hmod : M.size % 32 = 0)
    -- The offset `start` of the write is `t`.
    (ht : start.toNat = t)
    -- The word ends at or before byte 1,248.
    (hend : t + 32 ≤ 1248)
    -- The frame has at least 200 gas.
    (hgas : 200 ≤ gas)
    -- Take memory `M'`: `M` grown by `e` bytes, with the word written at `t`.
    (next : ∀ M' e g', M' = memoryWrite (memoryExtend M e) t (wordBytes value) →
      -- The grown memory holds the word.
      t + 32 ≤ M.size + e →
      -- `M'` has the size of the grown memory.
      M'.size = M.size + e →
      -- `M'` has whole words.
      M'.size % 32 = 0 →
      -- The step spent at most 200 gas.
      gas ≤ g' + 200 →
      -- From `pc + 1`, with `rest` on the stack and memory `M'`, the code ends in `Q`.
      Spec fork (At code message (pc + 1) rest M' g' S ss returnData) Q) :
    -- Then the code from `pc`, with `start` and `value` above `rest` on the stack, ends in `Q`.
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have hcost := extendMemory_cost_le (size := M.size) hmod (ht ▸ hend)
  refine Triple.seq (mstore hlt hbyte (by omega)) ?_
  have hsz := size_memoryExtend_extendMemory (memory := M) (start := start) (length := 32) hmod
    (by decide)
  rw [size_memoryExtend] at hsz
  have hc := ceil32_mod (start.toNat + (32 : U256).toNat)
  have hl := le_ceil32 (start.toNat + (32 : U256).toNat)
  have h32 : (32 : U256).toNat = 32 := rfl
  rw [ht]
  have hfit : t + 32 ≤ M.size + (extendMemory M.size [(start, 32)]).expandBy := by
    rw [hsz]
    omega
  have hs := size_memoryWrite
    (memory := memoryExtend M (extendMemory M.size [(start, 32)]).expandBy) (start := t)
    (value := wordBytes value) (by rw [size_memoryExtend, size_wordBytes]; exact hfit)
  rw [size_memoryExtend] at hs
  refine next _ _ _ rfl hfit hs ?_ (by omega)
  rw [hs, hsz]
  omega

/-- MSTORE of a word right after the bytes `R` that memory holds from offset 0. -/
theorem mstore_append
    -- The counter, the offset, the word, the stack, memory, its bytes, gas, states and the goal.
    {pc t : Nat} {start value : U256}
    {rest : List U256} {M R : ByteArray} {gas : Nat} {S : State.TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    -- The counter `pc` is within the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is MSTORE.
    (hbyte : code[pc] = 0x52)
    -- Memory holds `R` from offset 0.
    (hR : Holds M 0 R)
    -- The offset `start` of the write is `t`.
    (ht : start.toNat = t)
    -- The bytes `R` number `t`, so the word goes right after them.
    (hRt : R.size = t)
    -- Memory has whole words.
    (hmod : M.size % 32 = 0)
    -- Memory has fewer than 16,384 bytes.
    (hs : M.size < 16384)
    -- The frame has at least 8 gas.
    (hgas : 8 ≤ gas)
    -- When memory `M'` holds `R`, then the word `value`, from offset 0, the code goes on.
    (next : ∀ M' g', Holds M' 0 (R ++ wordBytes value) →
      -- Memory grows, if it must, to cover the word written, in whole words.
      M'.size = max M.size ((t + 63) / 32 * 32) →
      -- It still has whole words.
      M'.size % 32 = 0 →
      -- The step spent at most 8 gas.
      gas ≤ g' + 8 →
      -- The code is at `pc + 1`, with `rest` on the stack.
      Spec fork (At code message (pc + 1) rest M' g' S ss returnData) Q) :
    -- Then the code from `pc`, with `start` and `value` above `rest` on the stack, ends in `Q`.
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have h32 : (32 : U256).toNat = 32 := rfl
  have hin : t ≤ M.size := by have := hR.1; omega
  -- The growth is one word when the word passes the end of memory, and none otherwise.
  have hext : (extendMemory M.size [(start, 32)]).cost ≤ 5 ∧
      (extendMemory M.size [(start, 32)]).expandBy = (if M.size < t + 32 then 32 else 0) := by
    by_cases h : M.size < t + 32
    · rw [extendMemory_of_lt hmod (by decide) (by rw [ht, h32]; exact h)]
      have hc : ceil32 (start.toNat + (32 : U256).toNat) = M.size + 32 := by
        have := ceil32_mod (start.toNat + (32 : U256).toNat)
        have := le_ceil32 (start.toNat + (32 : U256).toNat)
        have := ceil32_le (value := start.toNat + (32 : U256).toNat) (bound := M.size + 32)
          (by omega) (by omega)
        omega
      have := memoryGasCost_add_word hmod hs
      simp only [hc, h, ↓reduceIte]
      omega
    · rw [extendMemory_of_le (by omega)]
      simp only [h, ↓reduceIte]
      decide
  obtain ⟨hcost, hexp⟩ := hext
  refine Triple.seq (mstore hlt hbyte (by omega)) ?_
  rw [ht, hexp]
  have hfit : t + (wordBytes value).size ≤
      M.size + (if M.size < t + 32 then 32 else 0) := by
    rw [size_wordBytes]
    split <;> omega
  have hsz := size_memoryWrite (memory := memoryExtend M (if M.size < t + 32 then 32 else 0))
    (start := t) (value := wordBytes value) (by rw [size_memoryExtend]; exact hfit)
  rw [size_memoryExtend] at hsz
  refine next _ _ ((hR.extend_write hfit (by omega)).append
    (by rw [Nat.zero_add, hRt]; exact holds_extend_write hfit)) ?_ ?_ (by omega)
  · rw [hsz]; split <;> omega
  · rw [hsz]; split <;> omega

end Writes

/-! ## What a stopped frame holds -/

section Frames

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.State (TransactionState)
open EthLib.Base (Fork Address)

/-- What a stopped frame holds when a call adds the request `words` with the log data `data`.

The pseudocode of the EIP has no log; its code writes this one. -/
def Added {fork : Fork} (slots : Nat) (target : Address) (words : List U256) (data : ByteArray)
    (state : TransactionState) (substate : Substate) (evm : Evm fork Nat) : Prop :=
  -- The frame stops with no error and no output.
  evm.error = none ∧ evm.output = .empty ∧
    -- The state holds the storage after the request is added, at the contract, and keeps the rest.
    WritesStorage target (afterAdd slots words (storageOf state target)) state
      evm.state ∧
    -- The logs gain one log of the contract, with no topic and the data `data`.
    evm.substate.logs = substate.logs.push { address := target, topics := [], data := data }

/-- A call that adds a request, or reverts with an answer, stops with no error or a revert. -/
theorem carried_of_added {fork : Fork} {b : Bool} {slots : Nat} {target : Address}
    {words : List U256} {data : ByteArray} {state : TransactionState} {substate : Substate}
    {evm : Evm fork Nat}
    (h : if b then Added slots target words data state substate evm
      else SystemContract.Answer state none evm) :
    Carried evm.error := by
  split at h
  · exact .inl h.1
  · exact .inr h.2.1

/-- Equal storages, keys and words give equal storages after the write. -/
theorem setSlot_congr {r r' : U256 → U256} {k k' v v' : U256} (hr : r = r') (hk : k = k')
    (hv : v = v') : setSlot r k v = setSlot r' k' v' := by
  rw [hr, hk, hv]

/-- A bound on the gas of the dequeue loop with `n` runs left: `cost` per run, 30 for the exit. -/
def deqGas (cost : Nat) : Nat → Nat
  | 0 => 30
  | n + 1 => deqGas cost n + cost

/-- The bound on the gas of the dequeue loop with `n` runs left is `30 + cost * n`. -/
theorem deqGas_eq (cost n : Nat) : deqGas cost n = 30 + cost * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [deqGas, ih, Nat.mul_succ]; omega

/-- At most `max` runs of the dequeue loop take at most `30 + cost * max` gas. -/
theorem deqGas_le (cost : Nat) {n max : Nat} (hn : n ≤ max) :
    deqGas cost n ≤ 30 + cost * max := by
  rw [deqGas_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left cost hn) 30

/-- From the head of a dequeue loop at `head`, the loop writes the records from `k` up to `c`. -/
theorem deq_loop
    -- The frame, the bytes of the loop head and exit, the count `c`, the storage and the goal.
    {fork : Fork} {code : ByteArray} {message : Message fork} {returnData : ByteArray}
    {head exit c : Nat} {read : U256 → U256} {r2 tail : U256} {Q : Evm fork Nat → Prop}
    -- Each run of the loop costs at most `cost` gas.
    (cost : Nat)
    -- The predicate `Mem k M` says what the memory `M` holds after `k` records.
    (Mem : Nat → ByteArray → Prop)
    -- With `c` records written, the loop leaves for at most 30 gas.
    (leave : ∀ {M : ByteArray} {g : Nat} {S : TransactionState} {ss : Substate}
      {Q' : Evm fork Nat → Prop},
      -- The frame has at least 30 gas.
      30 ≤ g →
      -- The frame at the exit meets `Q'` once at most 30 gas is spent.
      (∀ g', g ≤ g' + 30 → Spec fork (At code message exit
        [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q') →
      -- Then so does the frame at the loop head.
      Spec fork (At code message head [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g S
        ss returnData) Q')
    -- Otherwise one run writes record `k` for at most `cost` gas, and only reads the storage.
    (body : ∀ {k : Nat} {M : ByteArray} {g : Nat} {S : TransactionState} {ss : Substate}
      {Q' : Evm fork Nat → Prop},
      -- Fewer than `c` records are written.
      k < c →
      -- The storage of the contract is `read`.
      storageOf S message.currentTarget = read →
      -- Memory holds the first `k` records.
      Mem k M →
      -- The frame has at least `cost` gas.
      cost ≤ g →
      -- The frame at the loop head after the run meets `Q'`.
      (∀ M' S' g' ss',
        -- Memory holds the first `k + 1` records.
        Mem (k + 1) M' →
        -- The contract keeps the storage `read`, and the rest of the state stays.
        WritesStorage message.currentTarget read S S' →
        -- At most `cost` gas is spent.
        g ≤ g' + cost →
        -- The frame at the loop head with `k + 1` records meets `Q'`.
        Spec fork (At code message head
          [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, r2, tail] M' g' S' ss' returnData) Q') →
      -- Then so does the frame with `k` records.
      Spec fork (At code message head [BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail] M g S
        ss returnData) Q')
    -- The loop has `n` runs left.
    (n : Nat) :
    -- Take a state, a substate, a memory, a gas and a count `k`.
    ∀ {S : TransactionState} {ss : Substate} {M : ByteArray} {g k : Nat},
    -- The count `k` of records written so far is `n` below `c`.
    k + n = c →
    -- The storage of the contract is `read`.
    storageOf S message.currentTarget = read →
    -- Memory holds the first `k` records.
    Mem k M →
    -- The frame has the gas of `n` runs and the exit.
    deqGas cost n ≤ g →
    -- The frame at `exit`, with all `c` records written, meets `Q`.
    (∀ M' S' g' ss',
      -- Memory holds all `c` records.
      Mem c M' →
      -- The contract keeps the storage `read`, and the rest of the state stays.
      WritesStorage message.currentTarget read S S' →
      -- At most the gas of `n` runs and the exit is spent.
      g ≤ g' + deqGas cost n →
      -- The frame at `exit` meets `Q`.
      Spec fork (At code message exit [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M' g'
        S' ss' returnData) Q) →
    -- Then so does the frame at the loop head.
    Spec fork (At code message head [BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail] M g S ss
      returnData) Q := by
  induction n with
  | zero =>
    intro S ss M g k hk hread hM hg next
    rw [Nat.add_zero] at hk
    subst hk
    simp only [deqGas] at hg next
    exact leave hg fun g' hg' => next M S g' ss hM (hread ▸ WritesStorage.refl _ _) hg'
  | succ n ih =>
    intro S ss M g k hk hread hM hg next
    simp only [deqGas] at hg next
    refine body (by omega) hread hM (by omega) fun M₁ S₁ g₁ ss₁ hM₁ hw₁ hg₁ =>
      ih (by omega) (funext hw₁.1) hM₁ (by omega) fun M' S' g' ss' hM' hw' hg' =>
        next M' S' g' ss' hM' (WritesStorage.trans hw₁ hw')
          (Nat.le_trans hg₁ (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hg' _))

/-- What a stopped frame holds at the end of the system call, from the state `S`.

It stops with no error, returns `size` bytes of the memory `M`, and holds the storage `store`. -/
def Returned {fork : Fork} (target : Address) (M : ByteArray) (size : Nat)
    (store : U256 → U256) (S : TransactionState) (evm : Evm fork Nat) : Prop :=
  evm.error = none ∧ evm.output = memoryReadBytes M 0 size ∧ WritesStorage target store S evm.state

end Frames

/-! ## The bytes of a log -/

section LogBytes

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Base (byteAtOrZero byteAtOrZero_append byteAtOrZero_extract ByteOrder.toBE
  ByteOrder.length_toList_toBE ByteOrder.toBE_mod)

/-- A word shifted up by 96 bits starts with the last 20 bytes of the word. -/
theorem byteAtOrZero_wordBytes_shl (c : U256) {i : Nat} (hi : i < 20) :
    byteAtOrZero (wordBytes (bitwiseShl 96#256 c)) i = byteAtOrZero (wordBytes c) (12 + i) := by
  have hw : (bitwiseShl 96#256 c).toNat / 256 ^ 12 = c.toNat % 256 ^ 20 := by
    simp only [bitwiseShl, BitVec.reduceToNat]
    rw [ite_eq_left (by decide), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 256 = 256 ^ 12 * 256 ^ 20 from rfl, Nat.mod_mul_right_div_self,
      show (2 : Nat) ^ 96 = 256 ^ 12 from rfl, Nat.mul_div_cancel _ (by decide)]
  rw [wordBytes_eq_append _ (show 20 + 12 = 32 from rfl), wordBytes_eq_append c
    (show 12 + 20 = 32 from rfl), byteAtOrZero_append, byteAtOrZero_append, hw, ByteOrder.toBE_mod]
  have h1 : (⟨(ByteOrder.toBE 20 c.toNat).toArray⟩ : ByteArray).size = 20 := by
    simp [ByteArray.size]
  have h2 : (⟨(ByteOrder.toBE 12 (c.toNat / 256 ^ 20)).toArray⟩ : ByteArray).size = 12 := by
    simp [ByteArray.size]
  rw [h1, h2, ite_eq_left hi, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The mask of the code keeps the first 16 bytes of a word. -/
theorem byteAtOrZero_wordBytes_and (v : U256) {i : Nat} (hi : i < 16) :
    EthLib.Base.byteAtOrZero (wordBytes (bitwiseAnd
      0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256 v)) i =
      EthLib.Base.byteAtOrZero (wordBytes v) i := by
  have key : (bitwiseAnd
      0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256 v).toNat / 2 ^ 128 =
      v.toNat / 2 ^ 128 := by
    rw [toNat_bitwiseAnd, Nat.and_div_two_pow,
      show (0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256 : U256).toNat /
        2 ^ 128 = 2 ^ 128 - 1 from rfl, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by have := v.isLt; omega))
  rw [byteAtOrZero_wordBytes _ (by omega), byteAtOrZero_wordBytes _ (by omega),
    show 256 ^ (31 - i) = 2 ^ 128 * 256 ^ (15 - i) by
      rw [show 31 - i = 16 + (15 - i) by omega, Nat.pow_add],
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, key]

/-- The mask of the code keeps the first 16 bytes of a word. -/
theorem extract_wordBytes_and (v : U256) :
    (wordBytes (bitwiseAnd
      0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256 v)).extract 0 16 =
      (wordBytes v).extract 0 16 := by
  refine EthLib.Base.eq_of_byteAtOrZero (by simp [size_wordBytes]) fun j => ?_
  rw [byteAtOrZero_extract, byteAtOrZero_extract, size_wordBytes, size_wordBytes]
  split
  · exact byteAtOrZero_wordBytes_and v (by omega)
  · rfl

/-- The three words that start a record, after the bytes `pre` from offset 0. -/
theorem holds_recordHead
    -- The memories, the bytes before, the offset, the growths and the three words.
    {M M₁ M₂ M₃ pre : ByteArray} {off e₁ e₂ e₃ : Nat} {v₀ v₁ v₂ : U256}
    -- Memory `M` holds `pre` from offset 0.
    (hpre : Holds M 0 pre)
    -- The bytes `pre` have size `off`.
    (hoff : pre.size = off)
    -- The first word, written at `off`, holds the address in its first 20 bytes.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- The second, the first 32 bytes of the key, starts at `off + 20`, over the tail of the first.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 20) (wordBytes v₁))
    -- The third, the rest of the key from its start, starts at `off + 52`, where the second ends.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 52) (wordBytes v₂))
    -- The first growth covers the first word.
    (h₁ : off + 32 ≤ M.size + e₁)
    -- The second growth covers the second word.
    (h₂ : off + 20 + 32 ≤ M₁.size + e₂)
    -- The third growth covers the third word.
    (h₃ : off + 52 + 32 ≤ M₂.size + e₃) :
    -- Memory then holds `pre`, the address, the second word and the first 16 bytes of the third.
    Holds M₃ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++
      (wordBytes v₂).extract 0 16)) := by
  have s := size_wordBytes
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; exact h₁
  have w₂ : off + 20 + (wordBytes v₁).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 52 + (wordBytes v₂).size ≤ M₂.size + e₃ := by rw [s]; omega
  -- The address is the last 20 bytes of the first word, shifted to its start.
  have hA₁ : Holds M₁ off ((wordBytes v₀).extract 12 32) := by
    have hw := hM₁ ▸ holds_extend_write w₁
    have hfit : off + ((wordBytes v₀).extract 12 32).size ≤ M₁.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_wordBytes_shl v₀ (by omega),
      byteAtOrZero_extract, s, ite_eq_left (by omega)]
  have hsA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  -- Each later write starts past the bytes before it, so it keeps them.
  have hA₃ : Holds M₃ off ((wordBytes v₀).extract 12 32) :=
    hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write hA₁ w₂ (by omega)) w₃ (by omega)
  have hB₃ : Holds M₃ (off + 20) (wordBytes v₁) :=
    hM₃ ▸ Holds.extend_write (hM₂ ▸ holds_extend_write w₂) w₃ (by rw [s]; omega)
  have hC₃ : Holds M₃ (off + 52) ((wordBytes v₂).extract 0 16) := by
    have hw := hM₃ ▸ holds_extend_write w₃
    have hfit : off + 52 + ((wordBytes v₂).extract 0 16).size ≤ M₃.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_extract, s, ite_eq_left (by omega),
      Nat.zero_add]
  have hP₃ : Holds M₃ 0 pre := hM₃ ▸ Holds.extend_write
    (hM₂ ▸ Holds.extend_write (hM₁ ▸ Holds.extend_write hpre w₁ (by omega)) w₂ (by omega)) w₃
    (by omega)
  have hR := (Holds.append hA₃ (by rw [hsA]; exact hB₃)).append
    (by rw [ByteArray.size_append, hsA, s]; exact hC₃)
  exact Holds.append hP₃ (by rw [Nat.zero_add, hoff]; exact hR)

/-- The memory of a log of the caller and the input.

A word with the caller in its first 20 bytes is written at offset 0.

The input is then copied from offset 20.

The first `20 + n` bytes of memory are the 20 bytes of the caller, then the input. -/
theorem log_memory {c : U256} {data : ByteArray} {n e : Nat}
    (hn : data.size = n) (he : 20 + n ≤ 32 + e) :
    memoryReadBytes (memoryWrite (memoryExtend (wordBytes (bitwiseShl 96#256 c)) e) 20
      ⟨(bufferRead data 0 n).toArray⟩) 0 (20 + n) = (wordBytes c).extract 12 32 ++ data := by
  rw [show (⟨(bufferRead data 0 n).toArray⟩ : ByteArray) = data by
    subst hn; rw [bufferRead_zero_size]]
  have hs : (memoryExtend (wordBytes (bitwiseShl 96#256 c)) e).size = 32 + e := by
    rw [size_memoryExtend, size_wordBytes]
  have hA : Holds (memoryExtend (wordBytes (bitwiseShl 96#256 c)) e) 0
      ((wordBytes c).extract 12 32) := by
    refine Holds.of_byteAtOrZero (by simp [hs]; omega) fun i hi => ?_
    simp only [ByteArray.size_extract, size_wordBytes] at hi
    rw [Nat.zero_add, byteAtOrZero_memoryExtend, byteAtOrZero_wordBytes_shl c (by omega),
      byteAtOrZero_extract, size_wordBytes, ite_eq_left (by omega)]
  have hw : 20 + data.size ≤ (memoryExtend (wordBytes (bitwiseShl 96#256 c)) e).size := by
    rw [hs]; omega
  have h := (hA.memoryWrite_of_disjoint hw (by simp [size_wordBytes])).append
    (by simpa [size_wordBytes] using holds_memoryWrite hw)
  have := h.2
  simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes] at this
  rw [← hn]
  simpa using this

end LogBytes

/-! ## A request contract

Each request contract of EIP-7685 is an instance of one structure.

A result about the system call of a block is proved once for the structure.
-/

section Contract

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.State (TransactionState)
open EthLib.Base (Fork)

/-- A queue contract: a request contract with its code and the constants of its queue. -/
-- The fields are data.
--
-- A result about a block also needs this code at the address, and a proof that it takes requests.
structure QueueContract where
  /-- The entry of the contract in the table of system contracts. -/
  entry : SystemContract
  /-- The type of the requests of the contract. -/
  type : Base.RequestType
  /-- The code at the address of the contract. -/
  code : ByteArray
  /-- The most requests that a block takes from the queue. -/
  maxPerBlock : Nat
  /-- The requests per block that keep the fee where it is. -/
  targetPerBlock : Nat
  /-- The fee at an excess of 0, in wei. -/
  minFee : Nat
  /-- The divisor of the excess in the exponent of the fee. -/
  feeFraction : Nat
  /-- The size of the input of a call that adds a request, in bytes. -/
  inputSize : Nat
  /-- The record of the request at an index of the queue, from the storage. -/
  record : (U256 → U256) → U256 → ByteArray
  /-- The table of system contracts holds the entry. -/
  mem : entry ∈ SYSTEM_CONTRACTS
  /-- A block calls the contract for its requests of that type. -/
  kind_eq : entry.kind = .requests type
  /-- The code is not empty. -/
  size_ne_zero : code.size ≠ 0
  /-- The code passes the opcode check of Glamsterdam. -/
  supported : SupportedCode code = true
  /-- The code is not a delegation indicator. -/
  delegatedAddress_eq_none : delegatedAddress code = none
  /-- The divisor of the excess is positive, so the fee never divides by 0. -/
  feeFraction_pos : 0 < feeFraction := by decide
  /-- The fee to add a request with the storage `read`, or none while the inhibitor holds.

  By default, it is the fee of EIP-7002, from the stored excess alone. -/
  fee : (U256 → U256) → Option Nat := fun read => getFee minFee feeFraction feeFraction_pos (read 0)
  /-- The storage after the system call with an input, from the storage before it.

  By default, it is the rule of EIP-7002, which does not read the input. -/
  after : ByteArray → (U256 → U256) → U256 → U256 :=
    fun _ => afterDequeue maxPerBlock targetPerBlock

namespace QueueContract

variable (c : QueueContract)

/-- The contract is a request contract, of its type and at its address. -/
theorem requestContract? :
    c.entry.requestContract? = some { requestType := c.type, address := c.entry.address } := by
  simp [SystemContract.requestContract?, c.kind_eq]

/-- The address of the contract is not a precompile. -/
theorem addedAt : Precompiles.addedAt c.entry.address.toU256.toNat = none :=
  SystemContract.addedAt_of_mem_SYSTEM_CONTRACTS c.mem

/-- The fee of the contract is that of EIP-7002, from the stored excess alone. -/
abbrev FeeOfExcess : Prop :=
  ∀ read, c.fee read = getFee c.minFee c.feeFraction c.feeFraction_pos (read 0)

/-- What a call with the input `input` and the value `value` gets, when it adds no request. -/
def getFeeResult (read : U256 → U256) (input : ByteArray) (value : U256) : Option U256 :=
  feeResult (c.fee read) input value

/-- A call with the value `value` pays the fee of the contract. -/
def pays (read : U256 → U256) (value : U256) : Bool :=
  paysFee (c.fee read) value

/-- The code takes requests from its queue in each system frame with at least `budget` gas. -/
def Dequeues (fork : Fork) (budget : Nat) : Prop :=
  ∀ (message : Message fork) (state : TransactionState) (substate : Substate) (gas : Nat),
    -- The frame comes from the system address, and may change the state.
    message.caller = SYSTEM_ADDRESS → message.isStatic = false →
    -- The account of the contract exists, and its counters meet the bounds of the queue.
    (state.getAccountOptional message.currentTarget).isSome = true →
    Bounded (storageOf state message.currentTarget) →
    -- The budget is scaled from Glamsterdam, as for the writes of the storage.
    --
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    budget * storageGasScale fork ≤ gas →
    Spec fork (At c.code message 0 [] .empty gas state substate .empty) fun evm =>
      -- The frame stops with no error, and returns the records of the requests it takes.
      evm.error = none ∧
      evm.output = dequeued c.maxPerBlock c.record (storageOf state message.currentTarget) ∧
      -- The state holds the storage after the call with its input, and keeps the rest.
      WritesStorage message.currentTarget
        (c.after message.calldata (storageOf state message.currentTarget)) state evm.state

/-- From Paris, the system call of a block to the contract takes its requests. -/
theorem systemCall_dequeue
    -- The fork, the block environment, the block state, the input and the budget.
    {fork : Fork} {env : BlockEnvironment fork}
    {block : State.BlockState} {data : ByteArray} {budget : Nat}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The code takes the requests from a frame with the budget.
    (hdeq : c.Dequeues fork budget)
    -- The scaled budget fits in the gas of a system call.
    (hbudget : budget * storageGasScale fork ≤ SYSTEM_TRANSACTION_GAS)
    -- The account at the address of the contract holds its code.
    (hcode : (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code)
    -- The counters of its storage meet the bounds of the queue.
    (hbounded : Bounded (storageOf (.ofBlock block) c.entry.address)) :
    -- The call with the input `data` runs with the gas meter of its fork and returns `out`.
    ∃ out, systemCall env block c.entry.address data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- The call returns the records of the requests it takes.
      out.returnData =
        dequeued c.maxPerBlock c.record (storageOf (.ofBlock block) c.entry.address) ∧
      -- The contract holds its storage after the call; other storage, accounts and codes stay.
      WritesStorage c.entry.address (c.after data (storageOf (.ofBlock block) c.entry.address))
        (.ofBlock block) out.postState :=
  SystemContract.systemCall_of_writesStorage (P := Bounded) _ _ hfork (fun _ => c.supported)
    hcode c.size_ne_zero c.addedAt c.delegatedAddress_eq_none hbounded
    fun message state substate hcaller htarget hstatic _ hdata hgas hacc hread => by
      rw [← htarget, ← hdata]
      exact hdeq message state substate _ hcaller hstatic (htarget ▸ hacc) (htarget ▸ hread)
        (hgas ▸ hbudget)

end QueueContract

/-! ## Successive calls of the request contracts -/

open EthLib.Base (Address)

/-- A full word of calldata, read back as bytes, is the corresponding slice of the input. -/
theorem wordBytes_loadWord_of_le {input : ByteArray} {s : Nat} (h : s + 32 ≤ input.size) :
    wordBytes (loadWord input s 32) = input.extract s (s + 32) := by
  have e := ByteArray.extract_zero_size (b := wordBytes (loadWord input s 32))
  rw [size_wordBytes] at e
  rw [← e, extract_wordBytes_loadWord (Nat.le_refl _) h]

/-- A surviving addition with its original input, or the system call at the end of a block. -/
inductive QueueEvent where
  | add (caller : Address) (input : ByteArray)
  | endBlock

/-- Each block's returned bytes and the final queue, computed from the inputs in order. -/
def delivery (limit : Nat) (encode : Address → ByteArray → ByteArray)
    (queue : List ByteArray) : List QueueEvent → List ByteArray × List ByteArray
  | [] => ([], queue)
  -- A paid call adds one record after all earlier records.
  | .add caller input :: rest => delivery limit encode (queue ++ [encode caller input]) rest
  -- Only the suffix remains for later blocks.
  | .endBlock :: rest =>
    let later := delivery limit encode (queue.drop limit) rest
    -- Keep one return per system call, including an empty return.
    (((queue.take limit).foldl (· ++ ·) ByteArray.empty) :: later.1, later.2)

namespace QueueContract

/-- Conditions for a paid frame at the deployed contract under the one-counter meter. -/
structure Paid (c : QueueContract) (width : Nat) {fork : Fork} (msg : Message fork)
    (state : TransactionState) (steps : Nat) : Prop where
  active : .pectra ≤ fork
  counter : fork < .glamsterdam
  target : msg.currentTarget = c.entry.address
  installed : state.getAccountCode msg.currentTarget = .ok c.code
  code : msg.code = c.code
  caller : msg.caller ≠ SYSTEM_ADDRESS
  writable : msg.isStatic = false
  account : (state.getAccountOptional msg.currentTarget).isSome = true
  size : msg.calldata.size = c.inputSize
  fits : storageOf state msg.currentTarget 0 ≠ EXCESS_INHIBITOR →
    FeeFits c.minFee c.feeFraction (storageOf state msg.currentTarget 0).toNat steps
  gas : 200000 * storageGasScale fork + 100 * steps ≤ msg.gas
  pays : c.pays (storageOf state msg.currentTarget) msg.value = true
  bounded : Bounded (storageOf state msg.currentTarget)
  count : (storageOf state msg.currentTarget 1).toNat + 1 < 2 ^ 256
  slots : firstSlot width (storageOf state msg.currentTarget 3).toNat + width ≤ 2 ^ 256

/-- A sequence of calls linked by the contract's storage alone.

The additions are frames whose writes survive, in execution order.

No other write to that storage intervenes between the calls. -/
inductive Run (c : QueueContract) (width : Nat) :
    (U256 → U256) → List QueueEvent → List ByteArray → (U256 → U256) → Prop where
  | nil (r) : Run c width r [] [] r
  | add {fork : Fork} {msg : Message fork} {state : TransactionState} {ss : Substate}
      {steps : Nat} {evm : Evm fork Nat} {events returns final}
      (paid : c.Paid width msg state steps)
      (ran : runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
        (startFrame msg state ss msg.gas) (Nat.le_refl _) = .ok evm)
      (rest : Run c width (storageOf evm.state msg.currentTarget) events returns final) :
      Run c width (storageOf state msg.currentTarget)
        (.add msg.caller msg.calldata :: events) returns final
  | system {fork : Fork} {env : BlockEnvironment fork} {block : State.BlockState}
      {out : SystemCallOutput} {events returns final}
      (active : .pectra ≤ fork)
      (code : (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code)
      (bounded : Bounded (storageOf (.ofBlock block) c.entry.address))
      (slots : firstSlot width (storageOf (.ofBlock block) c.entry.address 3).toNat ≤ 2 ^ 256)
      (ran : systemCall env block c.entry.address .empty = .ok out)
      (rest : Run c width (storageOf out.postState c.entry.address) events returns final) :
      Run c width (storageOf (.ofBlock block) c.entry.address)
        (.endBlock :: events) (out.returnData :: returns) final

/-- The bytecode and record rules needed to follow this queue across calls. -/
structure QueueRules (c : QueueContract) (width : Nat)
    (words : Address → ByteArray → List U256) (encode : Address → ByteArray → ByteArray) :
    Prop where
  positive : 0 < width
  length : ∀ caller input, (words caller input).length = width
  reads : ReadsRecord width c.record
  -- The record at the old tail has the required encoding.
  fresh : ∀ caller input r, input.size = c.inputSize →
    firstSlot width (r 3).toNat + width ≤ 2 ^ 256 →
    c.record (afterAdd width (words caller input) r) (r 3) = encode caller input
  -- Run the add path from its initial frame.
  add : ∀ {fork : Fork} {msg : Message fork} {state : TransactionState} {steps : Nat}
    (ss : Substate), c.Paid width msg state steps →
    Spec fork (At c.code msg 0 [] .empty msg.gas state ss .empty) fun evm =>
      WritesStorage msg.currentTarget
        (afterAdd width (words msg.caller msg.calldata) (storageOf state msg.currentTarget))
        state evm.state
  -- Run the system call with empty input as the block does.
  system : ∀ {fork : Fork} {env : BlockEnvironment fork} {block : State.BlockState},
    .pectra ≤ fork →
    (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code →
    Bounded (storageOf (.ofBlock block) c.entry.address) →
    ∃ out, systemCall env block c.entry.address .empty = .ok out ∧ out.error = none ∧
      out.returnData =
        dequeued c.maxPerBlock c.record (storageOf (.ofBlock block) c.entry.address) ∧
      WritesStorage c.entry.address (afterDequeue c.maxPerBlock c.targetPerBlock
        (storageOf (.ofBlock block) c.entry.address)) (.ofBlock block) out.postState

/-- Every system call returns the oldest records up to the limit and keeps the suffix. -/
theorem Run.fifo
    -- The contract, its record width, the stored words and the output encoding.
    {c : QueueContract} {width : Nat} {words : Address → ByteArray → List U256}
    {encode : Address → ByteArray → ByteArray}
    -- The storage at both ends, the events and the actual returned bytes.
    {initial final : U256 → U256} {events : List QueueEvent} {returns : List ByteArray}
    -- The calls run in order with no other changes to this storage.
    (run : c.Run width initial events returns final)
    -- The contract satisfies the one-call rules.
    (rules : c.QueueRules width words encode) :
    -- The inputs determine all returns and all records still live at the end.
    (returns, pending c.record final) = delivery c.maxPerBlock encode
      (pending c.record initial) events := by
  induction run with
  | nil => rfl
  | @add fork msg state ss steps evm events returns final paid ran _ ih =>
    -- Identify the stopped frame with the frame of the paid call.
    obtain ⟨stopped, hrun, writes⟩ := (rules.add ss paid).runFrame
      (runChild := processRunner fork msg.gas) (at_startFrame paid.code state ss) (Nat.le_refl _)
    cases Except.ok.inj (ran.symm.trans hrun)
    rw [funext writes.1, pending_afterAdd rules.reads rules.positive (rules.length _ _)
      paid.bounded.1 paid.slots, rules.fresh _ _ _ paid.size paid.slots] at ih
    exact ih
  | @system fork env block out events returns final active code bounded slots ran _ ih =>
    -- Use both projections of the same system call.
    obtain ⟨result, hrun, _, bytes, writes⟩ := rules.system (env := env) active code bounded
    cases Except.ok.inj (ran.symm.trans hrun)
    rw [funext writes.1, pending_afterDequeue _ _ rules.reads bounded.1 slots] at ih
    rw [delivery, ← ih, bytes, dequeued_eq_take]

end QueueContract

end Contract

end EthLib.Execution.Blocks.RequestQueue
