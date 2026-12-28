module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqMessage

/-!
# FIFO delivery of EIP-8483 registrations across blocks

In the devnet-1 storage model, the [validator][v] and [builder][b] queues return the oldest first.

The proofs start at the storage writes of full-length registrations.

They exclude the 128-byte consolidations that the validator queue also takes.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#system-call
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (Address U256)
open EthLib.Execution.Blocks.RequestQueue

/-- The records between the head and the tail, in queue order. -/
def queuedRecords (r : Registration) (read : U256 → U256) : List ByteArray :=
  (List.range ((read 3).toNat - (read 2).toNat)).map fun i =>
    r.record read (read 2 + BitVec.ofNat 256 i)

/-- The storage after the registration writes of a block, in call order. -/
def afterRegistrations (r : Registration) (read : U256 → U256)
    (calls : List (Address × ByteArray)) :=
  calls.foldl (fun s call => r.write call.1 call.2 s) read

/-- Each append logs the caller and the bytes before the signature. -/
def addedRecords (r : Registration) (calls : List (Address × ByteArray)) : List ByteArray :=
  calls.map fun call => requestLog call.1 (call.2.extract 0 r.inputSize)

variable {r : Registration} {read post : U256 → U256}

/-! ## Records that a write leaves in place -/

/-- Every slot of a record that fits has its ordinary integer address. -/
private theorem slot_toNat (width i j : U256) (hj : j.toNat < width.toNat)
    (fit : 4 + width.toNat * (i.toNat + 1) ≤ 2 ^ 256) :
    (4 + width * i + j).toNat = 4 + width.toNat * i.toNat + j.toNat := by
  rw [Nat.mul_add, Nat.mul_one] at fit
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, show (4 : U256).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- An append changes no record slot below the old tail. -/
private theorem write_before_tail (kind : r = validator ∨ r = builder) (caller : Address)
    (input : ByteArray) (fit : 4 + r.recordSlots * ((read 3).toNat + 1) ≤ 2 ^ 256)
    (k : U256) (lo : 4 ≤ k.toNat) (hi : k.toNat < 4 + r.recordSlots * (read 3).toNat) :
    r.write caller input read k = read k := by
  have h3 : k ≠ 3 := by intro e; subst k; contradiction
  -- The new record starts just beyond the interval of old slots.
  have ne (w j : U256) (hw : w.toNat = r.recordSlots) (hj : j.toNat < w.toNat) :
      k ≠ 4 + w * read 3 + j := by
    intro he
    rw [he, slot_toNat w _ j hj (hw.symm ▸ fit), hw] at hi
    omega
  rcases kind with rfl | rfl
  · have h := fun j => ne 5 j rfl
    have h0 := h 0#256 (by decide)
    rw [BitVec.add_zero] at h0
    simp only [validator, validatorAfterAdd, setSlot, h3, h0, h 1 (by decide), h 2 (by decide),
      h 3 (by decide), h 4 (by decide), ↓reduceIte]
  · have h := fun j => ne 4 j rfl
    have h0 := h 0#256 (by decide)
    rw [BitVec.add_zero] at h0
    simp only [builder, builderAfterAdd, setSlot, h3, h0, h 1 (by decide), h 2 (by decide),
      h 3 (by decide), ↓reduceIte]

/-- Agreement from slot 4 up to the tail preserves every record below the tail. -/
private theorem record_eq (kind : r = validator ∨ r = builder)
    (fit : 4 + r.recordSlots * (read 3).toNat ≤ 2 ^ 256)
    (same : ∀ k : U256, 4 ≤ k.toNat → k.toNat < 4 + r.recordSlots * (read 3).toNat →
      post k = read k)
    (i : U256) (hi : i.toNat < (read 3).toNat) :
    r.record post i = r.record read i := by
  have eq (w j : U256) (hw : w.toNat = r.recordSlots) (hj : j.toNat < w.toNat) :
      post (4 + w * i + j) = read (4 + w * i + j) := by
    have le := Nat.mul_le_mul_left w.toNat (show i.toNat + 1 ≤ _ from hi)
    rw [← hw] at fit
    have hs := slot_toNat w i j hj (by omega)
    rw [Nat.mul_add, Nat.mul_one] at le
    apply same
    · omega
    · rw [← hw]; omega
  rcases kind with rfl | rfl
  · have h := fun j => eq 5 j rfl
    have h0 := h 0#256 (by decide)
    rw [BitVec.add_zero] at h0
    simp only [validator, validatorRecord, h0, h 1 (by decide), h 2 (by decide),
      h 3 (by decide), h 4 (by decide)]
  · have h := fun j => eq 4 j rfl
    have h0 := h 0#256 (by decide)
    rw [BitVec.add_zero] at h0
    simp only [builder, builderRecord, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-! ## Appends -/

/-- A record indexed from the head lies below the tail. -/
private theorem index_lt {i : Nat} (hi : i < (read 3).toNat - (read 2).toNat) :
    (read 2 + BitVec.ofNat 256 i).toNat < (read 3).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Each successful append extends the list by its log, even when it reuses old slots. -/
private theorem queuedRecords_write
    -- Use either of the two record layouts.
    (kind : r = validator ∨ r = builder) (caller : Address) (input : ByteArray)
    -- The call has the full registration length.
    (size : input.size = r.inputSize + 2264)
    -- The head has not passed the tail.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- Even the last slot of the new record fits.
    (fit : 4 + r.recordSlots * ((read 3).toNat + 1) ≤ 2 ^ 256) :
    -- Use the actual writes at the old tail.
    let next := r.write caller input read
    -- The head stays in place.
    next 2 = read 2 ∧
    -- The tail advances once.
    (next 3).toNat = (read 3).toNat + 1 ∧
    -- Older records precede the new record.
    queuedRecords r next =
      queuedRecords r read ++ [requestLog caller (input.extract 0 r.inputSize)] := by
  let next := r.write caller input read
  have effect : next 2 = read 2 ∧ (next 3).toNat = (read 3).toNat + 1 ∧
      r.record next (read 3) = requestLog caller (input.extract 0 r.inputSize) := by
    rcases kind with rfl | rfl
    · change 4 + 5 * ((read 3).toNat + 1) ≤ _ at fit
      change input.size = 130 + 2264 at size
      exact validator_after_add caller input read (by omega) (by omega)
    · change 4 + 4 * ((read 3).toNat + 1) ≤ _ at fit
      exact builder_after_add caller input read size (by omega)
  obtain ⟨head, tail, last⟩ := effect
  refine ⟨head, tail, ?_⟩
  -- Split off the new index and identify it with the old tail.
  have endIndex : read 2 + BitVec.ofNat 256 ((read 3).toNat - (read 2).toNat) = read 3 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  change queuedRecords r next = _
  rw [queuedRecords, head, tail, show (read 3).toNat + 1 - (read 2).toNat =
    ((read 3).toNat - (read 2).toNat).succ by omega, List.range_succ, List.map_append,
    List.map_singleton, endIndex, last]
  exact congrArg (· ++ _) (List.map_congr_left fun i hi =>
    record_eq kind (by rw [Nat.mul_add] at fit; omega) (write_before_tail kind caller input fit)
      _ (index_lt (List.mem_range.mp hi)))

/-- A batch of writes preserves all earlier records and appends the logs in order. -/
theorem queuedRecords_afterRegistrations
    -- Choose the contract and the successful calls in the block.
    (kind : r = validator ∨ r = builder) (calls : List (Address × ByteArray))
    -- Each call has the full registration length.
    (sizes : ∀ c ∈ calls, c.2.size = r.inputSize + 2264)
    -- The queue starts with ordered pointers.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The entire batch fits without wraparound.
    (fit : 4 + r.recordSlots * ((read 3).toNat + calls.length) ≤ 2 ^ 256) :
    -- Read the storage after all the writes.
    let next := afterRegistrations r read calls
    -- The head stays in place.
    next 2 = read 2 ∧
    -- The tail advances by the number of calls.
    (next 3).toNat = (read 3).toNat + calls.length ∧
    -- The queue now ends with the records of these calls.
    queuedRecords r next = queuedRecords r read ++ addedRecords r calls := by
  induction calls generalizing read with
  | nil => simp [afterRegistrations, addedRecords]
  | cons c cs ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at fit
    obtain ⟨head, tail, records⟩ := queuedRecords_write kind c.1 c.2 (sizes c (by simp)) hq
      (by rw [Nat.mul_add] at fit; omega)
    obtain ⟨h, t, e⟩ := ih (read := r.write c.1 c.2 read)
      (fun x hx => sizes x (List.mem_cons_of_mem _ hx)) (by rw [head, tail]; omega)
      (by rw [tail]; exact fit)
    refine ⟨h.trans head, t.trans ?_, e.trans ?_⟩
    · rw [tail, List.length_cons]; omega
    · simp [records, addedRecords]

/-! ## The end of a block -/

/-- The dequeue function concatenates the oldest records up to the cap. -/
theorem dequeued_eq_take_queuedRecords (r : Registration) (read : U256 → U256) (limit : Nat) :
    dequeued limit r.record read =
      ((queuedRecords r read).take limit).foldl (· ++ ·) ByteArray.empty := by
  rw [queuedRecords, ← List.map_take, List.take_range, List.foldl_map, Nat.min_comm]
  rfl

/-- A system call removes exactly its prefix and resets both pointers on a full drain. -/
theorem queuedRecords_afterSystemCall
    -- Choose the contract and the per-block limit.
    (kind : r = validator ∨ r = builder) (limit : Nat)
    -- The head has not passed the tail.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The record slots do not wrap around.
    (fit : 4 + r.recordSlots * (read 3).toNat ≤ 2 ^ 256) :
    -- The block calls the contract with empty input.
    let next := afterSystemCall limit .empty read
    -- The records past the cap remain in order.
    queuedRecords r next = (queuedRecords r read).drop limit ∧
    -- The head still lies at or before the tail.
    (next 2).toNat ≤ (next 3).toNat ∧
    -- The remaining records still fit.
    4 + r.recordSlots * (next 3).toNat ≤ 2 ^ 256 ∧
    -- Draining the queue makes the first record slot available again.
    if (queuedRecords r read).length ≤ limit then next 2 = 0 ∧ next 3 = 0
    -- Otherwise the head advances by the limit and the tail stays in place.
    else (next 2).toNat = (read 2).toNat + limit ∧ next 3 = read 3 := by
  intro next
  have len : (queuedRecords r read).length = (read 3).toNat - (read 2).toNat := by
    simp [queuedRecords]
  by_cases small : (read 3).toNat - (read 2).toNat ≤ limit
  · have reset : next 2 = 0 ∧ next 3 = 0 := by
      simp only [next, afterSystemCall, afterHead, numDequeued, Nat.min_eq_left small,
        Nat.add_sub_of_le hq, setSlot, ↓reduceIte, BitVec.reduceEq, and_self]
    rw [show (queuedRecords r read).drop limit = [] from List.drop_eq_nil_of_le (len ▸ small)]
    rw [len, ite_eq_left small]
    refine ⟨?_, ?_, ?_, reset⟩
    · rw [queuedRecords, reset.1, reset.2]; rfl
    · rw [reset.1, reset.2]; exact Nat.le_refl _
    · rw [reset.2, show (0 : U256).toNat = 0 from rfl, Nat.mul_zero]; decide
  · have large : (read 2).toNat + limit < (read 3).toNat := by omega
    have count : numDequeued limit read = limit := Nat.min_eq_right (by omega)
    have step : next 2 = BitVec.ofNat 256 ((read 2).toNat + limit) ∧ next 3 = read 3 := by
      simp only [next, afterSystemCall, afterHead, count, Nat.ne_of_lt large, setSlot,
        ↓reduceIte, BitVec.reduceEq, and_self]
    have head : (next 2).toNat = (read 2).toNat + limit := by
      rw [step.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, by rw [head, step.2]; omega, by rw [step.2]; exact fit, ?_⟩
    · -- The new index `i` and the old index `limit + i` name the same record.
      change queuedRecords r next = _
      apply List.ext_getElem
      · simp only [queuedRecords, List.length_map, List.length_range, List.length_drop,
          step.2, head, Nat.sub_sub]
      intro i _ hi
      rw [List.length_drop, len] at hi
      rw [List.getElem_drop]
      simp only [queuedRecords, List.getElem_map, List.getElem_range]
      rw [step.1, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      apply record_eq kind fit _ _ (index_lt (by omega))
      intro k lo _
      have ne (j : U256) (hj : j.toNat < 4) : k ≠ j := by intro e; subst k; omega
      simp only [next, afterSystemCall, afterHead, count, Nat.ne_of_lt large, setSlot,
        ne 0 (by decide), ne 2 (by decide), ↓reduceIte]
    · rw [len, ite_eq_right small]
      exact ⟨head, step.2⟩

/-! ## Successive blocks -/

/-- The storage updates and dequeued bytes of successive blocks for one contract. -/
inductive QueueRun (r : Registration) (limit : Nat) :
    (U256 → U256) → List (List ByteArray) → List ByteArray → (U256 → U256) → Prop where
  | nil (read : U256 → U256) : QueueRun r limit read [] [] read
  | cons {read final : U256 → U256} {batches : List (List ByteArray)} {outputs : List ByteArray}
      -- Write the registrations of this block before its system call.
      (calls : List (Address × ByteArray))
      -- Each call has the full registration length.
      (sizes : ∀ c ∈ calls, c.2.size = r.inputSize + 2264)
      -- The whole batch fits without wraparound.
      (fit : 4 + r.recordSlots * ((read 3).toNat + calls.length) ≤ 2 ^ 256)
      -- The next block starts with the storage left by this call.
      (rest : QueueRun r limit (afterSystemCall limit .empty (afterRegistrations r read calls))
        batches outputs final) :
      -- Record the logs of this block and the bytes that its system call dequeues.
      QueueRun r limit read (addedRecords r calls :: batches)
        (dequeued limit r.record (afterRegistrations r read calls) :: outputs) final

/-- The oldest records due in each block after its appends. -/
def deliveries (limit : Nat) (backlog : List ByteArray) : List (List ByteArray) →
    List (List ByteArray)
  | [] => []
  | batch :: rest =>
    let queue := backlog ++ batch
    queue.take limit :: deliveries limit (queue.drop limit) rest

/-- Every block returns its oldest records, and every record stays in order until delivery. -/
theorem QueueRun.fifo
    -- Fix the cap, the appended records of each block and the dequeued bytes.
    {limit : Nat} {batches : List (List ByteArray)} {outputs : List ByteArray}
    -- The run links the storage updates of consecutive blocks.
    (run : QueueRun r limit read batches outputs post)
    -- Use the validator or builder layout.
    (kind : r = validator ∨ r = builder)
    -- The initial pointers are ordered.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The initial records fit in storage.
    (fit : 4 + r.recordSlots * (read 3).toNat ≤ 2 ^ 256) :
    -- Split the stream of records at each block's limit.
    let sent := deliveries limit (queuedRecords r read) batches
    -- Each call returns exactly the bytes of its records.
    outputs = sent.map (fun records => records.foldl (· ++ ·) ByteArray.empty) ∧
    -- The delivered records and the remaining queue account for every input in order.
    sent.flatten ++ queuedRecords r post = queuedRecords r read ++ batches.flatten ∧
    -- The final queue still has ordered pointers.
    (post 2).toNat ≤ (post 3).toNat ∧
    -- Its records still fit in storage.
    4 + r.recordSlots * (post 3).toNat ≤ 2 ^ 256 := by
  induction run with
  | nil => exact ⟨rfl, by simp [deliveries], hq, fit⟩
  | @cons read final batches outputs calls sizes room rest ih =>
    obtain ⟨head, tail, added⟩ := queuedRecords_afterRegistrations kind calls sizes hq room
    obtain ⟨suffix, ordered, fits, _⟩ := queuedRecords_afterSystemCall kind limit
      (read := afterRegistrations r read calls) (by rw [head, tail]; omega)
      (by rw [tail]; exact room)
    -- The remaining records of this call form the next backlog.
    rw [added] at suffix
    obtain ⟨bytes, records, bounds⟩ := ih ordered fits
    rw [suffix] at bytes records
    refine ⟨?_, ?_, bounds⟩
    · rw [dequeued_eq_take_queuedRecords, added, bytes, deliveries, List.map_cons]
    · rw [deliveries, List.flatten_cons, List.append_assoc, records, ← List.append_assoc,
        List.take_append_drop, List.flatten_cons, List.append_assoc]

end EthLib.Execution.Blocks.PqRegistrations
