module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# Proofs: first-in, first-out delivery of a request queue

A request contract keeps its live records between the head in slot 2 and the tail in slot 3.

An addition writes one record at the tail.

The system call of a block returns records from the head.

The proofs here follow every record across a sequence of such calls.

The layout is that of [EIP-7002][eip-7002] and [EIP-7251][eip-7251].

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#withdrawal-request-contract
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#consolidation-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.RequestQueue

open EthLib.Base (U256)

/-! ## Records between the head and the tail -/

section Records

variable {width : Nat} {words : List U256} {read post : U256 → U256}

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

/-- An addition preserves the excess and increments the count if the record slots do not wrap. -/
theorem afterAdd_counters (hlen : words.length = width)
    (hfit : firstSlot width (read 3).toNat + width ≤ 2 ^ 256) :
    afterAdd width words read 0 = read 0 ∧ afterAdd width words read 1 = read 1 + 1 := by
  have h4 : 4 ≤ firstSlot width (read 3).toNat := Nat.le_add_right _ _
  rw [afterAdd_eq_words]
  constructor
  · rw [setSlot, ite_eq_right (by decide),
      writeWords_before (by omega) (by change 0 < _; omega)]
    rfl
  · rw [setSlot, ite_eq_right (by decide),
      writeWords_before (by omega) (by change 1 < _; omega)]
    rfl

/-- Room for the next record keeps the first free slot in storage after the insertion. -/
theorem firstSlot_afterAdd_le (hfit : firstSlot width (read 3).toNat + width ≤ 2 ^ 256) :
    firstSlot width (afterAdd width words read 3).toNat ≤ 2 ^ 256 := by
  have tail : afterAdd width words read 3 = read 3 + 1 := by
    rw [afterAdd, setSlot, ite_eq_left rfl]
  rw [tail, BitVec.toNat_add, show (1 : U256).toNat = 1 from rfl]
  unfold firstSlot at *
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) _) ?_
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact hfit

/-- Reading a record uses only the slots of that record. -/
def ReadsRecord (width : Nat) (record : (U256 → U256) → U256 → ByteArray) : Prop :=
  ∀ (r s : U256 → U256) (i : Nat),
    (∀ j, j < width → r (BitVec.ofNat 256 (firstSlot width i + j)) =
      s (BitVec.ofNat 256 (firstSlot width i + j))) →
    record r (BitVec.ofNat 256 i) = record s (BitVec.ofNat 256 i)

/-- The live records, oldest first, excluding any words left behind after a drain.

They are indexed from the head as the system call reads them. -/
def queuedRecords (record : (U256 → U256) → U256 → ByteArray) (read : U256 → U256) :
    List ByteArray :=
  (List.range ((read 3).toNat - (read 2).toNat)).map fun k =>
    record read (read 2 + BitVec.ofNat 256 k)

variable {record : (U256 → U256) → U256 → ByteArray}

-- The same list, with each index as a natural number.
private theorem queuedRecords_eq (record : (U256 → U256) → U256 → ByteArray)
    (read : U256 → U256) :
    queuedRecords record read = (List.range ((read 3).toNat - (read 2).toNat)).map fun k =>
      record read (BitVec.ofNat 256 ((read 2).toNat + k)) := by
  simp only [queuedRecords, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem slot_lt {i tail j : Nat} (hi : i < tail) (hj : j < width) :
    firstSlot width i + j < firstSlot width tail := by
  have h := Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at h
  unfold firstSlot
  omega

/-- The bytes that the system call returns concatenate the oldest records up to the limit. -/
theorem dequeued_eq_take_queuedRecords (max : Nat) :
    dequeued max record read =
      ((queuedRecords record read).take max).foldl (· ++ ·) ByteArray.empty := by
  rw [queuedRecords, ← List.map_take, List.take_range, List.foldl_map, Nat.min_comm]
  rfl

/-- Storage with the same pointers and the same live record slots holds the same records. -/
theorem queuedRecords_congr
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The head and the tail agree.
    (head : post 2 = read 2) (tail : post 3 = read 3)
    -- Every slot of a live record agrees.
    (live : ∀ i j, (read 2).toNat ≤ i → i < (read 3).toNat → j < width →
      post (BitVec.ofNat 256 (firstSlot width i + j)) =
        read (BitVec.ofNat 256 (firstSlot width i + j))) :
    -- Both storages hold the same live records.
    queuedRecords record post = queuedRecords record read := by
  rw [queuedRecords_eq, queuedRecords_eq, head, tail]
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.mp hk
  exact locality _ _ _ fun j hj => live _ j (by omega) (by omega) hj

/-- A storage with the same head and old record slots, and no lower tail, keeps the old records. -/
theorem queuedRecords_prefix
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The head agrees.
    (head : post 2 = read 2)
    -- The tail does not move back.
    (tail : (read 3).toNat ≤ (post 3).toNat)
    -- Every slot of an old live record agrees.
    (live : ∀ i j, (read 2).toNat ≤ i → i < (read 3).toNat → j < width →
      post (BitVec.ofNat 256 (firstSlot width i + j)) =
        read (BitVec.ofNat 256 (firstSlot width i + j))) :
    -- The old records are a prefix of the new ones.
    queuedRecords record read <+: queuedRecords record post := by
  rw [queuedRecords_eq, queuedRecords_eq, head, List.prefix_iff_eq_take, List.length_map,
    List.length_range, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.mp hk
  exact locality _ _ _ fun j hj => (live _ j (by omega) (by omega) hj).symm

/-- A write that keeps the head and the old records, and moves the tail by one, appends a record. -/
theorem queuedRecords_of_append
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The head has not passed the tail.
    (horder : (read 2).toNat ≤ (read 3).toNat)
    -- The slots of the old records fit below `2^256`.
    (hfit : firstSlot width (read 3).toNat ≤ 2 ^ 256)
    -- The write keeps the head.
    (head : post 2 = read 2)
    -- The tail moves past one new record.
    (tail : (post 3).toNat = (read 3).toNat + 1)
    -- Every record slot below the old tail keeps its word.
    (keep : ∀ slot : U256, 4 ≤ slot.toNat → slot.toNat < firstSlot width (read 3).toNat →
      post slot = read slot) :
    -- The old records stay in order, and the record at the old tail follows them.
    queuedRecords record post = queuedRecords record read ++ [record post (read 3)] := by
  rw [queuedRecords_eq, queuedRecords_eq, head, tail, Nat.succ_sub horder, List.range_succ,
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
  apply keep <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega

/-- An addition keeps all live records and appends the record at the old tail. -/
theorem queuedRecords_afterAdd
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The new record fills one or more slots.
    (hw : 0 < width)
    -- The addition writes one word per slot.
    (hlen : words.length = width)
    -- The head has not passed the tail.
    (horder : (read 2).toNat ≤ (read 3).toNat)
    -- All slots up to and including the new record fit below `2^256`.
    (hfit : firstSlot width (read 3).toNat + width ≤ 2 ^ 256) :
    -- The old records stay in order.
    queuedRecords record (afterAdd width words read) = queuedRecords record read ++
      -- The last record is the only new one.
      [record (afterAdd width words read) (read 3)] := by
  have h4 : 4 ≤ firstSlot width (read 3).toNat := Nat.le_add_right _ _
  have keep (slot : U256) (h : slot.toNat < firstSlot width (read 3).toNat)
      (h1 : slot ≠ 1) (h3 : slot ≠ 3) :
      afterAdd width words read slot = read slot := by
    rw [afterAdd_eq_words, setSlot, ite_eq_right h3, writeWords_before (by omega) (by omega),
      setSlot, ite_eq_right h1]
  refine queuedRecords_of_append locality horder (by omega)
    (keep 2 (by change 2 < _; omega) (by decide) (by decide)) ?_
    fun slot lo hi => keep slot hi ?_ ?_
  · have := Nat.le_mul_of_pos_right (read 3).toNat hw
    unfold firstSlot at hfit
    rw [afterAdd_eq_words, setSlot, ite_eq_left rfl, BitVec.toNat_add,
      show (1 : U256).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  all_goals
    intro e
    rw [e] at lo
    exact absurd lo (by decide)

/-- Moving the head past a block's records leaves the suffix, even when both pointers reset. -/
theorem queuedRecords_afterHead
    -- The limit of the contract.
    (max : Nat)
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The slots of every live record fit below `2^256`.
    (hfit : firstSlot width (read 3).toNat ≤ 2 ^ 256) :
    -- The records still in storage start after the returned prefix.
    queuedRecords record (afterHead read (numDequeued max read)) =
      (queuedRecords record read).drop max := by
  have hmin : numDequeued max read = min ((read 3).toNat - (read 2).toNat) max := rfl
  rw [queuedRecords_eq, queuedRecords_eq]
  by_cases unordered : (read 3).toNat < (read 2).toNat
  · -- With the head past the tail, the queue is empty and the head stays.
    have hn : numDequeued max read = 0 := by omega
    have hne : ¬ (read 2).toNat + numDequeued max read = (read 3).toNat := by omega
    have h2 : afterHead read (numDequeued max read) 2 = read 2 := by
      rw [afterHead, ite_eq_right hne, hn]
      simp [setSlot]
    have h3 : afterHead read (numDequeued max read) 3 = read 3 := by
      rw [afterHead, ite_eq_right hne]
      rfl
    rw [h2, h3, Nat.sub_eq_zero_of_le (by omega), List.range_zero, List.map_nil, List.map_nil,
      List.drop_nil]
  have horder : (read 2).toNat ≤ (read 3).toNat := by omega
  by_cases drain : (read 2).toNat + numDequeued max read = (read 3).toNat
  · have h2 : afterHead read (numDequeued max read) 2 = 0 := by
      rw [afterHead, ite_eq_left drain]; rfl
    have h3 : afterHead read (numDequeued max read) 3 = 0 := by
      rw [afterHead, ite_eq_left drain]; rfl
    rw [h2, h3, List.drop_eq_nil_of_le]
    · rfl
    · simp only [List.length_map, List.length_range]
      omega
  -- With records left, the head advances by the full limit and the tail stays.
  have he : (read 2).toNat + numDequeued max read = (read 2).toNat + max := by omega
  have h2 :
      afterHead read (numDequeued max read) 2 = BitVec.ofNat 256 ((read 2).toNat + max) := by
    rw [afterHead, ite_eq_right drain, he]; rfl
  have h3 : afterHead read (numDequeued max read) 3 = read 3 := by
    rw [afterHead, ite_eq_right drain]; rfl
  rw [h2, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (read 3).isLt; omega)]
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_map, List.length_range]
    omega
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range, ← Nat.add_assoc]
  apply locality
  intro j hj
  have h := slot_lt (tail := (read 3).toNat) (i := (read 2).toNat + max + i) (by omega) hj
  have hb : 4 ≤ firstSlot width ((read 2).toNat + max + i) := Nat.le_add_right _ _
  -- The head is the only slot that moves, and it lies below every record.
  have h4 : 4 ≤ (BitVec.ofNat 256 (firstSlot width ((read 2).toNat + max + i) + j)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [afterHead, ite_eq_right drain, setSlot, ite_eq_right]
  intro e
  rw [e] at h4
  exact absurd h4 (by decide)

/-- Storage that differs from the moved head only in the excess and count keeps the same suffix. -/
theorem queuedRecords_of_agree_afterHead
    -- The limit of the contract.
    (max : Nat)
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The slots of every live record fit below `2^256`.
    (hfit : firstSlot width (read 3).toNat ≤ 2 ^ 256)
    -- Only the excess and count can change after the head moves.
    (same : ∀ slot : U256, slot ≠ 0 → slot ≠ 1 →
      post slot = afterHead read (numDequeued max read) slot) :
    -- The records still in storage start after the returned prefix.
    queuedRecords record post = (queuedRecords record read).drop max := by
  have h3 : (afterHead read (numDequeued max read) 3).toNat ≤ (read 3).toNat := by
    unfold afterHead
    split <;> simp [setSlot]
  -- The slots of the live records lie above slot 1.
  have live (i j : Nat) (_ : (afterHead read (numDequeued max read) 2).toNat ≤ i)
      (hi : i < (afterHead read (numDequeued max read) 3).toNat) (hj : j < width) :
      post (BitVec.ofNat 256 (firstSlot width i + j)) =
        afterHead read (numDequeued max read) (BitVec.ofNat 256 (firstSlot width i + j)) := by
    have h := slot_lt (tail := (read 3).toNat) (i := i) (by omega) hj
    have hb : 4 ≤ firstSlot width i := Nat.le_add_right _ _
    apply same
    all_goals
      intro e
      have he := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he
      simp only [BitVec.reduceToNat] at he
      omega
  rw [queuedRecords_congr locality (same 2 (by decide) (by decide))
    (same 3 (by decide) (by decide)) live, queuedRecords_afterHead max locality hfit]

/-- Only the undelivered suffix remains live after the system call of a request contract. -/
theorem queuedRecords_afterDequeue
    -- The limit and target of the contract.
    (max target : Nat)
    -- Each record reads only its own slots.
    (locality : ReadsRecord width record)
    -- The slots of every live record fit below `2^256`.
    (hfit : firstSlot width (read 3).toNat ≤ 2 ^ 256) :
    -- The records still in storage start after the returned prefix.
    queuedRecords record (afterDequeue max target read) = (queuedRecords record read).drop max := by
  apply queuedRecords_of_agree_afterHead max locality hfit
  intro slot h0 h1
  rw [← deq_store max target read (afterHead read (numDequeued max read)) rfl]
  simp only [setSlot, h0, h1, ite_false]

end Records

/-! ## Successive calls of the request contracts -/

section Contract

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.State (TransactionState)
open EthLib.Base (Address Fork)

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
  /-- The contract exists from Pectra. -/
  active : .pectra ≤ fork
  /-- The one-counter meter is that of every fork before Glamsterdam. -/
  counter : fork < .glamsterdam
  /-- The frame runs at the address of the contract. -/
  target : msg.currentTarget = c.entry.address
  /-- The account there holds the code of the contract. -/
  installed : state.getAccountCode msg.currentTarget = .ok c.code
  /-- The frame runs that code. -/
  code : msg.code = c.code
  /-- The caller is not the system address. -/
  caller : msg.caller ≠ SYSTEM_ADDRESS
  /-- The frame may change the state. -/
  writable : msg.isStatic = false
  /-- The account of the contract exists. -/
  account : (state.getAccountOptional msg.currentTarget).isSome = true
  /-- The input has the size of a request. -/
  size : msg.calldata.size = c.inputSize
  /-- The loop of the fee stops within `steps` steps, unless the inhibitor holds. -/
  fits : storageOf state msg.currentTarget 0 ≠ EXCESS_INHIBITOR →
    FeeFits c.minFee c.feeFraction (storageOf state msg.currentTarget 0).toNat steps
  /-- The frame has the gas of the add rule: 200,000 before Glamsterdam, and 100 more per step. -/
  gas : 200000 * storageGasScale fork + 100 * steps ≤ msg.gas
  /-- The value pays the fee. -/
  pays : c.pays (storageOf state msg.currentTarget) msg.value = true
  /-- The head of the queue has not passed its tail. -/
  order :
    (storageOf state msg.currentTarget 2).toNat ≤ (storageOf state msg.currentTarget 3).toNat
  /-- The slots of the new record fit below `2^256`. -/
  slots : firstSlot width (storageOf state msg.currentTarget 3).toNat + width ≤ 2 ^ 256

/-- A sequence of calls linked by the contract's storage alone.

The additions are frames whose writes survive, in execution order.

No other write to that storage intervenes between the calls. -/
inductive Run (c : QueueContract) (width : Nat) :
    (U256 → U256) → List QueueEvent → List ByteArray → (U256 → U256) → Prop where
  | nil (r) : Run c width r [] [] r
  | add {fork : Fork} {msg : Message fork} {state : TransactionState} {ss : Substate}
      {steps : Nat} {evm : Evm fork Nat} {events returns final}
      -- A paid frame at the contract.
      (paid : c.Paid width msg state steps)
      -- The frame runs from its start to `evm`.
      (ran : runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
        (startFrame msg state ss msg.gas) (Nat.le_refl _) = .ok evm)
      -- The later calls start from the storage that the frame leaves.
      (rest : Run c width (storageOf evm.state msg.currentTarget) events returns final) :
      Run c width (storageOf state msg.currentTarget)
        (.add msg.caller msg.calldata :: events) returns final
  | system {fork : Fork} {env : BlockEnvironment fork} {block : State.BlockState}
      {out : SystemCallOutput} {events returns final}
      -- The contract exists from Pectra.
      (active : .pectra ≤ fork)
      -- The account at the address holds the code of the contract.
      (code : (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code)
      -- The counters meet the bounds of the queue.
      (bounded : Bounded (storageOf (.ofBlock block) c.entry.address))
      -- The slots of every live record fit below `2^256`.
      (slots : firstSlot width (storageOf (.ofBlock block) c.entry.address 3).toNat ≤ 2 ^ 256)
      -- The system call of the block, with empty input, returns `out`.
      (ran : systemCall env block c.entry.address .empty = .ok out)
      -- The later calls start from the storage that the call leaves.
      (rest : Run c width (storageOf out.postState c.entry.address) events returns final) :
      Run c width (storageOf (.ofBlock block) c.entry.address)
        (.endBlock :: events) (out.returnData :: returns) final

/-- The bytecode and record rules needed to follow this queue across calls. -/
structure QueueRules (c : QueueContract) (width : Nat)
    (words : Address → ByteArray → List U256) (encode : Address → ByteArray → ByteArray) :
    Prop where
  /-- A record fills one or more slots. -/
  positive : 0 < width
  /-- An addition stores one word per slot of its record. -/
  length : ∀ caller input, (words caller input).length = width
  /-- Each record reads only its own slots. -/
  reads : ReadsRecord width c.record
  /-- The record at the old tail has the required encoding. -/
  fresh : ∀ caller input r, input.size = c.inputSize →
    firstSlot width (r 3).toNat + width ≤ 2 ^ 256 →
    c.record (afterAdd width (words caller input) r) (r 3) = encode caller input
  /-- A paid frame writes the addition. -/
  add : ∀ {fork : Fork} {msg : Message fork} {state : TransactionState} {steps : Nat}
    (ss : Substate), c.Paid width msg state steps →
    Spec fork (At c.code msg 0 [] .empty msg.gas state ss .empty) fun evm =>
      WritesStorage msg.currentTarget
        (afterAdd width (words msg.caller msg.calldata) (storageOf state msg.currentTarget))
        state evm.state
  /-- The system call with empty input, as the block makes it, dequeues. -/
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
    (returns, queuedRecords c.record final) = delivery c.maxPerBlock encode
      (queuedRecords c.record initial) events := by
  induction run with
  | nil => rfl
  | @add fork msg state ss steps evm events returns final paid ran _ ih =>
    -- Identify the stopped frame with the frame of the paid call.
    obtain ⟨stopped, hrun, writes⟩ := (rules.add ss paid).runFrame
      (runChild := processRunner fork msg.gas) (at_startFrame paid.code state ss) (Nat.le_refl _)
    cases Except.ok.inj (ran.symm.trans hrun)
    rw [funext writes.1, queuedRecords_afterAdd rules.reads rules.positive (rules.length _ _)
      paid.order paid.slots, rules.fresh _ _ _ paid.size paid.slots] at ih
    exact ih
  | @system fork env block out events returns final active code bounded slots ran _ ih =>
    -- Use both projections of the same system call.
    obtain ⟨result, hrun, _, bytes, writes⟩ := rules.system (env := env) active code bounded
    cases Except.ok.inj (ran.symm.trans hrun)
    rw [funext writes.1, queuedRecords_afterDequeue _ _ rules.reads slots] at ih
    rw [delivery, ← ih, bytes, dequeued_eq_take_queuedRecords]

end QueueContract

end Contract

end EthLib.Execution.Blocks.RequestQueue
