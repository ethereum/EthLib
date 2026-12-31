module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.ReqResp.Validity
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.ReqResp.Serving
import Mathlib.Data.List.Chain
import Mathlib.Data.List.TakeWhile

/-!
# `Consensus.Proofs.ReqResp.Serving`

A node never serves a block below its earliest available slot.

When its blocks are in increasing order of slot, it serves those of the range, up to the limit.

When they also form a chain, its answer is a valid response.

A request from the slot that its status gives never gets ResourceUnavailable.

Its answer to a request for blocks by head is valid, and stops short only where the source allows.

A backfill forms a chain in increasing order of slot up to the anchor block.

Each of its blocks but the genesis block carries the signature of its proposer.

A backfill in batches fails at the first rejected batch, else it goes on below that batch.

Blocks added below the earliest available slot change exactly the answers that start in the gap.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib.Consensus EthLib.Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## The items of a range -/

section ItemsInRange

variable {α : Type} {slotOf : α → Slot} {startSlot : Slot} {count : UInt64} {limit : Nat}

/-- Each item that answers a request by range lies in the requested slots. -/
theorem inCountRange_of_mem_itemsInRange {items : List α} {item : α}
    (mem : item ∈ itemsInRange slotOf startSlot count limit items) :
    InCountRange startSlot count (slotOf item) := by
  have inRange := List.mem_takeWhile_imp (List.mem_of_mem_take mem)
  exact of_decide_eq_true inRange

/-- The items that answer a request by range are some of the list, in the same order. -/
theorem itemsInRange_sublist {items : List α} :
    (itemsInRange slotOf startSlot count limit items).Sublist items :=
  (List.take_sublist _ _).trans
    ((List.takeWhile_sublist _).trans (List.dropWhile_sublist _))

/-- The answer to a request by range has at most the count of items, and at most the limit. -/
theorem length_itemsInRange_le {items : List α} :
    (itemsInRange slotOf startSlot count limit items).length ≤ min count.toNat limit :=
  List.length_take_le _ _

/-- The check of adjacent pairs passes on the items of a range when it passes on the whole list.

Those items are a prefix of a suffix of the list. -/
theorem isChain_itemsInRange {r : α → α → Bool} {items : List α}
    (adjacent : isChain r items = true) :
    isChain r (itemsInRange slotOf startSlot count limit items) = true :=
  isChain_eq_true.mpr ((isChain_eq_true.mp adjacent).infix
    ((List.take_prefix _ _).isInfix.trans
      ((List.takeWhile_prefix _).isInfix.trans (List.dropWhile_suffix _).isInfix)))

/-- On items in increasing order of slot, those from a slot on are those at or after it. -/
private theorem dropWhile_eq_filter :
    ∀ {items : List α}, items.Pairwise (fun a b => slotOf a < slotOf b) →
      items.dropWhile (fun item => decide (slotOf item < startSlot)) =
        items.filter (fun item => decide (startSlot ≤ slotOf item))
  | [], _ => rfl
  | a :: rest, ordered => by
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    by_cases below : slotOf a < startSlot
    · rw [List.dropWhile_cons_of_pos (by simpa using below), dropWhile_eq_filter ordered,
        List.filter_cons_of_neg (by simpa using UInt64.not_le.mpr below)]
    · have atOrAfter : startSlot ≤ slotOf a := UInt64.not_lt.mp below
      rw [List.dropWhile_cons_of_neg (by simpa using below),
        List.filter_cons_of_pos (by simpa using atOrAfter)]
      congr 1
      exact (List.filter_eq_self.mpr fun b mem =>
        by simpa using UInt64.le_trans atOrAfter (UInt64.le_of_lt (later b mem))).symm

/-- On items at or after the start slot, in increasing order, the range is a prefix of them. -/
private theorem takeWhile_eq_filter :
    ∀ {items : List α}, items.Pairwise (fun a b => slotOf a < slotOf b) →
      (∀ item ∈ items, startSlot ≤ slotOf item) →
      items.takeWhile (fun item => decide (InCountRange startSlot count (slotOf item))) =
        items.filter (fun item => decide (InCountRange startSlot count (slotOf item)))
  | [], _, _ => rfl
  | a :: rest, ordered, after => by
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    by_cases inRange : InCountRange startSlot count (slotOf a)
    · have rest := takeWhile_eq_filter ordered fun b mem => after b (List.mem_cons_of_mem _ mem)
      simp only [List.takeWhile_cons, List.filter_cons, inRange, decide_true, ↓reduceIte, rest]
    · simp only [List.takeWhile_cons, List.filter_cons, inRange, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      -- The item `a` is past the range, and the items after it are at higher slots.
      refine (List.filter_eq_nil_iff.mpr fun b mem contained => ?_).symm
      have higher := UInt64.lt_iff_toNat_lt.mp (later b mem)
      have atOrAfter := UInt64.le_iff_toNat_le.mp (after a List.mem_cons_self)
      have bIn := of_decide_eq_true contained
      unfold InCountRange at inRange bIn
      omega

/-- On items in increasing order of slot, the answer to a request by range is a filter of them.

It has the items in the requested slots, in order, up to the count and the limit. -/
theorem itemsInRange_eq_filter {items : List α}
    (ordered : items.Pairwise fun a b => slotOf a < slotOf b) :
    itemsInRange slotOf startSlot count limit items =
      (items.filter fun item => decide (InCountRange startSlot count (slotOf item))).take
        (min count.toNat limit) := by
  unfold itemsInRange
  simp only [dropWhile_eq_filter ordered]
  rw [takeWhile_eq_filter (ordered.filter _) (fun b mem => by
    simpa using (List.mem_filter.mp mem).2), List.filter_filter]
  congr 2
  funext item
  -- An item in the requested slots is at or after the start slot.
  by_cases contained : InCountRange startSlot count (slotOf item)
  · simp [contained, UInt64.le_iff_toNat_le.mpr contained.1]
  · simp [contained]

/-- A strictly increasing list in a half-open interval of naturals has at most its width. -/
private theorem length_le_sub_of_pairwise_lt (key : α → Nat) (xs : List α)
    (lo hi : Nat) (sorted : xs.Pairwise fun a b => key a < key b)
    (within : ∀ x ∈ xs, lo ≤ key x ∧ key x < hi) :
    xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    obtain ⟨ltTail, tailSorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨atLeast, below⟩ := within head List.mem_cons_self
    have bound := ih (key head + 1) tailSorted (fun elem mem =>
      ⟨ltTail elem mem, (within elem (List.mem_cons_of_mem _ mem)).2⟩)
    rw [List.length_cons]
    omega

/-- Of items in increasing order of slot, a range holds at most as many as its slot count. -/
private theorem length_filter_inCountRange_le {items : List α}
    (ordered : items.Pairwise fun a b => slotOf a < slotOf b) :
    (items.filter fun item => decide (InCountRange startSlot count (slotOf item))).length ≤
      count.toNat := by
  have bound := length_le_sub_of_pairwise_lt (fun item => (slotOf item).toNat) _
    startSlot.toNat (startSlot.toNat + count.toNat)
    ((ordered.filter fun item => decide (InCountRange startSlot count (slotOf item))).imp
      fun h => UInt64.lt_iff_toNat_lt.mp h)
    fun item mem => of_decide_eq_true (List.mem_filter.mp mem).2
  omega

/-- On items in increasing order of slot, the count never cuts the answer: only the limit does. -/
theorem itemsInRange_eq_filter_take_limit {items : List α}
    (ordered : items.Pairwise fun a b => slotOf a < slotOf b) :
    itemsInRange slotOf startSlot count limit items =
      (items.filter fun item => decide (InCountRange startSlot count (slotOf item))).take
        limit := by
  rw [itemsInRange_eq_filter ordered, Nat.min_comm, ← List.take_take,
    List.take_of_length_le (length_filter_inCountRange_le ordered)]

/-- The rows that fit within a cap on items start the joined rows. -/
theorem wholeRowsWithin_prefix :
    ∀ (cap : Nat) (rows : List (List α)), wholeRowsWithin cap rows <+: rows.flatten
  | _, [] => List.prefix_refl _
  | cap, row :: rest => by
    unfold wholeRowsWithin
    split
    · exact (List.prefix_append_right_inj row).mpr (wholeRowsWithin_prefix _ rest)
    · exact List.nil_prefix

/-- The rows that fit within a cap on items have at most that many items. -/
theorem length_wholeRowsWithin_le :
    ∀ (cap : Nat) (rows : List (List α)), (wholeRowsWithin cap rows).length ≤ cap
  | _, [] => Nat.zero_le _
  | cap, row :: rest => by
    unfold wholeRowsWithin
    split
    · have := length_wholeRowsWithin_le (cap - row.length) rest
      rw [List.length_append]
      omega
    · exact Nat.zero_le _

end ItemsInRange

/-! ## Serving blocks by range -/

/-- A node answers ResourceUnavailable exactly when the range starts below its earliest slot. -/
theorem serveBlocksByRange_eq_resourceUnavailable_iff {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} :
    serveBlocksByRange config fork history request = .resourceUnavailable ↔
      request.startSlot < history.earliestAvailableSlot := by
  unfold serveBlocksByRange
  split <;> simp_all

/-- Each block that a node serves lies in the requested slots. -/
theorem containsSlot_of_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    (served : serveBlocksByRange config fork history request = .blocks blocks)
    {block : ResponseBlock} (mem : block ∈ blocks) : request.containsSlot block.slot = true := by
  unfold serveBlocksByRange at served
  split at served
  · cases served
  simp only [BlocksByRangeAnswer.blocks.injEq] at served
  subst served
  exact decide_eq_true (inCountRange_of_mem_itemsInRange mem)

/-- A node never serves a block below its earliest available slot. -/
theorem le_slot_of_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    (served : serveBlocksByRange config fork history request = .blocks blocks)
    {block : ResponseBlock} (mem : block ∈ blocks) :
    history.earliestAvailableSlot ≤ block.slot := by
  have inRange := containsSlot_of_serveBlocksByRange served mem
  have notBelow : ¬ request.startSlot < history.earliestAvailableSlot := by
    intro below
    rw [← serveBlocksByRange_eq_resourceUnavailable_iff (config := config) (fork := fork)] at below
    rw [below] at served
    cases served
  simp only [BeaconBlocksByRangeRequest.containsSlot, InCountRange] at inRange
  exact UInt64.le_trans (UInt64.not_lt.mp notBelow)
    (UInt64.le_iff_toNat_le.mpr (of_decide_eq_true inRange).1)

/-- A node whose blocks are in increasing order of slot serves the first blocks of the range.

It serves the blocks that it holds in the range, in order, up to the count and the request limit.

So it serves at least the first block of the range that it holds, when both limits are positive. -/
theorem serveBlocksByRange_eq_filter {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot) :
    serveBlocksByRange config fork history request =
      .blocks ((history.blocks.filter (fun block => request.containsSlot block.slot)).take
        (min request.count.toNat (config.maxRequestBlocks fork).toNat)) := by
  have below : ¬ request.startSlot < history.earliestAvailableSlot := UInt64.not_lt.mpr notBelow
  simp only [serveBlocksByRange, below, ↓reduceIte,
    itemsInRange_eq_filter (Validity.pairwise_of_slotsAscending ascending)]
  rfl

/-- A node whose blocks are in increasing order of slot serves first the first block of the range.

That block is the first one that it holds in the range, and both limits are positive. -/
theorem head?_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot)
    (positive : 0 < min request.count.toNat (config.maxRequestBlocks fork).toNat) :
    ∃ blocks, serveBlocksByRange config fork history request = .blocks blocks ∧
      blocks.head? = (history.blocks.filter (fun block => request.containsSlot block.slot)).head? :=
  ⟨_, serveBlocksByRange_eq_filter ascending notBelow, by
    rw [List.head?_take, ite_eq_right (Nat.pos_iff_ne_zero.mp positive)]⟩

/-- Splitting a strictly increasing list at a cut keeps its order. -/
private theorem filter_lt_append_filter_ge {α : Type} (key : α → Nat) (cut : Nat) (xs : List α)
    (sorted : xs.Pairwise fun a b => key a < key b) :
    xs.filter (key · < cut) ++ xs.filter (cut ≤ key ·) = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨ltTail, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases first : key head < cut
    · rw [List.filter_cons_of_pos (by simpa using first),
        List.filter_cons_of_neg (by simpa using first), List.cons_append, ih tailSorted]
    · -- Every later element is above the head, so it is past the cut too.
      have past : ∀ b ∈ tail, cut ≤ key b := fun b mem =>
        Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.not_lt.mp first) (ltTail b mem))
      rw [List.filter_cons_of_neg (by simpa using first),
        List.filter_cons_of_pos (by simpa using first),
        List.filter_eq_nil_iff.mpr fun b mem => by simpa using past b mem,
        List.filter_eq_self.mpr fun b mem => decide_eq_true (past b mem)]
      rfl

/-- Cutting two lists to a length, joining them and cutting again cuts their join. -/
private theorem take_append_take_take {α : Type} (cap : Nat) (a b : List α) :
    (a.take cap ++ b.take cap).take cap = (a ++ b).take cap := by
  rw [List.take_append, List.take_append, List.take_take, List.take_take]
  by_cases short : a.length ≤ cap
  · rw [List.length_take, Nat.min_eq_right short, List.take_of_length_le short, Nat.min_comm,
      Nat.min_eq_left (Nat.sub_le _ _), Nat.min_self, List.take_of_length_le short]
  · have long : cap ≤ a.length := by omega
    rw [List.length_take, Nat.min_eq_left long, Nat.sub_self, Nat.min_self, Nat.zero_min,
      Nat.sub_eq_zero_of_le long]

/-- In a slot-ordered history, a range holds at most as many blocks as its slot count. -/
private theorem length_filter_containsSlot_le {history : BlockHistory}
    {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true) :
    (history.blocks.filter (fun block => request.containsSlot block.slot)).length ≤
      request.count.toNat :=
  length_filter_inCountRange_le (Validity.pairwise_of_slotsAscending ascending)

/-- A node whose blocks are in increasing order of slot serves the range up to the request limit.

The count never trims the answer, since a range holds at most one block per slot. -/
theorem serveBlocksByRange_eq_filter_take_maxRequestBlocks {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot) :
    -- The node serves the held blocks of the range, cut only to the request limit of the fork.
    serveBlocksByRange config fork history request =
      .blocks ((history.blocks.filter (fun block => request.containsSlot block.slot)).take
        (config.maxRequestBlocks fork).toNat) := by
  have below : ¬ request.startSlot < history.earliestAvailableSlot := UInt64.not_lt.mpr notBelow
  simp only [serveBlocksByRange, below, ↓reduceIte,
    itemsInRange_eq_filter_take_limit (Validity.pairwise_of_slotsAscending ascending)]
  rfl

/-- A range request within the request limit returns every held block in the range. -/
theorem serveBlocksByRange_eq_filter_of_le_maxRequestBlocks {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot)
    -- The requested slot count does not exceed the request limit of the fork.
    (belowCap : request.count.toNat ≤ (config.maxRequestBlocks fork).toNat) :
    -- The node serves every held block in the range, in slot order.
    serveBlocksByRange config fork history request =
      .blocks (history.blocks.filter (fun block => request.containsSlot block.slot)) := by
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending notBelow,
    List.take_of_length_le (Nat.le_trans (length_filter_containsSlot_le ascending) belowCap)]

/-- Splitting a slot-ordered range into two adjacent ranges splits its held blocks. -/
private theorem filter_containsSlot_append {history : BlockHistory}
    {whole left right : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The left range starts where the combined range starts.
    (start : left.startSlot = whole.startSlot)
    -- The right range starts right after the left range.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat) :
    -- The held blocks of the two ranges, joined, are those of the combined range.
    history.blocks.filter (fun block => left.containsSlot block.slot) ++
      history.blocks.filter (fun block => right.containsSlot block.slot) =
        history.blocks.filter (fun block => whole.containsSlot block.slot) := by
  have startNat := congrArg UInt64.toNat start
  let full := history.blocks.filter (fun block => whole.containsSlot block.slot)
  have order := (Validity.pairwise_of_slotsAscending ascending).filter
    (fun block => whole.containsSlot block.slot)
  have parts := filter_lt_append_filter_ge (fun block : ResponseBlock => block.slot.toNat)
    right.startSlot.toNat full (order.imp fun h => UInt64.lt_iff_toNat_lt.mp h)
  have leftFilter : full.filter (fun block => block.slot.toNat < right.startSlot.toNat) =
      history.blocks.filter (fun block => left.containsSlot block.slot) := by
    dsimp [full]
    rw [List.filter_filter]
    congr 1
    funext block
    change (decide (block.slot.toNat < right.startSlot.toNat) &&
      decide (InCountRange whole.startSlot whole.count block.slot)) =
        decide (InCountRange left.startSlot left.count block.slot)
    rw [← Bool.decide_and, decide_eq_decide]
    unfold InCountRange
    omega
  have rightFilter : full.filter (fun block => right.startSlot.toNat ≤ block.slot.toNat) =
      history.blocks.filter (fun block => right.containsSlot block.slot) := by
    dsimp [full]
    rw [List.filter_filter]
    congr 1
    funext block
    change (decide (right.startSlot.toNat ≤ block.slot.toNat) &&
      decide (InCountRange whole.startSlot whole.count block.slot)) =
        decide (InCountRange right.startSlot right.count block.slot)
    rw [← Bool.decide_and, decide_eq_decide]
    unfold InCountRange
    omega
  rwa [leftFilter, rightFilter] at parts

/-- Two adjacent range requests, joined and cut to the request limit, answer the combined range. -/
theorem serveBlocksByRange_partition {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {whole left right : BeaconBlocksByRangeRequest}
    {leftBlocks rightBlocks : List ResponseBlock}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The left request starts where the combined request starts.
    (start : left.startSlot = whole.startSlot)
    -- The right request starts right after the left request.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat)
    -- The node serves the left request.
    (leftServed : serveBlocksByRange config fork history left = .blocks leftBlocks)
    -- The node serves the right request.
    (rightServed : serveBlocksByRange config fork history right = .blocks rightBlocks) :
    -- The combined request returns the two answers joined, cut to the request limit.
    serveBlocksByRange config fork history whole =
      .blocks ((leftBlocks ++ rightBlocks).take (config.maxRequestBlocks fork).toNat) := by
  -- A served left request starts at or after the earliest available slot.
  have leftAt : history.earliestAvailableSlot ≤ left.startSlot := by
    refine UInt64.not_lt.mp fun below => ?_
    rw [← serveBlocksByRange_eq_resourceUnavailable_iff (config := config) (fork := fork)] at below
    rw [below] at leftServed
    cases leftServed
  have notBelow : history.earliestAvailableSlot ≤ whole.startSlot := start ▸ leftAt
  have rightAt : history.earliestAvailableSlot ≤ right.startSlot := by
    rw [UInt64.le_iff_toNat_le] at leftAt ⊢
    omega
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending leftAt] at leftServed
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending rightAt] at rightServed
  cases leftServed
  cases rightServed
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending notBelow,
    take_append_take_take, filter_containsSlot_append ascending start boundary count]

/-- The answer of a node whose blocks form a chain in increasing order of slot is valid.

It is a valid response to the request for blocks by range, at the fork. -/
theorem isValidBlocksByRangeResponse_of_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (linked : ResponseBlock.parentsLinked history.blocks = true)
    (served : serveBlocksByRange config fork history request = .blocks blocks) :
    isValidBlocksByRangeResponse config fork request blocks = true := by
  have inRange := fun block (mem : block ∈ blocks) => containsSlot_of_serveBlocksByRange served mem
  unfold serveBlocksByRange at served
  split at served
  · cases served
  simp only [BlocksByRangeAnswer.blocks.injEq] at served
  subst served
  have short := Nat.le_min.mp (length_itemsInRange_le (slotOf := ResponseBlock.slot)
    (startSlot := request.startSlot) (count := request.count)
    (limit := (config.maxRequestBlocks fork).toNat) (items := history.blocks))
  simp only [isValidBlocksByRangeResponse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true]
  exact ⟨⟨⟨short, inRange⟩, isChain_itemsInRange ascending⟩, .inr (isChain_itemsInRange linked)⟩

/-- The first slot whose block a node must serve, in closed form.

It is the first slot of the epochs of block requests before the current epoch, from genesis.

When the first slot of the finalized epoch is lower, it is that slot. -/
theorem requiredEarliestSlot_toNat {config : Config} {fork : Base.Fork}
    {currentEpoch finalizedEpoch : Epoch} {required : Slot}
    (computed : requiredEarliestSlot (preset := preset) config fork currentEpoch finalizedEpoch =
      .ok required) :
    ∃ minEpochs, config.computeMinEpochsForBlockRequests fork = .ok minEpochs ∧
      required.toNat = min ((currentEpoch.toNat - minEpochs.toNat) * preset.SLOTS_PER_EPOCH.toNat)
        (finalizedEpoch.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  unfold requiredEarliestSlot blockRequestWindowStart at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨windowStart, ⟨minEpochs, minOk, windowOk⟩, finalizedStart, finalizedOk, rfl⟩ := computed
  refine ⟨minEpochs, minOk, ?_⟩
  have window := (computeStartSlotAtEpoch_ok_iff.mp windowOk).2
  have finalized := (computeStartSlotAtEpoch_ok_iff.mp finalizedOk).2
  rw [Uint64.toNat_saturatingSub] at window
  split
  · rename_i le
    have := UInt64.le_iff_toNat_le.mp le
    omega
  · rename_i lt
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp lt)
    omega

/-! ## Serving blocks by head -/

private theorem blocksByHeadFrom_spec (lookup : Root → Option ResponseBlock) (earliestSlot : Slot)
    (remaining : Nat) (root : Root) (childSlot : Option Slot) :
    -- The response below the optional child slot.
    let blocks := blocksByHeadFrom lookup earliestSlot remaining root childSlot
    -- The walk stays within its budget.
    blocks.length ≤ remaining ∧
    -- It serves held blocks at or after the first slot of the window.
    (∀ block ∈ blocks, lookup block.root = some block ∧ earliestSlot ≤ block.slot) ∧
    -- It starts at the requested root, below the child slot if there is one.
    (∀ block ∈ blocks.head?, block.root = root ∧
      childSlot.all (fun slot => block.slot < slot) = true) ∧
    -- Each next block has a lower slot and is the parent of the block before it.
    blocks.IsChain
      (fun child parent => parent.slot < child.slot ∧ child.parentRoot = parent.root) := by
  induction remaining generalizing root childSlot with
  | zero => simp [blocksByHeadFrom]
  | succ remaining ih =>
    cases found : lookup root with
    | none => simp [blocksByHeadFrom, found]
    | some block =>
      simp only [blocksByHeadFrom, found]
      split
      · rename_i eligible
        obtain ⟨short, held, first, linked⟩ := ih block.parentRoot (some block.slot)
        refine ⟨Nat.succ_le_succ short, ?_, ?_, linked.cons ?_⟩
        · intro entry mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨eligible.1.symm ▸ found, eligible.2.1⟩
          · exact held entry later
        · intro entry mem
          have same : block = entry := Option.some.inj (Option.mem_def.mp mem)
          subst entry
          exact ⟨eligible.1, eligible.2.2⟩
        · intro parent mem
          obtain ⟨parentRoot, below⟩ := first parent mem
          exact ⟨by simpa using below, parentRoot.symm⟩
      · simp

/-- A walk shorter than its budget stopped at a parent below the first slot, or at no parent. -/
private theorem lt_earliest_of_length_blocksByHeadFrom_lt (lookup : Root → Option ResponseBlock)
    (earliestSlot : Slot) (remaining : Nat) (root : Root) (childSlot : Option Slot)
    {last parent : ResponseBlock}
    -- The walk took fewer blocks than its budget.
    (short : (blocksByHeadFrom lookup earliestSlot remaining root childSlot).length < remaining)
    -- The walk ends with `last`.
    (ends : (blocksByHeadFrom lookup earliestSlot remaining root childSlot).getLast? = some last)
    -- The node holds a block under the parent root of `last`.
    (found : lookup last.parentRoot = some parent)
    -- That block has the root it is held under.
    (named : parent.root = last.parentRoot)
    -- That block lies below `last`.
    (below : parent.slot < last.slot) :
    -- That parent lies below the first slot.
    parent.slot < earliestSlot := by
  induction remaining generalizing root childSlot with
  | zero => simp at short
  | succ remaining ih =>
    cases held : lookup root with
    | none => simp [blocksByHeadFrom, held] at ends
    | some block =>
      simp only [blocksByHeadFrom, held] at short ends
      by_cases eligible : block.root = root ∧ earliestSlot ≤ block.slot ∧
          childSlot.all (fun slot => block.slot < slot) = true
      · simp only [eligible, and_self, ↓reduceIte] at short ends
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at short
        cases rest : blocksByHeadFrom lookup earliestSlot remaining block.parentRoot
            (some block.slot) with
        | nil =>
          rw [rest] at ends
          simp only [List.getLast?_singleton, Option.some.injEq] at ends
          subst ends
          cases remaining with
          | zero => simp at short
          | succ remaining =>
            simp only [blocksByHeadFrom, found] at rest
            split at rest
            · simp at rest
            · rename_i ineligible
              simp only [named, Option.all_some, decide_eq_true_eq, below, and_true,
                true_and] at ineligible
              exact UInt64.not_le.mp ineligible
        | cons next later =>
          rw [rest, List.getLast?_cons_cons] at ends
          exact ih block.parentRoot (some block.slot) (rest ▸ short) (rest ▸ ends)
      · simp only [eligible, ↓reduceIte] at ends
        simp at ends

/-- A response to a request for blocks by head is valid. -/
theorem isValidBlocksByHeadResponse_of_serveBlocksByHead {config : Config}
    {lookup : Root → Option ResponseBlock} {currentEpoch : Epoch}
    {request : BeaconBlocksByHeadRequest} {blocks : List ResponseBlock}
    (served : serveBlocksByHead (preset := preset) config fork lookup currentEpoch request =
      .ok blocks) :
    isValidBlocksByHeadResponse config request blocks = true := by
  simp only [serveBlocksByHead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at served
  obtain ⟨windowStart, -, rfl⟩ := served
  obtain ⟨short, _, first, linked⟩ :=
    blocksByHeadFrom_spec lookup windowStart
      (min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat) request.beaconRoot none
  have limits := Nat.le_min.mp short
  refine (Validity.isValidBlocksByHeadResponse_iff _ _ _).mpr
    ⟨limits.1, limits.2, ?_, List.isChain_iff_getElem.mp linked⟩
  intro positive
  apply (first _ ?_).1
  simpa only [Option.mem_def, List.head?_eq_getElem?] using (List.getElem?_eq_getElem positive)

/-- A served block is one that the node holds under its root. -/
theorem lookup_eq_some_of_mem_serveBlocksByHead {config : Config}
    {lookup : Root → Option ResponseBlock} {currentEpoch : Epoch}
    {request : BeaconBlocksByHeadRequest} {blocks : List ResponseBlock} {block : ResponseBlock}
    (served : serveBlocksByHead (preset := preset) config fork lookup currentEpoch request =
      .ok blocks)
    (mem : block ∈ blocks) :
    lookup block.root = some block := by
  simp only [serveBlocksByHead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at served
  obtain ⟨windowStart, -, rfl⟩ := served
  exact ((blocksByHeadFrom_spec lookup windowStart _ request.beaconRoot none).2.1 block mem).1

/-- A served block lies at or after the first slot of the epochs of block requests. -/
theorem windowStart_le_slot_of_mem_serveBlocksByHead {config : Config}
    {lookup : Root → Option ResponseBlock} {currentEpoch : Epoch}
    {request : BeaconBlocksByHeadRequest} {blocks : List ResponseBlock} {block : ResponseBlock}
    {windowStart : Slot}
    -- The first slot of the epochs of block requests.
    (window : blockRequestWindowStart (preset := preset) config fork currentEpoch =
      .ok windowStart)
    -- The response.
    (served : serveBlocksByHead (preset := preset) config fork lookup currentEpoch request =
      .ok blocks)
    -- A block of the response.
    (mem : block ∈ blocks) :
    -- The block lies at or after the first slot.
    windowStart ≤ block.slot := by
  simp only [serveBlocksByHead, window, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left'] at served
  subst served
  exact ((blocksByHeadFrom_spec lookup windowStart _ request.beaconRoot none).2.1 block mem).2

/-- A held head in the epochs of block requests comes first, when the request takes a block. -/
theorem head?_serveBlocksByHead_eq_some_of_lookup {config : Config}
    {lookup : Root → Option ResponseBlock} {currentEpoch : Epoch}
    {request : BeaconBlocksByHeadRequest} {blocks : List ResponseBlock} {block : ResponseBlock}
    {windowStart : Slot}
    -- The first slot of the epochs of block requests.
    (window : blockRequestWindowStart (preset := preset) config fork currentEpoch =
      .ok windowStart)
    -- The response.
    (served : serveBlocksByHead (preset := preset) config fork lookup currentEpoch request =
      .ok blocks)
    -- The node holds the block under the requested root.
    (found : lookup request.beaconRoot = some block)
    -- The requested root is the root of the block.
    (root : block.root = request.beaconRoot)
    -- The block lies at or after the first slot.
    (inWindow : windowStart ≤ block.slot)
    -- The request can take at least one block.
    (positive : 0 < min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat) :
    -- The block is first in the response.
    blocks.head? = some block := by
  simp only [serveBlocksByHead, window, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left'] at served
  subst served
  cases budget : min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat with
  | zero => simp [budget] at positive
  | succ remaining => simp [blocksByHeadFrom, found, root, inWindow]

/-- A held head below the epochs of block requests gets no blocks, which the source allows. -/
theorem serveBlocksByHead_eq_nil_of_slot_lt {config : Config}
    {lookup : Root → Option ResponseBlock} {currentEpoch : Epoch}
    {request : BeaconBlocksByHeadRequest} {block : ResponseBlock} {windowStart : Slot}
    -- The first slot of the epochs of block requests.
    (window : blockRequestWindowStart (preset := preset) config fork currentEpoch =
      .ok windowStart)
    -- The node holds the block under the requested root.
    (found : lookup request.beaconRoot = some block)
    -- The block lies below the first slot.
    (below : block.slot < windowStart) :
    -- The response is empty.
    serveBlocksByHead (preset := preset) config fork lookup currentEpoch request = .ok [] := by
  have outside : ¬ windowStart ≤ block.slot := UInt64.not_le.mpr below
  simp only [serveBlocksByHead, window, bind, Except.bind, pure, Except.pure]
  cases min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat with
  | zero => rfl
  | succ remaining => simp [blocksByHeadFrom, found, outside]

/-- A response shorter than its budget stops at a parent below the epochs of block requests.

It can also stop short at a parent that the node lacks, held under another root, or not below. -/
theorem slot_lt_windowStart_of_length_serveBlocksByHead_lt {config : Config}
    {lookup : Root → Option ResponseBlock} {currentEpoch : Epoch}
    {request : BeaconBlocksByHeadRequest} {blocks : List ResponseBlock}
    {windowStart : Slot} {last parent : ResponseBlock}
    -- The first slot of the epochs of block requests.
    (window : blockRequestWindowStart (preset := preset) config fork currentEpoch =
      .ok windowStart)
    -- The response.
    (served : serveBlocksByHead (preset := preset) config fork lookup currentEpoch request =
      .ok blocks)
    -- The response has fewer blocks than the request allows.
    (short : blocks.length < min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The response ends with `last`.
    (ends : blocks.getLast? = some last)
    -- The node holds a block under the parent root of `last`.
    (found : lookup last.parentRoot = some parent)
    -- That block has the root it is held under.
    (named : parent.root = last.parentRoot)
    -- That block lies below `last`.
    (below : parent.slot < last.slot) :
    -- That parent lies below the first slot.
    parent.slot < windowStart := by
  simp only [serveBlocksByHead, window, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left'] at served
  subst served
  exact lt_earliest_of_length_blocksByHeadFrom_lt lookup windowStart _ request.beaconRoot none
    short ends found named below

/-- A longer walk resumes at the parent of the last block, below its slot. -/
private theorem blocksByHeadFrom_add (lookup : Root → Option ResponseBlock) (start : Slot)
    (budget extra : Nat) (root : Root) (child : Option Slot) {last : ResponseBlock}
    -- The first walk has a last block, even if it stopped short of its budget.
    (ends : (blocksByHeadFrom lookup start budget root child).getLast? = some last) :
    -- The extra steps keep the slot check at the join.
    blocksByHeadFrom lookup start (budget + extra) root child =
      blocksByHeadFrom lookup start budget root child ++
        blocksByHeadFrom lookup start extra last.parentRoot (some last.slot) := by
  induction budget generalizing root child with
  | zero => simp [blocksByHeadFrom] at ends
  | succ budget ih =>
    cases held : lookup root with
    | none => simp [blocksByHeadFrom, held] at ends
    | some block =>
      simp only [Nat.succ_add, blocksByHeadFrom, held] at ends ⊢
      split at ends
      · rename_i eligible
        simp only [eligible, ↓reduceIte, List.cons_append, List.cons.injEq, true_and]
        cases rest : blocksByHeadFrom lookup start budget block.parentRoot (some block.slot) with
        | nil =>
          rw [rest, List.getLast?_singleton, Option.some.injEq] at ends
          subst last
          cases budget with
          | zero => simp
          | succ budget =>
            -- With steps left, the walk stopped at a missing or ineligible parent.
            cases found : lookup block.parentRoot with
            | none =>
              cases extra <;> simp [blocksByHeadFrom, found]
            | some parent =>
              simp only [blocksByHeadFrom, found] at rest
              split at rest
              · contradiction
              · rename_i stopped
                cases extra <;>
                  simp only [blocksByHeadFrom, found, stopped, ↓reduceIte,
                    List.nil_append]
        | cons next later =>
          rw [rest, List.getLast?_cons_cons] at ends
          have resume := ih block.parentRoot (some block.slot)
            (by rw [rest]; exact ends)
          rw [resume, rest]
      · simp at ends

/-- Two answers by head form one walk exactly when the second starts below the first or is empty. -/
theorem serveBlocksByHead_append_iff {config : Config} {lookup : Root → Option ResponseBlock}
    {currentEpoch : Epoch} {request next : BeaconBlocksByHeadRequest} {start : Slot}
    {first second : List ResponseBlock} {last : ResponseBlock}
    -- The epochs of block requests start at this slot.
    (window : blockRequestWindowStart (preset := preset) config fork currentEpoch = .ok start)
    -- The node serves the first request.
    (served : serveBlocksByHead (preset := preset) config fork lookup currentEpoch request =
      .ok first)
    -- The first answer ends at this block.
    (ends : first.getLast? = some last)
    -- The second request starts at its parent root.
    (resume : next.beaconRoot = last.parentRoot)
    -- The node serves the second request from the same blocks, in the same epoch.
    (continued : serveBlocksByHead (preset := preset) config fork lookup currentEpoch next =
      .ok second) :
    -- A single walk with the sum of the two capped counts gives exactly the two answers.
    blocksByHeadFrom lookup start
      (min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat +
        min next.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat) request.beaconRoot none =
      first ++ second ↔
      -- A fresh request drops the child slot, so check it at the join.
      second.head?.all (fun parent => parent.slot < last.slot) = true := by
  simp only [serveBlocksByHead, window, resume, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left'] at served continued
  subst first second
  -- The walks now differ only in the child slot at the parent root.
  rw [blocksByHeadFrom_add _ _ _ _ _ _ ends, List.append_cancel_left_eq]
  cases min next.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat with
  | zero => simp [blocksByHeadFrom]
  | succ remaining =>
    cases held : lookup last.parentRoot with
    | none => simp [blocksByHeadFrom, held]
    | some parent =>
      by_cases eligible : parent.root = last.parentRoot ∧ start ≤ parent.slot
      · by_cases below : parent.slot < last.slot <;>
          simp [blocksByHeadFrom, held, eligible.1, eligible.2, below]
      · simp [blocksByHeadFrom, held, eligible, ← and_assoc]

/-! ## Backfill -/

/-- A backfilled block is the parent of the block above it, at a lower slot. -/
theorem backfillBlock_ok {blockFork : Base.Fork} {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {expected : Root} {childSlot : Slot}
    {signed : SignedBeaconBlock preset blockFork} {block : ResponseBlock}
    -- The backfill accepts the block below a block with parent root `expected` at slot `childSlot`.
    (computed : backfillBlock config checks anchorState expected childSlot signed = .ok block) :
    -- The block `block` is what a check reads from the signed block.
    ResponseBlock.ofSigned signed = .ok block ∧
      -- Its root is the parent root `expected` of the block above.
      block.root = expected ∧
      -- Its slot is below the slot of the block above.
      block.slot < childSlot ∧
      -- Unless it is at the genesis slot, the proposer, domain and signing root are found.
      (block.slot ≠ GENESIS_SLOT → ∃ proposer domain signingRoot,
        -- The proposer is the validator of its index in the anchor state.
        getValidator anchorState signed.message.proposerIndex = .ok proposer ∧
        -- The domain is that of proposers at the fork version of the epoch of the block.
        computeDomain config DOMAIN_BEACON_PROPOSER
          (config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
          anchorState.genesisValidatorsRoot = .ok domain ∧
        -- The signing root is that of the block under the domain.
        computeSigningRoot signed.message domain = .ok signingRoot ∧
        -- The signature verifies under the key of the proposer.
        checks.verify proposer.pubkey (bytesOfVector signingRoot) signed.signature = true) := by
  unfold backfillBlock at computed
  cases rooted : ResponseBlock.ofSigned signed with
  | error e => simp [rooted, Except.mapError, bind, Except.bind] at computed
  | ok made =>
    simp only [rooted, Except.mapError, bind, Except.bind] at computed
    split at computed
    · rename_i same
      split at computed
      · rename_i lower
        split at computed
        · rename_i genesis
          simp only [pure, Except.pure, Except.ok.injEq] at computed
          subst computed
          exact ⟨rfl, same, lower, fun notGenesis => absurd genesis notGenesis⟩
        · rename_i notGenesis
          cases found : getValidator anchorState signed.message.proposerIndex with
          | error e => simp [found] at computed
          | ok proposer =>
            simp only [found] at computed
            cases domained : computeDomain config DOMAIN_BEACON_PROPOSER
                (config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
                anchorState.genesisValidatorsRoot with
            | error e => simp [domained] at computed
            | ok domain =>
              simp only [domained] at computed
              cases signedRoot : computeSigningRoot signed.message domain with
              | error e => simp [signedRoot] at computed
              | ok signingRoot =>
                simp only [signedRoot] at computed
                split at computed
                · rename_i valid
                  simp only [pure, Except.pure, Except.ok.injEq] at computed
                  subst computed
                  exact ⟨rfl, same, lower, fun _ => ⟨proposer, domain, signingRoot, rfl, rfl,
                    signedRoot, by simpa using valid⟩⟩
                · simp [throw, throwThe, MonadExceptOf.throw] at computed
      · simp [throw, throwThe, MonadExceptOf.throw] at computed
    · simp [throw, throwThe, MonadExceptOf.throw] at computed

/-- Each backfilled block passed the checks of one block, the signature of its proposer among them.

The chain of roots and slots is that of `chain_backfillBlocks`. -/
theorem mem_backfillBlocks {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} :
    ∀ {expected : Root} {childSlot : Slot} {signedBlocks : List ((blockFork : Base.Fork) ×
        SignedBeaconBlock preset blockFork)} {blocks : List ResponseBlock},
      backfillBlocks config checks anchorState expected childSlot signedBlocks = .ok blocks →
      ∀ block ∈ blocks, ∃ entry ∈ signedBlocks, ∃ slot,
        backfillBlock config checks anchorState block.root slot entry.2 = .ok block
  | _, _, [], _, computed, block, mem => by
    simp only [backfillBlocks, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    cases mem
  | expected, childSlot, ⟨_, signed⟩ :: older, _, computed, block, mem => by
    simp only [backfillBlocks, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨newest, checked, earlier, rest, rfl⟩ := computed
    rcases List.mem_append.mp mem with inEarlier | isNewest
    · obtain ⟨entry, inOlder, slot, ok⟩ := mem_backfillBlocks rest block inEarlier
      exact ⟨entry, List.mem_cons_of_mem _ inOlder, slot, ok⟩
    · rw [List.mem_singleton.mp isNewest]
      refine ⟨⟨_, signed⟩, List.mem_cons_self, childSlot, ?_⟩
      rw [(backfillBlock_ok checked).2.1]
      exact checked

/-- The backfilled blocks form a chain in increasing order of slot, below the block above them. -/
theorem chain_backfillBlocks {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} :
    -- Signed blocks, the blocks that the backfill reads from them, and a block above.
    ∀ {expected : Root} {childSlot : Slot} {signedBlocks : List ((blockFork : Base.Fork) ×
        SignedBeaconBlock preset blockFork)} {blocks : List ResponseBlock} {above : ResponseBlock},
      -- The backfill below the parent root `expected` and the slot `childSlot` gives `blocks`.
      backfillBlocks config checks anchorState expected childSlot signedBlocks = .ok blocks →
      -- The block above has that parent root and that slot.
      above.parentRoot = expected → above.slot = childSlot →
      -- Each block, the block above included, names the one before it as its parent.
      ResponseBlock.parentsLinked (blocks ++ [above]) = true ∧
        -- The slots increase along the blocks and the block above.
        ResponseBlock.slotsAscending (blocks ++ [above]) = true
  | _, _, [], _, _, computed, _, _ => by
    simp only [backfillBlocks, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp [ResponseBlock.parentsLinked, ResponseBlock.slotsAscending]
  | expected, childSlot, ⟨_, signed⟩ :: older, _, above, computed, named, atSlot => by
    simp only [backfillBlocks, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨newest, checked, earlier, rest, rfl⟩ := computed
    obtain ⟨-, rooted, lower, -⟩ := backfillBlock_ok checked
    -- The earlier blocks form a chain below the newest one.
    obtain ⟨linked, ascending⟩ := chain_backfillBlocks (above := newest) rest rfl rfl
    unfold ResponseBlock.parentsLinked at linked ⊢
    unfold ResponseBlock.slotsAscending at ascending ⊢
    rw [List.append_assoc, List.singleton_append]
    exact ⟨isChain_append_pair linked (by simp [named, rooted]),
      isChain_append_pair ascending (by simp [atSlot, lower])⟩

/-- The backfill below the anchor forms a chain in increasing order of slot, up to the anchor. -/
theorem chain_backfillFromAnchor {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork}
    {signedBlocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {blocks : List ResponseBlock} {anchor : ResponseBlock}
    -- The backfill below the anchor state reads the blocks `blocks`.
    (computed : backfillFromAnchor config checks anchorState signedBlocks = .ok blocks)
    -- The anchor block has the parent root of the latest block header of the state.
    (named : anchor.parentRoot = anchorState.latestBlockHeader.parentRoot)
    -- The anchor block has the slot of that header.
    (atSlot : anchor.slot = anchorState.latestBlockHeader.slot) :
    -- Each block, the anchor included, names the one before it as its parent.
    ResponseBlock.parentsLinked (blocks ++ [anchor]) = true ∧
      -- The slots increase along the blocks and the anchor.
      ResponseBlock.slotsAscending (blocks ++ [anchor]) = true :=
  chain_backfillBlocks computed named atSlot

/-- **A node whose blocks are its backfill, an anchor and a chain above serves valid lists.** -/
theorem isValidBlocksByRangeResponse_of_backfillFromAnchor {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {signedBlocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {backfilled above : List ResponseBlock} {anchor : ResponseBlock} {servedFork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {answer : List ResponseBlock}
    -- The backfill below the anchor state reads the blocks `backfilled`.
    (computed : backfillFromAnchor config checks anchorState signedBlocks = .ok backfilled)
    -- The anchor block has the parent root of the anchor state's latest block header.
    (named : anchor.parentRoot = anchorState.latestBlockHeader.parentRoot)
    -- The anchor block has the slot of that header.
    (atSlot : anchor.slot = anchorState.latestBlockHeader.slot)
    -- From the anchor block up, each block above names the one before it as its parent.
    (aboveLinked : ResponseBlock.parentsLinked (anchor :: above) = true)
    -- From the anchor block up, the slots of the blocks above increase.
    (aboveAscending : ResponseBlock.slotsAscending (anchor :: above) = true)
    -- The node's blocks are exactly the backfill, the anchor block, then the blocks above.
    (held : history.blocks = backfilled ++ anchor :: above)
    -- At the fork `servedFork`, the node serves the list `answer` for the request by range.
    (served : serveBlocksByRange config servedFork history request = .blocks answer) :
    -- The list is a valid response to the request at that fork.
    isValidBlocksByRangeResponse config servedFork request answer = true := by
  -- The backfill forms a chain up to the anchor block.
  obtain ⟨linked, ascending⟩ := chain_backfillFromAnchor computed named atSlot
  -- It shares the anchor block with the chain above, so the two join into one chain.
  refine isValidBlocksByRangeResponse_of_serveBlocksByRange ?_ ?_ served
  · rw [held]
    exact isChain_append_cons ascending aboveAscending
  · rw [held]
    exact isChain_append_cons linked aboveLinked

/-! ## The earliest available slot of a status -/

/-- A node never gives an earliest available slot below the slot of its earliest block. -/
theorem le_advertisedEarliestSlot (blockEarliest sidecarEarliest retentionStart : Slot) :
    blockEarliest ≤ advertisedEarliestSlot blockEarliest sidecarEarliest retentionStart := by
  unfold advertisedEarliestSlot
  split
  · rename_i both
    exact UInt64.le_trans both.1 (UInt64.le_of_lt both.2)
  · exact UInt64.le_refl _

/-- A node that serves all sidecars of the retention period gives the slot of its earliest block. -/
theorem advertisedEarliestSlot_of_le {blockEarliest sidecarEarliest retentionStart : Slot}
    (sidecars : sidecarEarliest ≤ retentionStart) :
    advertisedEarliestSlot blockEarliest sidecarEarliest retentionStart = blockEarliest := by
  have notLt : ¬ retentionStart < sidecarEarliest := UInt64.not_lt.mpr sidecars
  simp [advertisedEarliestSlot, notLt]

/-- A request from the earliest available slot of the status of a node gets blocks.

The node holds its blocks from the slot of its earliest block. -/
theorem serveBlocksByRange_of_advertised {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    {sidecarEarliest retentionStart : Slot}
    (from_ : advertisedEarliestSlot history.earliestAvailableSlot sidecarEarliest retentionStart ≤
      request.startSlot) :
    serveBlocksByRange config fork history request ≠ .resourceUnavailable := by
  rw [Ne, serveBlocksByRange_eq_resourceUnavailable_iff]
  exact UInt64.not_lt.mpr (UInt64.le_trans (le_advertisedEarliestSlot _ _ _) from_)

/-! ## Backfill in batches -/

/-- A backfill of two batches is the backfill of the newer one, resumed below its oldest block. -/
private theorem backfillBlocks_append {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork}
    (expectedRoot : Root) (childSlot : Slot)
    (newer older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)) :
    -- The backfill of both batches is that of the newer one, then the older one below it.
    backfillBlocks config checks anchorState expectedRoot childSlot (newer ++ older) =
      (backfillBlocks config checks anchorState expectedRoot childSlot newer).bind
        fun accepted =>
          -- When the newer batch is empty, the older batch starts below the same block.
          (backfillBlocks config checks anchorState
            ((accepted.head?.map (·.parentRoot)).getD expectedRoot)
            ((accepted.head?.map (·.slot)).getD childSlot) older).map (· ++ accepted) := by
  induction newer generalizing expectedRoot childSlot with
  | nil =>
    show _ = Except.map (· ++ []) (backfillBlocks config checks anchorState expectedRoot childSlot
      older)
    cases found : backfillBlocks config checks anchorState expectedRoot childSlot older <;>
      simp [found, Except.map]
  | cons entry rest ih =>
    obtain ⟨_, signed⟩ := entry
    simp only [List.cons_append, backfillBlocks, ih]
    cases backfillBlock config checks anchorState expectedRoot childSlot signed with
    | error => rfl
    | ok block =>
      cases found : backfillBlocks config checks anchorState block.parentRoot block.slot rest with
      | error => simp [found, bind, Except.bind]
      | ok accepted =>
        -- The older batch starts below the oldest block accepted so far.
        cases accepted with
        | nil =>
          cases below :
              backfillBlocks config checks anchorState block.parentRoot block.slot older <;>
            simp [found, below, bind, Except.bind, Except.map, pure, Except.pure]
        | cons oldest more =>
          cases below :
              backfillBlocks config checks anchorState oldest.parentRoot oldest.slot older <;>
            simp [found, below, bind, Except.bind, Except.map, pure, Except.pure]

/-- A rejected batch makes its backfill followed by any older batch fail with the same error. -/
theorem backfillBlocks_append_of_error {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {expectedRoot : Root} {childSlot : Slot}
    {newer older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {err : BackfillError}
    -- The backfill rejects the newer batch with the error `err`.
    (failed : backfillBlocks config checks anchorState expectedRoot childSlot newer = .error err) :
    -- The backfill of the newer batch followed by any older one fails with that error.
    backfillBlocks config checks anchorState expectedRoot childSlot (newer ++ older) =
      .error err := by
  rw [backfillBlocks_append, failed]
  rfl

/-- After an accepted batch, the backfill goes on below its oldest block, with the next batch. -/
theorem backfillBlocks_append_of_ok {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {expectedRoot : Root} {childSlot : Slot}
    {newer older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {oldest : ResponseBlock} {accepted : List ResponseBlock}
    -- The backfill accepts the newer batch, with `oldest` as its oldest block.
    (passed : backfillBlocks config checks anchorState expectedRoot childSlot newer =
      .ok (oldest :: accepted)) :
    -- The backfill of both batches is that of the older one below `oldest`, then the newer one.
    backfillBlocks config checks anchorState expectedRoot childSlot (newer ++ older) =
      (backfillBlocks config checks anchorState oldest.parentRoot oldest.slot older).map
        (· ++ oldest :: accepted) := by
  rw [backfillBlocks_append, passed]
  rfl

/-! ## Serving blocks by range across a backfill -/

/-- Lowering the earliest slot, with blocks added below the old one, changes the answers in a gap.

Those are exactly the answers to the requests that start in the gap.

The gap runs from the new earliest available slot, included, to the old one, excluded. -/
theorem serveBlocksByRange_eq_of_olderPrefix_iff {config : Config} {fork : Base.Fork}
    {old new : BlockHistory} {older : List ResponseBlock}
    -- The later history moves its earliest available slot earlier or leaves it unchanged.
    (lowered : new.earliestAvailableSlot ≤ old.earliestAvailableSlot)
    -- The later history prepends the older blocks to the earlier history.
    (prepended : new.blocks = older ++ old.blocks)
    -- Every prepended block lies strictly below the earliest available slot of the earlier history.
    (strictlyOlder : ∀ block ∈ older, block.slot < old.earliestAvailableSlot)
    -- The range request being served.
    (request : BeaconBlocksByRangeRequest) :
    -- Both histories give the same answer exactly when the start lies outside the gap.
    serveBlocksByRange config fork old request = serveBlocksByRange config fork new request ↔
      request.startSlot < new.earliestAvailableSlot ∨
        old.earliestAvailableSlot ≤ request.startSlot := by
  by_cases below : request.startSlot < old.earliestAvailableSlot
  · rw [serveBlocksByRange_eq_resourceUnavailable_iff.mpr below, eq_comm,
      serveBlocksByRange_eq_resourceUnavailable_iff, or_iff_left (UInt64.not_le.mpr below)]
  · have avail := UInt64.not_lt.mp below
    have present := UInt64.not_lt.mpr (UInt64.le_trans lowered avail)
    have gone : older.dropWhile (fun block => block.slot < request.startSlot) = [] :=
      List.dropWhile_eq_nil_iff.mpr fun block mem =>
        decide_eq_true (UInt64.lt_of_lt_of_le (strictlyOlder block mem) avail)
    refine iff_of_true ?_ (Or.inr avail)
    simp only [serveBlocksByRange, itemsInRange, below, present, ↓reduceIte, prepended,
      List.dropWhile_append, gone, List.isEmpty_nil]

/-- **A batch backfilled below the oldest block changes exactly the answers in the gap it opens.**

The earliest available slot of each history is the slot of its oldest block.

The gap runs from the oldest added block, included, to the oldest block before, excluded. -/
theorem serveBlocksByRange_eq_of_backfillBlocks_iff {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork}
    {older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {added above : List ResponseBlock} {oldest : ResponseBlock} {servedFork : Base.Fork}
    -- Below the oldest block that the node holds, the backfill of a batch gives `added`.
    (resumed : backfillBlocks config checks anchorState oldest.parentRoot oldest.slot older =
      .ok added)
    -- The range request being served.
    (request : BeaconBlocksByRangeRequest) :
    -- Before: the node holds `oldest` and the blocks `above` it.
    let before : BlockHistory := { earliestAvailableSlot := oldest.slot, blocks := oldest :: above }
    -- After: the node also holds the added blocks, from the oldest of them.
    let after : BlockHistory :=
      { earliestAvailableSlot := (added.head?.getD oldest).slot
        blocks := added ++ oldest :: above }
    -- Both histories give the same answer exactly when the start lies outside the gap.
    serveBlocksByRange config servedFork before request =
        serveBlocksByRange config servedFork after request ↔
      request.startSlot < after.earliestAvailableSlot ∨ oldest.slot ≤ request.startSlot := by
  intro before after
  -- The added blocks lie strictly below the oldest block held before.
  have ordered :=
    Validity.pairwise_of_slotsAscending (chain_backfillBlocks (above := oldest) resumed rfl rfl).2
  have below : ∀ block ∈ added, block.slot < oldest.slot :=
    fun block mem => (List.pairwise_append.mp ordered).2.2 block mem _ List.mem_cons_self
  apply serveBlocksByRange_eq_of_olderPrefix_iff (older := added) _ rfl below
  cases added with
  | nil => exact UInt64.le_refl _
  | cons block rest => exact UInt64.le_of_lt (below block List.mem_cons_self)

end EthLib.Consensus.Proofs.ReqResp.Serving
