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

When its blocks are in increasing order of slot, it serves the first blocks of the range it holds.

When they also form a chain, its answer is a valid response.

A request from the slot that its status gives never gets ResourceUnavailable.

A backfill forms a chain in increasing order of slot up to the anchor block.

Each of its blocks but the genesis block carries the signature of its proposer.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib.Consensus EthLib.Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## Adjacent pairs of a part of a list -/

/-- The check of adjacent pairs passes on the served part of a list where it passes.

That part is a prefix of a suffix of the list. -/
private theorem isChain_served {α : Type} {r : α → α → Bool} {items : List α}
    {skip keep : α → Bool} {count : Nat} (adjacent : isChain r items = true) :
    isChain r (((items.dropWhile skip).takeWhile keep).take count) = true :=
  isChain_eq_true.mpr ((isChain_eq_true.mp adjacent).infix
    ((List.take_prefix _ _).isInfix.trans
      ((List.takeWhile_prefix _).isInfix.trans (List.dropWhile_suffix _).isInfix)))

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
  have inRange := List.mem_takeWhile_imp (List.mem_of_mem_take mem)
  exact inRange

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

/-- On blocks in increasing order of slot, those from a slot on are those at or after it. -/
private theorem dropWhile_eq_filter {start : Slot} :
    ∀ {blocks : List ResponseBlock}, blocks.Pairwise (fun a b => a.slot < b.slot) →
      blocks.dropWhile (fun block => decide (block.slot < start)) =
        blocks.filter (fun block => decide (start ≤ block.slot))
  | [], _ => rfl
  | a :: rest, ordered => by
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    by_cases below : a.slot < start
    · rw [List.dropWhile_cons_of_pos (by simpa using below), dropWhile_eq_filter ordered,
        List.filter_cons_of_neg (by simpa using UInt64.not_le.mpr below)]
    · have atOrAfter : start ≤ a.slot := UInt64.not_lt.mp below
      rw [List.dropWhile_cons_of_neg (by simpa using below),
        List.filter_cons_of_pos (by simpa using atOrAfter)]
      congr 1
      exact (List.filter_eq_self.mpr fun b mem =>
        by simpa using UInt64.le_trans atOrAfter (UInt64.le_of_lt (later b mem))).symm

/-- On blocks at or after the start slot, in increasing order, the range is a prefix of them. -/
private theorem takeWhile_eq_filter {request : BeaconBlocksByRangeRequest} :
    ∀ {blocks : List ResponseBlock}, blocks.Pairwise (fun a b => a.slot < b.slot) →
      (∀ block ∈ blocks, request.startSlot ≤ block.slot) →
      blocks.takeWhile (fun block => request.containsSlot block.slot) =
        blocks.filter (fun block => request.containsSlot block.slot)
  | [], _, _ => rfl
  | a :: rest, ordered, after => by
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    by_cases inRange : request.containsSlot a.slot = true
    · have rest := takeWhile_eq_filter ordered fun b mem => after b (List.mem_cons_of_mem _ mem)
      simp only [List.takeWhile_cons, List.filter_cons, inRange, ↓reduceIte, rest]
    · simp only [List.takeWhile_cons, List.filter_cons, inRange, Bool.false_eq_true, ↓reduceIte]
      -- The block `a` is past the range, and the blocks after it are at higher slots.
      refine (List.filter_eq_nil_iff.mpr fun b mem contained => ?_).symm
      have higher := UInt64.lt_iff_toNat_lt.mp (later b mem)
      have atOrAfter := UInt64.le_iff_toNat_le.mp (after a List.mem_cons_self)
      simp only [BeaconBlocksByRangeRequest.containsSlot, InCountRange] at inRange contained
      have bIn := of_decide_eq_true contained
      have aOut : ¬ (request.startSlot.toNat ≤ a.slot.toNat ∧
          a.slot.toNat < request.startSlot.toNat + request.count.toNat) :=
        fun h => inRange (decide_eq_true h)
      omega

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
  have ordered := Validity.pairwise_of_slotsAscending ascending
  have below : ¬ request.startSlot < history.earliestAvailableSlot := UInt64.not_lt.mpr notBelow
  simp only [serveBlocksByRange, below, ↓reduceIte, dropWhile_eq_filter ordered]
  congr 2
  rw [takeWhile_eq_filter (ordered.filter _) (fun b mem => by
    simpa using (List.mem_filter.mp mem).2), List.filter_filter]
  congr 1
  funext block
  simp only [BeaconBlocksByRangeRequest.containsSlot, InCountRange]
  by_cases contained : request.startSlot.toNat ≤ block.slot.toNat ∧
      block.slot.toNat < request.startSlot.toNat + request.count.toNat
  · simp [contained, UInt64.le_iff_toNat_le]
  · simp [contained]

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
    · have after : ¬ cut ≤ key head := by omega
      simp [first, after, ih tailSorted]
    · have after : cut ≤ key head := by omega
      have below : tail.filter (key · < cut) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro elem mem
        have := ltTail elem mem
        simp
        omega
      rw [List.filter_cons, List.filter_cons, below]
      have remain : tail.filter (cut ≤ key ·) = tail := by
        simpa [below] using ih tailSorted
      simp [first, after, remain]

/-- A strictly increasing list in a half-open integer interval has at most its width. -/
private theorem length_le_sub_of_pairwise_lt {α : Type} (key : α → Nat) (xs : List α)
    (lo hi : Nat) (sorted : xs.Pairwise fun a b => key a < key b)
    (within : ∀ x ∈ xs, lo ≤ key x ∧ key x < hi) :
    xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨ltTail, tailSorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨hlo, hhi⟩ := within head (by simp)
    have bound := ih (key head + 1) tailSorted (fun elem mem =>
      ⟨ltTail elem mem, (within elem (List.mem_cons_of_mem _ mem)).2⟩)
    simp
    omega

/-- In a slot-ordered history, a range holds at most as many blocks as its slot count. -/
private theorem length_filter_containsSlot_le {history : BlockHistory}
    {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true) :
    (history.blocks.filter (fun block => request.containsSlot block.slot)).length ≤
      request.count.toNat := by
  have order := Validity.pairwise_of_slotsAscending ascending
  have within : ∀ block ∈ history.blocks.filter (fun block => request.containsSlot block.slot),
      request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat := by
    intro block mem
    have yes := (List.mem_filter.mp mem).2
    change decide (InCountRange request.startSlot request.count block.slot) = true at yes
    exact of_decide_eq_true yes
  have bound := length_le_sub_of_pairwise_lt (fun block : ResponseBlock => block.slot.toNat) _
    request.startSlot.toNat (request.startSlot.toNat + request.count.toNat)
    ((order.filter _).imp fun h => UInt64.lt_iff_toNat_lt.mp h) within
  omega

/-- A slot-ordered range holds at most `request.count` blocks, so only the fork cap trims it. -/
private theorem serveBlocksByRange_eq_filter_take_cap {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot) :
    serveBlocksByRange config fork history request =
      .blocks ((history.blocks.filter (fun block => request.containsSlot block.slot)).take
        (config.maxRequestBlocks fork).toNat) := by
  rw [serveBlocksByRange_eq_filter ascending notBelow, Nat.min_comm, ← List.take_take,
    List.take_of_length_le (length_filter_containsSlot_le ascending)]

/-- A range request within the fork cap returns every held block in the range without trimming. -/
theorem serveBlocksByRange_eq_filter_of_le_maxRequestBlocks {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot)
    -- The requested slot count does not exceed the per-request fork cap.
    (belowCap : request.count.toNat ≤ (config.maxRequestBlocks fork).toNat) :
    -- The node serves every held block in the range, in slot order.
    serveBlocksByRange config fork history request =
      .blocks (history.blocks.filter (fun block => request.containsSlot block.slot)) := by
  rw [serveBlocksByRange_eq_filter_take_cap ascending notBelow,
    List.take_of_length_le (Nat.le_trans (length_filter_containsSlot_le ascending) belowCap)]

/-- Rewriting a boolean conjunction of decidable propositions to a single decidable proposition. -/
private theorem decide_and_eq_decide {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (equiv : a ∧ b ↔ c) : (decide a && decide b) = decide c := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact equiv

/-- Splitting a slot-ordered range into two contiguous subranges partitions its held blocks. -/
private theorem filter_partition {history : BlockHistory}
    {whole left right : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The left page starts where the combined request starts.
    (start : left.startSlot = whole.startSlot)
    -- The right page starts immediately after the left page.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two page counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat) :
    -- The filtered blocks of the two pages concatenate to those of the combined request.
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
    apply decide_and_eq_decide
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
    apply decide_and_eq_decide
    unfold InCountRange
    omega
  rwa [leftFilter, rightFilter] at parts

/-- A combined range request returns the fork-capped prefix of two adjacent cap-valid pages. -/
theorem serveBlocksByRange_partition {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {whole left right : BeaconBlocksByRangeRequest}
    {leftBlocks rightBlocks : List ResponseBlock}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The combined request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ whole.startSlot)
    -- The left page starts where the combined request starts.
    (start : left.startSlot = whole.startSlot)
    -- The right page starts immediately after the left page.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two page counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat)
    -- The left page fits within the per-request fork cap.
    (leftCap : left.count.toNat ≤ (config.maxRequestBlocks fork).toNat)
    -- The right page fits within the per-request fork cap.
    (rightCap : right.count.toNat ≤ (config.maxRequestBlocks fork).toNat)
    -- The node serves the left page.
    (leftServed : serveBlocksByRange config fork history left = .blocks leftBlocks)
    -- The node serves the right page.
    (rightServed : serveBlocksByRange config fork history right = .blocks rightBlocks) :
    -- The combined request returns the capped prefix of the concatenated page responses.
    serveBlocksByRange config fork history whole =
      .blocks ((leftBlocks ++ rightBlocks).take (config.maxRequestBlocks fork).toNat) := by
  have leftAt : history.earliestAvailableSlot ≤ left.startSlot := by simpa [start] using notBelow
  have rightAt : history.earliestAvailableSlot ≤ right.startSlot := by
    rw [UInt64.le_iff_toNat_le] at leftAt ⊢
    omega
  have leftEq := serveBlocksByRange_eq_filter_of_le_maxRequestBlocks ascending leftAt leftCap
  have rightEq := serveBlocksByRange_eq_filter_of_le_maxRequestBlocks ascending rightAt rightCap
  rw [leftEq] at leftServed
  rw [rightEq] at rightServed
  cases leftServed
  cases rightServed
  rw [serveBlocksByRange_eq_filter_take_cap ascending notBelow,
    filter_partition ascending start boundary count]

/-- A combined range request matches two adjacent cap-valid pages exactly when their blocks fit. -/
theorem serveBlocksByRange_partition_eq_append_iff {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {whole left right : BeaconBlocksByRangeRequest}
    {leftBlocks rightBlocks : List ResponseBlock}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The combined request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ whole.startSlot)
    -- The left page starts where the combined request starts.
    (start : left.startSlot = whole.startSlot)
    -- The right page starts immediately after the left page.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two page counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat)
    -- The left page fits within the per-request fork cap.
    (leftCap : left.count.toNat ≤ (config.maxRequestBlocks fork).toNat)
    -- The right page fits within the per-request fork cap.
    (rightCap : right.count.toNat ≤ (config.maxRequestBlocks fork).toNat)
    -- The node serves the left page.
    (leftServed : serveBlocksByRange config fork history left = .blocks leftBlocks)
    -- The node serves the right page.
    (rightServed : serveBlocksByRange config fork history right = .blocks rightBlocks) :
    -- The combined request equals the concatenation exactly when the block count fits the cap.
    serveBlocksByRange config fork history whole = .blocks (leftBlocks ++ rightBlocks) ↔
      (leftBlocks ++ rightBlocks).length ≤ (config.maxRequestBlocks fork).toNat := by
  rw [serveBlocksByRange_partition ascending notBelow start boundary count leftCap rightCap
    leftServed rightServed]
  constructor
  · intro same
    have lens := congrArg List.length (BlocksByRangeAnswer.blocks.inj same)
    simp only [List.length_take] at lens
    omega
  · intro fits
    rw [List.take_of_length_le fits]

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
  simp only [isValidBlocksByRangeResponse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_take, Bool.or_eq_true]
  refine ⟨⟨⟨⟨by omega, by omega⟩, inRange⟩, ?_⟩, .inr ?_⟩
  · exact isChain_served ascending
  · exact isChain_served linked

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
  unfold requiredEarliestSlot at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨minEpochs, minOk, windowStart, windowOk, finalizedStart, finalizedOk, rfl⟩ := computed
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

end EthLib.Consensus.Proofs.ReqResp.Serving
