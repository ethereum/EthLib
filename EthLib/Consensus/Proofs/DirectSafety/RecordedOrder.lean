module

public import EthLib.Consensus.Proofs.DirectSafety.FfgAccountableSafety
public import EthLib.Consensus.Proofs.DirectSafety.Hashes
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Recorded root order across two forked runs

Two runs from one genesis order roots by the block-root links that their states record.

Past a slot where the runs cache different headers, their roots conflict in that order.

Otherwise the objects that the runs hash hold a SHA-256 collision or a zero root.

Without that evidence, branches that finalize past their split bound the stake by slashable stake.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g x y left right : ForkedBeaconState preset} {i j d : Nat} {h k : BeaconBlockHeader}
  {a b : Root}

/-- One root link, of consecutive slots or from the zero root, that a state in the list records. -/
def recordedRootEdge (states : List (ForkedBeaconState preset)) (a b : Root) : Prop :=
  ∃ s ∈ states, (a, b) ∈ rootLinks s.state

/-- The roots, ordered by the links that the given states record.

Unlike the order of every reachable state, it holds no link of a header outside these states. -/
def RecordedRoot (_states : List (ForkedBeaconState preset)) : Type :=
  Root

/-- Two roots are in order when recorded links lead from the older to the newer one. -/
instance RecordedRoot.instPreorder (states : List (ForkedBeaconState preset)) :
    Preorder (RecordedRoot states) where
  le older newer := Relation.ReflTransGen (recordedRootEdge states) older newer
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Each root as a root ordered by the links of the given states. -/
def toRecordedRoot (states : List (ForkedBeaconState preset)) (root : Root) :
    RecordedRoot states :=
  root

/-- A slot step of the run at the given slot cached the header as the latest block header. -/
def _root_.EthLib.Consensus.Run.Stamped (run : Run config checks g y) (slot : Nat)
    (header : BeaconBlockHeader) : Prop :=
  ∃ u v, ∃ ok : advanceSlotAcross config checks u = .ok v,
    run.Contains (.slot ok) ∧ u.state.slot.toNat = slot ∧ v.state.latestBlockHeader = header

/-- The root hashes a header stamped along the run whose own slot is at or after the fork slot. -/
def _root_.EthLib.Consensus.Run.PostForkRoot (run : Run config checks g y) (forkSlot : Nat)
    (root : Root) : Prop :=
  ∃ slot header, run.Stamped slot header ∧ forkSlot ≤ header.slot.toNat ∧
    hashTreeRoot header = .ok root

/-- The run cached a header from the fork slot on, by the first slot of its last finalized epoch. -/
def _root_.EthLib.Consensus.Run.FinalizedPast (run : Run config checks g y) (forkSlot : Nat) :
    Prop :=
  ∃ slot header, run.Stamped slot header ∧ forkSlot ≤ header.slot.toNat ∧
    slot ≤ y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat

/-- The header was cached by a slot step of at least one of the two runs. -/
private def SeenEither (L : Run config checks g left) (R : Run config checks g right)
    (header : BeaconBlockHeader) : Prop :=
  (∃ slot, L.Stamped slot header) ∨ ∃ slot, R.Stamped slot header

section Helpers

variable {run : Run config checks g y}

/-- Appending a step preserves every stamped header of the run. -/
private theorem stamped_snoc {step : Step config checks y x} (s : run.Stamped i h) :
    (run.snoc step).Stamped i h := by
  obtain ⟨u, v, ok, mem, atSlot, eq⟩ := s
  exact ⟨u, v, ok, .earlier mem step, atSlot, eq⟩

/-- Two slot steps at the same slot along one run cache the same header. -/
private theorem stamped_unique (one : run.Stamped i h) (two : run.Stamped i k) : h = k := by
  obtain ⟨u, v, ok, mem, pos, rfl⟩ := one
  obtain ⟨w, z, ok2, mem2, pos2, rfl⟩ := two
  have next := (advanceSlotAcross_cases ok).1
  have next2 := (advanceSlotAcross_cases ok2).1
  rcases Run.contains_same_or_before mem mem2 with ⟨_, eq, _⟩ | mid | mid
  · rw [eq]
  · obtain ⟨path⟩ := mid
    have := path.slot_le
    omega
  · obtain ⟨path⟩ := mid
    have := path.slot_le
    omega

/-- A run from slot zero ends either at a block header or with a stamp at the prior slot. -/
private theorem last_stamped (start : g.state.slot = 0) (head : g.state.latestBlockHeader.slot = 0)
    (path : Run config checks g y) :
    (y.state.latestBlockHeader.slot = y.state.slot ∧
      (0 < y.state.slot.toNat → ∃ f, path.Stamped (y.state.slot.toNat - 1) f ∧
        hashTreeRoot f = .ok y.state.latestBlockHeader.parentRoot)) ∨
    (y.state.latestBlockHeader.slot.toNat < y.state.slot.toNat ∧
      path.Stamped (y.state.slot.toNat - 1) y.state.latestBlockHeader) := by
  induction path with
  | nil => exact .inl ⟨head.trans start.symm, by simp [start]⟩
  | @snoc u v pre step ih =>
    cases step with
    | slot ok =>
      obtain ⟨same, next⟩ := headerSlot_of_advanceSlotAcross ok
      right
      refine ⟨?_, u, v, ok, .last _ _, by omega, rfl⟩
      rw [same]
      rcases ih with ⟨eq, _⟩ | ⟨lt, _⟩
      · rw [eq, next]; exact Nat.lt_succ_self _
      · omega
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨atSlot, newer, parent⟩ := processBlock_parentRoot blockRun.processedOk
      obtain ⟨_, _, stored⟩ := latestBlockHeader_processBlock blockRun.processedOk
      have same := processBlock_slot blockRun.processedOk
      left
      refine ⟨headerSlot_of_applySignedBlock ok, fun _ => ?_⟩
      rw [atSlot] at newer
      rcases ih with ⟨eq, _⟩ | ⟨_, prev⟩
      · exact absurd eq (UInt64.ne_of_lt newer)
      · dsimp only
        rw [same, stored]
        exact ⟨_, stamped_snoc prev, parent⟩

/-- Every header stamped along the run has a nonzero state root. -/
private def StampedFilled (path : Run config checks g y) : Prop :=
  ∀ i h, path.Stamped i h → h.stateRoot ≠ Vector.replicate 32 0

/-- Stepping back one slot from a stamp stays on the same header across skips or hits its parent. -/
private theorem stamped_prior (start : g.state.slot = 0)
    (head : g.state.latestBlockHeader.slot = 0) (filled : StampedFilled run)
    (s : run.Stamped i h) :
    h.slot.toNat ≤ i ∧ (0 < i → ∃ f, run.Stamped (i - 1) f ∧
      (h.slot.toNat < i → f = h) ∧
      (h.slot.toNat = i → hashTreeRoot f = .ok h.parentRoot)) := by
  obtain ⟨u, v, ok, mem, rfl, rfl⟩ := s
  obtain ⟨pre, post, eq⟩ := run.contains_split _ mem
  have liftStamp {f} (old : pre.Stamped (u.state.slot.toNat - 1) f) :
      run.Stamped (u.state.slot.toNat - 1) f := by
    rw [eq]
    obtain ⟨w, z, ok2, mem2, pos, same⟩ := old
    exact ⟨w, z, ok2, (Run.contains_append _ _ _).mpr (.inl (.earlier mem2 _)), pos, same⟩
  obtain ⟨_, _, _, root, _, updated⟩ := advanceSlotAcross_cases ok
  rcases last_stamped start head pre with ⟨same, old⟩ | ⟨lt, old⟩
  · have slot := (headerSlot_of_advanceSlotAcross ok).1.trans same
    rw [slot]
    refine ⟨le_rfl, fun pos => ?_⟩
    obtain ⟨f, sf, parent⟩ := old pos
    refine ⟨f, liftStamp sf, fun bad => (Nat.lt_irrefl _ bad).elim, fun _ => ?_⟩
    rw [updated]
    split <;> exact parent
  · have prev := liftStamp old
    rw [ite_eq_right (filled _ _ prev)] at updated
    rw [updated]
    exact ⟨lt.le, fun _ => ⟨_, prev, fun _ => rfl, fun eq => (lt.ne eq).elim⟩⟩

/-- Any block root read from the final state of a run from slot zero hashes a stamped header. -/
private theorem stamped_of_getBlockRootAtSlot (start : g.state.slot = 0)
    (path : Run config checks g y) {slot : Slot}
    (read : getBlockRootAtSlot y.state slot = .ok a) :
    ∃ h, path.Stamped slot.toNat h ∧ hashTreeRoot h = .ok a := by
  induction path with
  | nil =>
    have lt := (getBlockRootAtSlot_ok_iff.mp read).1
    simp [start] at lt
  | @snoc u v pre step ih =>
    cases step with
    | slot ok =>
      rcases (advanceSlotAcross_cases ok).2.2.1 read with ⟨_, old⟩ | ⟨rfl, hashed⟩
      · obtain ⟨h, s, hash⟩ := ih old
        exact ⟨h, stamped_snoc s, hash⟩
      · exact ⟨_, ⟨u, v, ok, .last _ _, rfl, rfl⟩, hashed⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have block := blockRun.processedOk
      rw [getBlockRootAtSlot_congr (processBlock_slot block) (processBlock_blockRoots block)]
        at read
      obtain ⟨h, s, hash⟩ := ih read
      exact ⟨h, stamped_snoc s, hash⟩

/-- Any block root recorded by a run from slot zero hashes a stamped header of that run. -/
private theorem stamped_of_records (start : g.state.slot = 0) {slot : Slot}
    (read : run.Records slot a) : ∃ h, run.Stamped slot.toNat h ∧ hashTreeRoot h = .ok a := by
  induction run with
  | nil =>
    obtain ⟨u, mem, read⟩ := read
    rw [List.mem_singleton.mp mem] at read
    exact stamped_of_getBlockRootAtSlot start .nil read
  | snoc pre step ih =>
    obtain ⟨u, mem, read⟩ := read
    rcases List.mem_append.mp mem with old | last
    · obtain ⟨h, s, hash⟩ := ih ⟨u, old, read⟩
      exact ⟨h, stamped_snoc s, hash⟩
    · rw [List.mem_singleton.mp last] at read
      exact stamped_of_getBlockRootAtSlot start _ read

variable {L : Run config checks g left} {R : Run config checks g right}

/-- Hash tree root is injective on headers seen across the two runs. -/
private def HeadersBound (L : Run config checks g left) (R : Run config checks g right) : Prop :=
  ∀ {h k : BeaconBlockHeader} {z : Root}, SeenEither L R h → SeenEither L R k →
    hashTreeRoot h = .ok z → hashTreeRoot k = .ok z → h = k

/-- Equal stamped headers at or after the fork slot force equal stamped headers at the fork slot. -/
private theorem stamped_disjoint_after_fork (start : g.state.slot = 0)
    (head : g.state.latestBlockHeader.slot = 0)
    (fl : StampedFilled L) (fr : StampedFilled R) (binds : HeadersBound L R)
    (split : ∀ f, L.Stamped d f → R.Stamped d f → False)
    (one : L.Stamped i h) (two : R.Stamped j h) (di : d ≤ i) (dj : d ≤ j) : False := by
  induction sum : i + j using Nat.strong_induction_on generalizing i j h with
  | ind n ih =>
    obtain ⟨li, back⟩ := stamped_prior start head fl one
    obtain ⟨lj, back2⟩ := stamped_prior start head fr two
    rcases lt_trichotomy i j with lt | rfl | gt
    · obtain ⟨f, prev, same, _⟩ := back2 (by omega)
      rw [same (by omega)] at prev
      exact ih (i + (j - 1)) (by omega) one prev di (by omega) rfl
    · by_cases eq : i = d
      · subst i; exact split h one two
      obtain ⟨f, sf, skip, parent⟩ := back (by omega)
      obtain ⟨k, sk, skip2, parent2⟩ := back2 (by omega)
      have same : f = k := by
        rcases li.eq_or_lt with same | before
        · exact binds (.inl ⟨_, sf⟩) (.inr ⟨_, sk⟩) (parent same) (parent2 same)
        · exact (skip before).trans (skip2 before).symm
      subst k
      exact ih (i - 1 + (i - 1)) (by omega) sf sk (by omega) (by omega) rfl
    · obtain ⟨f, prev, same, _⟩ := back (by omega)
      rw [same (by omega)] at prev
      exact ih (i - 1 + j) (by omega) prev two (by omega) dj rfl

/-- From a post-fork root of one branch, every recorded root edge stays on that branch. -/
private theorem postForkRoot_step (start : g.state.slot = 0)
    (head : g.state.latestBlockHeader.slot = 0)
    (fl : StampedFilled L) (fr : StampedFilled R) (binds : HeadersBound L R)
    (nz : ∀ h, SeenEither L R h → hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    (sep : ∀ {i j h}, L.Stamped i h → R.Stamped j h → d ≤ i → d ≤ j → False)
    (new : L.PostForkRoot d a) (edge : recordedRootEdge (L.states ++ R.states) a b) :
    L.PostForkRoot d b := by
  obtain ⟨i, h, one, fresh, ha⟩ := new
  obtain ⟨s, mem, ⟨slot, read, next⟩ | ⟨zero, _⟩⟩ := edge
  · rcases List.mem_append.mp mem with inLeft | inRight
    · obtain ⟨f, sf, hf⟩ := stamped_of_records (run := L) start ⟨s, inLeft, read⟩
      obtain ⟨k, sk, hk⟩ := stamped_of_records (run := L) start ⟨s, inLeft, next⟩
      have eq := binds (.inl ⟨_, one⟩) (.inl ⟨_, sf⟩) ha hf
      subst f
      have lt := (getBlockRootAtSlot_ok_iff.mp read).1
      have fits := s.state.slot.toNat_lt
      have succ : (slot + 1).toNat = slot.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [succ] at sk
      refine ⟨_, k, sk, ?_, hk⟩
      by_contra early
      have le := (stamped_prior start head fl sf).1
      obtain ⟨prevHeader, prev, same, _⟩ := (stamped_prior start head fl sk).2 (by omega)
      have eq := (stamped_unique sf prev).trans (same (by omega))
      exact early (eq ▸ fresh)
    · obtain ⟨f, sf, hf⟩ := stamped_of_records (run := R) start ⟨s, inRight, read⟩
      have eq := binds (.inl ⟨_, one⟩) (.inr ⟨_, sf⟩) ha hf
      subst f
      exact (sep one sf (fresh.trans (stamped_prior start head fl one).1)
        (fresh.trans (stamped_prior start head fr sf).1)).elim
  · exact (nz h (.inl ⟨_, one⟩) (zero ▸ ha)).elim

/-- The state after a contained step lies in the state list of the run. -/
private theorem after_mem_states {u v : ForkedBeaconState preset}
    {step : Step config checks u v} (mem : run.Contains step) : v ∈ run.states := by
  induction mem with
  | last pre step => exact List.mem_append_right _ (List.mem_singleton_self _)
  | earlier _ _ ih => exact List.mem_append_left _ ih

/-- A checkpoint weighed by a run from slot zero hashes a header stamped at its first slot. -/
private theorem stamped_of_checkpointWeights (start : g.state.slot = 0)
    {states : List (ForkedBeaconState preset)} {c : Models.Ffg.Checkpoint (RecordedRoot states)}
    (w : (run.checkpointWeights (toRecordedRoot states) c).Nonempty) :
    ∃ h, run.Stamped (c.epoch * preset.SLOTS_PER_EPOCH.toNat) h ∧
      hashTreeRoot h = .ok c.block := by
  obtain ⟨_, u, v, step, mem, _, epoch, root, _, got, rfl, _⟩ := w
  obtain ⟨slot, product, read⟩ := getBlockRoot_ok_iff.mp got
  dsimp only
  rw [← (Uint64.mulChecked_ok_iff.mp product).2]
  exact stamped_of_records start ⟨u, Run.mem_states_of_contains mem, read⟩

/-- Post-fork roots of opposite branches conflict in the recorded order. -/
private theorem postForkRoot_conflicting
    -- The starting state and its latest block header are at slot zero.
    (start : g.state.slot = 0) (head : g.state.latestBlockHeader.slot = 0)
    -- The stamped headers have nonzero state roots, and header roots bind.
    (fl : StampedFilled L) (fr : StampedFilled R) (binds : HeadersBound L R)
    -- No stamped header hashes to the zero root.
    (nz : ∀ h, SeenEither L R h → hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    -- No header is stamped by both runs at or after the fork slot.
    (sep : ∀ {i j h}, L.Stamped i h → R.Stamped j h → d ≤ i → d ≤ j → False)
    -- A post-fork root of each run.
    (one : L.PostForkRoot d a) (two : R.PostForkRoot d b) :
    -- The two roots conflict in the recorded order.
    Models.Ffg.Conflicting (toRecordedRoot (L.states ++ R.states) a)
      (toRecordedRoot (L.states ++ R.states) b) := by
  have excludes {z} (one : L.PostForkRoot d z) (two : R.PostForkRoot d z) : False := by
    obtain ⟨i, h, sh, fresh, ha⟩ := one
    obtain ⟨j, k, sk, fresh2, hb⟩ := two
    have eq := binds (.inl ⟨_, sh⟩) (.inr ⟨_, sk⟩) ha hb
    subst k
    exact sep sh sk (fresh.trans (stamped_prior start head fl sh).1)
      (fresh2.trans (stamped_prior start head fr sk).1)
  have swap : HeadersBound R L := fun s t => binds (Or.symm s) (Or.symm t)
  have keep {z w} (new : R.PostForkRoot d z) (edge : recordedRootEdge (L.states ++ R.states) z w) :
      R.PostForkRoot d w := by
    apply postForkRoot_step start head fr fl swap (fun h m => nz h (Or.symm m))
      (fun sk sh dj di => sep sh sk di dj) new
    obtain ⟨s, m, link⟩ := edge
    exact ⟨s, List.mem_append.mpr (List.mem_append.mp m).symm, link⟩
  constructor
  · intro path
    apply excludes _ two
    change Relation.ReflTransGen _ a b at path
    clear two
    induction path with
    | refl => exact one
    | tail _ edge ih => exact postForkRoot_step start head fl fr binds nz sep ih edge
  · intro path
    apply excludes one
    change Relation.ReflTransGen _ b a at path
    clear one
    induction path with
    | refl => exact two
    | tail _ edge ih => exact keep ih edge

/-- A finalized checkpoint past the fork slot is a post-fork root of the run. -/
private theorem postForkRoot_finalized (start : g.state.slot = 0) (valid : Invariant g.state)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (new : run.FinalizedPast d)
    (early : g.state.slot.toNat <
      y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    run.PostForkRoot d y.state.finalizedCheckpoint.root := by
  obtain ⟨i, h, ⟨u, v, ok, mem, eq, rfl⟩, fresh, before⟩ := new
  obtain ⟨fits, record⟩ := (ChainRoots.of_run window valid run).checkpoints _ (by simp) early
  obtain ⟨k, ⟨w, z, ok2, mem2, eq2, rfl⟩, hash⟩ := stamped_of_records start record
  refine ⟨_, _, ⟨_, _, _, mem2, rfl, rfl⟩, ?_, hash⟩
  rcases Run.contains_same_or_before mem mem2 with ⟨_, same, _⟩ | mid | mid
  · exact same ▸ fresh
  · obtain ⟨path⟩ := mid
    exact fresh.trans ((latestBlockHeader_slot_le_of_chainSteps path.chainSteps).trans
      (Step.slot ok2).chainStep.latestBlockHeader_slot_le)
  · obtain ⟨path⟩ := mid
    have le := path.slot_le
    have next := (advanceSlotAcross_cases ok2).1
    have lim := y.state.slot.toNat_lt
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)] at eq2
    omega

/-- The objects that a contained step hashes are objects that the run hashes. -/
private theorem hashObjects_subset_of_contains {run : Run config checks g y}
    {u v : ForkedBeaconState preset} {step : Step config checks u v} (mem : run.Contains step) :
    step.hashObjects ⊆ run.hashObjects := by
  induction mem with
  | last pre step => exact fun _ member => List.mem_append_right pre.hashObjects member
  | earlier _ next ih => exact fun _ member => List.mem_append_left next.hashObjects (ih member)

/-- With no zero root among the objects of a run, its stamped headers are among them, nonzero. -/
private theorem stamped_guards {run : Run config checks g y}
    (nonzero : ∀ object ∈ run.hashObjects, object.root ≠ some (Vector.replicate 32 0))
    (s : run.Stamped i h) :
    .header h ∈ run.hashObjects ∧ h.stateRoot ≠ Vector.replicate 32 0 ∧
      hashTreeRoot h ≠ .ok (Vector.replicate 32 0) := by
  obtain ⟨u, v, ok, mem, _, rfl⟩ := s
  have objects := hashObjects_subset_of_contains mem
  have member : HashObject.header v.state.latestBlockHeader ∈ run.hashObjects :=
    objects (by simp [Step.hashObjects])
  refine ⟨member, ?_, fun zero => nonzero _ member (by simp [HashObject.root, zero,
    Except.toOption])⟩
  obtain ⟨-, -, -, root, hashed, header⟩ := advanceSlotAcross_cases ok
  rw [header]
  split
  · intro zero
    apply nonzero (.state u) (objects (by simp [Step.hashObjects]))
    simp only [HashObject.root, hashed, ← zero, Except.toOption]
  · assumption

/-- Without hash evidence, the stamped headers of two runs bind and avoid zero roots. -/
private theorem guards_of_not_hashEvidence {L : Run config checks g left}
    {R : Run config checks g right} (none : ¬HashEvidence (L.hashObjects ++ R.hashObjects)) :
    StampedFilled L ∧ StampedFilled R ∧ HeadersBound L R ∧
      ∀ h, SeenEither L R h → hashTreeRoot h ≠ .ok (Vector.replicate 32 0) := by
  have nonzero : ∀ object ∈ L.hashObjects ++ R.hashObjects,
      object.root ≠ some (Vector.replicate 32 0) :=
    fun object member zero => none (hashEvidence_iff.mpr (.inr ⟨object, member, zero⟩))
  have onLeft {i h} (s : L.Stamped i h) :=
    stamped_guards (fun object member => nonzero object (List.mem_append_left _ member)) s
  have onRight {i h} (s : R.Stamped i h) :=
    stamped_guards (fun object member => nonzero object (List.mem_append_right _ member)) s
  have seen {h} (s : SeenEither L R h) : .header h ∈ L.hashObjects ++ R.hashObjects ∧
      hashTreeRoot h ≠ .ok (Vector.replicate 32 0) := by
    rcases s with ⟨_, s⟩ | ⟨_, s⟩
    · exact ⟨List.mem_append_left _ (onLeft s).1, (onLeft s).2.2⟩
    · exact ⟨List.mem_append_right _ (onRight s).1, (onRight s).2.2⟩
  refine ⟨fun _ _ s => (onLeft s).2.1, fun _ _ s => (onRight s).2.1, ?_,
    fun _ s => (seen s).2⟩
  intro h k z one two hashH hashK
  exact (header_binding _ h k (seen one).1 (seen two).1 z hashH hashK).resolve_right none

/-- A genesis state built from deposits is at slot zero. -/
private theorem genesis_slot (genesis : Genesis config checks g) : g.state.slot = 0 := by
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  simpa [GENESIS_SLOT] using (initializeBeaconStateFromEth1_checkpoints initialized).1

end Helpers

/-- Every root link of a step of either run is in order in the recorded order of the two runs. -/
theorem toRecordedRoot_le_of_contains
    -- Two runs from a common starting state.
    {L : Run config checks g left} {R : Run config checks g right}
    -- A step from one state to the next.
    {u v : ForkedBeaconState preset} {step : Step config checks u v}
    -- The step belongs to the left or right run.
    (member : L.Contains step ∨ R.Contains step)
    -- A pair of roots.
    {link : Root × Root}
    -- The link appears in the recorded root links of the post-state.
    (linkMem : link ∈ rootLinks v.state) :
    -- The order of the combined state lists orders that link.
    toRecordedRoot (L.states ++ R.states) link.1 ≤ toRecordedRoot (L.states ++ R.states) link.2 :=
  Relation.ReflTransGen.single (r := recordedRootEdge (L.states ++ R.states))
    ⟨v, List.mem_append.mpr (member.imp after_mem_states after_mem_states), linkMem⟩

/-- Post-fork roots of runs split at a slot conflict in the recorded order, or hashes fail. -/
theorem toRecordedRoot_conflicting_postForkRoots
    -- Two runs from a common starting state.
    {L : Run config checks g left} {R : Run config checks g right}
    -- The starting state is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The two runs stamp distinct headers at the fork slot.
    (split : ∃ f k, L.Stamped d f ∧ R.Stamped d k ∧ f ≠ k) :
    -- Either SHA-256 collides in a header root, or a header or state of the runs has root zero,
    HashEvidence (L.hashObjects ++ R.hashObjects) ∨
    -- or every post-fork root of the left run conflicts with every one of the right run.
    ∀ a b, L.PostForkRoot d a → R.PostForkRoot d b →
      Models.Ffg.Conflicting (toRecordedRoot (L.states ++ R.states) a)
        (toRecordedRoot (L.states ++ R.states) b) := by
  by_cases evidence : HashEvidence (L.hashObjects ++ R.hashObjects)
  · exact .inl evidence
  obtain ⟨fl, fr, binds, nz⟩ := guards_of_not_hashEvidence evidence
  have start := genesis_slot genesis
  have head := (genesis_header genesis).1
  obtain ⟨f, k, sf, sk, diff⟩ := split
  have sep : ∀ {i j h}, L.Stamped i h → R.Stamped j h → d ≤ i → d ≤ j → False :=
    fun one two => stamped_disjoint_after_fork start head fl fr binds
      (fun _ sl sr => diff ((stamped_unique sf sl).trans (stamped_unique sr sk))) one two
  exact .inr fun a b => postForkRoot_conflicting start head fl fr binds nz sep

/-- Finalized roots past a split of the runs conflict in the recorded order, or hashes fail. -/
theorem toRecordedRoot_conflicting_finalized
    -- Two runs from a common starting state.
    {L : Run config checks g left} {R : Run config checks g right}
    -- The starting state is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The buffer of roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The fork slot is positive.
    (pos : 0 < d)
    -- Both runs stamp distinct headers at the fork slot.
    (split : ∃ f k, L.Stamped d f ∧ R.Stamped d k ∧ f ≠ k)
    -- The left run cached a header from the fork slot on, by the first slot of its finalized epoch.
    (leftFinal : L.FinalizedPast d)
    -- The right run did the same.
    (rightFinal : R.FinalizedPast d) :
    -- Either SHA-256 collides in a header root, or a header or state of the runs has root zero,
    HashEvidence (L.hashObjects ++ R.hashObjects) ∨
    -- or the two finalized checkpoint roots conflict in the recorded root order.
    Models.Ffg.Conflicting
      (toRecordedRoot (L.states ++ R.states) left.state.finalizedCheckpoint.root)
      (toRecordedRoot (L.states ++ R.states) right.state.finalizedCheckpoint.root) := by
  by_cases evidence : HashEvidence (L.hashObjects ++ R.hashObjects)
  · exact .inl evidence
  obtain ⟨fl, fr, -, -⟩ := guards_of_not_hashEvidence evidence
  have conflict := (toRecordedRoot_conflicting_postForkRoots genesis split).resolve_left evidence
  have start := genesis_slot genesis
  have head := (genesis_header genesis).1
  have valid := Genesis.invariant genesis
  have early {y} {path : Run config checks g y} (filled : StampedFilled path)
      (new : path.FinalizedPast d) :
      g.state.slot.toNat <
        y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    obtain ⟨i, h, s, fresh, le⟩ := new
    rw [start, UInt64.toNat_zero]
    exact pos.trans_le ((fresh.trans (stamped_prior start head filled s).1).trans le)
  exact .inr (conflict _ _
    (postForkRoot_finalized start valid window leftFinal (early fl leftFinal))
    (postForkRoot_finalized start valid window rightFinal (early fr rightFinal)))

/-- Every checkpoint that runs split at a slot both weigh starts before it, or hashes fail. -/
theorem checkpointWeights_epoch_lt_of_split
    -- Two runs from a common starting state.
    {L : Run config checks g left} {R : Run config checks g right}
    -- The starting state is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The two runs stamp distinct headers at the fork slot.
    (split : ∃ f k, L.Stamped d f ∧ R.Stamped d k ∧ f ≠ k) :
    -- Either SHA-256 collides in a header root, or a header or state of the runs has root zero,
    HashEvidence (L.hashObjects ++ R.hashObjects) ∨
    -- or every checkpoint that both runs weigh starts before the fork slot.
    ∀ c, (L.checkpointWeights (toRecordedRoot (L.states ++ R.states)) c).Nonempty →
      (R.checkpointWeights (toRecordedRoot (L.states ++ R.states)) c).Nonempty →
      c.epoch * preset.SLOTS_PER_EPOCH.toNat < d := by
  by_cases evidence : HashEvidence (L.hashObjects ++ R.hashObjects)
  · exact .inl evidence
  obtain ⟨fl, fr, binds, -⟩ := guards_of_not_hashEvidence evidence
  have start := genesis_slot genesis
  have head := (genesis_header genesis).1
  obtain ⟨f, k, sf, sk, diff⟩ := split
  refine .inr fun c one two => ?_
  -- The checkpoint names one header that both runs cached at its first slot.
  obtain ⟨h, sh, hash⟩ := stamped_of_checkpointWeights start one
  obtain ⟨k', sk', hash2⟩ := stamped_of_checkpointWeights start two
  have eq := binds (.inl ⟨_, sh⟩) (.inr ⟨_, sk'⟩) hash hash2
  subst k'
  -- No header is cached by both runs at or after the fork slot.
  exact Nat.lt_of_not_ge fun le => stamped_disjoint_after_fork start head fl fr binds
    (fun _ sl sr => diff ((stamped_unique sf sl).trans (stamped_unique sr sk))) sh sk' le le

/-- Branches split at the slot of the fork state share the maps of active sets, or hashes fail. -/
theorem exists_forkedSets_of_split
    -- A shared prefix run to the fork state.
    (shared : Run config checks g x)
    -- The left branch continuing from the fork state.
    (toLeft : Run config checks x left)
    -- The right branch continuing from the fork state.
    (toRight : Run config checks x right)
    -- The starting state is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The preset seed lookahead is at least one epoch.
    (look : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Each epoch has at least two slots.
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The two branches stamp distinct headers at the slot of the fork state.
    (split : ∃ f k, (shared.append toLeft).Stamped x.state.slot.toNat f ∧
      (shared.append toRight).Stamped x.state.slot.toNat k ∧ f ≠ k) :
    -- The left full run from the starting state.
    let L := shared.append toLeft
    -- The right full run from the starting state.
    let R := shared.append toRight
    -- The states of both runs, whose recorded links order the roots.
    let S := L.states ++ R.states
    -- Either SHA-256 collides in a header root, or a header or state of the runs has root zero,
    HashEvidence (L.hashObjects ++ R.hashObjects) ∨
    -- or one pair of maps gives the active sets of each branch on what it weighs.
    ∃ V U : Models.Ffg.Checkpoint (RecordedRoot S) → Finset ValidatorIndex,
      (∀ c, (L.checkpointWeights (toRecordedRoot S) c).Nonempty →
        V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1)) ∧
      (∀ c, (R.checkpointWeights (toRecordedRoot S) c).Nonempty →
        V c = activeSetAt right.state c.epoch ∧
        U c = activeSetAt right.state (c.epoch + 1)) := by
  intro L R S
  rcases checkpointWeights_epoch_lt_of_split genesis split with evidence | before
  · exact .inl evidence
  -- A checkpoint that both branches weigh has its next epoch by the fixed epoch of the fork.
  have fixed (c) (one : (L.checkpointWeights (toRecordedRoot S) c).Nonempty)
      (two : (R.checkpointWeights (toRecordedRoot S) c).Nonempty) :
      c.epoch + 1 ≤ (activityFixedEpoch x.state).toNat := by
    have lt := before c one two
    have small :=
      (Nat.le_div_iff_mul_le (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)).mpr lt.le
    have fits := x.state.slot.toNat_lt
    have twice := Nat.mul_le_mul_left c.epoch slots
    rw [activityFixedEpoch_toNat, getCurrentEpoch_toNat]
    omega
  exact .inr (exists_forkedSets (block := toRecordedRoot S) shared toLeft toRight
    (fun c a b late => False.elim (by have := fixed c a b; omega))
    (fun c a b late => False.elim (Nat.not_lt_of_le (fixed c a b) late)))

section RecordedSafety

variable
    -- A run from genesis reaches a state `x`, and two runs go on from `x`.
    (shared : Run config checks g x) (toLeft : Run config checks x left)
    (toRight : Run config checks x right)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The two branches cache different headers at the slot of `x`.
    (split : ∃ f k, (shared.append toLeft).Stamped x.state.slot.toNat f ∧
      (shared.append toRight).Stamped x.state.slot.toNat k ∧ f ≠ k)
    -- The left run cached a header from that slot on, by the first slot of its finalized epoch.
    (leftFinal : (shared.append toLeft).FinalizedPast x.state.slot.toNat)
    -- The right run did the same.
    (rightFinal : (shared.append toRight).FinalizedPast x.state.slot.toNat)
    -- Assume more than 1.5 increments active before each step of the left run that ends an epoch.
    (largeLeft : ∀ {u v} (step : Step config checks u v), (shared.append toLeft).Contains step →
      v.state.slot ≠ u.state.slot → (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (fun index => balanceAt u.state index.toNat)
          (getActiveValidatorIndices u.state (getCurrentEpoch u.state)).toFinset)
    -- Assume the same of each step of the right run.
    (largeRight : ∀ {u v} (step : Step config checks u v), (shared.append toRight).Contains step →
      v.state.slot ≠ u.state.slot → (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (fun index => balanceAt u.state index.toNat)
          (getActiveValidatorIndices u.state (getCurrentEpoch u.state)).toFinset)
    -- Assume the guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : Apriori.forkGuardAt config x high)
    -- Assume both finalized epochs lie at or before `high`.
    (to_high : max left.state.finalizedCheckpoint.epoch.toNat
      right.state.finalizedCheckpoint.epoch.toNat ≤ high)
    {exitCap cap big inherited rise : Nat}
    -- Assume the left branch meets the caller bounds of the window other than the slashed one.
    (leftBounds : RunWindowQueueBounds config checks toLeft
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise)
    -- Assume the right branch meets the same caller bounds, with the same constants.
    (rightBounds : RunWindowQueueBounds config checks toRight
      (min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      (max left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat)
      exitCap cap big inherited rise)

include genesis twoSlots maxLookahead parameters caps aligned split leftFinal rightFinal
  largeLeft largeRight guard to_high leftBounds rightBounds

open scoped Classical in
/-- Branches split at the slot of `x` bound its stake with the largest slashed change. -/
theorem accountable_safety_slack_of_forked_runs_recorded_slashedChange :
    -- The left full run from genesis.
    let L := shared.append toLeft
    -- The right full run from genesis.
    let R := shared.append toRight
    -- The states of both runs, whose recorded links order the roots.
    let S := L.states ++ R.states
    -- Either SHA-256 collides in a header root, or a header or state of the runs has root zero,
    HashEvidence (L.hashObjects ++ R.hashObjects) ∨
    -- or the largest correction is at most the charge from slashing counts,
    forkedRunsSlashedChange toLeft toRight ≤
      (3 * max toLeft.slashingCount toRight.slashingCount +
        (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
          preset.largestEffectiveBalance ∧
    -- and maps `V` and `U` give each checkpoint weighed by a branch the active sets of that branch,
    ∃ V U : Models.Ffg.Checkpoint (RecordedRoot S) → Finset ValidatorIndex,
      (∀ c, (L.checkpointWeights (toRecordedRoot S) c).Nonempty →
        V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1)) ∧
      (∀ c, (R.checkpointWeights (toRecordedRoot S) c).Nonempty →
        V c = activeSetAt right.state c.epoch ∧ U c = activeSetAt right.state (c.epoch + 1)) ∧
      -- and two checkpoints `l` and `r` exist; the epoch of `l` lies between the finalized epochs.
      ∃ l r : Models.Ffg.Checkpoint (RecordedRoot S),
        min left.state.finalizedCheckpoint.epoch.toNat
            right.state.finalizedCheckpoint.epoch.toNat ≤ l.epoch ∧
        l.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
          right.state.finalizedCheckpoint.epoch.toNat ∧
        -- The epoch of `r` lies between the finalized epochs.
        min left.state.finalizedCheckpoint.epoch.toNat
            right.state.finalizedCheckpoint.epoch.toNat ≤ r.epoch ∧
        r.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
          right.state.finalizedCheckpoint.epoch.toNat ∧
        -- `l` is slack-justified with the weights and votes of both branches together.
        Models.Ffg.SlackJustified V U
          (fun c => L.checkpointWeights (toRecordedRoot S) c ∪
            R.checkpointWeights (toRecordedRoot S) c)
          (toRecordedRoot S (Vector.replicate 32 0))
          (ffgVotes (toRecordedRoot S) L.stepVotes ∪ ffgVotes (toRecordedRoot S) R.stepVotes) l ∧
        -- So is `r`.
        Models.Ffg.SlackJustified V U
          (fun c => L.checkpointWeights (toRecordedRoot S) c ∪
            R.checkpointWeights (toRecordedRoot S) c)
          (toRecordedRoot S (Vector.replicate 32 0))
          (ffgVotes (toRecordedRoot S) L.stepVotes ∪ ffgVotes (toRecordedRoot S) R.stepVotes) r ∧
        -- A branch weighs each of `l` and `r`, which fixes its sets.
        (L.checkpointWeights (toRecordedRoot S) l ∪
          R.checkpointWeights (toRecordedRoot S) l).Nonempty ∧
        (L.checkpointWeights (toRecordedRoot S) r ∪
          R.checkpointWeights (toRecordedRoot S) r).Nonempty ∧
        -- The unslashed stake of `x` is at most 3 times their slashable stake plus twice the error.
        Models.stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
          3 * Models.stake (fun i => balanceAt x.state i.toNat)
            ({v ∈ V l ∩ V r | Models.Ffg.Slashable
              (ffgVotes (toRecordedRoot S) L.stepVotes ∪ ffgVotes (toRecordedRoot S) R.stepVotes)
                v} ∩ unslashedSetAt x.state) +
          -- The error is the drift, the larger correction and twice the queue terms.
          2 * (Apriori.forkDrift (config := config) x high +
            forkedRunsSlashedChange toLeft toRight +
            2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
              max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
              inherited + rise)) := by
  intro L R S
  -- Without hash evidence, the order, the conflict and the sets all follow from the split.
  by_cases evidence : HashEvidence (L.hashObjects ++ R.hashObjects)
  · exact .inl evidence
  have start := genesis_slot genesis
  -- Genesis is at Phase 0 and `x` at Electra or later, so `x` is past the first epoch.
  have late : 0 < (getCurrentEpoch x.state).toNat := by
    by_contra early
    have same : getCurrentEpoch x.state = getCurrentEpoch g.state := UInt64.toNat_inj.mp (by
      rw [getCurrentEpoch_toNat g.state, start, UInt64.toNat_zero, Nat.zero_div]
      omega)
    rw [shared.fork_eq_of_same_epoch same, genesis.phase0] at electra
    exact absurd electra (by decide)
  have pos : 0 < x.state.slot.toNat := by
    rw [getCurrentEpoch_toNat] at late
    exact Nat.pos_of_ne_zero fun zero => by simp [zero] at late
  have hc := (toRecordedRoot_conflicting_finalized genesis
    (by have := parameters.roots; omega) pos split leftFinal rightFinal).resolve_left evidence
  obtain ⟨V, U, leftSets, rightSets⟩ :=
    (exists_forkedSets_of_split shared toLeft toRight genesis maxLookahead twoSlots
      split).resolve_left evidence
  -- Each finalized epoch is at or after the current epoch of `x`, by its cached header.
  obtain ⟨fl, fr, -, -⟩ := guards_of_not_hashEvidence evidence
  have head := (genesis_header genesis).1
  have past {y} {path : Run config checks g y} (filled : StampedFilled path)
      (new : path.FinalizedPast x.state.slot.toNat) :
      (getCurrentEpoch x.state).toNat ≤ y.state.finalizedCheckpoint.epoch.toNat := by
    obtain ⟨i, h, s, fresh, le⟩ := new
    have cached := (fresh.trans (stamped_prior start head filled s).1).trans le
    rw [getCurrentEpoch_toNat]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact cached)
  have from_x := Nat.le_min.mpr ⟨past fl leftFinal, past fr rightFinal⟩
  -- The guard asks for a withdrawal delay of at least two epochs.
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, two, -⟩ := guard
    omega
  obtain ⟨l, r, lowL, highL, lowR, highR, justL, justR, weighL, weighR, bound⟩ :=
    accountable_safety_slack_of_forked_runs_slashedChange (block := toRecordedRoot S)
      shared toLeft toRight genesis electra twoSlots maxLookahead
      (by have := parameters.roots; omega) parameters.lookahead parameters caps aligned
      (fun step member => ⟨largeLeft step member,
        fun _ link => toRecordedRoot_le_of_contains (.inl member) link⟩)
      (fun step member => ⟨largeRight step member,
        fun _ link => toRecordedRoot_le_of_contains (.inr member) link⟩)
      hc leftSets rightSets guard from_x to_high leftBounds rightBounds
  -- Both epochs are positive, so neither checkpoint is the genesis checkpoint.
  have weighed {c : Models.Ffg.Checkpoint (RecordedRoot S)}
      (low : min left.state.finalizedCheckpoint.epoch.toNat
        right.state.finalizedCheckpoint.epoch.toNat ≤ c.epoch) {p : Prop}
      (either : c = { block := toRecordedRoot S (Vector.replicate 32 0), epoch := 0 } ∨ p) : p :=
    either.resolve_left fun eq => by
      have zero := congrArg Models.Ffg.Checkpoint.epoch eq
      dsimp only at zero
      omega
  have le :=
    forkedRunsSlashedChange_le_slashingCount shared toLeft toRight genesis caps delay from_x
  exact .inr ⟨le, V, U, leftSets, rightSets, l, r, lowL, highL, lowR, highR, justL, justR,
    weighed lowL weighL, weighed lowR weighR, bound⟩

open scoped Classical in
/-- **Branches split at the slot of `x` bound its stake in the recorded order, or hashes fail.**

It is the bound with slashing counts, in that order.

The order, the conflict, the sets, the start of the window and the withdrawal delay are derived. -/
theorem accountable_safety_slack_of_forked_runs_recorded :
    -- The left full run from genesis.
    let L := shared.append toLeft
    -- The right full run from genesis.
    let R := shared.append toRight
    -- The states of both runs, whose recorded links order the roots.
    let S := L.states ++ R.states
    -- Either SHA-256 collides in a header root, or a header or state of the runs has root zero,
    HashEvidence (L.hashObjects ++ R.hashObjects) ∨
    -- or maps `V` and `U` give each checkpoint that a branch weighs the active sets of that branch,
    ∃ V U : Models.Ffg.Checkpoint (RecordedRoot S) → Finset ValidatorIndex,
      (∀ c, (L.checkpointWeights (toRecordedRoot S) c).Nonempty →
        V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1)) ∧
      (∀ c, (R.checkpointWeights (toRecordedRoot S) c).Nonempty →
        V c = activeSetAt right.state c.epoch ∧ U c = activeSetAt right.state (c.epoch + 1)) ∧
      -- and two checkpoints `l` and `r` exist; the epoch of `l` lies between the finalized epochs.
      ∃ l r : Models.Ffg.Checkpoint (RecordedRoot S),
        min left.state.finalizedCheckpoint.epoch.toNat
            right.state.finalizedCheckpoint.epoch.toNat ≤ l.epoch ∧
        l.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
          right.state.finalizedCheckpoint.epoch.toNat ∧
        -- The epoch of `r` lies between the finalized epochs.
        min left.state.finalizedCheckpoint.epoch.toNat
            right.state.finalizedCheckpoint.epoch.toNat ≤ r.epoch ∧
        r.epoch ≤ max left.state.finalizedCheckpoint.epoch.toNat
          right.state.finalizedCheckpoint.epoch.toNat ∧
        -- `l` is slack-justified with the weights and votes of both branches together.
        Models.Ffg.SlackJustified V U
          (fun c => L.checkpointWeights (toRecordedRoot S) c ∪
            R.checkpointWeights (toRecordedRoot S) c)
          (toRecordedRoot S (Vector.replicate 32 0))
          (ffgVotes (toRecordedRoot S) L.stepVotes ∪ ffgVotes (toRecordedRoot S) R.stepVotes) l ∧
        -- So is `r`.
        Models.Ffg.SlackJustified V U
          (fun c => L.checkpointWeights (toRecordedRoot S) c ∪
            R.checkpointWeights (toRecordedRoot S) c)
          (toRecordedRoot S (Vector.replicate 32 0))
          (ffgVotes (toRecordedRoot S) L.stepVotes ∪ ffgVotes (toRecordedRoot S) R.stepVotes) r ∧
        -- A branch weighs each of `l` and `r`, which fixes its sets.
        (L.checkpointWeights (toRecordedRoot S) l ∪
          R.checkpointWeights (toRecordedRoot S) l).Nonempty ∧
        (L.checkpointWeights (toRecordedRoot S) r ∪
          R.checkpointWeights (toRecordedRoot S) r).Nonempty ∧
        -- The unslashed stake of `x` is at most 3 times their slashable stake plus twice the error.
        Models.stake (fun i => balanceAt x.state i.toNat) (unslashedSetAt x.state) ≤
          3 * Models.stake (fun i => balanceAt x.state i.toNat)
            ({v ∈ V l ∩ V r | Models.Ffg.Slashable
              (ffgVotes (toRecordedRoot S) L.stepVotes ∪ ffgVotes (toRecordedRoot S) R.stepVotes)
                v} ∩ unslashedSetAt x.state) +
          -- The error is the drift, the slashed charge, and twice the queue terms.
          2 * (Apriori.forkDrift (config := config) x high +
            -- The slashed charge counts three times the slashings of the branch with more of them.
            (3 * max toLeft.slashingCount toRight.slashingCount +
              -- It adds the keys slashed and active at `x`, each at the largest effective balance.
              (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
                preset.largestEffectiveBalance +
            2 * (max (exitCap + big) (x.state.exitBalanceToConsume electra).toNat +
              max (cap + big) (x.state.consolidationBalanceToConsume electra).toNat +
              inherited + rise)) := by
  intro L R S
  rcases accountable_safety_slack_of_forked_runs_recorded_slashedChange shared toLeft toRight
      genesis electra twoSlots maxLookahead parameters caps aligned split leftFinal rightFinal
      largeLeft largeRight guard to_high leftBounds rightBounds with
    evidence | ⟨le, V, U, leftSets, rightSets, l, r, lowL, highL, lowR, highR, justL, justR,
      weighL, weighR, bound⟩
  · exact .inl evidence
  · refine .inr ⟨V, U, leftSets, rightSets, l, r, lowL, highL, lowR, highR, justL, justR,
      weighL, weighR, ?_⟩
    dsimp only [S, L, R]
    omega

end RecordedSafety

end EthLib.Consensus.DirectSafety
