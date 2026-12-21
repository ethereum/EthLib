module

public import EthLib.Consensus.Proofs.DirectSafety.FfgAccountableSafety
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Cryptography.Hash.Collision
import EthLib.Consensus.Proofs.DirectSafety.Hashes
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Recorded root preorder across two forked runs

Two runs sharing a prefix induce a root preorder from their recorded block-root links.

Absent a header hash collision, tips and finalized checkpoints past the fork slot conflict.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Serialization.Ssz.SszType Cryptography.Hash

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g x y left right : ForkedBeaconState preset} {i j d : Nat} {h k : BeaconBlockHeader}
  {a b : Root}

/-- One recorded parent-child block-root link witnessed by some state in the list. -/
def recordedRootEdge (states : List (ForkedBeaconState preset)) (a b : Root) : Prop :=
  ∃ s ∈ states, (a, b) ∈ rootLinks s.state

/-- The least preorder on roots containing every recorded root link of the listed states. -/
@[instance_reducible]
def recordedRootOrder (states : List (ForkedBeaconState preset)) : Preorder Root where
  le := Relation.ReflTransGen (recordedRootEdge states)
  lt a b :=
    Relation.ReflTransGen (recordedRootEdge states) a b ∧
      ¬Relation.ReflTransGen (recordedRootEdge states) b a
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- A slot step of the run at the given slot cached the header as the latest block header. -/
def Stamped (run : Run config checks g y) (slot : Nat) (header : BeaconBlockHeader) : Prop :=
  ∃ u v, ∃ ok : advanceSlotAcross config checks u = .ok v,
    run.Contains (.slot ok) ∧ u.state.slot.toNat = slot ∧ v.state.latestBlockHeader = header

/-- The header was cached by a slot step of at least one of the two runs. -/
def SeenEither (L : Run config checks g left) (R : Run config checks g right)
    (header : BeaconBlockHeader) : Prop :=
  (∃ slot, Stamped L slot header) ∨ ∃ slot, Stamped R slot header

/-- The root hashes a header stamped along the run whose own slot is at or after the fork slot. -/
def FreshTip (run : Run config checks g y) (forkSlot : Nat) (root : Root) : Prop :=
  ∃ slot header, Stamped run slot header ∧ forkSlot ≤ header.slot.toNat ∧
    hashTreeRoot header = .ok root

/-- A header at or after the fork slot was stamped by the run at or before its finalized slot. -/
def FinalizedPast (run : Run config checks g y) (forkSlot : Nat) : Prop :=
  ∃ slot header, Stamped run slot header ∧ forkSlot ≤ header.slot.toNat ∧
    slot ≤ y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat

section Helpers

variable {run : Run config checks g y}

/-- Appending a step preserves every stamped header of the run. -/
private theorem stamped_snoc {step : Step config checks y x} (s : Stamped run i h) :
    Stamped (run.snoc step) i h := by
  obtain ⟨u, v, ok, mem, atSlot, eq⟩ := s
  exact ⟨u, v, ok, .earlier mem step, atSlot, eq⟩

/-- Two slot steps at the same slot along one run cache the same header. -/
private theorem stamped_unique (one : Stamped run i h) (two : Stamped run i k) : h = k := by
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
      (0 < y.state.slot.toNat → ∃ f, Stamped path (y.state.slot.toNat - 1) f ∧
        hashTreeRoot f = .ok y.state.latestBlockHeader.parentRoot)) ∨
    (y.state.latestBlockHeader.slot.toNat < y.state.slot.toNat ∧
      Stamped path (y.state.slot.toNat - 1) y.state.latestBlockHeader) := by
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
  ∀ i h, Stamped path i h → h.stateRoot ≠ Vector.replicate 32 0

/-- Stepping back one slot from a stamp stays on the same header across skips or hits its parent. -/
private theorem stamped_prior (start : g.state.slot = 0)
    (head : g.state.latestBlockHeader.slot = 0) (filled : StampedFilled run)
    (s : Stamped run i h) :
    h.slot.toNat ≤ i ∧ (0 < i → ∃ f, Stamped run (i - 1) f ∧
      (h.slot.toNat < i → f = h) ∧
      (h.slot.toNat = i → hashTreeRoot f = .ok h.parentRoot)) := by
  obtain ⟨u, v, ok, mem, rfl, rfl⟩ := s
  obtain ⟨pre, post, eq⟩ := run.contains_split _ mem
  have liftStamp {f} (old : Stamped pre (u.state.slot.toNat - 1) f) :
      Stamped run (u.state.slot.toNat - 1) f := by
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
    ∃ h, Stamped path slot.toNat h ∧ hashTreeRoot h = .ok a := by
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
    (read : run.Records slot a) : ∃ h, Stamped run slot.toNat h ∧ hashTreeRoot h = .ok a := by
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
    (split : ∀ f, Stamped L d f → Stamped R d f → False)
    (one : Stamped L i h) (two : Stamped R j h) (di : d ≤ i) (dj : d ≤ j) : False := by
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

/-- Once a path reaches a fresh tip on one branch, every recorded root edge stays on that branch. -/
private theorem freshTip_step (start : g.state.slot = 0)
    (head : g.state.latestBlockHeader.slot = 0)
    (fl : StampedFilled L) (fr : StampedFilled R) (binds : HeadersBound L R)
    (nz : ∀ h, SeenEither L R h → hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    (sep : ∀ {i j h}, Stamped L i h → Stamped R j h → d ≤ i → d ≤ j → False)
    (new : FreshTip L d a) (edge : recordedRootEdge (L.states ++ R.states) a b) :
    FreshTip L d b := by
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

/-- Both endpoints of a contained step lie in the state list of the run. -/
private theorem endpoints_mem_states {u v : ForkedBeaconState preset}
    {step : Step config checks u v} (mem : run.Contains step) :
    u ∈ run.states ∧ v ∈ run.states := by
  induction mem with
  | last pre step =>
    refine ⟨List.mem_append_left _ ?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
    cases pre with
    | nil => exact List.mem_singleton_self _
    | snoc => exact List.mem_append_right _ (List.mem_singleton_self _)
  | earlier _ _ ih => exact ⟨List.mem_append_left _ ih.1, List.mem_append_left _ ih.2⟩

/-- A checkpoint weighed along a run from slot zero hashes a header stamped at its epoch. -/
private theorem stamped_of_checkpointWeights (start : g.state.slot = 0)
    {c : Models.Ffg.Checkpoint Root} (w : (run.checkpointWeights id c).Nonempty) :
    ∃ h, Stamped run (c.epoch * preset.SLOTS_PER_EPOCH.toNat) h ∧
      hashTreeRoot h = .ok c.block := by
  obtain ⟨_, u, v, step, mem, _, epoch, root, _, got, rfl, _⟩ := w
  obtain ⟨slot, product, read⟩ := getBlockRoot_ok_iff.mp got
  dsimp only
  rw [← (Uint64.mulChecked_ok_iff.mp product).2]
  exact stamped_of_records start ⟨u, (endpoints_mem_states mem).1, read⟩

/-- Without a header collision, fresh tips on opposite branches conflict in the recorded order. -/
private theorem freshTip_conflicting (start : g.state.slot = 0)
    (head : g.state.latestBlockHeader.slot = 0) (fl : StampedFilled L) (fr : StampedFilled R)
    (binds : HeadersBound L R)
    (nz : ∀ h, SeenEither L R h → hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    (sep : ∀ {i j h}, Stamped L i h → Stamped R j h → d ≤ i → d ≤ j → False)
    (one : FreshTip L d a) (two : FreshTip R d b) :
    @Models.Ffg.Conflicting Root (recordedRootOrder (L.states ++ R.states)) a b := by
  have excludes {z} (one : FreshTip L d z) (two : FreshTip R d z) : False := by
    obtain ⟨i, h, sh, fresh, ha⟩ := one
    obtain ⟨j, k, sk, fresh2, hb⟩ := two
    have eq := binds (.inl ⟨_, sh⟩) (.inr ⟨_, sk⟩) ha hb
    subst k
    exact sep sh sk (fresh.trans (stamped_prior start head fl sh).1)
      (fresh2.trans (stamped_prior start head fr sk).1)
  have swap : HeadersBound R L := fun s t => binds (Or.symm s) (Or.symm t)
  have keep {z w} (new : FreshTip R d z) (edge : recordedRootEdge (L.states ++ R.states) z w) :
      FreshTip R d w := by
    apply freshTip_step start head fr fl swap (fun h m => nz h (Or.symm m))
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
    | tail _ edge ih => exact freshTip_step start head fl fr binds nz sep ih edge
  · intro path
    apply excludes one
    change Relation.ReflTransGen _ b a at path
    clear one
    induction path with
    | refl => exact two
    | tail _ edge ih => exact keep ih edge

/-- A finalized checkpoint past the fork slot is a fresh tip of the run. -/
private theorem freshTip_finalized (start : g.state.slot = 0) (valid : Invariant g.state)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (new : FinalizedPast run d)
    (early : g.state.slot.toNat <
      y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    FreshTip run d y.state.finalizedCheckpoint.root := by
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

/-- Split on whether header hashing is injective on headers seen across two runs. -/
private theorem headersBound_or_collision (L : Run config checks g left)
    (R : Run config checks g right) :
    (∃ h k z, SeenEither L R h ∧ SeenEither L R k ∧
      hashTreeRoot h = .ok z ∧ IsCollision hashTreeRoot (h, k)) ∨
      HeadersBound L R := by
  by_cases binds : HeadersBound L R
  · exact .inr binds
  · unfold HeadersBound at binds
    push Not at binds
    obtain ⟨h, k, z, sh, sk, first, second, ne⟩ := binds
    exact .inl ⟨h, k, z, sh, sk, first, ne, first.trans second.symm⟩

end Helpers

/-- Every root link of a step in either run is ordered in the recorded root preorder of both. -/
theorem recordedRootOrder_of_contains
    -- Two runs from a common starting state.
    {L : Run config checks g left} {R : Run config checks g right}
    -- A step contained in at least one of the two runs.
    {u v : ForkedBeaconState preset} {step : Step config checks u v}
    -- The step belongs to the left or right run.
    (member : L.Contains step ∨ R.Contains step)
    -- A root link recorded in the post-state of that step.
    {link : Root × Root}
    -- The link appears in the recorded root links of the post-state.
    (linkMem : link ∈ rootLinks v.state) :
    -- The preorder of the combined state lists orders that link.
    (recordedRootOrder (L.states ++ R.states)).le link.1 link.2 := by
  have mem : v ∈ L.states ++ R.states := List.mem_append.mpr
    (member.imp (fun h => (endpoints_mem_states h).2) (fun h => (endpoints_mem_states h).2))
  exact Relation.ReflTransGen.single (r := recordedRootEdge (L.states ++ R.states))
    ⟨v, mem, linkMem⟩

/-- Absent a header hash collision, fresh tips on diverging runs conflict in the recorded order. -/
theorem recordedRootOrder_conflicting_tips
    -- Two runs from a common starting state.
    {L : Run config checks g left} {R : Run config checks g right}
    -- The starting state and its latest block header are both at slot zero.
    (start : g.state.slot = 0)
    -- The latest block header of the starting state is at slot zero.
    (head : g.state.latestBlockHeader.slot = 0)
    -- Every stamped header of either run has a nonzero state root and a nonzero hash tree root.
    (guards : ∀ h, SeenEither L R h →
      h.stateRoot ≠ Vector.replicate 32 0 ∧ hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    -- The two runs stamp distinct headers at the fork slot.
    (split : ∃ f k, Stamped L d f ∧ Stamped R d k ∧ f ≠ k) :
    -- Either two headers stamped across the runs collide under hash tree root,
    (∃ h k z, SeenEither L R h ∧ SeenEither L R k ∧
      hashTreeRoot h = .ok z ∧ IsCollision hashTreeRoot (h, k)) ∨
    -- or every fresh tip on the left conflicts with every fresh tip on the right.
    ∀ a b, FreshTip L d a → FreshTip R d b →
      @Models.Ffg.Conflicting Root (recordedRootOrder (L.states ++ R.states)) a b := by
  rcases headersBound_or_collision L R with col | binds
  · exact .inl col
  · obtain ⟨f, k, sf, sk, diff⟩ := split
    have fl : StampedFilled L := fun i h s => (guards h (.inl ⟨i, s⟩)).1
    have fr : StampedFilled R := fun i h s => (guards h (.inr ⟨i, s⟩)).1
    have sep : ∀ {i j h}, Stamped L i h → Stamped R j h → d ≤ i → d ≤ j → False :=
      fun one two => stamped_disjoint_after_fork start head fl fr binds
        (fun _ sl sr => diff ((stamped_unique sf sl).trans (stamped_unique sr sk))) one two
    exact .inr fun a b => freshTip_conflicting start head fl fr binds
      (fun h m => (guards h m).2) sep

/-- Absent a header collision, finalized roots past a fork slot conflict in the recorded order. -/
theorem recordedRootOrder_conflicting_finalized
    -- Two runs from a valid starting state at slot zero.
    {L : Run config checks g left} {R : Run config checks g right}
    -- The starting state is at slot zero.
    (start : g.state.slot = 0)
    -- The latest block header of the starting state is at slot zero.
    (head : g.state.latestBlockHeader.slot = 0)
    -- The starting state meets the consensus invariant.
    (valid : Invariant g.state)
    -- The historical root buffer covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The fork slot is positive.
    (pos : 0 < d)
    -- Both runs stamp distinct headers at the fork slot.
    (split : ∃ f k, Stamped L d f ∧ Stamped R d k ∧ f ≠ k)
    -- Every stamped header of either run has a nonzero state root and a nonzero hash tree root.
    (guards : ∀ h, SeenEither L R h →
      h.stateRoot ≠ Vector.replicate 32 0 ∧ hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    -- The left run finalized at or after a header from at least the fork slot.
    (leftFinal : FinalizedPast L d)
    -- The right run finalized at or after a header from at least the fork slot.
    (rightFinal : FinalizedPast R d) :
    -- Either two headers stamped across the runs collide under hash tree root,
    (∃ h k z, SeenEither L R h ∧ SeenEither L R k ∧
      hashTreeRoot h = .ok z ∧ IsCollision hashTreeRoot (h, k)) ∨
    -- or the two finalized checkpoint roots conflict in the recorded root preorder.
    @Models.Ffg.Conflicting Root (recordedRootOrder (L.states ++ R.states))
      left.state.finalizedCheckpoint.root right.state.finalizedCheckpoint.root := by
  rcases recordedRootOrder_conflicting_tips start head guards split with col | conflict
  · exact .inl col
  · have fl : StampedFilled L := fun i h s => (guards h (.inl ⟨i, s⟩)).1
    have fr : StampedFilled R := fun i h s => (guards h (.inr ⟨i, s⟩)).1
    have early {y} {path : Run config checks g y} (filled : StampedFilled path)
        (new : FinalizedPast path d) :
        g.state.slot.toNat <
          y.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      obtain ⟨i, h, s, fresh, le⟩ := new
      rw [start, UInt64.toNat_zero]
      exact pos.trans_le ((fresh.trans (stamped_prior start head filled s).1).trans le)
    exact .inr (conflict _ _ (freshTip_finalized start valid window leftFinal (early fl leftFinal))
      (freshTip_finalized start valid window rightFinal (early fr rightFinal)))

/-- Absent a header collision, jointly weighed checkpoints of diverging runs share active sets. -/
theorem recordedRootOrder_joint_activeSet
    -- A shared prefix run to the fork state.
    (shared : Run config checks g x)
    -- The left branch continuing from the fork state.
    (toLeft : Run config checks x left)
    -- The right branch continuing from the fork state.
    (toRight : Run config checks x right)
    -- The starting state is at slot zero.
    (start : g.state.slot = 0)
    -- The latest block header of the starting state is at slot zero.
    (head : g.state.latestBlockHeader.slot = 0)
    -- The preset seed lookahead is at least one epoch.
    (look : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Each epoch has at least two slots.
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Every stamped header of either branch has a nonzero state root and hash tree root.
    (guards : ∀ h, SeenEither (shared.append toLeft) (shared.append toRight) h →
      h.stateRoot ≠ Vector.replicate 32 0 ∧ hashTreeRoot h ≠ .ok (Vector.replicate 32 0))
    -- The two branches stamp distinct headers at the slot of the fork state.
    (split : ∃ f k, Stamped (shared.append toLeft) x.state.slot.toNat f ∧
      Stamped (shared.append toRight) x.state.slot.toNat k ∧ f ≠ k) :
    -- The left full run from the starting state.
    let L := shared.append toLeft
    -- The right full run from the starting state.
    let R := shared.append toRight
    -- Either two headers stamped across the runs collide under hash tree root,
    (∃ h k z, SeenEither L R h ∧ SeenEither L R k ∧
      hashTreeRoot h = .ok z ∧ IsCollision hashTreeRoot (h, k)) ∨
    -- or every jointly weighed checkpoint lies within the fixed-activity window of the fork state.
    ((∀ c, (L.checkpointWeights id c).Nonempty → (R.checkpointWeights id c).Nonempty →
        c.epoch + 1 ≤ (activityFixedEpoch x.state).toNat ∧
        activeSetAt left.state c.epoch = activeSetAt right.state c.epoch ∧
        activeSetAt left.state (c.epoch + 1) = activeSetAt right.state (c.epoch + 1)) ∧
      -- Both branches share one pair of active-set maps over their weighed checkpoints.
      ∃ V U : Models.Ffg.Checkpoint Root → Finset ValidatorIndex,
        (∀ c, (L.checkpointWeights id c).Nonempty →
          V c = activeSetAt left.state c.epoch ∧ U c = activeSetAt left.state (c.epoch + 1)) ∧
        (∀ c, (R.checkpointWeights id c).Nonempty →
          V c = activeSetAt right.state c.epoch ∧
          U c = activeSetAt right.state (c.epoch + 1))) := by
  intro L R
  rcases headersBound_or_collision L R with col | binds
  · exact .inl col
  · obtain ⟨f, k, sf, sk, diff⟩ := split
    have fl : StampedFilled L := fun i h s => (guards h (.inl ⟨i, s⟩)).1
    have fr : StampedFilled R := fun i h s => (guards h (.inr ⟨i, s⟩)).1
    have sep : ∀ {i j h}, Stamped L i h → Stamped R j h →
        x.state.slot.toNat ≤ i → x.state.slot.toNat ≤ j → False :=
      fun one two => stamped_disjoint_after_fork start head fl fr binds
        (fun _ sl sr => diff ((stamped_unique sf sl).trans (stamped_unique sr sk))) one two
    have fixed (c) (one : (L.checkpointWeights id c).Nonempty)
        (two : (R.checkpointWeights id c).Nonempty) :
        c.epoch + 1 ≤ (activityFixedEpoch x.state).toNat := by
      obtain ⟨h, sh, hash⟩ := stamped_of_checkpointWeights start one
      obtain ⟨k, sk, hash2⟩ := stamped_of_checkpointWeights start two
      have eq := binds (.inl ⟨_, sh⟩) (.inr ⟨_, sk⟩) hash hash2
      subst k
      have lt : c.epoch * preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat :=
        Nat.lt_of_not_ge fun le => sep sh sk le le
      have small :=
        (Nat.le_div_iff_mul_le (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)).mpr lt.le
      have fits := x.state.slot.toNat_lt
      have twice := Nat.mul_le_mul_left c.epoch slots
      rw [activityFixedEpoch_toNat, getCurrentEpoch_toNat]
      omega
    obtain ⟨V, U, onLeft, onRight⟩ := exists_forkedSets (block := id) shared toLeft toRight
      (fun c a b late => False.elim (by have := fixed c a b; omega))
      (fun c a b late => False.elim (Nat.not_lt_of_le (fixed c a b) late))
    refine .inr ⟨fun c a b => ?_, V, U, onLeft, onRight⟩
    exact ⟨fixed c a b, (onLeft c a).1.symm.trans (onRight c b).1,
      (onLeft c a).2.symm.trans (onRight c b).2⟩

end EthLib.Consensus.DirectSafety
