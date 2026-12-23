module

public import EthLib.Consensus.Proofs.Gossip.CrossSeed
public import EthLib.Consensus.Proofs.Gossip.Topics

/-!
# Proofs: canonical replay batches for built column sidecars

Importing built column sidecars depends only on unseen sidecars kept at first key appearance.

Two batches agree on every singleton subnet iff they share the same canonical batch.

That canonical batch is the unique shortest equivalent batch and is contextually interchangeable.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base
open EthLib.Networking.Gossip (SubnetID)

variable {preset : Preset} {fork : Fork}

/-- Unseen built column sidecars kept in order of first key appearance. -/
def freshBuiltSidecars (seen : Seen) (xs : List (DataColumnSidecar preset fork)) :
    List (DataColumnSidecar preset fork) :=
  (xs.filter fun x => !(seen.containsDataColumnSidecar x)).eraseDupsBy sameDataColumnSidecarKey

-- First unseen representative of each key, preserving the whole sidecar.
private def front (seen : Seen) (xs : List (DataColumnSidecar preset fork)) :=
  (xs.filter fun x => !(seen.containsDataColumnSidecar x)).eraseDupsBy sameDataColumnSidecarKey

private theorem swapKey (x y : DataColumnSidecar preset fork) :
    sameDataColumnSidecarKey x y = sameDataColumnSidecarKey y x := by
  by_cases h : .glamsterdam ≤ fork
  · simp only [sameDataColumnSidecarKey, h, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    exact eq_comm
  · simp only [sameDataColumnSidecarKey, h, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    exact eq_comm

private theorem first (seen : Seen) (x : DataColumnSidecar preset fork)
    (xs : List (DataColumnSidecar preset fork)) :
    front seen (x :: xs) = if seen.containsDataColumnSidecar x then front seen xs
      else x :: front (seen.recordColumnSidecar x) xs := by
  cases hx : seen.containsDataColumnSidecar x with
  | true => simp [front, hx]
  | false =>
    simp only [front, List.filter_cons, hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      List.eraseDupsBy_cons, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro y _
    rw [Seen.containsDataColumnSidecar_recordColumnSidecar, swapKey y x]
    cases seen.containsDataColumnSidecar y <;> cases sameDataColumnSidecarKey x y <;> rfl

private theorem sub (seen : Seen) (xs : List (DataColumnSidecar preset fork)) :
    (front seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => simp [front]
  | cons x xs ih =>
    rw [first]
    split
    · exact (ih seen).cons x
    · exact (ih _).cons_cons x
private def output (c : Config) (u : List SubnetID)
    (ys : List (DataColumnSidecar preset fork)) :=
  (ys.map fun x => (x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT, x)).filter
    fun e => u.contains e.1

private theorem compute (c : Config) (u : List SubnetID) (seen : Seen)
    (xs : List (DataColumnSidecar preset fork)) :
    importBuiltDataColumnSidecars c u seen xs =
      if c.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0 ∧ (front seen xs).isEmpty = false then
        .error .zeroSubnetCount
      else
        .ok (output c u (front seen xs), (front seen xs).foldl Seen.recordColumnSidecar seen) := by
  induction xs generalizing seen with
  | nil => simp [importBuiltDataColumnSidecars, front, output]
  | cons x xs ih =>
    rw [importBuiltDataColumnSidecars, first]
    by_cases stored : seen.containsDataColumnSidecar x = true
    · rw [ite_eq_left stored, ite_eq_left stored, ih]
    rw [ite_eq_right stored, ite_eq_right stored]
    by_cases zero : c.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0
    · simp [computeSubnetForDataColumnSidecar, zero, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind]
    have step : computeSubnetForDataColumnSidecar c x.index =
        .ok (x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT) := by
      simp [computeSubnetForDataColumnSidecar, zero, pure, Except.pure]
    simp only [step, bind, Except.bind, ih, zero, false_and, ↓reduceIte,
      List.foldl_cons, output, List.map_cons, List.filter_cons, List.contains_iff_mem]
    split <;> rfl

private theorem replay (c : Config) (u : List SubnetID) (seen : Seen)
    (xs : List (DataColumnSidecar preset fork)) (nz : c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0) :
    importBuiltDataColumnSidecars c u seen xs =
      .ok (output c u (front seen xs), (front seen xs).foldl Seen.recordColumnSidecar seen) := by
  rw [compute, ite_eq_right (fun h => nz h.1)]
-- The state projection keeps the entire key order, including unpublished keys.
private theorem projection {K : Type} (get : Seen → List K)
    (key : DataColumnSidecar preset fork → K)
    (step : ∀ s x, get (s.recordColumnSidecar x) = key x :: get s)
    (seen : Seen) (xs : List (DataColumnSidecar preset fork)) :
    get (xs.foldl Seen.recordColumnSidecar seen) = (xs.map key).reverse ++ get seen := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, step, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

private theorem recoverKeys {K : Type} (get : Seen → List K)
    (key : DataColumnSidecar preset fork → K)
    (step : ∀ s x, get (s.recordColumnSidecar x) = key x :: get s)
    (test : ∀ x y, key x = key y → sameDataColumnSidecarKey x y = true)
    {seen : Seen} {xs ys : List (DataColumnSidecar preset fork)}
    (eq : xs.foldl Seen.recordColumnSidecar seen = ys.foldl Seen.recordColumnSidecar seen) :
    List.Forall₂ (fun x y => sameDataColumnSidecarKey x y = true) xs ys := by
  have cols := congrArg get eq
  rw [projection get key step, projection get key step] at cols
  have same := List.reverse_inj.mp (List.append_cancel_right cols)
  clear cols eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have h := List.cons.inj same
      exact .cons (test x y h.1) (ih h.2)

private theorem recorded {seen : Seen} {xs ys : List (DataColumnSidecar preset fork)}
    (eq : xs.foldl Seen.recordColumnSidecar seen = ys.foldl Seen.recordColumnSidecar seen) :
    List.Forall₂ (fun x y => sameDataColumnSidecarKey x y = true) xs ys := by
  by_cases h : .glamsterdam ≤ fork
  · refine recoverKeys Seen.dataColumnSidecarRoots
      (fun x => (x.beaconBlockRoot h, x.index)) ?_ ?_ eq
    · intro s x
      simp only [Seen.recordColumnSidecar, h, ↓reduceDIte, Seen.recordGloasDataColumnSidecar]
    · intro x y key
      simpa only [sameDataColumnSidecarKey, h, ↓reduceDIte, beq_iff_eq] using key.symm
  · refine recoverKeys Seen.dataColumnSidecarTuples
      (dataColumnSidecarKey (Nat.lt_of_not_le h)) ?_ ?_ eq
    · intro s x
      simp only [Seen.recordColumnSidecar, h, ↓reduceDIte, Seen.recordDataColumnSidecar]
    · intro x y key
      simpa only [sameDataColumnSidecarKey, h, ↓reduceDIte, beq_iff_eq] using key.symm

private theorem sameStep {x y : DataColumnSidecar preset fork}
    (same : sameDataColumnSidecarKey x y = true) :
    x.index = y.index ∧ ∀ s : Seen, s.recordColumnSidecar x = s.recordColumnSidecar y := by
  by_cases h : .glamsterdam ≤ fork
  · simp only [sameDataColumnSidecarKey, h, ↓reduceDIte, beq_iff_eq] at same
    refine ⟨congrArg Prod.snd same.symm, fun s => ?_⟩
    simp only [Seen.recordColumnSidecar, h, ↓reduceDIte, Seen.recordGloasDataColumnSidecar, same]
  · simp only [sameDataColumnSidecarKey, h, ↓reduceDIte, beq_iff_eq] at same
    refine ⟨congrArg (fun k => k.2.2) same.symm, fun s => ?_⟩
    simp only [Seen.recordColumnSidecar, h, ↓reduceDIte, Seen.recordDataColumnSidecar, same]
private def agrees (c : Config) (u : List SubnetID)
    (x y : DataColumnSidecar preset fork) : Prop :=
  sameDataColumnSidecarKey x y = true ∧
    (x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ u → x = y)

private theorem outputCons (c : Config) (u : List SubnetID)
    (x : DataColumnSidecar preset fork) (xs : List (DataColumnSidecar preset fork)) :
    output c u (x :: xs) = if x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ u then
      (x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT, x) :: output c u xs
    else output c u xs := by
  simp only [output, List.map_cons, List.filter_cons, List.contains_iff_mem]

private theorem observed (c : Config) (u : List SubnetID)
    {xs ys : List (DataColumnSidecar preset fork)}
    (keys : List.Forall₂ (fun x y => sameDataColumnSidecarKey x y = true) xs ys)
    (published : output c u xs = output c u ys) :
    List.Forall₂ (agrees c u) xs ys := by
  induction keys with
  | nil => exact .nil
  | @cons x y xs ys key _ ih =>
    have i := (sameStep key).1
    rw [outputCons, outputCons, ← i] at published
    by_cases showX : x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ u
    · rw [ite_eq_left showX, ite_eq_left showX] at published
      obtain ⟨pair, tail⟩ := List.cons.inj published
      exact .cons ⟨key, fun _ => congrArg Prod.snd pair⟩ (ih tail)
    · rw [ite_eq_right showX, ite_eq_right showX] at published
      exact .cons ⟨key, fun h => (showX h).elim⟩ (ih published)

private theorem emit {c : Config} {u : List SubnetID} (s : Seen)
    {xs ys : List (DataColumnSidecar preset fork)}
    (rel : List.Forall₂ (agrees c u) xs ys) :
    output c u xs = output c u ys ∧
    xs.foldl Seen.recordColumnSidecar s = ys.foldl Seen.recordColumnSidecar s := by
  induction rel generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | @cons x y xs ys a _ ih =>
    obtain ⟨i, step⟩ := sameStep a.1
    refine ⟨?_, ?_⟩
    · rw [outputCons, outputCons, ← i, (ih s).1]
      split
      · rw [a.2 (by assumption)]
      · rfl
    · rw [List.foldl_cons, List.foldl_cons, step]
      exact (ih _).2

private theorem one (c : Config) (nz : c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    (u : List SubnetID) (s : Seen) (xs ys : List (DataColumnSidecar preset fork)) :
    importBuiltDataColumnSidecars c u s xs = importBuiltDataColumnSidecars c u s ys ↔
    List.Forall₂ (agrees c u) (front s xs) (front s ys) := by
  rw [replay c u s xs nz, replay c u s ys nz, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨fun eq => observed c u (recorded eq.2) eq.1, emit s⟩
-- Two sidecars match over a family when their keys match and observed subnets agree.
private def views (c : Config) (Q : List SubnetID → Prop)
    (x y : DataColumnSidecar preset fork) : Prop :=
  sameDataColumnSidecarKey x y = true ∧
    (∀ u, Q u → x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ u → x = y)

private theorem forall2_imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (imp : ∀ a b, R a b → S a b) : List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (imp _ _ hab) ih

private theorem many (c : Config) (nz : c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    (seen : Seen) (xs ys : List (DataColumnSidecar preset fork))
    (Q : List SubnetID → Prop) (someQ : ∃ u, Q u) :
    (∀ u, Q u → importBuiltDataColumnSidecars c u seen xs =
      importBuiltDataColumnSidecars c u seen ys) ↔
    List.Forall₂ (views c Q) (front seen xs) (front seen ys) := by
  simp only [one c nz]
  refine ⟨?_, fun rel u hu => forall2_imp rel fun _ _ h => ⟨h.1, h.2 _ hu⟩⟩
  obtain ⟨u, hu⟩ := someQ
  generalize front seen xs = as
  generalize front seen ys = bs
  intro all
  have firstView := all u hu
  induction firstView with
  | nil => exact .nil
  | @cons x y xs ys rel _ ih =>
    refine .cons ⟨rel.1, fun q hq => (List.forall₂_cons.mp (all q hq)).1.2⟩ ?_
    exact ih fun q hq => (List.forall₂_cons.mp (all q hq)).2

-- Point queries on every listed data-column topic see every position.
private theorem listed (c : Config) (nz : c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    (active : .fusaka ≤ fork) (x : DataColumnSidecar preset fork) :
    .dataColumnSidecar (x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT) ∈ c.gossipTopics fork := by
  have ok : computeSubnetForDataColumnSidecar c x.index =
      .ok (x.index % c.DATA_COLUMN_SIDECAR_SUBNET_COUNT) := by
    simp [computeSubnetForDataColumnSidecar, nz, pure, Except.pure]
  have lt := EthLib.Consensus.Proofs.Gossip.Topics.computeSubnetForDataColumnSidecar_lt ok
  unfold Config.gossipTopics
  apply List.mem_append_left
  apply List.mem_append_right
  rw [ite_eq_left active]
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp lt),
    congrArg GossipTopic.dataColumnSidecar UInt64.ofNat_toNat⟩

private theorem singles (c : Config) (nz : c.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    (active : .fusaka ≤ fork) (seen : Seen) (xs ys : List (DataColumnSidecar preset fork)) :
    (∀ j, GossipTopic.dataColumnSidecar j ∈ c.gossipTopics fork →
      importBuiltDataColumnSidecars c [j] seen xs =
      importBuiltDataColumnSidecars c [j] seen ys) ↔
    front seen xs = front seen ys := by
  constructor
  · intro tests
    have hit (j) (hj : GossipTopic.dataColumnSidecar j ∈ c.gossipTopics fork) :=
      (one c nz [j] seen xs ys).mp (tests j hj)
    generalize front seen xs = as at hit ⊢
    generalize front seen ys = bs at hit ⊢
    have zero : GossipTopic.dataColumnSidecar 0 ∈ c.gossipTopics fork := by
      unfold Config.gossipTopics
      apply List.mem_append_left
      apply List.mem_append_right
      rw [ite_eq_left active]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr
        (UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr nz)), rfl⟩
    have rel := hit 0 zero
    induction rel with
    | nil => rfl
    | @cons x y xs ys h _ ih =>
      have eq : x = y :=
        (List.forall₂_cons.mp (hit _ (listed c nz active x))).1.2 (List.mem_singleton_self _)
      exact congrArg₂ List.cons eq (ih fun j hj => (List.forall₂_cons.mp (hit j hj)).2)
  · intro eq j _
    rw [compute, compute, eq]
private theorem append (seen : Seen) (xs ys : List (DataColumnSidecar preset fork)) :
    front seen (xs ++ ys) =
      front seen xs ++ front ((front seen xs).foldl Seen.recordColumnSidecar seen) ys := by
  induction xs generalizing seen with
  | nil => simp [front]
  | cons x xs ih =>
    rw [List.cons_append, first, first]
    split
    · exact ih _
    · rw [List.cons_append, List.foldl_cons, ih]

-- Pre-filtering by an earlier seen cache leaves filtering by a larger seen cache unchanged.
private theorem increase {s t : Seen}
    (holds : ∀ x : DataColumnSidecar preset fork, s.containsDataColumnSidecar x = true →
      t.containsDataColumnSidecar x = true)
    (xs : List (DataColumnSidecar preset fork)) :
    front t (front s xs) = front t xs := by
  induction xs generalizing s t with
  | nil => simp [front]
  | cons x xs ih =>
    by_cases known : s.containsDataColumnSidecar x = true
    · rw [first s, ite_eq_left known, first t, ite_eq_left (holds x known)]
      exact ih holds
    rw [first s, ite_eq_right known, first t, first t]
    split
    · rename_i hx
      apply ih
      intro y hy
      rw [Seen.containsDataColumnSidecar_recordColumnSidecar, Bool.or_eq_true] at hy
      cases hy with
      | inl h => exact holds y h
      | inr h => exact (t.containsDataColumnSidecar_of_same h).symm.trans hx
    · refine congrArg (List.cons x) (ih ?_)
      intro y hy
      rw [Seen.containsDataColumnSidecar_recordColumnSidecar, Bool.or_eq_true] at hy ⊢
      exact hy.imp_left (holds y)

private theorem context {s t : Seen}
    (holds : ∀ x : DataColumnSidecar preset fork, s.containsDataColumnSidecar x = true →
      t.containsDataColumnSidecar x = true)
    {xs ys : List (DataColumnSidecar preset fork)} (eq : front s xs = front s ys)
    (pre post : List (DataColumnSidecar preset fork)) :
    front t (pre ++ xs ++ post) = front t (pre ++ ys ++ post) := by
  induction pre generalizing t with
  | nil =>
    have h : front t xs = front t ys := by
      rw [← increase holds xs, ← increase holds ys, eq]
    rw [List.nil_append, List.nil_append, append t xs, append t ys, h]
  | cons x pre ih =>
    simp only [List.cons_append, first]
    split
    · exact ih holds
    · refine congrArg (List.cons x) (ih ?_)
      intro y hy
      rw [Seen.containsDataColumnSidecar_recordColumnSidecar, Bool.or_eq_true]
      exact Or.inl (holds y hy)

private theorem combine (s : Seen) (chunks : List (List (DataColumnSidecar preset fork))) :
    front s (chunks.map (front s)).flatten = front s chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons xs chunks ih =>
    simp only [List.map_cons, List.flatten_cons]
    have eq := context (s := s) (t := s) (fun _ h => h) ih xs []
    rw [List.append_nil, List.append_nil] at eq
    rw [← eq, append, append s xs, increase (s := s) (t := s) (fun _ h => h)]
/-- Closed form of importing built column sidecars from a seen cache. -/
theorem importBuiltDataColumnSidecars_eq (config : Config) (subscribed : List SubnetID)
    -- The seen cache before import.
    (seen : Seen)
    -- The batch of locally built column sidecars.
    (xs : List (DataColumnSidecar preset fork)) :
    -- Fails only on zero subnets with fresh sidecars; otherwise publishes and records fresh keys.
    importBuiltDataColumnSidecars config subscribed seen xs =
      if config.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0 ∧
          (freshBuiltSidecars seen xs).isEmpty = false then
        .error .zeroSubnetCount
      else
        .ok ((((freshBuiltSidecars seen xs).map fun x =>
            (x.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT, x)).filter
            fun e => subscribed.contains e.1),
          (freshBuiltSidecars seen xs).foldl Seen.recordColumnSidecar seen) :=
  compute config subscribed seen xs

/-- Two batches agree on a subscription family iff their fresh lists match on observed subnets. -/
theorem importBuiltDataColumnSidecars_eq_iff_forall2 {config : Config}
    -- The configuration has at least one column sidecar subnet.
    (nz : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    -- The seen cache before import.
    (seen : Seen)
    -- The two built sidecar batches.
    (xs ys : List (DataColumnSidecar preset fork))
    -- The family of subscription lists being observed.
    (Q : List SubnetID → Prop)
    -- At least one subscription list is observed.
    (nonempty : ∃ u, Q u) :
    -- Family agreement equals key-by-key fresh-list agreement and equality on observed subnets.
    (∀ u, Q u → importBuiltDataColumnSidecars config u seen xs =
        importBuiltDataColumnSidecars config u seen ys) ↔
      List.Forall₂ (fun x y => sameDataColumnSidecarKey x y = true ∧
        (∀ u, Q u → x.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ u → x = y))
        (freshBuiltSidecars seen xs) (freshBuiltSidecars seen ys) :=
  many config nz seen xs ys Q nonempty

/-- From Fusaka, two batches agree on every singleton column subnet iff their fresh lists match. -/
theorem importBuiltDataColumnSidecars_singletons_iff {config : Config}
    -- The configuration has at least one column sidecar subnet.
    (nz : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    -- The fork is Fusaka or later.
    (active : .fusaka ≤ fork)
    -- The seen cache before import.
    (seen : Seen)
    -- The two built sidecar batches.
    (xs ys : List (DataColumnSidecar preset fork)) :
    -- Agreeing on every singleton column subnet equals having the same fresh sidecar list.
    (∀ j, GossipTopic.dataColumnSidecar j ∈ config.gossipTopics fork →
        importBuiltDataColumnSidecars config [j] seen xs =
          importBuiltDataColumnSidecars config [j] seen ys) ↔
      freshBuiltSidecars seen xs = freshBuiltSidecars seen ys :=
  singles config nz active seen xs ys

/-- From Fusaka, singleton-subnet agreement equals full contextual interchangeability. -/
theorem importBuiltDataColumnSidecars_singletons_iff_contextual {config : Config}
    -- The configuration has at least one column sidecar subnet.
    (nz : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    -- The fork is Fusaka or later.
    (active : .fusaka ≤ fork)
    -- The seen cache before import.
    (seen : Seen)
    -- The two built sidecar batches.
    (xs ys : List (DataColumnSidecar preset fork)) :
    -- Agreeing on every singleton column subnet equals contextual equivalence everywhere.
    (∀ j, GossipTopic.dataColumnSidecar j ∈ config.gossipTopics fork →
        importBuiltDataColumnSidecars config [j] seen xs =
          importBuiltDataColumnSidecars config [j] seen ys) ↔
      ∀ t : Seen, (∀ x : DataColumnSidecar preset fork,
        seen.containsDataColumnSidecar x = true → t.containsDataColumnSidecar x = true) →
        ∀ (pre post : List (DataColumnSidecar preset fork)) (d : Config) (u : List SubnetID),
          importBuiltDataColumnSidecars d u t (pre ++ xs ++ post) =
            importBuiltDataColumnSidecars d u t (pre ++ ys ++ post) := by
  constructor
  · intro h t holds pre post d u
    have eq := (singles config nz active seen xs ys).mp h
    rw [compute, compute, context holds eq pre post]
  · intro full j _
    simpa only [List.nil_append, List.append_nil] using
      full seen (fun _ h => h) [] [] config [j]

/-- The fresh sidecar list is a sublist of every batch agreeing on all singleton column subnets. -/
theorem freshBuiltSidecars_sublist_of_singletons {config : Config}
    -- The configuration has at least one column sidecar subnet.
    (nz : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    -- The fork is Fusaka or later.
    (active : .fusaka ≤ fork)
    -- The seen cache before import.
    (seen : Seen)
    -- The original and candidate sidecar batches.
    {xs ys : List (DataColumnSidecar preset fork)}
    -- The candidate batch agrees on every singleton column subnet.
    (same : ∀ j, GossipTopic.dataColumnSidecar j ∈ config.gossipTopics fork →
      importBuiltDataColumnSidecars config [j] seen xs =
        importBuiltDataColumnSidecars config [j] seen ys) :
    -- The fresh sidecar list of `xs` is a sublist of `ys`.
    (freshBuiltSidecars seen xs).Sublist ys := by
  have eq := (singles config nz active seen xs ys).mp same
  change (front seen xs).Sublist ys
  exact eq.symm ▸ sub seen ys

/-- The fresh sidecar list is the unique shortest batch matching all singleton column subnets. -/
theorem freshBuiltSidecars_eq_of_singletons_length_le {config : Config}
    -- The configuration has at least one column sidecar subnet.
    (nz : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0)
    -- The fork is Fusaka or later.
    (active : .fusaka ≤ fork)
    -- The seen cache before import.
    (seen : Seen)
    -- The original and candidate sidecar batches.
    {xs ys : List (DataColumnSidecar preset fork)}
    -- The candidate batch agrees on every singleton column subnet.
    (same : ∀ j, GossipTopic.dataColumnSidecar j ∈ config.gossipTopics fork →
      importBuiltDataColumnSidecars config [j] seen xs =
        importBuiltDataColumnSidecars config [j] seen ys)
    -- The candidate length is at most the fresh sidecar list length.
    (short : ys.length ≤ (freshBuiltSidecars seen xs).length) :
    -- The candidate equals the fresh sidecar list.
    ys = freshBuiltSidecars seen xs := by
  have part := freshBuiltSidecars_sublist_of_singletons nz active seen same
  exact (part.eq_of_length (Nat.le_antisymm part.length_le short)).symm

/-- Reducing built sidecar chunks before flattening equals reducing the flattened list directly. -/
theorem freshBuiltSidecars_flatten_map (seen : Seen)
    -- The list of built sidecar chunks.
    (chunks : List (List (DataColumnSidecar preset fork))) :
    -- Chunk-wise reduction followed by flattening equals reducing the flattened list.
    freshBuiltSidecars seen (chunks.map (freshBuiltSidecars seen)).flatten =
      freshBuiltSidecars seen chunks.flatten :=
  combine seen chunks

end EthLib.Consensus
