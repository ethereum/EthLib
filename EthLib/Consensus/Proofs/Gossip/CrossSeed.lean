module

public import EthLib.Consensus.Gossip.CrossSeed
public import EthLib.Consensus.Proofs.Gossip.Sidecar

/-!
# Proofs: column sidecars that a node built itself

After the import, the seen keys are the earlier ones and the keys of the built sidecars.

So gossip ignores any sidecar with the key of a built one.

Before Gloas that includes an equivocating one.

A node publishes only new sidecars, each on the subnet of its column, which it subscribes to.

It publishes every built sidecar whose key is new, on a subnet that it subscribes to.
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Networking.Gossip (SubnetID SubnetError)

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Recording a built sidecar adds its key, and only its key, to the seen keys. -/
theorem Seen.containsDataColumnSidecar_recordColumnSidecar (seen : Seen)
    (built sidecar : DataColumnSidecar preset fork) :
    (seen.recordColumnSidecar built).containsDataColumnSidecar sidecar =
      (seen.containsDataColumnSidecar sidecar || sameDataColumnSidecarKey built sidecar) := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [Seen.recordColumnSidecar, Seen.containsDataColumnSidecar,
      sameDataColumnSidecarKey, gloas, dite_true, Seen.recordGloasDataColumnSidecar,
      List.contains_cons]
    exact Bool.or_comm _ _
  · simp only [Seen.recordColumnSidecar, Seen.containsDataColumnSidecar,
      sameDataColumnSidecarKey, gloas, dite_false, Seen.recordDataColumnSidecar,
      List.contains_cons]
    exact Bool.or_comm _ _

/-- Two sidecars with the same key are both seen or both unseen. -/
theorem Seen.containsDataColumnSidecar_of_same (seen : Seen)
    {first second : DataColumnSidecar preset fork}
    (same : sameDataColumnSidecarKey first second = true) :
    seen.containsDataColumnSidecar first = seen.containsDataColumnSidecar second := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [sameDataColumnSidecarKey, gloas, dite_true, beq_iff_eq] at same
    simp only [Seen.containsDataColumnSidecar, gloas, dite_true, same]
  · simp only [sameDataColumnSidecarKey, gloas, dite_false, beq_iff_eq] at same
    simp only [Seen.containsDataColumnSidecar, gloas, dite_false, same]

/-- After the import, the seen keys hold the key of a sidecar exactly in two cases. -/
theorem containsDataColumnSidecar_importBuilt {subscribed : List SubnetID} {seen seen' : Seen}
    -- The sidecars that the node built.
    {sidecars : List (DataColumnSidecar preset fork)}
    -- The sidecars that the import publishes, each with its subnet.
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- The import of the built sidecars succeeds, and the seen keys become `seen'`.
    (computed : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- The sidecar `sidecar` is any column sidecar.
    (sidecar : DataColumnSidecar preset fork) :
    -- After the import the key of `sidecar` is seen exactly when one of two cases holds.
    seen'.containsDataColumnSidecar sidecar = true ↔
      -- The key was seen before the import.
      seen.containsDataColumnSidecar sidecar = true ∨
      -- Or a built sidecar has the same key.
      ∃ built ∈ sidecars, sameDataColumnSidecarKey built sidecar = true := by
  induction sidecars generalizing seen published with
  | nil =>
    simp only [importBuiltDataColumnSidecars, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨-, rfl⟩ := computed
    simp
  | cons first rest ih =>
    rw [importBuiltDataColumnSidecars] at computed
    split at computed
    · -- A seen sidecar changes nothing, and its key was already seen.
      rename_i seenFirst
      rw [ih computed]
      constructor
      · rintro (held | ⟨built, member, same⟩)
        · exact Or.inl held
        · exact Or.inr ⟨built, List.mem_cons_of_mem _ member, same⟩
      · rintro (held | ⟨built, member, same⟩)
        · exact Or.inl held
        · rcases List.mem_cons.mp member with rfl | member
          · exact Or.inl ((seen.containsDataColumnSidecar_of_same same).symm.trans seenFirst)
          · exact Or.inr ⟨built, member, same⟩
    · -- A new sidecar adds its key, then the rest of the import runs.
      simp only [bind, Except.bind] at computed
      split at computed
      · cases computed
      · split at computed
        · cases computed
        · rename_i pair next
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
          obtain ⟨-, rfl⟩ := computed
          rw [ih (published := pair.1) next, Seen.containsDataColumnSidecar_recordColumnSidecar,
            Bool.or_eq_true]
          constructor
          · rintro ((held | same) | ⟨built, member, same⟩)
            · exact Or.inl held
            · exact Or.inr ⟨first, List.mem_cons_self, same⟩
            · exact Or.inr ⟨built, List.mem_cons_of_mem _ member, same⟩
          · rintro (held | ⟨built, member, same⟩)
            · exact Or.inl (Or.inl held)
            · rcases List.mem_cons.mp member with rfl | member
              · exact Or.inl (Or.inr same)
              · exact Or.inr ⟨built, member, same⟩

/-- A subnet that the computation gives is the column modulo the number of column subnets. -/
private theorem eq_of_computeSubnetForDataColumnSidecar {column : UInt64} {subnet : SubnetID}
    (computed : computeSubnetForDataColumnSidecar config column = .ok subnet) :
    subnet = column % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT := by
  unfold computeSubnetForDataColumnSidecar at computed
  split at computed
  · cases computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed.symm

/-- A published sidecar is a new built sidecar on a subnet that the node subscribes to. -/
theorem mem_importBuilt_published {subscribed : List SubnetID} {seen seen' : Seen}
    -- The sidecars that the node built.
    {sidecars : List (DataColumnSidecar preset fork)}
    -- The sidecars that the import publishes, each with its subnet.
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- The import of the built sidecars succeeds, and the seen keys become `seen'`.
    (computed : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- A subnet and a sidecar.
    {subnet : SubnetID} {sidecar : DataColumnSidecar preset fork}
    -- The import publishes `sidecar` on `subnet`.
    (member : (subnet, sidecar) ∈ published) :
    -- The node built the sidecar.
    sidecar ∈ sidecars ∧
      -- Its key was not seen before the import.
      seen.containsDataColumnSidecar sidecar = false ∧
      -- The subnet is its column modulo the number of column subnets.
      subnet = sidecar.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∧
      -- The node subscribes to the subnet.
      subnet ∈ subscribed := by
  induction sidecars generalizing seen seen' published with
  | nil =>
    simp only [importBuiltDataColumnSidecars, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, -⟩ := computed
    cases member
  | cons first rest ih =>
    rw [importBuiltDataColumnSidecars] at computed
    split at computed
    · obtain ⟨inRest, unseen, rest'⟩ := ih computed member
      exact ⟨List.mem_cons_of_mem _ inRest, unseen, rest'⟩
    · rename_i unseenFirst
      simp only [bind, Except.bind] at computed
      split at computed
      · cases computed
      · split at computed
        · cases computed
        · rename_i _ firstSubnet subnetOk _ pair next
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
          obtain ⟨rfl, -⟩ := computed
          -- A sidecar of the rest was unseen after the first was recorded, so unseen before.
          have fromRest : (subnet, sidecar) ∈ pair.1 →
              sidecar ∈ first :: rest ∧ seen.containsDataColumnSidecar sidecar = false ∧
                subnet = sidecar.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∧
                  subnet ∈ subscribed := fun inPair => by
            obtain ⟨inRest, unseen, rest'⟩ := ih (published := pair.1) next inPair
            rw [Seen.containsDataColumnSidecar_recordColumnSidecar, Bool.or_eq_false_iff] at unseen
            exact ⟨List.mem_cons_of_mem _ inRest, unseen.1, rest'⟩
          split at member
          · rcases List.mem_cons.mp member with same | inPair
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
              exact ⟨List.mem_cons_self, Bool.eq_false_iff.mpr unseenFirst,
                eq_of_computeSubnetForDataColumnSidecar subnetOk, ‹_›⟩
            · exact fromRest inPair
          · exact fromRest member

/-- A node publishes a built sidecar on a subnet that it subscribes to, when its key is new. -/
theorem mem_importBuilt_published_of_new {subscribed : List SubnetID} {seen seen' : Seen}
    -- The sidecars that the node built, and the parts before and after one of them.
    {sidecars before after : List (DataColumnSidecar preset fork)}
    -- The sidecars that the import publishes, each with its subnet.
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- A built sidecar.
    {sidecar : DataColumnSidecar preset fork}
    -- The import of the built sidecars succeeds, and the seen keys become `seen'`.
    (computed : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- The built sidecars are `before`, then `sidecar`, then `after`.
    (split : sidecars = before ++ sidecar :: after)
    -- The key of the sidecar was not seen before the import.
    (unseen : seen.containsDataColumnSidecar sidecar = false)
    -- No sidecar built before it has the same key.
    (first : ∀ earlier ∈ before, sameDataColumnSidecarKey earlier sidecar = false)
    -- The column of the sidecar modulo the number of column subnets is a subscribed subnet.
    (subscribedTo : sidecar.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ subscribed) :
    -- The import publishes the sidecar on that subnet.
    (sidecar.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT, sidecar) ∈ published := by
  subst split
  induction before generalizing seen seen' published with
  | nil =>
    rw [List.nil_append, importBuiltDataColumnSidecars, ite_eq_right (by simp [unseen])] at computed
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    · split at computed
      · cases computed
      · rename_i _ subnet subnetOk _ pair _
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
        obtain ⟨rfl, -⟩ := computed
        rw [← eq_of_computeSubnetForDataColumnSidecar subnetOk] at subscribedTo ⊢
        simp [subscribedTo]
  | cons earliest rest ih =>
    have restFirst : ∀ earlier ∈ rest, sameDataColumnSidecarKey earlier sidecar = false :=
      fun earlier member => first earlier (List.mem_cons_of_mem _ member)
    rw [List.cons_append, importBuiltDataColumnSidecars] at computed
    split at computed
    · exact ih unseen restFirst computed
    · simp only [bind, Except.bind] at computed
      split at computed
      · cases computed
      · split at computed
        · cases computed
        · rename_i _ _ _ _ pair next
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
          obtain ⟨rfl, -⟩ := computed
          -- After the earliest sidecar is recorded, the key of the sidecar is still new.
          have stillUnseen :
              (seen.recordColumnSidecar earliest).containsDataColumnSidecar sidecar = false := by
            rw [Seen.containsDataColumnSidecar_recordColumnSidecar, unseen,
              first earliest List.mem_cons_self]
            rfl
          have inPair := ih (published := pair.1) stillUnseen restFirst next
          split
          · exact List.mem_cons_of_mem _ inPair
          · exact inPair

/-- A node never publishes two sidecars with the same key. -/
theorem importBuilt_published_pairwise {subscribed : List SubnetID} {seen seen' : Seen}
    {sidecars : List (DataColumnSidecar preset fork)}
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    (computed : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen')) :
    published.Pairwise fun first second => sameDataColumnSidecarKey first.2 second.2 = false := by
  induction sidecars generalizing seen seen' published with
  | nil =>
    simp only [importBuiltDataColumnSidecars, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, -⟩ := computed
    exact List.Pairwise.nil
  | cons first rest ih =>
    rw [importBuiltDataColumnSidecars] at computed
    split at computed
    · exact ih computed
    · simp only [bind, Except.bind] at computed
      split at computed
      · cases computed
      · split at computed
        · cases computed
        · rename_i _ _ _ _ pair next
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
          obtain ⟨rfl, -⟩ := computed
          have restPairwise := ih (published := pair.1) next
          split
          · refine List.pairwise_cons.mpr ⟨fun later member => ?_, restPairwise⟩
            -- A later published sidecar was unseen once the first was recorded.
            obtain ⟨-, unseen, -⟩ := mem_importBuilt_published (published := pair.1) next member
            rw [Seen.containsDataColumnSidecar_recordColumnSidecar, Bool.or_eq_false_iff] at unseen
            exact unseen.2
          · exact restPairwise

/-- With column subnets, the import of built sidecars succeeds. -/
theorem importBuilt_exists_ok {subscribed : List SubnetID} (seen : Seen)
    (sidecars : List (DataColumnSidecar preset fork))
    (nonzero : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0) :
    ∃ result, importBuiltDataColumnSidecars config subscribed seen sidecars = .ok result := by
  induction sidecars generalizing seen with
  | nil => exact ⟨_, rfl⟩
  | cons first rest ih =>
    rw [importBuiltDataColumnSidecars]
    split
    · exact ih seen
    · obtain ⟨result, next⟩ := ih (seen.recordColumnSidecar first)
      have subnetOk : computeSubnetForDataColumnSidecar config first.index =
          .ok (first.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT) := by
        simp [computeSubnetForDataColumnSidecar, nonzero, pure, Except.pure]
      simp only [bind, Except.bind, subnetOk, next]
      exact ⟨_, rfl⟩

/-- At Fulu, after the import, gossip ignores any sidecar with the key of a built one. -/
theorem validateDataColumnSidecar_importBuilt {subscribed : List SubnetID} {seen seen' : Seen}
    -- The sidecars that the node built.
    {sidecars : List (DataColumnSidecar preset fork)}
    -- The sidecars that the import publishes, each with its subnet.
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- The import of the built sidecars succeeds, and the seen keys become `seen'`.
    (computed : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- The signature checks, the trusted setup and the store of the gossip check.
    {checks : SignatureChecks} {setup : Cryptography.Kzg.TrustedSetup} {store : Store preset fork}
    -- The fork is Fulu or later, and before Gloas.
    {columns : .fusaka ≤ fork ∧ fork < .glamsterdam}
    -- A built sidecar, the sidecar that gossip receives, the clock and the subnet.
    {built sidecar : DataColumnSidecar preset fork}
    {currentTimeMs subnetId : UInt64}
    -- The node built `built`.
    (member : built ∈ sidecars)
    -- `sidecar` has the slot, proposer and column of `built`, even when it equivocates.
    (same : sameDataColumnSidecarKey built sidecar = true) :
    -- The gossip check with the seen keys after the import ignores `sidecar` as already seen.
    validateDataColumnSidecar config checks setup seen' store columns sidecar currentTimeMs
        subnetId =
      .ok (.ignore "already seen sidecar from this proposer for this slot and index") := by
  have held := (containsDataColumnSidecar_importBuilt computed sidecar).mpr
    (Or.inr ⟨built, member, same⟩)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt columns.2
  simp only [Seen.containsDataColumnSidecar, notGloas, dite_false, List.contains_iff_mem] at held
  exact validateDataColumnSidecar_of_seen held

/-- From Gloas, after the import, gossip ignores any sidecar with the key of a built one. -/
theorem validateGloasDataColumnSidecar_importBuilt {subscribed : List SubnetID}
    -- The seen keys before and after the import, and the sidecars that the node built.
    {seen seen' : Seen} {sidecars : List (DataColumnSidecar preset fork)}
    -- The sidecars that the import publishes, each with its subnet.
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- The import of the built sidecars succeeds, and the seen keys become `seen'`.
    (computed : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- The trusted setup and the store of the gossip check.
    {setup : Cryptography.Kzg.TrustedSetup} {store : Store preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- A built sidecar, the sidecar that gossip receives, the clock and the subnet.
    {built sidecar : DataColumnSidecar preset fork}
    {currentTimeMs subnetId : UInt64}
    -- The node built `built`.
    (member : built ∈ sidecars)
    -- `sidecar` has the block root and column of `built`, though it may differ otherwise.
    (same : sameDataColumnSidecarKey built sidecar = true) :
    -- The gossip check with the seen keys after the import ignores `sidecar` as already seen.
    validateGloasDataColumnSidecar config setup seen' store gloas sidecar currentTimeMs subnetId =
      .ok (.ignore "already seen sidecar for this block root and index") := by
  have held := (containsDataColumnSidecar_importBuilt computed sidecar).mpr
    (Or.inr ⟨built, member, same⟩)
  simp only [Seen.containsDataColumnSidecar, gloas, dite_true, List.contains_iff_mem] at held
  exact validateGloasDataColumnSidecar_of_seen held

/-- Two sidecars share a key in either order. -/
theorem sameDataColumnSidecarKey_comm (first second : DataColumnSidecar preset fork) :
    sameDataColumnSidecarKey first second = sameDataColumnSidecarKey second first := by
  unfold sameDataColumnSidecarKey
  split <;> exact BEq.comm

/-- The built sidecars whose key is not seen, in order, with only the first of each key. -/
def freshBuiltSidecars (seen : Seen) (sidecars : List (DataColumnSidecar preset fork)) :
    List (DataColumnSidecar preset fork) :=
  (sidecars.filter fun sidecar => !seen.containsDataColumnSidecar sidecar).eraseDupsBy
    sameDataColumnSidecarKey

/-- A seen first sidecar is dropped; a new one is kept, and its key joins the seen keys. -/
private theorem freshBuiltSidecars_cons (seen : Seen) (first : DataColumnSidecar preset fork)
    (rest : List (DataColumnSidecar preset fork)) :
    freshBuiltSidecars seen (first :: rest) =
      if seen.containsDataColumnSidecar first then freshBuiltSidecars seen rest
      else first :: freshBuiltSidecars (seen.recordColumnSidecar first) rest := by
  cases seenFirst : seen.containsDataColumnSidecar first with
  | true => simp [freshBuiltSidecars, seenFirst]
  | false =>
    simp only [freshBuiltSidecars, List.filter_cons, seenFirst, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true, List.eraseDupsBy_cons, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro sidecar _
    rw [Seen.containsDataColumnSidecar_recordColumnSidecar,
      sameDataColumnSidecarKey_comm sidecar first]
    cases seen.containsDataColumnSidecar sidecar <;>
      cases sameDataColumnSidecarKey first sidecar <;> rfl

/-- The import of built sidecars in closed form, through the built sidecars whose key is new. -/
theorem importBuiltDataColumnSidecars_eq (subscribed : List SubnetID) (seen : Seen)
    (sidecars : List (DataColumnSidecar preset fork)) :
    -- The import of `sidecars` from the seen keys `seen` is one of two results.
    importBuiltDataColumnSidecars config subscribed seen sidecars =
      -- It fails exactly when there is no column subnet and some built sidecar has a new key.
      if config.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0 ∧ freshBuiltSidecars seen sidecars ≠ [] then
        .error .zeroSubnetCount
      else
        -- Otherwise each of those sidecars, in order, goes out on its subnet when subscribed.
        .ok (((freshBuiltSidecars seen sidecars).map fun sidecar =>
            (sidecar.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT, sidecar)).filter
            fun pair => pair.1 ∈ subscribed,
          -- The node records the key of each of those sidecars.
          (freshBuiltSidecars seen sidecars).foldl Seen.recordColumnSidecar seen) := by
  induction sidecars generalizing seen with
  | nil => simp [importBuiltDataColumnSidecars, freshBuiltSidecars]
  | cons first rest ih =>
    rw [importBuiltDataColumnSidecars, freshBuiltSidecars_cons]
    by_cases seenFirst : seen.containsDataColumnSidecar first = true
    · rw [ite_eq_left seenFirst, ite_eq_left seenFirst, ih]
    rw [ite_eq_right seenFirst, ite_eq_right seenFirst]
    by_cases zero : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0
    · simp [computeSubnetForDataColumnSidecar, zero, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind]
    have subnet : computeSubnetForDataColumnSidecar config first.index =
        .ok (first.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT) := by
      simp [computeSubnetForDataColumnSidecar, zero, pure, Except.pure]
    simp only [subnet, bind, Except.bind, ih, zero, false_and, ↓reduceIte, List.foldl_cons,
      List.map_cons, List.filter_cons, decide_eq_true_eq]
    split <;> rfl

/-- Importing two lists of built sidecars one after the other equals importing them at once. -/
theorem importBuiltDataColumnSidecars_append (subscribed : List SubnetID) (seen : Seen)
    (first second : List (DataColumnSidecar preset fork)) :
    -- Importing `first ++ second` in one call.
    importBuiltDataColumnSidecars config subscribed seen (first ++ second) = do
      -- The second import starts from the seen keys after the first.
      let (publishedFirst, seenAfterFirst) ←
        importBuiltDataColumnSidecars config subscribed seen first
      let (publishedSecond, seenAfterSecond) ←
        importBuiltDataColumnSidecars config subscribed seenAfterFirst second
      -- The node publishes what the first import publishes, then what the second does.
      return (publishedFirst ++ publishedSecond, seenAfterSecond) := by
  induction first generalizing seen with
  | nil =>
    rw [List.nil_append, importBuiltDataColumnSidecars]
    simp only [bind, Except.bind, pure, Except.pure, List.nil_append]
    split <;> simp_all
  | cons sidecar rest ih =>
    rw [List.cons_append, importBuiltDataColumnSidecars, importBuiltDataColumnSidecars]
    split
    · exact ih seen
    · rw [ih]
      simp only [bind_assoc, pure_bind]
      congr 1
      funext subnet
      congr 1
      funext pair
      congr 1
      funext pair'
      split <;> rfl

end EthLib.Consensus
