module

public import EthLib.Consensus.Proofs.DirectSafety.Evidence
public import EthLib.Consensus.Proofs.DirectSafety.Fields

/-!
# Conflicting concrete checkpoint fields expose slashable quorum pairs

The induction follows actual calls of the state transition and their checkpoint epochs.

No abstract voting protocol, justification relation or finality relation is an input.

The two slashing conditions are those of [Casper FFG], Figure 2 and §2.1, Theorem 1.

[Casper FFG]: https://arxiv.org/abs/1710.09437v4
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- One of the two runs accepted a vote for `data` by `key`. -/
def AcceptedEither {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) (data : AttestationData) : Prop :=
  left.Accepted key data ∨ right.Accepted key data

/-- The two runs together accepted two votes by `key` that meet the attester slashing condition.

Each vote may come from either run. -/
def Slashable {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) : Prop :=
  ∃ d₁ d₂, AcceptedEither left right key d₁ ∧ AcceptedEither left right key d₂ ∧
    isSlashableAttestationData d₁ d₂ = true

/-- A key is accountable when the runs accepted two of its votes that meet the slashing test.

It is also accountable when a block of either tail applied a slashing that names it. -/
def Accountable {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (key : BLSPubkey) : Prop :=
  -- The votes may come from the shared prefix or from either tail.
  Slashable (shared.append left) (shared.append right) key ∨
    -- That slashing may be a proposer slashing.
    --
    -- A slashing in the shared prefix does not make a key accountable by itself.
    left.SlashingEvidence key ∨ right.SlashingEvidence key

/-- A quorum call of either run.

Two such calls may be on the same run. -/
abbrev EitherCall {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) := QuorumCall left ⊕ QuorumCall right

/-- The epoch of the target of the call. -/
def EitherCall.targetEpoch {g a b : ForkedBeaconState preset} {left : Run config checks g a}
    {right : Run config checks g b} (call : EitherCall left right) : Nat :=
  match call with
  | .inl c => c.target.epoch.toNat
  | .inr c => c.target.epoch.toNat

/-- The keys counted by the call. -/
noncomputable def EitherCall.voters {g a b : ForkedBeaconState preset}
    {left : Run config checks g a} {right : Run config checks g b}
    (call : EitherCall left right) : Finset BLSPubkey :=
  match call with
  | .inl c => c.voters
  | .inr c => c.voters

/-- The state at which the call ran its test, after caching the slot. -/
def EitherCall.state {g a b : ForkedBeaconState preset} {left : Run config checks g a}
    {right : Run config checks g b} (call : EitherCall left right) : ForkedBeaconState preset :=
  match call with
  | .inl c => ⟨c.before.fork, c.cached⟩
  | .inr c => ⟨c.before.fork, c.cached⟩

/-- Two conflicting votes on their respective runs, with the right vote outermost in a surround. -/
def ConflictingVotes {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (s1 t1 s2 t2 : Checkpoint) (key : BLSPubkey)
    (d1 d2 : AttestationData) : Prop :=
  left.Accepted key d1 ∧ d1.source = s1 ∧ d1.target = t1 ∧
  right.Accepted key d2 ∧ d2.source = s2 ∧ d2.target = t2 ∧
  -- The surround test reads its first vote as the outer one, here the right vote.
  isSlashableAttestationData d2 d1 = true

private theorem view_conflicting_votes {g a b : ForkedBeaconState preset}
    -- Two runs from `g`, to `a` and to `b`.
    (left : Run config checks g a) (right : Run config checks g b)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The runs start at one genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A view is the last state of a run, or one justification step on it.
    {va : TerminalView a} {vb : TerminalView b}
    -- A quorum of each run, read in its view.
    (one : ViewQuorum left va) (two : ViewQuorum right vb)
    -- The targets differ at one epoch, or the right link surrounds the left.
    (links : (one.target.epoch = two.target.epoch ∧ one.target ≠ two.target) ∨
      (two.source.epoch < one.source.epoch ∧ one.target.epoch < two.target.epoch)) :
    -- Each run accepted a vote for its link under each common key.
    ∀ key ∈ one.voters ∩ two.voters, ∃ d1 d2,
      ConflictingVotes left right one.source one.target two.source two.target key d1 d2 := by
  intro key member
  obtain ⟨inOne, inTwo⟩ := Finset.mem_inter.mp member
  obtain ⟨d1, accepted1, source1, target1⟩ :=
    view_quorum_attestations left parameters genesis one key inOne
  obtain ⟨d2, accepted2, source2, target2⟩ :=
    view_quorum_attestations right parameters genesis two key inTwo
  refine ⟨d1, d2, accepted1, source1, target1, accepted2, source2, target2, ?_⟩
  rcases links with ⟨epoch, different⟩ | ⟨source, target⟩
  · apply isSlashableAttestationData_of_double
    · rintro rfl
      exact different (target1.symm.trans target2)
    · rw [target2, target1, epoch]
  · apply isSlashableAttestationData_of_surround
    · rwa [source2, source1]
    · rwa [target1, target2]

private theorem slashable_of_votes {g a b : ForkedBeaconState preset}
    {left : Run config checks g a} {right : Run config checks g b}
    {s1 t1 s2 t2 : Checkpoint} {key : BLSPubkey}
    (votes : ∃ d1 d2, ConflictingVotes left right s1 t1 s2 t2 key d1 d2) :
    Slashable left right key := by
  obtain ⟨d1, d2, first, _, _, second, _, _, conflict⟩ := votes
  exact ⟨d2, d1, .inr second, .inl first, conflict⟩

/-- Two quorums with different targets at one epoch make their common voters slashable.

Each common voter has a vote of the runs for each target, so it voted twice in that epoch.

Each quorum is a quorum call of its run, or the test of the step of its view.

The runs start at one genesis built from deposits, and the preset meets the parameters. -/
theorem view_same_epoch {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {va : TerminalView a} {vb : TerminalView b}
    (one : ViewQuorum left va) (two : ViewQuorum right vb)
    (epoch : one.target.epoch = two.target.epoch) (different : one.target ≠ two.target) :
    ∀ key ∈ one.voters ∩ two.voters, Slashable left right key := by
  intro key member
  exact slashable_of_votes (view_conflicting_votes left right parameters genesis one two
    (.inl ⟨epoch, different⟩) key member)

private theorem checkpointPath_zero {g a : ForkedBeaconState preset}
    (run : Run config checks g a) : run.checkpointPath 0 = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    unfold Run.checkpointPath Run.headers
    rw [List.filter_append, show pre.headers.filter
      (fun h => decide (h.slot.toNat ≤ (0 : Epoch).toNat * preset.SLOTS_PER_EPOCH.toNat)) = []
        from ih]
    cases step with
    | slot ok => rfl
    | block engine signed due ok =>
      -- A block comes after the slot of the latest header, so its slot is not zero.
      have positive : 0 < signed.message.slot.toNat := by
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        have later := UInt64.lt_iff_toNat_lt.mp
          (processBlock_parentRoot blockRun.processedOk).2.1
        omega
      simp only [Step.headers, blockHeader]
      cases root : (Serialization.Ssz.SszType.hashTreeRoot signed.message.body).toOption <;>
        simp [Option.toList]
      omega

/-- Conflicting checkpoint fields of two views give conflicting votes of each common voter. -/
theorem view_conflicting_fields_votes {g a b : ForkedBeaconState preset}
    -- Two runs from `g`, to `a` and to `b`.
    (left : Run config checks g a) (right : Run config checks g b)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The runs start at one genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A view is the last state of a run, or one justification step on it.
    (va : TerminalView a) (vb : TerminalView b) (j : Checkpoint)
    -- The field `j` of the right view is justified or finalized.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint ∨
      j = vb.state.finalizedCheckpoint)
    -- The epoch of the finalized field of the left view is at most the epoch of `j`.
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The block headers of the runs differ up to the first slot of the earlier of the two epochs.
    (conflict : Conflict left right va.state.finalizedCheckpoint j) :
    -- There are two quorums, each a quorum call of its run or the test of the step of its view.
    (∃ (one : ViewQuorum left va) (two : ViewQuorum right vb),
      -- The target epoch of `one` is at least the epoch of the left finalized field.
      va.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      -- The target epoch of `one` is at most the epoch of `j`.
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- The target epoch of `two` is at least the epoch of the left finalized field.
      va.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      -- The target epoch of `two` is at most the epoch of `j`.
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- Each common voter has a vote on each run for that run's link, and the two votes conflict.
      ∀ key ∈ one.voters ∩ two.voters, ∃ d1 d2,
        ConflictingVotes left right one.source one.target two.source two.target key d1 d2) ∨
      -- Or SHA-256 collides in the root of a header or a state of the runs, or such a root is zero.
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  classical
  let f := va.state.finalizedCheckpoint
  have orderedNat := UInt64.le_iff_toNat_le.mp ordered
  have paths : left.checkpointPath f.epoch ≠ right.checkpointPath f.epoch := by
    simpa only [Conflict, UInt64.min_def, ite_eq_left ordered] using conflict
  have positive : 0 < f.epoch.toNat := by
    by_contra zero
    have epochZero : f.epoch = 0 := UInt64.toNat_inj.mp (by change f.epoch.toNat = 0; omega)
    exact paths (by rw [epochZero, checkpointPath_zero left, checkpointPath_zero right])
  have notGenesis : f ≠ ⟨GENESIS_EPOCH, Vector.replicate 32 0⟩ := by
    intro equal
    have zero : f.epoch.toNat = 0 := by rw [equal]; rfl
    omega
  obtain ⟨crossing, below, above, upper⟩ :=
    view_field_crossing right genesis vb j field f.epoch.toNat positive orderedNat
  -- Equal targets bind the selected paths at every earlier checkpoint boundary.
  have pair (one : ViewQuorum left va)
      (epoch : one.target.epoch = crossing.target.epoch)
      (lower : f.epoch.toNat ≤ one.target.epoch.toNat) :
      (∃ (one : ViewQuorum left va) (two : ViewQuorum right vb),
        f.epoch.toNat ≤ one.target.epoch.toNat ∧ one.target.epoch.toNat ≤ j.epoch.toNat ∧
        f.epoch.toNat ≤ two.target.epoch.toNat ∧ two.target.epoch.toNat ≤ j.epoch.toNat ∧
        ∀ key ∈ one.voters ∩ two.voters, ∃ d1 d2,
          ConflictingVotes left right one.source one.target two.source two.target key d1 d2) ∨
        HashEvidence (left.hashObjects ++ right.hashObjects) := by
    by_cases same : one.target = crossing.target
    · rcases view_quorum_target_binding left right parameters genesis one crossing same with
        bound | hash
      · have earlier : f.epoch ≤ one.target.epoch := UInt64.le_iff_toNat_le.mpr lower
        apply False.elim
        apply paths
        rw [left.checkpointPath_restrict f.epoch one.target.epoch earlier,
          right.checkpointPath_restrict f.epoch crossing.target.epoch (epoch ▸ earlier), bound]
      · exact .inr hash
    · exact .inl ⟨one, crossing, lower, by rw [epoch]; exact upper, above, upper,
        view_conflicting_votes left right parameters genesis one crossing (.inl ⟨epoch, same⟩)⟩
  obtain initial | ⟨outgoing, source, distance, ⟨incoming, incomingTarget⟩, middle⟩ :=
    view_finalized_quorums left genesis va
  · exact False.elim (notGenesis initial)
  change outgoing.target.epoch.toNat = f.epoch.toNat + 1 ∨
    outgoing.target.epoch.toNat = f.epoch.toNat + 2 at distance
  change outgoing.target.epoch.toNat = f.epoch.toNat + 2 →
    ∃ incoming : ViewQuorum left va, incoming.target.epoch.toNat = f.epoch.toNat + 1 at middle
  by_cases atFinal : crossing.target.epoch = f.epoch
  · exact pair incoming (by rw [incomingTarget, atFinal]) (by rw [incomingTarget])
  have aboveStrict : f.epoch.toNat < crossing.target.epoch.toNat := by
    have different : crossing.target.epoch.toNat ≠ f.epoch.toNat :=
      fun equal => atFinal (UInt64.toNat_inj.mp equal)
    omega
  by_cases beyond : outgoing.target.epoch.toNat < crossing.target.epoch.toNat
  · -- The crossing on the right surrounds the outgoing link on the left.
    refine .inl ⟨outgoing, crossing, ?_, ?_, above, upper, ?_⟩
    · change f.epoch.toNat ≤ outgoing.target.epoch.toNat
      rcases distance with one | two <;> omega
    · omega
    · exact view_conflicting_votes left right parameters genesis outgoing crossing
        (.inr ⟨by rw [source]; exact UInt64.lt_iff_toNat_lt.mpr below,
          UInt64.lt_iff_toNat_lt.mpr beyond⟩)
  by_cases sameEpoch : outgoing.target.epoch = crossing.target.epoch
  · exact pair outgoing sameEpoch (by rw [sameEpoch]; exact above)
  have middleEpoch : crossing.target.epoch.toNat = f.epoch.toNat + 1 := by
    have different : outgoing.target.epoch.toNat ≠ crossing.target.epoch.toNat :=
      fun equal => sameEpoch (UInt64.toNat_inj.mp equal)
    rcases distance with one | two <;> omega
  have gap : outgoing.target.epoch.toNat = f.epoch.toNat + 2 := by
    rcases distance with one | two
    · have same : outgoing.target.epoch = crossing.target.epoch := UInt64.toNat_inj.mp (by omega)
      exact False.elim (sameEpoch same)
    · exact two
  -- A two-epoch outgoing link needs the middle quorum when the crossing stops before its target.
  obtain ⟨between, betweenEpoch⟩ := middle gap
  exact pair between (UInt64.toNat_inj.mp (by rw [betweenEpoch]; omega))
    (by rw [betweenEpoch]; omega)

/-- Conflicting checkpoint fields of two views give slashable common voters, or hash evidence. -/
theorem view_conflicting_fields_quorums {g a b : ForkedBeaconState preset}
    -- Two runs from `g`, to `a` and to `b`.
    (left : Run config checks g a) (right : Run config checks g b)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The runs start at one genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A view is the last state of a run, or one justification step on it.
    (va : TerminalView a) (vb : TerminalView b) (j : Checkpoint)
    -- The field `j` of the right view is justified or finalized.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint ∨
      j = vb.state.finalizedCheckpoint)
    -- The epoch of the finalized field of the left view is at most the epoch of `j`.
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The block headers of the runs differ up to the first slot of the earlier of the two epochs.
    (conflict : Conflict left right va.state.finalizedCheckpoint j) :
    -- There are two quorums, each a quorum call of its run or the test of the step of its view.
    (∃ (one : ViewQuorum left va) (two : ViewQuorum right vb),
      -- The target epoch of `one` is at least the epoch of the left finalized field.
      va.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      -- The target epoch of `one` is at most the epoch of `j`.
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- The target epoch of `two` is at least the epoch of the left finalized field.
      va.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      -- The target epoch of `two` is at most the epoch of `j`.
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- The common voters of the two quorums are slashable.
      ∀ key ∈ one.voters ∩ two.voters, Slashable left right key) ∨
      -- Or SHA-256 collides in the root of a header or a state of the runs, or such a root is zero.
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  rcases view_conflicting_fields_votes left right parameters genesis va vb j field ordered
      conflict with ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, votes⟩ | hashes
  · exact .inl ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo,
    fun key member => slashable_of_votes (votes key member)⟩
  · exact .inr hashes

/-- Conflicting checkpoint fields of two runs give slashable common voters, or hash evidence. -/
theorem conflicting_fields_quorums {g a b : ForkedBeaconState preset}
    -- Two runs from `g`, to `a` and to `b`.
    (left : Run config checks g a) (right : Run config checks g b)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The runs start at one genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The field `j` of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    -- The epoch of the finalized field of the left run is at most the epoch of `j`.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The block headers of the runs differ up to the first slot of the earlier of the two epochs.
    (conflict : Conflict left right a.state.finalizedCheckpoint j) :
    -- Two quorum calls of the runs have target epochs between the two epochs, both included.
    (∃ one two : EitherCall left right,
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      -- The common voters of the two calls are slashable.
      ∀ key ∈ one.voters ∩ two.voters, Slashable left right key) ∨
      -- Or SHA-256 collides in the root of a header or a state of the runs, or such a root is zero.
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  rcases view_conflicting_fields_quorums left right parameters genesis .realized .realized j field
      ordered conflict with ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    exact .inl ⟨.inl one, .inr two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩
  · exact .inr hashes

end EthLib.Consensus.DirectSafety
