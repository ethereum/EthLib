module

public import EthLib.Consensus.Proofs.DirectSafety.Evidence
public import EthLib.Consensus.Proofs.DirectSafety.Fields

/-!
# Conflicting concrete checkpoint fields expose slashable quorum pairs

The induction follows actual calls of the state transition and their checkpoint epochs.

No abstract voting protocol, justification relation or finality relation is an input.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- One of the two runs accepted a vote for `data` by `key`. -/
def AcceptedEither {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) (data : AttestationData) : Prop :=
  left.Accepted key data ∨ right.Accepted key data

/-- The two runs together accepted two votes by `key` whose data a slashing would punish.

Each vote may come from either run. -/
def Slashable {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) : Prop :=
  ∃ d₁ d₂, AcceptedEither left right key d₁ ∧ AcceptedEither left right key d₂ ∧
    isSlashableAttestationData d₁ d₂ = true

/-- The runs accepted two votes by `key` that a slashing punishes, both targeting `epoch` or later.
-/
def SlashableFrom {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (epoch : Nat) (key : BLSPubkey) : Prop :=
  ∃ d₁ d₂, AcceptedEither left right key d₁ ∧ AcceptedEither left right key d₂ ∧
    isSlashableAttestationData d₁ d₂ = true ∧ epoch ≤ d₁.target.epoch.toNat ∧
    epoch ≤ d₂.target.epoch.toNat

/-- A key is accountable when the runs accepted two of its votes that a slashing would punish.

It is also accountable when a block of either tail applied a slashing that names it. -/
def Accountable {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (key : BLSPubkey) : Prop :=
  -- The votes may come from the shared prefix or from either tail.
  Slashable (shared.append left) (shared.append right) key ∨
    -- That slashing may be a proposer slashing.
    --
    -- A slashing in the shared prefix does not make a key accountable by itself.
    left.SlashingEvidence key ∨ right.SlashingEvidence key

/-- A key is accountable from `epoch` through two slashable votes that both target `epoch` or later.

It is also accountable when a block of either tail applied a slashing that names it.

That slashing has no restriction on its epoch, as for an accountable key. -/
def AccountableFrom {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (epoch : Nat)
    (key : BLSPubkey) : Prop :=
  SlashableFrom (shared.append left) (shared.append right) epoch key ∨
    left.SlashingEvidence key ∨ right.SlashingEvidence key

/-- A key slashable from an epoch is slashable. -/
theorem SlashableFrom.slashable {g a b : ForkedBeaconState preset} {left : Run config checks g a}
    {right : Run config checks g b} {epoch : Nat} {key : BLSPubkey}
    (slashable : SlashableFrom left right epoch key) : Slashable left right key :=
  have ⟨d₁, d₂, one, two, punished, _, _⟩ := slashable
  ⟨d₁, d₂, one, two, punished⟩

/-- A key accountable from an epoch is accountable. -/
theorem AccountableFrom.accountable {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {epoch : Nat} {key : BLSPubkey}
    (accountable : AccountableFrom shared left right epoch key) :
    Accountable shared left right key :=
  accountable.imp_left SlashableFrom.slashable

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

/-- The blocks of the runs include two votes at index `i` whose data the slashing rule matches.

Both votes target `epoch` or later, and each may come from either run.

No key is read, so one vote may be before PQ and the other after it.

The votes name one validator only if the checks of signatures and of key registrations are sound.

They name it only if the index also lies in the registry where the runs split. -/
def SlashableAtFrom {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (epoch : Nat) (i : ValidatorIndex) : Prop :=
  ∃ d₁ d₂, ((i, d₁) ∈ left.votes ∨ (i, d₁) ∈ right.votes) ∧
    ((i, d₂) ∈ left.votes ∨ (i, d₂) ∈ right.votes) ∧ isSlashableAttestationData d₁ d₂ = true ∧
    epoch ≤ d₁.target.epoch.toNat ∧ epoch ≤ d₂.target.epoch.toNat

/-- The slashing rule matches a vote for the first link together with a vote for the second link.

The first vote is given first, as the rule takes the outer vote of a surround first. -/
def SlashableLinks (source₁ target₁ source₂ target₂ : Checkpoint) : Prop :=
  ∀ d₁ d₂ : AttestationData, d₁.source = source₁ → d₁.target = target₁ → d₂.source = source₂ →
    d₂.target = target₂ → isSlashableAttestationData d₁ d₂ = true

/-- Two links with different targets at one epoch are a double vote. -/
theorem slashableLinks_of_double {source₁ target₁ source₂ target₂ : Checkpoint}
    (epoch : target₁.epoch = target₂.epoch) (different : target₁ ≠ target₂) :
    SlashableLinks source₁ target₁ source₂ target₂ := by
  intro d₁ d₂ _ t₁ _ t₂
  apply isSlashableAttestationData_of_double
  · intro same
    exact different (t₁.symm.trans ((congrArg AttestationData.target same).trans t₂))
  · rw [t₁, t₂]
    exact epoch

/-- A first link strictly around a second link is a surround vote. -/
theorem slashableLinks_of_surround {source₁ target₁ source₂ target₂ : Checkpoint}
    (source : source₁.epoch < source₂.epoch) (target : target₂.epoch < target₁.epoch) :
    SlashableLinks source₁ target₁ source₂ target₂ := by
  intro d₁ d₂ s₁ t₁ s₂ t₂
  apply isSlashableAttestationData_of_surround
  · rw [s₁, s₂]
    exact source
  · rw [t₁, t₂]
    exact target

/-- The common voters of two quorums whose links the slashing rule matches are slashable.

Both of the two votes of each common voter target an epoch from `low` on.

The runs start at one genesis built from deposits, and the preset meets the parameters.

Both runs are settled on one side of PQ from `low`, which is at most both targets.

The upgrade to PQ rewrites the key of every validator. -/
theorem view_overlap_slashableFrom {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {va : TerminalView config a} {vb : TerminalView config b}
    (one : ViewQuorum left va) (two : ViewQuorum right vb)
    (links : SlashableLinks one.source one.target two.source two.target ∨
      SlashableLinks two.source two.target one.source one.target)
    {low : Nat} (settledA : PqSettledFrom left low) (settledB : PqSettledFrom right low)
    (lateOne : low ≤ one.target.epoch.toNat) (lateTwo : low ≤ two.target.epoch.toNat) :
    ∀ key ∈ one.voters ∩ two.voters, SlashableFrom left right low key := by
  intro key member
  obtain ⟨inOne, inTwo⟩ := Finset.mem_inter.mp member
  obtain ⟨d₁, accepted₁, source₁, target₁⟩ :=
    view_quorum_attestations left parameters genesis one settledA lateOne key inOne
  obtain ⟨d₂, accepted₂, source₂, target₂⟩ :=
    view_quorum_attestations right parameters genesis two settledB lateTwo key inTwo
  have late₁ : low ≤ d₁.target.epoch.toNat := by rw [target₁]; exact lateOne
  have late₂ : low ≤ d₂.target.epoch.toNat := by rw [target₂]; exact lateTwo
  rcases links with links | links
  · exact ⟨d₁, d₂, .inl accepted₁, .inr accepted₂,
      links d₁ d₂ source₁ target₁ source₂ target₂, late₁, late₂⟩
  · exact ⟨d₂, d₁, .inr accepted₂, .inl accepted₁,
      links d₂ d₁ source₂ target₂ source₁ target₁, late₂, late₁⟩

/-- Two quorums whose links the slashing rule matches give each common index two such votes.

Both of the two votes of each common index target an epoch from `low` on.

The index is attributable, but the pair need not be slashable in protocol.

A pair across PQ, or under keys that differ between the runs, is not.

The votes name one validator only if the checks of signatures and of key registrations are sound.

An index can name a different validator on each run unless it lies in the registry at the split.

The runs start at one genesis built from deposits, and the preset meets the parameters.

No key is read, so the runs may cross the upgrade to PQ. -/
theorem view_overlap_slashableAtFrom {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {va : TerminalView config a} {vb : TerminalView config b}
    (one : ViewQuorum left va) (two : ViewQuorum right vb)
    (links : SlashableLinks one.source one.target two.source two.target ∨
      SlashableLinks two.source two.target one.source one.target)
    {low : Nat} (lateOne : low ≤ one.target.epoch.toNat) (lateTwo : low ≤ two.target.epoch.toNat) :
    ∀ i ∈ one.indices.toFinset ∩ two.indices.toFinset, SlashableAtFrom left right low i := by
  intro i member
  obtain ⟨inOne, inTwo⟩ := Finset.mem_inter.mp member
  obtain ⟨d₁, voted₁, source₁, target₁⟩ :=
    view_quorum_votes left parameters genesis one i (List.mem_toFinset.mp inOne)
  obtain ⟨d₂, voted₂, source₂, target₂⟩ :=
    view_quorum_votes right parameters genesis two i (List.mem_toFinset.mp inTwo)
  have late₁ : low ≤ d₁.target.epoch.toNat := by rw [target₁]; exact lateOne
  have late₂ : low ≤ d₂.target.epoch.toNat := by rw [target₂]; exact lateTwo
  rcases links with links | links
  · exact ⟨d₁, d₂, .inl voted₁, .inr voted₂,
      links d₁ d₂ source₁ target₁ source₂ target₂, late₁, late₂⟩
  · exact ⟨d₂, d₁, .inr voted₂, .inl voted₁,
      links d₂ d₁ source₂ target₂ source₁ target₁, late₂, late₁⟩

/-- Two quorums with different targets at one epoch make their common voters slashable.

Both of the two votes of each common voter target an epoch from `low` on.

Each common voter has a vote of the runs for each target, so it voted twice in that epoch.

Each quorum is a quorum call of its run, or the test of the step of its view.

The runs start at one genesis built from deposits, and the preset meets the parameters.

Both runs are settled on one side of PQ from an epoch no later than the target.

The upgrade to PQ rewrites the key of every validator. -/
theorem view_same_epoch {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {va : TerminalView config a} {vb : TerminalView config b}
    (one : ViewQuorum left va) (two : ViewQuorum right vb)
    (epoch : one.target.epoch = two.target.epoch) (different : one.target ≠ two.target)
    {low : Nat} (settledA : PqSettledFrom left low) (settledB : PqSettledFrom right low)
    (late : low ≤ one.target.epoch.toNat) :
    ∀ key ∈ one.voters ∩ two.voters, SlashableFrom left right low key :=
  view_overlap_slashableFrom left right parameters genesis one two
    (.inl (slashableLinks_of_double epoch different)) settledA settledB late
    (by rw [← epoch]; exact late)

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

/-- A finalized field of the left view conflicts with a right field at its epoch or later.

Then two quorums between the two epochs have links that the slashing rule matches.

Otherwise the hashes of the runs show evidence.

No key is read, so the runs may cross the upgrade to PQ. -/
theorem view_conflicting_quorum_pair {g a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- A view is the last state of a run, or one justification step on it.
    (va : TerminalView config a) (vb : TerminalView config b) (j : Checkpoint)
    -- The field of the right view is justified or finalized.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint ∨
      j = vb.state.finalizedCheckpoint)
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict left right va.state.finalizedCheckpoint j) :
    -- Two quorums, one of each run, have target epochs between the two epochs.
    --
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (∃ (one : ViewQuorum left va) (two : ViewQuorum right vb),
      va.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      va.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- The slashing rule matches a vote for one link with a vote for the other, in some order.
      (SlashableLinks one.source one.target two.source two.target ∨
        SlashableLinks two.source two.target one.source one.target)) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs, or a root is zero.
      --
      -- That root is the root of a header or a state.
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
        (SlashableLinks one.source one.target two.source two.target ∨
          SlashableLinks two.source two.target one.source one.target)) ∨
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
        .inl (slashableLinks_of_double epoch same)⟩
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
  · -- The crossing link of the right run surrounds the outgoing link of the left run.
    refine .inl ⟨outgoing, crossing, ?_, ?_, above, upper,
      .inr (slashableLinks_of_surround (by rw [source]; exact UInt64.lt_iff_toNat_lt.mpr below)
        (UInt64.lt_iff_toNat_lt.mpr beyond))⟩
    · change f.epoch.toNat ≤ outgoing.target.epoch.toNat
      rcases distance with one | two <;> omega
    · omega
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

/-- A finalized field of the left view conflicts with a right field at its epoch or later.

Then two quorums between the two epochs have slashable common voters, or there is hash evidence.

Both of the two votes of each common voter target the left finalized epoch or later.

Both runs are settled on one side of PQ from the finalized epoch of the left view.

The upgrade to PQ rewrites the key of every validator. -/
theorem view_conflicting_fields_quorums {g a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- A view is the last state of a run, or one justification step on it.
    (va : TerminalView config a) (vb : TerminalView config b) (j : Checkpoint)
    -- The field of the right view is justified or finalized.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint ∨
      j = vb.state.finalizedCheckpoint)
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict left right va.state.finalizedCheckpoint j)
    (settledA : PqSettledFrom left va.state.finalizedCheckpoint.epoch.toNat)
    (settledB : PqSettledFrom right va.state.finalizedCheckpoint.epoch.toNat) :
    -- Two quorums, one of each run, have target epochs between the two epochs.
    --
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (∃ (one : ViewQuorum left va) (two : ViewQuorum right vb),
      va.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      va.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- The common voters of the two quorums are slashable by votes from the finalized epoch on.
      ∀ key ∈ one.voters ∩ two.voters,
        SlashableFrom left right va.state.finalizedCheckpoint.epoch.toNat key) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs, or a root is zero.
      --
      -- That root is the root of a header or a state.
      HashEvidence (left.hashObjects ++ right.hashObjects) :=
  (view_conflicting_quorum_pair left right parameters genesis va vb j field ordered
    conflict).imp_left
    fun ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, links⟩ =>
      ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo,
        view_overlap_slashableFrom left right parameters genesis one two links settledA settledB
          lowerOne lowerTwo⟩

/-- A finalized field of the left view conflicts with a right field at its epoch or later.

Then two quorums between the epochs give each common index two votes the slashing rule matches.

Otherwise the hashes of the runs show evidence.

Both of the two votes of each common index target the left finalized epoch or later.

The index is attributable, but the pair need not be slashable in protocol.

A pair across PQ, or under keys that differ between the runs, is not.

The votes name one validator only if the checks of signatures and of key registrations are sound.

An index can name a different validator on each run unless it lies in the registry at the split.

No key is read, so the runs may cross the upgrade to PQ. -/
theorem view_conflicting_fields_quorum_indices {g a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- A view is the last state of a run, or one justification step on it.
    (va : TerminalView config a) (vb : TerminalView config b) (j : Checkpoint)
    -- The field of the right view is justified or finalized.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint ∨
      j = vb.state.finalizedCheckpoint)
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict left right va.state.finalizedCheckpoint j) :
    -- Two quorums, one of each run, have target epochs between the two epochs.
    (∃ (one : ViewQuorum left va) (two : ViewQuorum right vb),
      va.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      va.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      -- Each common index has two votes the slashing rule matches, from the finalized epoch on.
      ∀ i ∈ one.indices.toFinset ∩ two.indices.toFinset,
        SlashableAtFrom left right va.state.finalizedCheckpoint.epoch.toNat i) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs, or a root is zero.
      HashEvidence (left.hashObjects ++ right.hashObjects) :=
  (view_conflicting_quorum_pair left right parameters genesis va vb j field ordered
    conflict).imp_left
    fun ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, links⟩ =>
      ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo,
        view_overlap_slashableAtFrom left right parameters genesis one two links lowerOne
          lowerTwo⟩

/-- A finalized field of the left run conflicts with a field of the right run at its epoch or later.

Then two quorum calls between the two epochs have slashable common voters.

Otherwise the hashes of the runs show evidence.

Both runs are settled on one side of PQ from the finalized epoch of the left run.

The upgrade to PQ rewrites the key of every validator. -/
theorem conflicting_fields_quorums {g a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict left right a.state.finalizedCheckpoint j)
    (settledA : PqSettledFrom left a.state.finalizedCheckpoint.epoch.toNat)
    (settledB : PqSettledFrom right a.state.finalizedCheckpoint.epoch.toNat) :
    -- Two quorum calls of the runs have target epochs between the two epochs.
    (∃ one two : EitherCall left right,
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      -- The common voters of the two calls are slashable.
      ∀ key ∈ one.voters ∩ two.voters, Slashable left right key) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs, or a root is zero.
      --
      -- That root is the root of a header or a state.
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  rcases view_conflicting_fields_quorums left right parameters genesis .realized .realized j field
      ordered conflict settledA settledB with ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo,
      overlap⟩ | hashes
  · obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    exact .inl ⟨.inl one, .inr two, lowerOne, upperOne, lowerTwo, upperTwo, fun key member =>
      (overlap key member).slashable⟩
  · exact .inr hashes

end EthLib.Consensus.DirectSafety
