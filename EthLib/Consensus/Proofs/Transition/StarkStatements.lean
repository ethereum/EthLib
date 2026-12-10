module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Transition.Operations
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the statements that the proof of a block proves

From PQ the proof of a block proves the statements of its attestations, one after another.

Each attester of an attestation has its leanXMSS key in a statement of the attestation.

[EIP-8530] describes the proofs.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ the statements of an attestation are those cut from the shuffle of its epoch. -/
theorem getAttestationStatements_of_attesterShuffle {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} (pq : .pq ≤ fork)
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) =
      .ok (active, shuffled)) :
    getAttestationStatements config state pq attestation =
      attestationStatementsOf config state pq attestation
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset attestation.data.slot))
        active shuffled := by
  unfold getAttestationStatements
  split
  -- With no committee, the cut reads neither the count nor the shuffle.
  · rename_i empty
    simp only [attestationStatementsOf, empty, committeesAttesterGroupsOf]
  · simp only [shuffleOk, liftAccessor, Except.mapError, bind, Except.bind]

/-- The groups of attesters of the committees, one after another, are the attesters of them all. -/
theorem committeesAttestersOf_of_groups {slot : Slot} {bits : Array Bool} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} :
    ∀ {committees : List CommitteeIndex} {offset : Nat} {groups : List (List ValidatorIndex)},
      committeesAttesterGroupsOf preset slot bits perSlot active shuffled committees offset =
          .ok groups →
        committeesAttestersOf preset slot bits perSlot active shuffled committees offset =
          .ok groups.flatten
  | [], _, groups, computed => by
    simp only [committeesAttesterGroupsOf, Except.ok.injEq] at computed
    simp [committeesAttestersOf, ← computed]
  | index :: rest, offset, groups, computed => by
    simp only [committeesAttesterGroupsOf, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨committee, committeeOk, here, hereOk, later, laterOk, rfl⟩ := computed
    simp [committeesAttestersOf, committeeOk, hereOk,
      committeesAttestersOf_of_groups laterOk, bind, Except.bind, pure, Except.pure]

/-- Each input of a successful map over an array has its output among the outputs. -/
private theorem exists_mem_of_array_mapM_ok {α β ε : Type} {f : α → Except ε β} {xs : Array α}
    {ys : Array β} (made : xs.mapM f = .ok ys) {x : α} (member : x ∈ xs) :
    ∃ y ∈ ys, f x = .ok y := by
  obtain ⟨size, outputs⟩ := array_mapM_ok made
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  exact ⟨ys[i]'(size ▸ inside), Array.getElem_mem _, outputs i inside _⟩

/-- From PQ, each attester of an attestation cut from a shuffle has its key in a statement.

The key is the leanXMSS key of the validator at its index.

The message of the statement is the signing root of the data, padded to 36 bytes.

The domain is that of attesters at its target epoch. -/
theorem exists_statement_of_attestingIndicesOf {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {attestation : Attestation preset fork} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {statements : Array XMSSAggregateStatement}
    (stated : attestationStatementsOf config state pq attestation perSlot active shuffled =
      .ok statements)
    {attesters : List ValidatorIndex}
    (attesting : attestingIndicesOf attestation perSlot active shuffled = .ok attesters)
    {i : ValidatorIndex} (member : i ∈ attesters) :
    ∃ validator, state.validators.data[i.toNat]? = some validator ∧
      ∃ statement ∈ statements, validator.xmssPubkey ∈ statement.pubkeys ∧
        ∃ domain, getDomain config state DOMAIN_BEACON_ATTESTER
            (some attestation.data.target.epoch) = .ok domain ∧
          ∃ root, computeSigningRoot attestation.data domain = .ok root ∧
            statement.message = padToMessage root := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The attesters are the set of the attesters of the committees, which the groups list.
  simp only [attestingIndicesOf, electra, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at attesting
  obtain ⟨flat, flatOk, rfl⟩ := attesting
  simp only [attestationStatementsOf, liftAccessor, liftSsz, bind_ok_iff, mapError_ok_iff]
    at stated
  obtain ⟨domain, domainOk, message, messageOk, groups, groupsOk, mapped⟩ := stated
  rw [committeesAttestersOf_of_groups groupsOk, Except.ok.injEq] at flatOk
  subst flatOk
  obtain ⟨group, groupMember, inGroup⟩ := List.mem_flatten.mp (mem_sortedSet.mp member)
  -- The group of the attester gives a statement, with the keys of its members.
  obtain ⟨statement, statementMember, statementOk⟩ :=
    exists_mem_of_array_mapM_ok mapped (List.mem_toArray.mpr groupMember)
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at statementOk
  obtain ⟨pubkeys, pubkeysOk, rfl⟩ := statementOk
  obtain ⟨key, keyMember, keyOk⟩ :=
    exists_mem_of_array_mapM_ok pubkeysOk (List.mem_toArray.mpr inGroup)
  simp only [bind_ok_iff, mapError_ok_iff, Except.ok.injEq] at keyOk
  obtain ⟨validator, validatorOk, rfl⟩ := keyOk
  exact ⟨validator, getValidator_eq_ok_iff.mp validatorOk, _, statementMember, keyMember, domain,
    domainOk, message, messageOk, rfl⟩

/-- From PQ, each attester of an attestation has its leanXMSS key in a statement of it.

The message of the statement is the signing root of the data, padded to 36 bytes.

The domain is that of attesters at its target epoch. -/
theorem exists_statement_of_attester {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {attestation : Attestation preset fork} {statements : Array XMSSAggregateStatement}
    (stated : getAttestationStatements config state pq attestation = .ok statements)
    {attesters : List ValidatorIndex}
    (attesting : getAttestingIndices config state attestation = .ok attesters)
    {i : ValidatorIndex} (member : i ∈ attesters) :
    ∃ validator, state.validators.data[i.toNat]? = some validator ∧
      ∃ statement ∈ statements, validator.xmssPubkey ∈ statement.pubkeys ∧
        ∃ domain, getDomain config state DOMAIN_BEACON_ATTESTER
            (some attestation.data.target.epoch) = .ok domain ∧
          ∃ root, computeSigningRoot attestation.data domain = .ok root ∧
            statement.message = padToMessage root := by
  rcases getAttestingIndices_ok attesting with rfl | ⟨active, shuffled, shuffleOk, cut⟩
  · simp at member
  · rw [getAttestationStatements_of_attesterShuffle pq shuffleOk] at stated
    exact exists_statement_of_attestingIndicesOf pq stated cut member

/-- From PQ, the statements of each attestation of a block are among the statements of the block. -/
theorem getAttestationStatements_subset_getBlockStatements {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (pq : .pq ≤ fork)
    {statements : Array XMSSAggregateStatement}
    (stated : getBlockStatements config state body pq = .ok statements)
    {attestation : Attestation preset fork} (member : attestation ∈ body.attestations.data) :
    ∃ own, getAttestationStatements config state pq attestation = .ok own ∧
      ∀ statement ∈ own, statement ∈ statements := by
  unfold getBlockStatements at stated
  rw [← Array.foldlM_toList] at stated
  -- The fold only appends, so a statement once in stays in, and each attestation adds its own.
  suffices grows : ∀ (rest : List (Attestation preset fork)) (start : Array XMSSAggregateStatement),
      rest.foldlM (fun statements attestation => do
          return statements ++ (← getAttestationStatements config state pq attestation))
        start = .ok statements →
      (∀ statement ∈ start, statement ∈ statements) ∧
        ∀ attestation ∈ rest, ∃ own,
          getAttestationStatements config state pq attestation = .ok own ∧
            ∀ statement ∈ own, statement ∈ statements from
    (grows _ _ stated).2 attestation (Array.mem_toList_iff.mpr member)
  intro rest
  induction rest with
  | nil =>
    intro start computed
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ member => member, by simp⟩
  | cons first others ih =>
    intro start computed
    simp only [List.foldlM_cons, bind_ok_iff, pure, Except.pure] at computed
    obtain ⟨next, nextOk, restOk⟩ := computed
    simp only [Except.ok.injEq] at nextOk
    obtain ⟨own, ownOk, rfl⟩ := nextOk
    obtain ⟨kept, later⟩ := ih _ restOk
    refine ⟨fun statement member => kept _ (Array.mem_append_left _ member), ?_⟩
    intro attestation listed
    rcases List.mem_cons.mp listed with rfl | listed
    · exact ⟨own, ownOk, fun statement member => kept _ (Array.mem_append_right _ member)⟩
    · exact later attestation listed

/-! ## What the attestations of a block keep

The attesters and the domain that the proof reads come from some parts of the state.

They are the registry, the RANDAO mixes, the fork versions and the genesis validators root.

The attestations keep them. -/

/-- An attestation keeps the registry and the RANDAO mixes.

It keeps the fork versions and the genesis validators root too. -/
theorem processAttestation_signingInputsKept {state after : BeaconState preset fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    after.validators = state.validators ∧ after.randaoMixes = state.randaoMixes ∧
      after.forkVersions = state.forkVersions ∧
      after.genesisValidatorsRoot = state.genesisValidatorsRoot := by
  obtain ⟨validators, mixes⟩ := processAttestation_registry computed
  have frame := frame_processAttestation computed
  exact ⟨validators, mixes, frame.forkVersions, frame.genesisValidatorsRoot⟩

/-- The attestations of a block keep the registry and the RANDAO mixes.

They keep the fork versions and the genesis validators root too. -/
theorem foldAttestations_signingInputsKept {state after : BeaconState preset fork}
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    (computed : attestations.foldlM (processAttestation config checks · parentSlot ·) state =
      .ok after) :
    after.validators = state.validators ∧ after.randaoMixes = state.randaoMixes ∧
      after.forkVersions = state.forkVersions ∧
      after.genesisValidatorsRoot = state.genesisValidatorsRoot :=
  foldlM_ok_rel (fun one two : BeaconState preset fork =>
      two.validators = one.validators ∧ two.randaoMixes = one.randaoMixes ∧
        two.forkVersions = one.forkVersions ∧
        two.genesisValidatorsRoot = one.genesisValidatorsRoot)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.trans one.2.2.2⟩)
    (fun _ _ _ ok => processAttestation_signingInputsKept ok) computed

/-- Two states with the same fork versions and genesis validators root agree on the domain.

The domain is that of an epoch. -/
theorem getDomain_eq_of_eq {state other : BeaconState preset fork}
    (versions : other.forkVersions = state.forkVersions)
    (root : other.genesisValidatorsRoot = state.genesisValidatorsRoot) (domainType : DomainType)
    (epoch : Epoch) :
    getDomain config other domainType (some epoch) =
      getDomain config state domainType (some epoch) := by
  unfold getDomain
  rw [versions, root]
  rfl

end EthLib.Consensus
