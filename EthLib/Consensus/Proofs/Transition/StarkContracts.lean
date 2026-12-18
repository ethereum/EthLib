module

public import EthLib.Consensus.HonestAggregation
public import EthLib.Consensus.Transition.Operations
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.StarkStatements

/-!
# Proofs: the contracts of the STARK rules

From PQ an attestation carries no signature, and a STARK proof shows the signatures instead.

The statements of an attestation are one per committee, in order.

Each holds the leanXMSS keys of the attesters of its committee, in committee order, and one message.

That message is the signing root of the data, under the domain of attesters at the target epoch.

It is padded to 40 bytes.

A block hands the statements of its attestations, one after another, with its proof to the check.

A block without attestations carries the empty proof instead.

An aggregator hands the statements of its aggregate, with the signatures, to the prover.

The check and the prover stay abstract, so these contracts state only what reaches them.

[EIP-8530] describes the proofs.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- A map over a list succeeds when each output agrees with its input under a pointwise law. -/
private theorem list_mapM_ok_iff_of_spec {α β γ ε : Type} {f : α → Except ε β} {h : β → γ}
    {k : α → γ} {P : β → Prop} (spec : ∀ x y, f x = .ok y ↔ h y = k x ∧ P y) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys ↔ ys.map h = xs.map k ∧ ∀ y ∈ ys, P y
  | [], ys => by
    cases ys <;> simp [List.mapM_nil, pure, Except.pure]
  | x :: xs, ys => by
    rw [mapM_cons_ok]
    constructor
    · rintro ⟨y, rest, head, tail, rfl⟩
      obtain ⟨headMap, headP⟩ := (spec x y).mp head
      obtain ⟨tailMap, tailP⟩ := (list_mapM_ok_iff_of_spec spec).mp tail
      simp only [List.map_cons, headMap, tailMap, List.mem_cons, forall_eq_or_imp, true_and]
      exact ⟨headP, tailP⟩
    · intro agree
      cases ys with
      | nil => simp at agree
      | cons y rest =>
        simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp] at agree
        obtain ⟨⟨headMap, tailMap⟩, headP, tailP⟩ := agree
        exact ⟨y, rest, (spec x y).mpr ⟨headMap, headP⟩,
          (list_mapM_ok_iff_of_spec spec).mpr ⟨tailMap, tailP⟩, rfl⟩

/-- A map over the array of a list succeeds when each output agrees with its input. -/
private theorem array_mapM_ok_iff_of_spec {α β γ ε : Type} {f : α → Except ε β} {h : β → γ}
    {k : α → γ} {P : β → Prop} (spec : ∀ x y, f x = .ok y ↔ h y = k x ∧ P y) {xs : List α}
    {ys : Array β} :
    xs.toArray.mapM f = .ok ys ↔ ys.toList.map h = xs.map k ∧ ∀ y ∈ ys, P y := by
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray, map_ok_iff]
  constructor
  · rintro ⟨zs, made, rfl⟩
    simpa using (list_mapM_ok_iff_of_spec spec).mp made
  · intro agree
    refine ⟨ys.toList, (list_mapM_ok_iff_of_spec spec).mpr ?_, by simp⟩
    simpa using agree

/-- The keys of a group of attesters are their leanXMSS keys, each attester a validator. -/
private theorem keys_mapM_ok_iff {state : BeaconState preset fork} {group : List ValidatorIndex}
    {pubkeys : Array XMSSPubkey} :
    (group.toArray.mapM fun index => do
        return (← liftAccessor (getValidator state index)).xmssPubkey) = .ok pubkeys ↔
      pubkeys.toList.map some =
        group.map fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey) := by
  rw [array_mapM_ok_iff_of_spec (h := some)
    (k := fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)) (P := fun _ => True)]
  · simp
  · intro index key
    simp only [liftAccessor, bind_ok_iff, mapError_ok_iff, getValidator_eq_ok_iff, pure,
      Except.pure, Except.ok.injEq, and_true]
    rw [eq_comm, Option.map_eq_some_iff]

/-- The statements of the groups of attesters hold their keys, each with the one message. -/
private theorem statements_mapM_ok_iff {state : BeaconState preset fork}
    -- Groups of attester indices, and the message of their statements.
    {groups : List (List ValidatorIndex)} {message : Bytes40}
    -- The statements that the groups give.
    {statements : Array XMSSAggregateStatement} :
    -- Reading the keys of each group gives the statements exactly when two facts hold.
    (groups.toArray.mapM fun group => do
        let pubkeys ← group.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).xmssPubkey
        return ({ pubkeys, message } : XMSSAggregateStatement)) = .ok statements ↔
      -- The keys of the statements are those of the groups in the state.
      statements.toList.map (·.pubkeys.toList.map some) =
          groups.map (·.map fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)) ∧
        -- Each statement holds the message.
        ∀ statement ∈ statements, statement.message = message := by
  refine array_mapM_ok_iff_of_spec
    (h := fun statement : XMSSAggregateStatement => statement.pubkeys.toList.map some)
    (k := fun group : List ValidatorIndex =>
      group.map fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey))
    (P := fun statement : XMSSAggregateStatement => statement.message = message)
    fun group statement => ?_
  rw [bind_ok_iff]
  simp only [keys_mapM_ok_iff]
  simp only [pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨pubkeys, keys, rfl⟩
    exact ⟨keys, rfl⟩
  · rintro ⟨keys, same⟩
    exact ⟨statement.pubkeys, keys, by cases statement; simp_all⟩

/-- From PQ, the statements of an attestation cut from a shuffle, one per committee, in order.

Each holds the leanXMSS keys of the attesters of its committee, in committee order.

Each attester must be a validator.

Each has as message the signing root of the data, under the domain of attesters at its target.

The message is that root padded to 40 bytes. -/
theorem attestationStatementsOf_eq_ok_iff {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {attestation : Attestation preset fork} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {statements : Array XMSSAggregateStatement} :
    attestationStatementsOf config state pq attestation perSlot active shuffled =
        .ok statements ↔
      ∃ domain root groups,
        getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
          .ok domain ∧
        computeSigningRoot attestation.data domain = .ok root ∧
        committeesAttesterGroupsOf preset attestation.data.slot attestation.aggregationBits.bits
            perSlot active shuffled
            (getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq))) 0 =
          .ok groups ∧
        statements.toList.map (·.pubkeys.toList.map some) =
          groups.map (·.map fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)) ∧
        ∀ statement ∈ statements, statement.message = padToMessage root := by
  unfold attestationStatementsOf
  simp only [bind_ok_iff]
  simp only [statements_mapM_ok_iff]
  simp only [liftAccessor, liftSsz, mapError_ok_iff]
  constructor
  · rintro ⟨domain, domainOk, root, rootOk, groups, groupsOk, keys, messages⟩
    exact ⟨domain, root, groups, domainOk, rootOk, groupsOk, keys, messages⟩
  · rintro ⟨domain, root, groups, domainOk, rootOk, groupsOk, keys, messages⟩
    exact ⟨domain, domainOk, root, rootOk, groups, groupsOk, keys, messages⟩

/-- From PQ, the statements of an attestation that names no committee.

There are none, once the domain of attesters at the target and the signing root of the data compute.

No shuffle is read. -/
theorem getAttestationStatements_eq_ok_iff_of_nil {state : BeaconState preset fork}
    (pq : .pq ≤ fork) {attestation : Attestation preset fork}
    (noCommittee :
      getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) = [])
    {statements : Array XMSSAggregateStatement} :
    getAttestationStatements config state pq attestation = .ok statements ↔
      statements = #[] ∧ ∃ domain,
        getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
          .ok domain ∧ ∃ message, computeSigningRoot attestation.data domain = .ok message := by
  unfold getAttestationStatements
  simp only [noCommittee, ↓reduceIte]
  rw [attestationStatementsOf_eq_ok_iff pq, noCommittee]
  simp only [committeesAttesterGroupsOf, Except.ok.injEq, exists_and_left, exists_eq_left',
    List.map_nil]
  constructor
  · rintro ⟨domain, domainOk, message, messageOk, keys, -⟩
    exact ⟨Array.toList_eq_nil_iff.mp (List.map_eq_nil_iff.mp keys), domain, domainOk, message,
      messageOk⟩
  · rintro ⟨rfl, domain, domainOk, message, messageOk⟩
    exact ⟨domain, domainOk, message, messageOk, rfl, by simp⟩

/-- From PQ, the statements of an attestation that names a committee.

They are those cut from the shuffle of the epoch of its slot. -/
theorem getAttestationStatements_eq_ok_iff {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {attestation : Attestation preset fork}
    (named : getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) ≠ [])
    {statements : Array XMSSAggregateStatement} :
    getAttestationStatements config state pq attestation = .ok statements ↔
      ∃ active shuffled,
        attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) =
          .ok (active, shuffled) ∧
        attestationStatementsOf config state pq attestation
            (getCommitteeCountPerSlot config state
              (computeEpochAtSlot preset attestation.data.slot))
            active shuffled =
          .ok statements := by
  unfold getAttestationStatements
  simp only [named, ↓reduceIte]
  simp only [liftAccessor, bind_ok_iff, mapError_ok_iff, Prod.exists]

/-- The statements gathered from a start are the start, then those of each attestation in turn. -/
private theorem foldlM_statements_ok_iff {state : BeaconState preset fork} (pq : .pq ≤ fork) :
    ∀ {attestations : List (Attestation preset fork)} {start statements :
      Array XMSSAggregateStatement},
      attestations.foldlM (fun statements attestation => do
          return statements ++ (← getAttestationStatements config state pq attestation))
        start = .ok statements ↔
      ∃ parts : List (Array XMSSAggregateStatement),
        attestations.mapM (getAttestationStatements config state pq) = .ok parts ∧
        statements.toList = start.toList ++ (parts.map Array.toList).flatten
  | [], start, statements => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, List.mapM_nil]
    constructor
    · rintro rfl
      exact ⟨[], rfl, by simp⟩
    · rintro ⟨parts, made, flat⟩
      cases made
      exact Array.toList_inj.mp (by simpa using flat.symm)
  | first :: rest, start, statements => by
    simp only [List.foldlM_cons, bind_ok_iff, foldlM_statements_ok_iff pq, mapM_cons_ok]
    simp only [pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, ⟨own, ownOk, rfl⟩, parts, partsOk, flat⟩
      exact ⟨own :: parts, ⟨own, parts, ownOk, partsOk, rfl⟩, by simp [flat]⟩
    · rintro ⟨_, ⟨own, parts, ownOk, partsOk, rfl⟩, flat⟩
      exact ⟨_, ⟨own, ownOk, rfl⟩, parts, partsOk, by simp [flat]⟩

/-- From PQ, the statements of a block are those of its attestations, one after another. -/
theorem getBlockStatements_eq_ok_iff {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (pq : .pq ≤ fork)
    {statements : Array XMSSAggregateStatement} :
    getBlockStatements config state body pq = .ok statements ↔
      ∃ parts : List (Array XMSSAggregateStatement),
        body.attestations.data.toList.mapM (getAttestationStatements config state pq) =
          .ok parts ∧
        statements.toList = (parts.map Array.toList).flatten := by
  unfold getBlockStatements
  rw [← Array.foldlM_toList, foldlM_statements_ok_iff pq]
  simp

/-- From PQ, the check of the proof of a block.

A block without attestations passes exactly when its proof is empty.

Otherwise the statements of its attestations must compute, and the check must accept its proof. -/
theorem processStark_eq_ok_iff {checks : SignatureChecks} {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (pq : .pq ≤ fork) :
    processStark config checks state body pq = .ok () ↔
      (body.attestations.data.size = 0 ∧ (body.proof pq).data.size = 0) ∨
        (body.attestations.data.size ≠ 0 ∧ ∃ statements,
          getBlockStatements config state body pq = .ok statements ∧
          checks.xmss.verifyAggregates statements ⟨(body.proof pq).data⟩ = true) := by
  unfold processStark
  by_cases empty : body.attestations.data.size = 0 <;>
    simp [empty, ensure_ok_iff, bind_ok_iff]

/-- From PQ, the proof of an aggregate is what the prover gives for its statements and signatures.

The signatures go to the prover as those of one statement.

The proof must fit the limit of a proof. -/
theorem getAggregateStark_eq_ok_iff {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {prover : XMSSProver} {aggregate : Attestation preset fork}
    {signatures : Array XMSSSignature} {proof : AttestationProof preset} :
    getAggregateStark config state pq prover aggregate signatures = .ok proof ↔
      ∃ statements, getAttestationStatements config state pq aggregate = .ok statements ∧
        (prover.proveAggregates statements #[signatures]).data = proof.data := by
  simp only [getAggregateStark, bind_ok_iff, mapError_ok_iff]
  refine exists_congr fun statements => and_congr_right fun _ => ?_
  obtain ⟨data, bound⟩ := proof
  split
  · simp [pure, Except.pure]
  · rename_i large
    simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff]
    rintro rfl
    exact large bound

/-- From PQ, the proof of an aggregate fails with its statements, or past the limit of a proof. -/
theorem getAggregateStark_eq_error_iff {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {prover : XMSSProver} {aggregate : Attestation preset fork}
    {signatures : Array XMSSSignature} {error : ValidatorDutyError} :
    getAggregateStark config state pq prover aggregate signatures = .error error ↔
      (∃ cause, getAttestationStatements config state pq aggregate = .error cause ∧
          error = .transition cause) ∨
        ∃ statements, getAttestationStatements config state pq aggregate = .ok statements ∧
          preset.MAX_STARK_PROOF_SIZE.toNat <
            (prover.proveAggregates statements #[signatures]).size ∧
          error = .proofTooLarge (prover.proveAggregates statements #[signatures]).size
            preset.MAX_STARK_PROOF_SIZE.toNat := by
  unfold getAggregateStark
  cases stated : getAttestationStatements config state pq aggregate with
  | error cause =>
    simp [Except.mapError, bind, Except.bind, eq_comm]
  | ok statements =>
    simp only [Except.mapError, bind, Except.bind, ByteArray.size_data]
    split
    · rename_i fits
      simp only [pure, Except.pure, reduceCtorEq, false_iff]
      rintro (⟨cause, wrong, -⟩ | ⟨_, same, large, -⟩)
      · cases wrong
      · cases same
        omega
    · rename_i large
      simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq]
      constructor
      · rintro rfl
        exact Or.inr ⟨statements, rfl, by omega, rfl⟩
      · rintro (⟨cause, wrong, -⟩ | ⟨_, same, -, rfl⟩)
        · cases wrong
        · cases same
          rfl

end EthLib.Consensus
