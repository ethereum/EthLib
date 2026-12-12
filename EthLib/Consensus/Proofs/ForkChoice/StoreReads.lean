module

public import EthLib.Consensus.ForkChoice.ProposerHead

/-!
# Proofs: the reads of the fork choice store

The fork choice reads records of its store, and fails when the store holds none.

The votes of the payload committee and the timeliness of a block are such records.

So is the parent of a block, whose payload status the block and the parent fix.

An attester slashing passes its check when its two votes are slashable together.

Both votes must also be valid in the state of the justified block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset fork}

/-- An attester slashing passes its check exactly when:

- its two votes break a slashing condition of Casper FFG together;
- the store holds the state of the justified block;
- and both votes are valid in that state. -/
theorem validateOnAttesterSlashing_eq_ok_iff {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} :
    store.validateOnAttesterSlashing config checks slashing = .ok () ↔
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
      ∃ state, store.blockState store.justifiedCheckpoint.root = .ok state ∧
        isValidIndexedAttestation config checks state slashing.attestation1 = .ok true ∧
        isValidIndexedAttestation config checks state slashing.attestation2 = .ok true := by
  unfold validateOnAttesterSlashing
  cases slashable : isSlashableAttestationData slashing.attestation1.data
    slashing.attestation2.data <;>
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  cases found : store.blockState store.justifiedCheckpoint.root with
  | error _ => simp
  | ok state =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases first : isValidIndexedAttestation config checks state slashing.attestation1 with
    | error _ => simp [Except.mapError]
    | ok b =>
      cases b <;> simp [Except.mapError]
      cases second : isValidIndexedAttestation config checks state slashing.attestation2 with
      | error _ => simp
      | ok b => cases b <;> simp

/-- The votes of the payload committee for a block are those that the map holds for it. -/
theorem ptcVotes_eq_ok_iff
    {votes : Std.TreeMap Root (Vector (Option Bool) preset.PTC_SIZE.toNat)} {root : Root}
    {found : Vector (Option Bool) preset.PTC_SIZE.toNat} :
    ptcVotes votes root = .ok found ↔ votes[root]? = some found := by
  unfold ptcVotes
  rcases votes[root]? with _ | _ <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Reading the votes for a block fails exactly when the map holds none for it. -/
theorem ptcVotes_eq_error_iff
    {votes : Std.TreeMap Root (Vector (Option Bool) preset.PTC_SIZE.toNat)} {root : Root}
    {error : ForkChoiceError} :
    ptcVotes votes root = .error error ↔
      votes[root]? = none ∧ error = .unknownPayloadVotes root := by
  unfold ptcVotes
  rcases votes[root]? with _ | _ <;>
    simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, eq_comm]

/-- The timeliness of a block for the payload committee is the one that the store recorded. -/
theorem ptcTimely_eq_ok_iff {gloas : .glamsterdam ≤ fork} {root : Root} {timely : Bool} :
    store.ptcTimely gloas root = .ok timely ↔ (store.ptcTimeliness gloas)[root]? = some timely := by
  unfold ptcTimely
  rcases (store.ptcTimeliness gloas)[root]? with _ | _ <;>
    simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Reading the timeliness of a block fails exactly when the store recorded none for it. -/
theorem ptcTimely_eq_error_iff {gloas : .glamsterdam ≤ fork} {root : Root}
    {error : ForkChoiceError} :
    store.ptcTimely gloas root = .error error ↔
      (store.ptcTimeliness gloas)[root]? = none ∧ error = .unknownBlockTimeliness root := by
  unfold ptcTimely
  rcases (store.ptcTimeliness gloas)[root]? with _ | _ <;>
    simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, eq_comm]

/-- The status of the payload of the parent of a block is computed exactly when the store holds it.

It is then the status that the block and its parent fix, under the rules of the fork. -/
theorem getParentPayloadStatus_eq_ok_iff {block : BeaconBlock preset fork}
    {status : PayloadStatus} :
    store.getParentPayloadStatus block = .ok status ↔
      ∃ parent, store.blocks[block.parentRoot]? = some parent ∧
        status = parentPayloadStatus block parent := by
  unfold getParentPayloadStatus Store.block
  rcases store.blocks[block.parentRoot]? with _ | _ <;>
    simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, eq_comm]

/-- Whether a block builds on its full parent is computed exactly when the store holds the parent.

It builds on it exactly when the status of the payload of the parent is full. -/
theorem isParentNodeFull_eq_ok_iff {block : BeaconBlock preset fork} {full : Bool} :
    store.isParentNodeFull block = .ok full ↔
      ∃ parent, store.blocks[block.parentRoot]? = some parent ∧
        full = (parentPayloadStatus block parent == .full) := by
  unfold isParentNodeFull getParentPayloadStatus Store.block
  rcases store.blocks[block.parentRoot]? with _ | _ <;>
    simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, eq_comm]

end Store

/-- The proposer shuffling of a slot is fixed exactly when the slot does not start an epoch.

The test fails when an epoch has no slot. -/
theorem isShufflingStable_eq_ok_iff {slot : Slot} {stable : Bool} :
    isShufflingStable preset slot = .ok stable ↔
      preset.SLOTS_PER_EPOCH ≠ 0 ∧ stable = decide (slot % preset.SLOTS_PER_EPOCH ≠ 0) := by
  unfold isShufflingStable
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, eq_comm]

end EthLib.Consensus
