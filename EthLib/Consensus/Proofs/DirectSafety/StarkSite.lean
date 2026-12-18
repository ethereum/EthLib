module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures
public import EthLib.Consensus.Proofs.Transition.StarkStatements
import EthLib.Consensus.Proofs.DepositPubkey
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# The check of the proof of a block at PQ

From PQ the attestations of a block carry no signature.

One STARK proof shows the signatures of all of them.

A vote that a block of a run casts at PQ is then a leanXMSS signature by its validator.

This holds under the assumption on the proof checks that the blocks of the run made.

[EIP-8530] describes the proofs.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A block step of a run at PQ, with the states around its attestations, whose proof passed.

The proof is checked on the state after all its attestations. -/
structure StarkSite {g a : ForkedBeaconState preset} (run : Run config checks g a) extends
    CheckSite run where
  /-- The block is at PQ, so its attestations carry no signature. -/
  pq : .pq ≤ fork
  /-- The state after the proposer slashings of the block. -/
  proposersDone : BeaconState preset fork
  /-- The state after the attester slashings of the block. -/
  slashingsDone : BeaconState preset fork
  /-- The state after the attestations of the block. -/
  attested : BeaconState preset fork
  proposers : signed.message.body.proposerSlashings.data.toList.foldlM
    (processProposerSlashing config checks) input = .ok proposersDone
  slashings : signed.message.body.attesterSlashings.data.toList.foldlM
    (processAttesterSlashing config checks) proposersDone = .ok slashingsDone
  attestations : signed.message.body.attestations.data.toList.foldlM
    (processAttestation config checks · before.latestBlockHeader.slot ·) slashingsDone =
      .ok attested
  stark : processStark config checks attested signed.message.body pq = .ok ()

/-- The statements and proof bytes of the blocks of the run from PQ that pass the step of the proof.

Each call holds the statements of the attestations of a block and the bytes of its proof.

A block without attestations runs no check, and it adds a call with no statement and no byte. -/
def starkCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array XMSSAggregateStatement × ByteArray) :=
  {call | ∃ site : StarkSite run,
    getBlockStatements config site.attested site.signed.message.body site.pq = .ok call.1 ∧
      call.2 = ⟨(site.signed.message.body.proof site.pq).data⟩}

/-- A run that ends before PQ makes no proof check of a block, since no block of it is at PQ. -/
theorem starkCalls_eq_empty {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .pq) : starkCalls run = ∅ := by
  ext call
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨site, -⟩
  exact absurd site.pq (Nat.not_le.mpr (site.toCheckSite.fork_lt_pq early))

/-- Two validators of states at PQ or later with one BLS key field have one leanXMSS key.

From PQ that field holds the request form of the leanXMSS key, which names the key. -/
theorem _root_.EthLib.Consensus.Validator.xmssPubkey_eq_of_keysAt {one two : Fork}
    {v w : Validator} (pqOne : .pq ≤ one) (pqTwo : .pq ≤ two) (keysV : v.KeysAt one)
    (keysW : w.KeysAt two) (same : v.pubkey = w.pubkey) : v.xmssPubkey = w.xmssPubkey := by
  unfold Validator.KeysAt at keysV keysW
  simp only [pqOne, pqTwo, ↓reduceIte] at keysV keysW
  exact requestPubkey_injective (keysV.symm.trans (same.trans keysW))

/-- The attestation data of the blocks of the run whose proof check passed from PQ.

Each comes with the attester domain that the check reads, at the target epoch of the data. -/
def starkSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (AttestationData × Domain) :=
  {signing | ∃ site : StarkSite run, ∃ attestation ∈ site.signed.message.body.attestations.data,
    attestation.data = signing.1 ∧
      getDomain config site.attested DOMAIN_BEACON_ATTESTER (some signing.1.target.epoch) =
        .ok signing.2}

/-- A run that ends before PQ has no block whose proof check passed, so no signing of one. -/
theorem starkSignings_eq_empty {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .pq) : starkSignings run = ∅ := by
  ext signing
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨site, -⟩
  exact absurd site.pq (Nat.not_le.mpr (site.toCheckSite.fork_lt_pq early))

/-- From PQ, a vote that a block of the run casts is a leanXMSS signature by its validator.

This needs the assumption on the proof checks of the run, and a genesis built from deposits.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem _root_.EthLib.Consensus.Run.xmssSignedIn_of_vote {g a : ForkedBeaconState preset}
    -- The run starts at a genesis built from deposits.
    {run : Run config checks g a} (genesis : Genesis config checks g)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A step of the run from `x` to `y`.
    {x y : ForkedBeaconState preset} {step : Step config checks x y} (member : run.Contains step)
    -- The step starts from PQ, at a validator index and attestation data.
    (pq : .pq ≤ x.fork) {i : ValidatorIndex} {data : AttestationData}
    -- The step casts the vote of `i` for `data`.
    (vote : (i, data) ∈ step.votes) {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- The proof checks of the blocks of the run meet the assumption.
    (sound : checks.xmss.AggregateSoundOn (· ∈ starkCalls run) xmssSigned) {v : Validator}
    -- The validator at index `i` of `x` is `v`.
    (found : x.state.validators.data[i.toNat]? = some v) :
    -- The data and domain of the check are a signing of the run, and the signed root is its root.
    ∃ domain root, (data, domain) ∈ starkSignings run ∧
      computeSigningRoot data domain = .ok root ∧
      -- The key is the leanXMSS key of the validator in the state before the block.
      --
      -- The version is what the state before the block reads at the target epoch of the data.
      XmssSignedIn config g.state.genesisValidatorsRoot xmssSigned v.xmssPubkey
        DOMAIN_BEACON_ATTESTER (x.state.forkVersions.versionAt data.target.epoch) data root := by
  cases step with
  | slot ok => simp [Step.votes] at vote
  | @block fork before after engine signed due applied =>
    have pq : .pq ≤ fork := pq
    have processed : processBlock config checks engine before signed.message = .ok after := by
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      exact blockRun.processedOk
    obtain ⟨attestation, included, dataEq, indices, indicesOk, iMem⟩ := vote
    -- From PQ the operations of the block run the attestations, then check the proof.
    obtain ⟨input, last, started, operated, -, -⟩ := processBlock_operationsInput processed
    have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    simp only [processOperations, gloas, ↓reduceDIte] at operated
    obtain ⟨ops, -⟩ := processOperationsGloas_steps operated
    let site : StarkSite run :=
      ⟨⟨fork, before, after, engine, signed, due, applied, member, input, started⟩, pq,
        ops.proposerSlashed, ops.attesterSlashed, ops.attested, ops.proposerSlashedOk,
        ops.attesterSlashedOk, ops.attestedOk, ops.starkOk pq⟩
    have stark := ops.starkOk pq
    -- The block holds the attestation, so the check of its proof runs.
    unfold processStark at stark
    rw [ite_eq_right (Array.size_pos_of_mem included).ne'] at stark
    obtain ⟨statements, statementsOk, verified⟩ := bind_ok_iff.mp stark
    -- The call of the check is one of the proof calls of the run, and it accepted.
    have call : (statements, (⟨(signed.message.body.proof pq).data⟩ : ByteArray)) ∈
        starkCalls run := ⟨site, statementsOk, rfl⟩
    obtain ⟨own, ownOk, sub⟩ :=
      getAttestationStatements_subset_getBlockStatements pq statementsOk included
    -- The attesters after the attestations are those of the state before the block.
    have kept := foldAttestations_signingInputsKept ops.attestedOk
    have same := getAttestingIndices_attestationsStart lookahead started ops.proposerSlashedOk
      ops.attesterSlashedOk ops.attestedOk (Array.mem_toList_iff.mpr included)
    have attesters : getAttestingIndices config ops.attested attestation = .ok indices := by
      rw [getAttestingIndices_eq_of_eq (congrArg (·.data) kept.1)
        (congrArg (·.elements) kept.2.1), same]
      exact indicesOk
    obtain ⟨w, foundW, statement, statementMember, keyMember, domain, domainOk, root, rootOk,
      messageEq⟩ :=
      exists_statement_of_attester pq ownOk attesters iMem
    have signing : (attestation.data, domain) ∈ starkSignings run :=
      ⟨site, attestation, included, rfl, domainOk⟩
    have signs := sound _ _ call (ensure_ok_iff.mp verified) statement (sub _ statementMember) _
      keyMember
    -- The steps from the state before the block to the check form a frame.
    have frame : Frame before ops.attested :=
      (frame_operationsInput started).toFrame.trans <|
        (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
          ops.proposerSlashedOk).toFrame.trans <|
        (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
          ops.attesterSlashedOk).toFrame.trans
          (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) ops.attestedOk)
    -- The validator keeps its BLS key field, which from PQ is the request form of its key.
    obtain ⟨current, foundCurrent, currentKey⟩ :=
      validators_getElem?_of_validatorKeys_prefix frame.pubkeysPrefix found
    obtain rfl : current = w := Option.some.inj (foundCurrent.symm.trans foundW)
    obtain ⟨pre, -, -⟩ := run.contains_split _ member
    have keysBefore := reachable_keysOfFork pre genesis
    have oldKeys := keysBefore v (Array.mem_of_getElem? found)
    have newKeys := frame.keysOfFork keysBefore current (Array.mem_of_getElem? foundCurrent)
    have xmssEq : current.xmssPubkey = v.xmssPubkey :=
      Validator.xmssPubkey_eq_of_keysAt pq pq newKeys oldKeys currentKey
    -- The domain is that of the genesis root of the run and of the versions before the block.
    have rooted : ops.attested.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
      frame.genesisValidatorsRoot.trans pre.genesisValidatorsRoot
    simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, frame.forkVersions]
      at domainOk
    have dataEq : data = attestation.data := dataEq
    subst dataEq
    rw [messageEq, xmssEq] at signs
    exact ⟨domain, root, signing, rootOk, domain, domainOk, rootOk, signs⟩

end EthLib.Consensus.DirectSafety
