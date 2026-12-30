module

public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: delivery of timely signed payload votes across honest peers

A signed payload vote from an honest peer reaches every assigned seat within 32 slots.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Base EthLib.Consensus
open EthLib.Cryptography.Bls EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- A timely signed payload vote from one branch counts at every seat on another peer. -/
theorem payloadAttestation_reaches_peer_seats
    -- The preset has 32 slots per epoch.
    (slots : preset.SLOTS_PER_EPOCH.toNat = 32)
    -- The preset has one epoch of seed lookahead.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat = 1)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset} {genesis : UInt64}
    {honest : Set ValidatorIndex}
    {exec : Execution (honestForkChoice config .bls sources anchorState anchorBlock
      assignment genesis) honest}
    -- Every honest validator starts from a forward-reachable store built from the shared anchor.
    (started : ∀ v ∈ honest,
      Store.ForwardReachableWith config .bls anchorState anchorBlock (exec.start v))
    {gst delay sendStep readStep : ℕ}
    -- The network is partially synchronous with stabilization time `gst` and bound `delay`.
    (sync : exec.PartiallySynchronous gst delay)
    {u v : ValidatorIndex}
    -- Both sender and receiver belong to the honest set.
    (senderHonest : u ∈ honest) (receiverHonest : v ∈ honest)
    {senderStore receiverStore : Store preset fork}
    -- The sender's store at `sendStep`.
    (atSend : (exec.world sendStep).state u = senderStore)
    -- The receiver's store at `readStep`.
    (atRead : (exec.world readStep).state v = receiverStore)
    -- The read happens at least `delay` after both `sendStep` and stabilization.
    (deliveredBy : max (exec.world sendStep).time gst + delay ≤ (exec.world readStep).time)
    -- The receiver's store has processed every handleable message in its view.
    (upToDate : UpToDate config .bls sources (exec.world readStep).time
      ((exec.world readStep).view v) receiverStore)
    {dutyState votedState : BeaconState preset fork} {dutyRoot : Root}
    {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {sig : BLSSignature} {validator : Validator}
    -- BLS fast aggregate verification accepts a single signature created with `key`.
    (blsValid : ∀ bytes, Signatures.sign key bytes = .ok sig →
      Signatures.fastAggregateVerify #[Signatures.skToPk key] bytes sig = true)
    -- The message names the sender `u`.
    (owner : message.validatorIndex = u)
    -- The sender holds the duty state.
    (dutyHeld : senderStore.blockStates[dutyRoot]? = some dutyState)
    -- The receiver holds the voted block's state.
    (votedKnown : receiverStore.blockStates[message.data.beaconBlockRoot]? = some votedState)
    -- Neither store holds a state at or past the next consensus fork.
    (beforeNextFork : ∀ next ∈ config.nextConsensusFork fork,
      ∀ (r : Root) (s : BeaconState preset fork),
        (senderStore.blockStates[r]? = some s ∨ receiverStore.blockStates[r]? = some s) →
        s.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The vote targets the voted block's slot.
    (sameSlot : message.data.slot = votedState.slot)
    -- The voted slot lies within 32 slots of the anchor.
    (withinWindow : message.data.slot.toNat ≤ anchorState.slot.toNat + 32)
    -- The receiver's clock is at the voted slot.
    (currentSlot : receiverStore.getCurrentSlot config = .ok message.data.slot)
    -- The duty state assigns `u` to the payload committee of the voted slot.
    (dutyOk : getPtcAssignment config dutyState gloas
      (computeEpochAtSlot preset message.data.slot) u = .ok (some message.data.slot))
    -- The sender signed the message in `dutyState`.
    (signed : getPayloadAttestationMessageSignature config dutyState message key = .ok sig)
    -- The sender broadcast the signed message at `sendStep`.
    (sent : exec.events sendStep =
      .send u (.payloadAttestation gloas { message with signature := sig }))
    -- The voted block's state records validator `u`.
    (registered : getValidator votedState u = .ok validator)
    -- The recorded public key matches `key`.
    (matchingKey : validator.pubkey = Signatures.skToPk key) :
    -- Both states agree on the committee, and the receiver records both vote bits at every seat.
    ∃ ptc : PayloadTimelinessCommittee preset,
      getPtc config dutyState gloas message.data.slot = .ok ptc ∧
      getPtc config votedState gloas message.data.slot = .ok ptc ∧
      u ∈ ptc.toList ∧
      ∃ timeliness availability : Vector (Option Bool) preset.PTC_SIZE.toNat,
        (receiverStore.payloadTimelinessVote gloas)[message.data.beaconBlockRoot]? =
          some timeliness ∧
        (receiverStore.payloadDataAvailabilityVote gloas)[message.data.beaconBlockRoot]? =
          some availability ∧
        ∀ j : Fin preset.PTC_SIZE.toNat, ptc.get j = u →
          timeliness.get j = some message.data.payloadPresent ∧
          availability.get j = some message.data.blobDataAvailable := by
  subst atSend atRead
  subst u
  have left := exec.forwardReachableWith started sendStep _ senderHonest
  have right := exec.forwardReachableWith started readStep _ receiverHonest
  obtain ⟨dutyRun⟩ := left.reachable.nonempty_run_of_blockState left.blockStatesFromParents
    (fun next h _ _ read => beforeNextFork next h _ _ (.inl read)) dutyHeld
  obtain ⟨votedRun⟩ := right.reachable.nonempty_run_of_blockState right.blockStatesFromParents
    (fun next h _ _ read => beforeNextFork next h _ _ (.inr read)) votedKnown
  have horizon : (computeEpochAtSlot preset message.data.slot).toNat ≤
      (getCurrentEpoch anchorState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    unfold getCurrentEpoch computeEpochAtSlot
    rw [UInt64.toNat_div, UInt64.toNat_div, slots, lookahead]
    omega
  have fits : (getCurrentEpoch votedState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    unfold getCurrentEpoch computeEpochAtSlot
    rw [UInt64.toNat_div, slots, lookahead]
    have lim := UInt64.toNat_lt votedState.slot
    omega
  have window :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [lookahead, slots]
    omega
  obtain ⟨_, ⟨seats, read, member⟩, _⟩ := getPtcAssignment_sound dutyOk
  obtain ⟨_, pos, _⟩ := getPtc_ok read
  have epoch : getCurrentEpoch votedState = computeEpochAtSlot preset message.data.slot := by
    rw [sameSlot]
    rfl
  obtain ⟨ptc, ptcOk⟩ := getPtc_exists (config := config) (state := votedState) gloas
    (slot := message.data.slot) (by omega) fits window (ptcWindowPosition_sound pos).1
    (by rw [epoch]; omega) (by rw [epoch]; omega)
  have agreed : ptc = seats :=
    getPtc_eq_of_chainSteps dutyRun.chainSteps votedRun.chainSteps gloas
      (dutyGloas := gloas) (lastGloas := gloas) horizon (getPtcAssignment_fits dutyOk)
      fits window read ptcOk
  subst seats
  refine ⟨ptc, read, ptcOk, member, ?_⟩
  have signedHere :
      getPayloadAttestationMessageSignature config votedState message key = .ok sig := by
    have dutyCtx := SigningContextKept.of_chainSteps dutyRun.chainSteps
    have votedCtx := SigningContextKept.of_chainSteps votedRun.chainSteps
    unfold getPayloadAttestationMessageSignature at signed ⊢
    rw [signAtEpoch_eq_of_versionAt (state := dutyState)
      (by rw [votedCtx.forkVersions, dutyCtx.forkVersions])
      (votedCtx.genesisValidatorsRoot.trans dutyCtx.genesisValidatorsRoot.symm)]
    exact signed
  have delivered := exec.mem_view_of_send sync sent senderHonest receiverHonest deliveredBy
  have reached := right.reachable
  obtain ⟨block, found⟩ := reached.known_of_blockState votedKnown
  let root := message.data.beaconBlockRoot
  have contains : ((exec.world readStep).state v).blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (reached.payloadTimelinessVote_isSome contains gloas)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
    (reached.payloadDataAvailabilityVote_isSome contains gloas)
  let ps := ptcPositions ptc message.validatorIndex
  let t' := setPtcVotes t ps message.data.payloadPresent
  let d' := setPtcVotes d ps message.data.blobDataAvailable
  have rt : Store.ptcVotes (((exec.world readStep).state v).payloadTimelinessVote gloas) root =
      .ok t := by
    unfold Store.ptcVotes
    rw [ht]
    rfl
  have rd : Store.ptcVotes (((exec.world readStep).state v).payloadDataAvailabilityVote gloas)
      root = .ok d := by
    unfold Store.ptcVotes
    rw [hd]
    rfl
  let updated : Store preset fork := { (exec.world readStep).state v with
    payloadTimelinessVote := fun _ =>
      (((exec.world readStep).state v).payloadTimelinessVote gloas).insert root t'
    payloadDataAvailabilityVote := fun _ =>
      (((exec.world readStep).state v).payloadDataAvailabilityVote gloas).insert root d' }
  have writes : ((exec.world readStep).state v).recordPtcVotes gloas message.data ps =
      .ok updated := by
    unfold Store.recordPtcVotes
    dsimp only [root, ps] at rt rd ⊢
    simp only [rt, rd, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨first, rest, seq⟩ := List.exists_cons_of_ne_nil (show ps ≠ [] from by
    obtain ⟨idx, bound, seat⟩ := List.getElem_of_mem member
    let j : Fin preset.PTC_SIZE.toNat := ⟨idx, by simpa using bound⟩
    exact List.ne_nil_of_mem (show j ∈ ps from mem_ptcPositions.mpr (by simpa [j] using seat)))
  have verified : isValidIndexedPayloadAttestation config .bls votedState
      ⟨⟨#[message.validatorIndex], by simpa using Nat.succ_le_of_lt first.pos⟩,
        message.data, sig⟩ = .ok true := by
    unfold getPayloadAttestationMessageSignature signAtEpoch at signedHere
    obtain ⟨domain, domainOk, tail⟩ := bind_ok_iff.mp signedHere
    obtain ⟨digest, digestOk, signOk⟩ := bind_ok_iff.mp tail
    rw [mapError_ok_iff] at domainOk digestOk signOk
    unfold isValidIndexedPayloadAttestation
    simp only [List.mergeSort_singleton, List.toArray, ne_eq, not_true_eq_false, or_false,
      reduceCtorEq, ite_false, liftAccessor, liftSsz, domainOk, digestOk, Except.mapError,
      bind, Except.bind, pure, Except.pure, List.mapM_toArray]
    simp only [List.mapM_cons, List.mapM_nil, registered, matchingKey, bind, Except.bind, pure,
      Except.pure, SignatureChecks.bls]
    exact congrArg Except.ok (blsValid (bytesOfVector digest) signOk)
  let wire : PayloadAttestationMessage := { message with signature := sig }
  have check : ((exec.world readStep).state v).validatePtcMessage config .bls votedState wire
      first.pos = .ok () := by
    have cur : ((exec.world readStep).state v).getCurrentSlot config = .ok message.data.slot :=
      currentSlot
    unfold Store.validatePtcMessage
    simp only [wire, cur, bind, Except.bind, ne_eq, not_true_eq_false, ite_false,
      verified, Except.mapError, pure, Except.pure]
    rfl
  have action : ((exec.world readStep).state v).onPayloadAttestationMessage config .bls gloas
      wire false = ((exec.world readStep).state v).recordPtcVotes gloas message.data ps := by
    have stateOk : ((exec.world readStep).state v).blockState root = .ok votedState := by
      unfold Store.blockState
      change ((exec.world readStep).state v).blockStates[root]? = some votedState at votedKnown
      rw [votedKnown]
      rfl
    unfold Store.onPayloadAttestationMessage
    dsimp only [ps] at seq ⊢
    dsimp only [root] at stateOk
    dsimp only [wire] at check
    rw [sameSlot] at ptcOk
    simp only [wire, stateOk, sameSlot, ptcOk, seq, check, bind, Except.bind,
      ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, List.head?_cons,
      Option.elim, pure, Except.pure]
    rfl
  have fixed : updated = (exec.world readStep).state v :=
    upToDate.2 updated (.payloadAttestation delivered (action.trans writes))
  refine ⟨t', d', ?_, ?_, ?_⟩
  · change (((exec.world readStep).state v).payloadTimelinessVote gloas)[root]? = some t'
    rw [← fixed]
    exact Std.TreeMap.getElem?_insert_self
  · change (((exec.world readStep).state v).payloadDataAvailabilityVote gloas)[root]? = some d'
    rw [← fixed]
    exact Std.TreeMap.getElem?_insert_self
  intro j seat
  have jMem : j ∈ ps := mem_ptcPositions.mpr seat
  exact ⟨setPtcVotes_get_of_mem jMem, setPtcVotes_get_of_mem jMem⟩

end EthLib.Consensus.Models.Network
