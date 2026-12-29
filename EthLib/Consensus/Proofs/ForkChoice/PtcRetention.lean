module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.StoreReads
import Mathlib.Data.Fintype.Fin

/-!
# Proofs: votes of the payload timeliness committee under partial synchrony

A later vote on the wire or in an admitted block can replace a vote at every seat of its signer.

We bound the two counts of [EIP-7732, Fork choice][epbs] separately.

[epbs]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The two decisions of the payload timeliness committee. -/
inductive PtcBit
  | timeliness
  | availability

/-- The value that the signer reports for this decision. -/
def PtcBit.value : PtcBit → PayloadAttestationData → Bool
  | .timeliness => PayloadAttestationData.payloadPresent
  | .availability => PayloadAttestationData.blobDataAvailable

/-- The store's votes for one decision at one block root. -/
def PtcBit.votes (bit : PtcBit) (gloas : .glamsterdam ≤ fork) (s : Store preset fork)
    (root : Root) : Option (Vector (Option Bool) preset.PTC_SIZE.toNat) :=
  match bit with
  | .timeliness => (s.payloadTimelinessVote gloas)[root]?
  | .availability => (s.payloadDataAvailabilityVote gloas)[root]?

/-- Timely positive sends for one bit and two bounds on the positions that can lose it. -/
structure PtcSupport
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (gloas : .glamsterdam ≤ fork) (u : ValidatorIndex) (root : Root)
    (state : BeaconState preset fork) (ptc : PayloadTimelinessCommittee preset)
    (GST Δ k n : ℕ) (bit : PtcBit) where
  /-- Positions with a timely positive vote from their honest member. -/
  positive : Finset (Fin preset.PTC_SIZE.toNat)
  /-- Positions at risk from the wire. -/
  wire : Finset (Fin preset.PTC_SIZE.toNat)
  /-- Positions at risk from admitted blocks. -/
  carried : Finset (Fin preset.PTC_SIZE.toNat)
  -- Each member sent a vote that passes the slot and signature checks at the receiver.
  sent : ∀ i ∈ positive, ptc[i] ∈ J ∧ ∃ j m,
    e.events j = .send ptc[i] (.payloadAttestation gloas m) ∧
    max (e.world j).time GST + Δ ≤ (e.world k).time ∧
    m.validatorIndex = ptc[i] ∧ m.data.beaconBlockRoot = root ∧ m.data.slot = state.slot ∧
    ((e.world k).state u).validatePtcMessage config checks state m i.pos = .ok () ∧
    bit.value m.data = true
  -- The wire bound covers matching negative votes accepted between the two events.
  wireBound : ∀ j, k ≤ j → j < n → ∀ m,
    Message.payloadAttestation gloas m ∈ (e.world j).view u →
    ((e.world j).state u).onPayloadAttestationMessage config checks gloas m false =
      .ok ((e.world (j + 1)).state u) →
    m.data.beaconBlockRoot = root → m.data.slot = state.slot → bit.value m.data = false →
    ∀ i ∈ positive, m.validatorIndex = ptc[i] → i ∈ wire
  -- A new block supplies the state for reading the signers of each aggregate.
  --
  -- Each signer can overwrite every one of its positions in the voted block's committee.
  blockBound : ∀ j, k ≤ j → j < n → ∀ signed, Message.block signed ∈ (e.world j).view u →
    ∀ r, SszType.hashTreeRoot signed.message = .ok r → ¬ ((e.world j).state u).blocks.contains r →
    ((e.world j).state u).onBlock config checks sources signed = .ok ((e.world (j + 1)).state u) →
    ∀ post, ((e.world j).state u).validateOnBlock config checks sources signed r = .ok post →
    ∀ a ∈ (signed.message.body.payloadAttestations gloas).data.toList,
    ∀ indexed, getIndexedPayloadAttestation config post gloas a = .ok indexed →
    a.data.beaconBlockRoot = root → a.data.slot = state.slot → bit.value a.data = false →
    ∀ i ∈ positive, ptc[i] ∈ indexed.attestingIndices.data.toList → i ∈ carried

variable {gloas : .glamsterdam ≤ fork} {u : ValidatorIndex} {root : Root}
  {state : BeaconState preset fork} {ptc : PayloadTimelinessCommittee preset}
  {GST Δ k n : ℕ} {bit : PtcBit} {i : Fin preset.PTC_SIZE.toNat}
  {s t : Store preset fork}

/-- Exclude a position at most once, even if both routes can overwrite it. -/
def PtcSupport.retained (support : PtcSupport e gloas u root state ptc GST Δ k n bit) :=
  support.positive \ (support.wire ∪ support.carried)

private def Recorded (gloas : .glamsterdam ≤ fork) (root : Root)
    (state : BeaconState preset fork) (bit : PtcBit) (i : Fin preset.PTC_SIZE.toNat)
    (s : Store preset fork) : Prop :=
  s.blockStates[root]? = some state ∧
    ∃ votes, bit.votes gloas s root = some votes ∧ votes[i] = some true

private theorem contains_of_state (reach : Store.Reachable config anchorState anchorBlock s)
    (held : s.blockStates[root]? = some state) : s.blocks.contains root := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact reach.known_of_blockState held

/-- Every timely positive send sets the bit at the up-to-date receiver. -/
private theorem PtcSupport.recorded_of_sent
    -- The sends and the two loss bounds refer to this bit.
    (support : PtcSupport e gloas u root state ptc GST Δ k n bit)
    -- The network bounds delivery after stabilization.
    (sync : e.PartiallySynchronous GST Δ)
    -- The honest receiver has processed its view in a reachable store.
    (honest : u ∈ J) (reach : Store.Reachable config anchorState anchorBlock ((e.world k).state u))
    -- Every allowed move at k leaves the store unchanged.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- The receiver holds the state at the voted root.
    (held : ((e.world k).state u).blockStates[root]? = some state)
    -- Read the committee in that state.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- The position has a timely positive send.
    (hi : i ∈ support.positive) :
    -- The position records a positive vote at k.
    Recorded gloas root state bit i ((e.world k).state u) := by
  obtain ⟨member, j, m, sent, due, signer, atRoot, slot, valid, yes⟩ := support.sent i hi
  have seen := e.mem_view_of_send sync sent member honest due
  subst root
  have mem := mem_ptcPositions.mpr signer.symm
  have known := contains_of_state reach held
  -- Reachability supplies both vote maps before the handler runs.
  obtain ⟨tv, times⟩ := Option.isSome_iff_exists.mp (reach.payloadTimelinessVote_isSome known gloas)
  obtain ⟨av, data⟩ := Option.isSome_iff_exists.mp
    (reach.payloadDataAvailabilityVote_isSome known gloas)
  have ok : ∃ after, ((e.world k).state u).onPayloadAttestationMessage config checks gloas m
      false = .ok after := by
    cases ps : ptcPositions ptc m.validatorIndex with
    | nil => simp [ps] at mem
    | cons first rest =>
      simp [Store.onPayloadAttestationMessage, Store.blockState_ok_iff.mpr held, slot, seats,
        ps, valid, Store.recordPtcVotes, Store.ptcVotes, times, data, bind, Except.bind,
        Except.mapError, pure, Except.pure]
  obtain ⟨after, accepted⟩ := ok
  -- The successful handler is an allowed move, so its result equals the store at k.
  have fixed := ready.2 after (.payloadAttestation seen accepted)
  subst after
  obtain ⟨c, times, data, read, -, ht, ha, set⟩ :=
    Store.onPayloadAttestationMessage_votes held slot accepted
  rw [slot, seats] at read
  cases read
  obtain ⟨timely, available⟩ := set i mem
  refine ⟨held, ?_⟩
  cases bit
  · exact ⟨times, ht, timely.trans (congrArg some yes)⟩
  · exact ⟨data, ha, available.trans (congrArg some yes)⟩

/-- A write at another root or another position leaves the vote in place. -/
private theorem Recorded.recordPtcVotes
    -- The store records a positive vote here.
    (held : Recorded gloas root state bit i s)
    {data : PayloadAttestationData} {positions : List (Fin preset.PTC_SIZE.toNat)}
    -- The store writes both bits at the listed positions.
    (write : s.recordPtcVotes gloas data positions = .ok t)
    -- A write at this root and position reports a positive bit.
    (safe : data.beaconBlockRoot = root → i ∈ positions → bit.value data = true) :
    -- The resulting store still records this vote.
    Recorded gloas root state bit i t := by
  unfold Store.recordPtcVotes at write
  simp only [bind_ok_iff, Store.ptcVotes_eq_ok_iff, pure, Except.pure, Except.ok.injEq] at write
  obtain ⟨tv, ht, av, ha, rfl⟩ := write
  obtain ⟨found, votes, read, yes⟩ := held
  refine ⟨found, ?_⟩
  by_cases named : data.beaconBlockRoot = root
  · subst root
    have set : (setPtcVotes votes positions (bit.value data))[i] = some true := by
      by_cases mem : i ∈ positions
      · rw [setPtcVotes_get_of_mem mem, safe rfl mem]
      · rw [setPtcVotes_get_of_not_mem mem, yes]
    cases bit
    · cases ht.symm.trans read
      exact ⟨_, by simp [PtcBit.votes, PtcBit.value], set⟩
    · cases ha.symm.trans read
      exact ⟨_, by simp [PtcBit.votes, PtcBit.value], set⟩
  · exact ⟨votes, by cases bit <;> simpa [PtcBit.votes, getElem?_insert_root, named] using read,
      yes⟩

/-- Both routes use the committee of the voted block for the write. -/
private theorem Recorded.message
    -- The vote and its committee before this message.
    (held : Recorded gloas root state bit i s)
    -- The voted state gives this committee.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- A successful message from either route.
    {m : PayloadAttestationMessage} {fromBlock : Bool}
    -- The handler succeeds.
    (ok : s.onPayloadAttestationMessage config checks gloas m fromBlock = .ok t)
    -- Exclude a negative vote from the member at this position for this root and slot.
    (safe : m.data.beaconBlockRoot = root → m.data.slot = state.slot →
      bit.value m.data = false → m.validatorIndex = ptc[i] → False) :
    -- The message preserves the vote.
    Recorded gloas root state bit i t := by
  unfold Store.onPayloadAttestationMessage at ok
  obtain ⟨other, found, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · -- The handler ignores a vote for a different slot.
    cases ok
    exact held
  rename_i same
  simp only [bind_ok_iff, mapError_ok_iff] at ok
  obtain ⟨committee, read, _, -, ok⟩ := ok
  have write : s.recordPtcVotes gloas m.data (ptcPositions committee m.validatorIndex) =
      .ok t := by
    cases fromBlock
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at ok
      exact ok.choose_spec.2
    · simpa using ok
  apply held.recordPtcVotes write
  intro named mem
  subst root
  cases (Store.blockState_ok_iff.mp found).symm.trans held.1
  have slot := Decidable.of_not_not same
  rw [slot, seats] at read
  cases read
  exact Bool.eq_true_of_not_eq_false fun no =>
    safe rfl slot no (mem_ptcPositions.mp mem).symm

/-- A block can replace a vote even after the wire deadline. -/
private theorem Recorded.notify
    -- The stored vote and the committee of the voted block.
    (held : Recorded gloas root state bit i s)
    -- The committee fixes all positions of each signer.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- The admitted block supplies the state for extracting signers.
    {post : BeaconState preset fork} {attestations : List (PayloadAttestation preset)}
    -- The handler processes the aggregates.
    (ok : s.notifyPtcMessages config checks gloas post attestations = .ok t)
    -- No matching negative aggregate names the member at this position.
    (safe : ∀ a ∈ attestations, ∀ indexed,
      getIndexedPayloadAttestation config post gloas a = .ok indexed →
      a.data.beaconBlockRoot = root → a.data.slot = state.slot → bit.value a.data = false →
      ptc[i] ∈ indexed.attestingIndices.data.toList → False) :
    -- The vote survives the entire list.
    Recorded gloas root state bit i t := by
  unfold Store.notifyPtcMessages at ok
  -- Carry the vote through every aggregate, then through every signer of that aggregate.
  refine foldlM_ok_invariant_of_mem (Recorded gloas root state bit i)
    (fun _ a _ member prior step => ?_) held ok
  simp only [bind_ok_iff, mapError_ok_iff] at step
  obtain ⟨indexed, read, step⟩ := step
  refine foldlM_ok_invariant_of_mem (Recorded gloas root state bit i)
    (fun _ index _ signer prev update => prev.message seats update ?_) prior step
  intro named slot no same
  exact safe a member indexed read named slot no (same ▸ signer)

private theorem Recorded.tick (held : Recorded gloas root state bit i s) {ms : UInt64}
    (ok : s.onTick config ms = .ok t) : Recorded gloas root state bit i t := by
  -- Each slot boundary may move checkpoints, but preserves the vote.
  have step {a b : Store preset fork} {time : UInt64} (prior : Recorded gloas root state bit i a)
      (tick : a.onTickPerSlot config time = .ok b) : Recorded gloas root state bit i b := by
    unfold Store.onTickPerSlot at tick
    simp only [bind_ok_iff] at tick
    obtain ⟨_, -, _, -, tick⟩ := tick
    split at tick <;>
      · obtain ⟨_, -, tick⟩ := tick
        split at tick <;> cases tick <;> cases bit <;>
          simpa only [Store.updateCheckpoints_eq, Recorded, PtcBit.votes] using prior
  obtain ⟨_, _, -, caught, last⟩ := Store.onTick_ok ok
  exact step (Store.tickToSlot_preserves (P := Recorded gloas root state bit i) step held caught)
    last

private theorem Recorded.attestation (held : Recorded gloas root state bit i s)
    {a : Attestation preset fork} {fromBlock : Bool}
    (ok : s.onAttestation config checks a fromBlock = .ok t) :
    Recorded gloas root state bit i t := by
  -- A new checkpoint state and the latest messages leave both maps intact.
  unfold Store.onAttestation at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨_, -, _, stored, _, -, _, -, _, -, _, -, ok⟩ := ok
  split at ok
  · cases ok
    rcases Store.storeTargetCheckpointState_eq_ok_iff.mp stored with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;>
      cases bit <;> exact held
  · cases ok

private theorem Recorded.after_votes
    -- A block reaches the end of the block handler.
    {signed : SignedBeaconBlock preset fork} {r : Root}
    -- All steps of adding the block succeed.
    (run : Store.AddBlockRun config checks sources signed r s t)
    -- The vote survived the notifications.
    (held : Recorded gloas root state bit i run.voted) :
    -- The remaining steps also preserve it.
    Recorded gloas root state bit i t := by
  -- Block timeliness, proposer boost and checkpoints change no votes.
  obtain ⟨_, _, _, _, -, -, -, -, _, -, recorded⟩ :=
    Store.recordBlockTimeliness_eq_ok_iff.mp run.recordedOk
  obtain ⟨_, _, _, _, -, -, -, -, boosted⟩ :=
    Store.updateProposerBoostRoot_eq_ok_iff.mp run.boostedOk
  have pulled := run.pulledOk
  unfold Store.computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨_, -, _, -, _, -, _, -, pulled⟩ := pulled
  have prior : Recorded gloas root state bit i run.boosted := by
    rw [boosted, recorded]
    split <;> cases bit <;> exact held
  split at pulled <;> rw [← Except.ok.inj pulled] <;> cases bit <;>
    simpa only [Store.updateCheckpoints_eq, Store.updateUnrealizedCheckpoints_eq, Recorded,
      PtcBit.votes] using prior

/-- A fresh block initializes only its own votes, then processes all its aggregates. -/
private theorem Recorded.block
    -- The stored vote and its committee.
    (held : Recorded gloas root state bit i s)
    -- The store knows the voted block.
    (known : s.blocks.contains root)
    -- Its state gives this committee.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- The signed block may already be known.
    {signed : SignedBeaconBlock preset fork}
    -- The receiver accepts the block.
    (ok : s.onBlock config checks sources signed = .ok t)
    -- No extracted signer can set the selected bit to false at this position.
    (safe : ∀ r, SszType.hashTreeRoot signed.message = .ok r → ¬ s.blocks.contains r →
      ∀ run : Store.AddBlockRun config checks sources signed r s t,
      ∀ a ∈ (signed.message.body.payloadAttestations gloas).data.toList,
      ∀ indexed, getIndexedPayloadAttestation config run.state gloas a = .ok indexed →
      a.data.beaconBlockRoot = root → a.data.slot = state.slot → bit.value a.data = false →
      ptc[i] ∈ indexed.attestingIndices.data.toList → False) :
    -- The store still records the vote after the block.
    Recorded gloas root state bit i t := by
  rcases Store.onBlock_cases ok with rfl | ⟨r, hash, fresh, -, ⟨run⟩⟩
  · exact held
  have ne : r ≠ root := fun eq => fresh (eq ▸ known)
  have voted := run.votedOk
  simp only [Store.recordBlockPtcVotes, dite_eq_left gloas] at voted
  apply Recorded.after_votes run
  refine Recorded.notify ?_ seats voted (safe r hash fresh run)
  -- The new state and both empty vote vectors are inserted at a different key.
  cases bit <;>
    simpa only [Recorded, PtcBit.votes, getElem?_insert_root, ite_eq_right ne] using held

/-- Each move preserves every position outside the two loss bounds. -/
private theorem PtcSupport.recorded_of_handles
    -- The sends and the two loss bounds refer to this bit.
    (support : PtcSupport e gloas u root state ptc GST Δ k n bit)
    -- This positive position belongs to neither loss set.
    (hi : i ∈ support.retained)
    -- The voted state gives the committee.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- The move starts at an event in the interval.
    {j : ℕ} (lo : k ≤ j) (lt : j < n)
    -- The store before the move is reachable.
    (reach : Store.Reachable config anchorState anchorBlock ((e.world j).state u))
    -- The store records a positive vote here.
    (held : Recorded gloas root state bit i ((e.world j).state u))
    -- The next store results from a move at this event.
    (step : Handles config checks sources (e.world j).time ((e.world j).view u)
      ((e.world j).state u) ((e.world (j + 1)).state u)) :
    -- The position stays positive after the move.
    Recorded gloas root state bit i ((e.world (j + 1)).state u) := by
  obtain ⟨pos, outside⟩ := Finset.mem_sdiff.mp hi
  cases step with
  | tick _ _ ok => exact held.tick ok
  | attestation _ ok | blockAttestation _ _ _ _ ok => exact held.attestation ok
  | attesterSlashing _ ok | blockAttesterSlashing _ _ _ _ ok =>
    rw [(Store.onAttesterSlashing_eq_ok_iff.mp ok).2.2]
    cases bit <;> exact held
  | envelope _ ok =>
    obtain ⟨_, eq⟩ := Store.onExecutionPayloadEnvelope_changes ok
    rw [eq]
    cases bit <;> exact held
  | payloadAttestation seen ok =>
    apply held.message seats ok
    intro named slot no signer
    exact outside (Finset.mem_union_left _
      (support.wireBound j lo lt _ seen ok named slot no i pos signer))
  | block seen ok =>
    apply held.block (contains_of_state reach held.1) seats ok
    intro r hash fresh run a member indexed read named slot no signer
    exact outside (Finset.mem_union_right _
      (support.blockBound j lo lt _ seen r hash fresh ok run.state run.validOk a member
        indexed read named slot no i pos signer))

private theorem card_le_countP {N : ℕ} {votes : Vector (Option Bool) N} {positions : Finset (Fin N)}
    (yes : ∀ i ∈ positions, votes[i] = some true) :
    positions.card ≤ votes.toList.countP (· == some true) := by
  -- A validator can contribute several indices to the count.
  rw [← Vector.ofFn_getElem (xs := votes), Vector.toList_ofFn, List.countP_ofFn]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using yes i hi⟩

/-- Under partial synchrony each retained position contributes to the count at the later event. -/
theorem PtcSupport.votes_of_partiallySynchronous
    -- Timely positive sends and separate bounds on negative wire and block votes.
    (support : PtcSupport e gloas u root state ptc GST Δ k n bit)
    -- The network bounds delivery after stabilization.
    (sync : e.PartiallySynchronous GST Δ)
    -- The honest receiver starts from a reachable store.
    (honest : u ∈ J) (start : Store.Reachable config anchorState anchorBlock (e.start u))
    -- The receiver is up to date at event k.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- The receiver holds the state at the voted root.
    (held : ((e.world k).state u).blockStates[root]? = some state)
    -- Read the committee in that state.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- Read the votes at or after k.
    (later : k ≤ n) :
    -- The actual vote vector of the receiver at n exists.
    ∃ votes, bit.votes gloas ((e.world n).state u) root = some votes ∧
      -- Every selected position outside the loss bounds still votes yes.
      (∀ i ∈ support.retained, votes[i] = some true) ∧
      -- Their number bounds the positive count from below.
      support.retained.card ≤ votes.toList.countP (· == some true) := by
  have retained (i) (hi : i ∈ support.retained) :
      Recorded gloas root state bit i ((e.world n).state u) := by
    suffices ∀ j, k ≤ j → j ≤ n → Recorded gloas root state bit i ((e.world j).state u) from
      this n later le_rfl
    intro j le
    induction j, le using Nat.le_induction with
    | base =>
      intro _
      exact support.recorded_of_sent sync honest (e.reachable_of_start start k) ready held seats
        (Finset.mem_sdiff.mp hi).1
    | succ j lo ih =>
      intro bound
      have prior := ih (Nat.le_of_succ_le bound)
      rcases e.state_succ j u with same | ⟨_, move⟩
      · rwa [same]
      exact support.recorded_of_handles hi seats lo bound (e.reachable_of_start start j) prior move
  -- Even when no positions remain, reachability supplies the vote vector.
  obtain ⟨block, found⟩ := (e.reachable_of_start start k).known_of_blockState held
  have known : ((e.world n).state u).blocks.contains root := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, e.blocks_of_le later found]
  have reach := e.reachable_of_start start n
  have existsVotes : (bit.votes gloas ((e.world n).state u) root).isSome := by
    cases bit
    · exact reach.payloadTimelinessVote_isSome known gloas
    · exact reach.payloadDataAvailabilityVote_isSome known gloas
  obtain ⟨votes, read⟩ := Option.isSome_iff_exists.mp existsVotes
  have yes (i) (hi : i ∈ support.retained) : votes[i] = some true := by
    obtain ⟨_, eq, ok⟩ := (retained i hi).2
    cases read.symm.trans eq
    exact ok
  exact ⟨votes, read, yes, card_le_countP yes⟩

/-- Both counts exceed half when each bit retains a strict majority of positions. -/
theorem Execution.ptcMajorities_of_partiallySynchronous
    -- The network bounds delivery after stabilization.
    (sync : e.PartiallySynchronous GST Δ)
    -- The honest receiver starts from a reachable store.
    (honest : u ∈ J) (start : Store.Reachable config anchorState anchorBlock (e.start u))
    -- The receiver is up to date at k.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- It holds the state at the voted root.
    (held : ((e.world k).state u).blockStates[root]? = some state)
    -- That state gives the committee for its slot.
    (seats : getPtc config state gloas state.slot = .ok ptc)
    -- Read the votes at or after k.
    (later : k ≤ n)
    -- The timeliness votes come from these sends, with these loss bounds.
    (times : PtcSupport e gloas u root state ptc GST Δ k n .timeliness)
    -- More than half the positions retain a positive timeliness vote.
    (timely : ptcThreshold preset < times.retained.card)
    -- Availability can have different senders and losses.
    (data : PtcSupport e gloas u root state ptc GST Δ k n .availability)
    -- More than half retain a positive availability vote.
    (available : ptcThreshold preset < data.retained.card) :
    -- The receiver holds both vote vectors at n.
    ∃ tv av, (((e.world n).state u).payloadTimelinessVote gloas)[root]? = some tv ∧
      -- The timeliness count exceeds half.
      ptcThreshold preset < tv.toList.countP (· == some true) ∧
      -- The availability votes are for the same root.
      (((e.world n).state u).payloadDataAvailabilityVote gloas)[root]? = some av ∧
      -- The availability count also exceeds half.
      ptcThreshold preset < av.toList.countP (· == some true) := by
  obtain ⟨tv, ht, -, ct⟩ := times.votes_of_partiallySynchronous sync honest start ready held
    seats later
  obtain ⟨av, ha, -, ca⟩ := data.votes_of_partiallySynchronous sync honest start ready held
    seats later
  exact ⟨tv, av, ht, timely.trans_le ct, ha, available.trans_le ca⟩

end EthLib.Consensus.Models.Network
