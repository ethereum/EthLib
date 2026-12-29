module

public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Transition.Trace

import EthLib.Consensus.Proofs.HonestProposer

import EthLib.Consensus.Proofs.Containers.Forked
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.OnForkSchedule
import EthLib.Consensus.Proofs.Transition.PayloadCounts
import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds

/-!
# Proofs: recovering parent execution requests from a child block

An accepted child of a full parent recovers its committed requests ([EIP-7732][gloas]).

It holds across at most one fork upgrade without the payload envelope.

[gloas]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-7732.md#state-transition
-/

@[expose] public section

namespace EthLib.Consensus

open _root_.EthLib _root_.EthLib.Consensus _root_.EthLib.Base _root_.EthLib.Serialization.Ssz

variable {preset : Preset} {a b : Base.Fork} {config : Config} {checks : SignatureChecks}

private theorem lateFork (lo : .glamsterdam ≤ b) (hi : b ≤ .pq) :
    b = .glamsterdam ∨ b = .hegota ∨ b = .pq := by
  cases b <;> first | decide | exact absurd lo (by decide) | exact absurd hi (by decide)

private theorem bodyRows (body : BeaconBlockBody preset b) (hb : .glamsterdam ≤ b)
    (hi : b ≤ .pq) {n : Nat}
    (sized : Representable (SszType.desc (BeaconBlockBody preset b)) (SszType.toValue body) n) :
    ∃ rows, getExecutionRequestsList (body.parentExecutionRequests hb) = .ok rows := by
  apply getExecutionRequestsList_exists_ok
  unfold SszType.desc SszType.toValue BeaconBlockBody.instSszType SszType.forkContainer at sized
  simp only [hb, ↓reduceIte, SszType.progressiveContainer] at sized
  obtain ⟨_, each⟩ := progressiveContainer_of_representable sized
  refine SszType.serialize_exists_ok_of_representable (each (_, _) ?_)
  -- The position varies, so locate the pair of descriptor and value in each active layout.
  rcases lateFork hb hi with rfl | rfl | rfl
  all_goals repeat' first | exact List.Mem.head _ | apply List.Mem.tail

private theorem decodedRows {child : SignedBeaconBlock Preset.mainnet b} {raw : ByteArray}
    (hb : .glamsterdam ≤ b) (hi : b ≤ .pq)
    (decoded : SszType.deserialize (SignedBeaconBlock Preset.mainnet b) raw = .ok child) :
    ∃ rows, getExecutionRequestsList (child.message.body.parentExecutionRequests hb) =
      .ok rows := by
  let : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := ⟨by decide⟩
  let : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT_PQ.toNat := ⟨by decide⟩
  -- Signed bytes bound the nested lists even though the deposit type has no count limit.
  have wrote := SszType.serialize_ok_iff.mp (SszType.serialize_deserialize decoded)
  obtain ⟨_, signed⟩ := container_of_representable (representable_of_serialize _ _ _ wrote)
  have message := signed _ (List.Mem.head _)
  obtain ⟨_, fields⟩ := container_of_representable message
  refine bodyRows child.message.body hb hi (fields (_, _) ?_)
  simp [SszFields.descs, SszFields.toValues]

-- These three fields survive both upgrades, even when the bid pays nothing.
private def Tracks (slot : Slot) (bid : ExecutionPayloadBid preset a)
    (s : ForkedBeaconState preset) : Prop :=
  s.fork ≤ .pq ∧ ∃ h : .glamsterdam ≤ s.fork,
    (s.state.latestExecutionPayloadBid h).slot = slot ∧
    (s.state.latestExecutionPayloadBid h).blockHash = bid.blockHash ∧
    (s.state.latestExecutionPayloadBid h).executionRequestsRoot = bid.executionRequestsRoot

private theorem tracksUpgrade {slot : Slot} {bid : ExecutionPayloadBid preset a}
    {pre : ForkedBeaconState preset}
    {post : {s : ForkedBeaconState preset // pre.fork < s.fork}}
    (held : Tracks slot bid pre) (step : upgradeNext config checks pre = .ok post) :
    Tracks slot bid post.val := by
  obtain ⟨f, state⟩ := pre
  obtain ⟨hi, lo, kept⟩ := held
  rcases lateFork (b := f) lo hi with rfl | rfl | rfl
  · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨_, ok, rfl⟩ := step
    obtain rfl := upgradeToHeze_ok_iff.mp ok
    exact ⟨by dsimp only; decide, by dsimp only; decide, kept⟩
  · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨_, ok, rfl⟩ := step
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := upgradeToPq_ok_iff.mp ok
    exact ⟨by dsimp only; decide, by dsimp only; decide, kept⟩
  · cases step

private theorem tracksSlot {slot : Slot} {bid : ExecutionPayloadBid preset a}
    {s t : ForkedBeaconState preset} (held : Tracks slot bid s)
    (step : advanceSlotAcross config checks s = .ok t) : Tracks slot bid t := by
  obtain ⟨state, advanced, upgrades⟩ := bind_ok_iff.mp step
  refine processUpgrades_induction (property := Tracks slot bid) tracksUpgrade ?_ upgrades
  obtain ⟨cached, ok, -, -, -, -, same, -⟩ := advanceSlot_cachedRoots advanced
  obtain ⟨_, rfl⟩ := processSlot_ok ok
  obtain ⟨hi, lo, kept⟩ := held
  refine ⟨hi, lo, ?_⟩
  dsimp only
  rw [same]
  exact kept

private theorem spans (ha : .glamsterdam ≤ a) (hi : b ≤ .pq) (ab : a ≤ b)
    (adjacent : b = .pq → .hegota ≤ a) :
    a = b ∨ (a = .glamsterdam ∧ b = .hegota) ∨ (a = .hegota ∧ b = .pq) := by
  rcases lateFork ha (Nat.le_trans ab hi) with rfl | rfl | rfl <;>
    rcases lateFork (Nat.le_trans ha ab) hi with rfl | rfl | rfl <;>
    first | decide | exact absurd ab (by decide) | exact absurd (adjacent rfl) (by decide)

private theorem rowsUp (ha : .glamsterdam ≤ a) (hb : .glamsterdam ≤ b) (hi : b ≤ .pq)
    (ab : a ≤ b) (adjacent : b = .pq → .hegota ≤ a) (r : ExecutionRequests preset a) :
    getExecutionRequestsList (r.toFork b hb) = getExecutionRequestsList r := by
  rcases spans ha hi ab adjacent with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ExecutionRequests.toFork_self]
  -- The common lists have the same progressive encoding and the new lists filter out.
  · rfl
  · rfl

private theorem sameData {α : Type} {n : Nat} {x y : LimitedProgressiveList α n}
    (equal : x.data = y.data) : x = y := by
  cases x
  cases y
  cases equal
  rfl

private theorem fromGloas (r : ExecutionRequests preset .hegota) (none : r.pqCount = 0) :
    r = (r.toFork .glamsterdam (by decide)).toFork .hegota (by decide) := by
  obtain ⟨v, bld⟩ := (ExecutionRequests.pqCount_eq_zero_iff (by decide)).mp none
  cases r
  unfold ExecutionRequests.toFork
  congr 1 <;> funext h
  · exact sameData v
  · exact sameData bld
  · exact absurd h (by decide)

private theorem fromHeze (r : ExecutionRequests preset .pq)
    (none : r.voluntaryExitRequestCount = 0) :
    r = (r.toFork .hegota (by decide)).toFork .pq (by decide) := by
  have empty : (r.voluntaryExits (by decide)).data = #[] := Array.size_eq_zero_iff.mp none
  cases r
  unfold ExecutionRequests.toFork
  congr 1
  funext h
  exact sameData empty

private theorem fullRoot {state after : BeaconState preset b} {body : BeaconBlockBody preset b}
    -- The body contains a payload bid.
    {hb : .glamsterdam ≤ b}
    -- The child bid selects the full branch.
    (full : (body.signedExecutionPayloadBid hb).message.parentBlockHash =
      (state.latestExecutionPayloadBid hb).blockHash)
    -- The parent step succeeds.
    (ok : processParentExecutionPayload config checks state hb body = .ok after) :
    -- Recover the root check before applying the requests.
    parentRequestsRoot config (state.latestExecutionPayloadBid hb)
        (body.parentExecutionRequests hb) =
      .ok (state.latestExecutionPayloadBid hb).executionRequestsRoot := by
  unfold processParentExecutionPayload at ok
  dsimp only at ok
  split at ok
  · contradiction
  simp only [bind_ok_iff, ensure_ok_iff] at ok
  obtain ⟨_, checked, _, rfl, -⟩ := ok
  exact checked

private theorem projection (ha : .glamsterdam ≤ a) (hb : .glamsterdam ≤ b) (hi : b ≤ .pq)
    (ab : a ≤ b) (adjacent : b = .pq → .hegota ≤ a)
    {bid : ExecutionPayloadBid preset b} {r : ExecutionRequests preset b}
    (schedule : config.consensusForkAtEpoch (computeEpochAtSlot preset bid.slot) = a)
    (ok : parentRequestsRoot config bid r = .ok bid.executionRequestsRoot) :
    SszType.hashTreeRoot (r.toFork a ha) = .ok bid.executionRequestsRoot ∧
      r = (r.toFork a ha).toFork b hb := by
  rcases spans ha hi ab adjacent with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ExecutionRequests.toFork_self, ExecutionRequests.toFork_self]
    refine ⟨liftSsz_ok.mp ?_, rfl⟩
    rw [parentRequestsRoot_of_not_before] at ok
    · exact ok
    rcases lateFork ha hi with rfl | rfl | rfl
    · simp +decide
    · have late := ((Config.consensusForkAtEpoch_eq_hegota_iff _).mp schedule).1
      simp +decide [UInt64.not_lt, late]
    · have late := (Config.forkAtEpoch_eq_pq_iff _).mp schedule
      simp +decide [UInt64.not_lt, late]
  · have early := ((Config.consensusForkAtEpoch_eq_glamsterdam_iff _).mp schedule).2.1
    rw [parentRequestsRoot_of_before (by decide) (by decide) early] at ok
    split at ok
    · exact ⟨liftSsz_ok.mp ok, fromGloas r ‹_›⟩
    · cases ok
  · have early := ((Config.consensusForkAtEpoch_eq_hegota_iff _).mp schedule).2
    rw [parentRequestsRoot_of_before_pq (by decide) early] at ok
    split at ok
    · exact ⟨liftSsz_ok.mp ok, fromHeze r ‹_›⟩
    · cases ok

private theorem scheduledBound (epoch : Epoch) : config.consensusForkAtEpoch epoch ≤ .pq := by
  unfold Config.consensusForkAtEpoch
  repeat' split
  all_goals decide

private theorem installed {engine : ExecutionEngine preset a} {state mid : BeaconState preset a}
    {parent : SignedBeaconBlock preset a} (ha : .glamsterdam ≤ a) (hi : a ≤ .pq)
    (ok : applySignedBlock config checks engine state parent true = .ok mid) :
    Tracks parent.message.slot (parent.message.body.signedExecutionPayloadBid ha).message
      { fork := a, state := mid } := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock run.processedOk
  refine ⟨hi, ha, ?_, ?_⟩
  · exact (latestExecutionPayloadBid_slot_processBlock ha run.processedOk).trans
      (congrArg BeaconBlockHeader.slot header)
  · dsimp only
    rw [latestExecutionPayloadBid_processBlock ha run.processedOk]
    exact ⟨rfl, rfl⟩

/-- A decoded child of a full parent recovers its committed requests across at most one upgrade. -/
theorem parentExecutionRequests_recover_of_stateTransitionAcross
    {config : Config} {checks : SignatureChecks}
    -- Consensus forks activate in order.
    (ordered : config.ForkEpochsOrdered)
    {g launched start : ForkedBeaconState Preset.mainnet}
    -- The chain starts at genesis.
    (genesis : Genesis config checks g)
    -- The genesis state takes all upgrades due at its slot.
    (upgraded : processUpgrades config checks g = .ok launched)
    -- A run reaches the state before the two transitions.
    (history : Run config checks launched start)
    {a b : Base.Fork}
    -- Both blocks use payload bids.
    (ha : .glamsterdam ≤ a) (hb : .glamsterdam ≤ b)
    -- A PQ child hashes a pre-PQ parent in Heze form, so exclude a Gloas parent there.
    (adjacent : b = .pq → .hegota ≤ a)
    {engineA : ExecutionEngine Preset.mainnet a} {engineB : ExecutionEngine Preset.mainnet b}
    {parent : SignedBeaconBlock Preset.mainnet a} {child : SignedBeaconBlock Preset.mainnet b}
    {mid : BeaconState Preset.mainnet a} {post : BeaconState Preset.mainnet b} {raw : ByteArray}
    -- The signed child came from SSZ bytes.
    (decoded : SszType.deserialize (SignedBeaconBlock Preset.mainnet b) raw = .ok child)
    -- The parent passes validation.
    (first : stateTransitionAcross config checks engineA start parent true = .ok mid)
    -- The child passes validation from the result, including any skipped slots.
    (second : stateTransitionAcross config checks engineB { fork := a, state := mid }
      child true = .ok post)
    -- The child bid builds on the execution block of the parent bid.
    (full : (child.message.body.signedExecutionPayloadBid hb).message.parentBlockHash =
      (parent.message.body.signedExecutionPayloadBid ha).message.blockHash) :
    -- Project the requests in the child to the fork of the parent.
    let carried := child.message.body.parentExecutionRequests hb
    let old := carried.toFork a ha
    -- Their execution layer rows encode successfully and parse at the parent fork.
    ∃ rows : List ByteArray,
      getExecutionRequestsList carried = .ok rows ∧
      getExecutionRequests (preset := Preset.mainnet) (fork := a) rows = .ok old ∧
      -- The projected requests give the root in the parent bid.
      SszType.hashTreeRoot old =
        .ok (parent.message.body.signedExecutionPayloadBid ha).message.executionRequestsRoot ∧
      -- Equal rows characterize exactly the requests that convert to the carried value.
      ∀ r : ExecutionRequests Preset.mainnet a,
        carried = r.toFork b hb ↔ getExecutionRequestsList r = .ok rows := by
  -- The bid slot determines which request layout the child must check.
  obtain ⟨pre, slots, applied⟩ := stateTransitionAcross_ok first
  have on := processSlotsAcross_onForkSchedule ordered
    (history.onForkSchedule_of_genesis ordered genesis upgraded) slots
  unfold OnForkSchedule at on
  rw [(processSlotsAcross_slot slots).2] at on
  change a = _ at on
  have hiA : a ≤ .pq := by rw [on]; exact scheduledBound _
  -- Carry the installed bid to the start of the child block.
  obtain ⟨ready, advanced, next⟩ := stateTransitionAcross_ok second
  have ab : a ≤ b := processSlotsAcross_fork_le advanced
  obtain ⟨hi, _, atSlot, hash, root⟩ := invariant_of_advanceSlotsAcross _ tracksSlot
    (installed ha hiA applied) (processSlotsAcross_ok_iff.mp advanced).2
  obtain ⟨run, -⟩ := applySignedBlock_steps next
  obtain ⟨_, _, _, _, _, payload, -⟩ := processBlock_steps hb run.processedOk
  have checked := fullRoot (full.trans hash.symm) payload
  obtain ⟨committed, copied⟩ := projection ha hb hi ab adjacent (by rw [atSlot]; exact on.symm)
    checked
  rw [root] at committed
  -- A single parse at the parent fork identifies every candidate with these bytes.
  obtain ⟨rows, encoded⟩ := decodedRows hb hi decoded
  have transfer := rowsUp (preset := Preset.mainnet) ha hb hi ab adjacent
  have read := getExecutionRequests_eq_ok_iff.mpr
    ((transfer _).symm.trans ((congrArg getExecutionRequestsList copied.symm).trans encoded))
  refine ⟨rows, encoded, read, committed, fun r => ⟨?_, ?_⟩⟩
  · intro same
    rw [← transfer r, ← same]
    exact encoded
  · intro same
    rw [← Except.ok.inj (read.symm.trans (getExecutionRequests_eq_ok_iff.mpr same))]
    exact copied

end EthLib.Consensus
