module

public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Proofs.ForkChoice.PqPtcRetention
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.StoreReads
import EthLib.Consensus.Proofs.Gossip.Bid

/-!
# `Consensus.Proofs.Gossip.BidPtcConflict`

From PQ, accepting a bid that skips a full head's payload needs conflicting committee votes.

This holds when another store from the same anchor finds that payload timely and available.

Otherwise the two stores hold different blocks at one root.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Base EthLib.Consensus

section

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset} {r : Root} {g : .glamsterdam ≤ fork} {blobs yes : Bool}

/-- A head check that passes a bid skipping the full head's payload saw a negative verdict. -/
private theorem exists_negative_verdict_of_isBidCompatibleWithHead
    {block : BeaconBlock preset fork} {bid : ExecutionPayloadBid preset fork}
    -- The store chose the full node at `r`.
    (head : store.getHead config fork = .ok { root := r, payloadStatus := .full })
    -- The store holds the block at `r`.
    (held : store.blocks[r]? = some { fork := fork, value := block })
    -- The bid passes the head check.
    (ok : store.isBidCompatibleWithHead config g bid = .ok true)
    -- The bid does not reorg the head.
    (notReorg : ¬(bid.parentBlockRoot = block.parentRoot ∧ bid.parentBlockHash =
      (block.body.signedExecutionPayloadBid g).message.parentBlockHash))
    -- The bid does not extend the head payload.
    (notExtends : bid.parentBlockHash ≠
      (block.body.signedExecutionPayloadBid g).message.blockHash) :
    -- The store judges the payload late, or its blob data unavailable.
    ∃ blobs : Bool, (if blobs then store.payloadDataAvailability r false
      else store.payloadTimeliness r false) = .ok true := by
  have h := (isBidCompatibleWithHead_eq_ok_iff g head held).mp ok
  rw [ite_eq_right notReorg] at h
  split at h
  · cases h
  obtain ⟨full, build, pass⟩ := h
  cases full
  · simp only [Store.shouldBuildOnFull, reduceCtorEq, ↓reduceIte, bind_ok_iff] at build
    obtain ⟨_, -, _, -, build⟩ := build
    split at build
    · cases build
    obtain ⟨late, timed, build⟩ := bind_ok_iff.mp build
    cases late
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at build
      obtain ⟨missing, checked, build⟩ := build
      cases missing
      · cases build
      · exact ⟨true, checked⟩
    · exact ⟨false, timed⟩
  · exact (notExtends (pass.mp rfl)).elim

/-- If more than half the entries of a list are `some yes`, more than half the positions hold it. -/
private theorem exists_seats_of_countP {xs : List (Option Bool)} {N : Nat} (size : xs.length = N)
    (win : xs.length / 2 < xs.countP (· == some yes)) :
    ∃ seats : Finset (Fin N), N / 2 < seats.card ∧ ∀ i ∈ seats, xs[i.val]? = some (some yes) := by
  subst N
  refine ⟨Finset.univ.filter (fun i => (xs.get i == some yes) = true), ?_, fun i hi => ?_⟩
  · have count := List.countP_ofFn xs.get (· == some yes)
    rw [List.ofFn_get] at count
    rwa [count] at win
  · rw [List.getElem?_eq_getElem i.isLt]
    simpa using hi

/-- A verdict `yes` that needs the votes gives a strict majority of seats that recorded `yes`. -/
private theorem exists_majority_seats (g : .glamsterdam ≤ fork)
    -- The handlers built the store from the anchor.
    (reach : Store.ReachableAt config anchorState anchorBlock store)
    -- A negative verdict needs a verified payload, since the store rejects an unverified one.
    (localCheck : yes = true ∨ store.isPayloadVerified r = true)
    -- The store gives the verdict `yes` on the chosen bit.
    (won : (if blobs then store.payloadDataAvailability r yes
      else store.payloadTimeliness r yes) = .ok true) :
    -- The store holds the block state and a strict majority of seats that recorded `yes`.
    ∃ (state : BeaconState preset fork) (seats : Finset (Fin (ptcSize preset fork).toNat)),
      store.blockStates[r]? = some { fork := fork, state := state } ∧
      (ptcSize preset fork).toNat / 2 < seats.card ∧
      ∀ i ∈ seats, (if blobs then store.payloadDataAvailabilityVote[r]?
        else store.payloadTimelinessVote[r]?).bind (·[i.val]?) = some (some yes) := by
  have read : (do
      let xs ← Store.ptcVotes (if blobs then store.payloadDataAvailabilityVote
        else store.payloadTimelinessVote) r
      if (store.isPayloadVerified r).not then return yes.not
      return ptcMajority 2 xs yes) = .ok true := by
    cases blobs <;> exact won
  obtain ⟨xs, fetched, win⟩ := bind_ok_iff.mp read
  have found := Store.ptcVotes_eq_ok_iff.mp fetched
  have majority : ptcMajority 2 xs yes = true := by
    cases h : store.isPayloadVerified r
    · simp [h] at localCheck
      simp [h, localCheck, pure, Except.pure] at win
    · simpa [h, pure, Except.pure] using win
  have maps : store.payloadTimelinessVote[r]? = some xs ∨
      store.payloadDataAvailabilityVote[r]? = some xs := by
    cases blobs
    · exact .inl found
    · exact .inr found
  obtain ⟨block, known, -⟩ := maps.elim reach.reachable.payloadTimelinessVote_fork
    reach.reachable.payloadDataAvailabilityVote_fork
  obtain ⟨_, rfl⟩ := reach.block_of_fork known
  obtain ⟨state, stored, -⟩ := reach.blockStatesFromParents known
  obtain ⟨seats, many, atSeat⟩ := exists_seats_of_countP
    (Array.length_toList.trans (reach.votesSized g r xs maps)) (ptcMajority_iff.mp majority)
  refine ⟨state, seats, stored, many, fun i hi => ?_⟩
  have entries := (apply_ite (fun votes : Std.TreeMap Root (Array (Option Bool)) => votes[r]?)
    _ _ _).symm.trans found
  rw [entries, Option.bind_some, ← Array.getElem?_toList]
  exact atSeat i hi

end

/-- From PQ, a bid that skips a full head's payload needs a member with conflicting votes.

This holds when another store from the same anchor finds that payload timely and available.

At each seat in the overlap of two majorities, two validated wire messages disagree on one bit.

The other outcome is that the two stores hold different blocks at one root. -/
theorem Execution.exists_conflicting_ptcVotes_of_validateExecutionPayloadBid_eq_accept
    {preset : Preset} {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {ν κ : Type} [DecidableEq ν] {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchor : Store preset}
    -- The anchor determines the initial store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Both validators start from that store.
    {u w : ν} (startFirst : e.start u = anchor) (startSecond : e.start w = anchor)
    -- The fork is from PQ on.
    {g : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {n k : Nat} {r : Root}
    {block : BeaconBlock preset fork} {bid : SignedExecutionPayloadBid preset fork}
    {seen : Seen} {nowMs : UInt64} :
    -- Compare the store of `u` after `n` events with the store of `w` after `k` events.
    let left := (e.world n).state u
    let right := (e.world k).state w
    let N := (ptcSize preset fork).toNat
    -- The first store finds the payload timely.
    left.payloadTimeliness r true = .ok true →
    -- It also finds the blob data available.
    left.payloadDataAvailability r true = .ok true →
    -- The second store selects the full head, whose block it holds.
    right.getHead config fork = .ok { root := r, payloadStatus := .full } →
    right.blocks[r]? = some { fork := fork, value := block } →
    -- The second store accepts a bid.
    validateExecutionPayloadBid config checks seen right g bid nowMs = .ok .accept →
    -- The bid does not reorg the head: it does not build on its parent and that parent's payload.
    ¬(bid.message.parentBlockRoot = block.parentRoot ∧ bid.message.parentBlockHash =
      (block.body.signedExecutionPayloadBid g).message.parentBlockHash) →
    -- Nor does it extend the head payload.
    bid.message.parentBlockHash ≠ (block.body.signedExecutionPayloadBid g).message.blockHash →
    -- Both stores hold one state at the root, which fixes the committee.
    (∃ (state : BeaconState preset fork) (committee : PayloadTimelinessCommittee preset fork)
      (blobs : Bool) (seats : Finset (Fin N)),
      getPtc config state g state.slot = .ok committee ∧
      -- The seats are at least as many as the overlap of two strict majorities.
      2 * (N / 2 + 1) ≤ N + seats.card ∧
      -- Take `yes = true` for the first store and `yes = false` for the second.
      ∀ yes : Bool,
        let v := if yes then u else w
        let last := if yes then n else k
        let store := fun j => (e.world j).state v
        (store last).blockStates[r]? = some { fork := fork, state := state } ∧
        -- At each seat, an earlier move of that store handled a wire message in its view.
        ∀ i ∈ seats, ∃ j < last, ∃ m : PayloadAttestationMessage fork,
          .payloadAttestation g m ∈ (e.world j).view v ∧
          -- The message names the block and its slot.
          m.data.beaconBlockRoot = r ∧ m.data.slot = state.slot ∧
          -- It names the member at this seat as its validator.
          m.validatorIndex = committee.get i ∧
          -- Its bit on the disputed axis is `yes`.
          (if blobs then m.data.blobDataAvailable else m.data.payloadPresent) = yes ∧
          -- The store held the block state and validated the message before the move.
          (store j).blockStates[r]? = some { fork := fork, state := state } ∧
          (store j).validatePtcMessage config checks state m i.pos = .ok () ∧
          -- Handling the message gave the next store.
          (store j).onPayloadAttestationMessage config checks g m false = .ok (store (j + 1))) ∨
    -- Or the two stores hold different blocks at one root.
    ∃ root collision, Store.findBlockCollision left right [root] = some collision := by
  intro left right N timely available head held accepted notReorg notExtends
  by_cases agree : ∀ (root : Root) x y, left.blocks[root]? = some x →
      right.blocks[root]? = some y → x = y
  swap
  · push Not at agree
    obtain ⟨root, x, y, hx, hy, different⟩ := agree
    exact .inr ⟨root, (root, x, y), by simp [Store.findBlockCollision, hx, hy, different]⟩
  left
  obtain ⟨blobs, negative⟩ := exists_negative_verdict_of_isBidCompatibleWithHead head held
    (isBidCompatibleWithHead_of_validateExecutionPayloadBid_eq_accept accepted) notReorg notExtends
  have positive : (if blobs then left.payloadDataAvailability r true
      else left.payloadTimeliness r true) = .ok true := by rw [available, timely, ite_self]
  have reachFirst := e.reachable_of_start (startFirst ▸ Store.ReachableAt.anchor anchored) n
  have reachSecond := e.reachable_of_start (startSecond ▸ Store.ReachableAt.anchor anchored) k
  obtain ⟨state, yesSeats, leftState, manyYes, recordedYes⟩ :=
    exists_majority_seats g reachFirst (.inl rfl) positive
  obtain ⟨rightState, noSeats, rightStored, manyNo, recordedNo⟩ := exists_majority_seats g
    reachSecond (.inr (Store.isPayloadVerified_of_getHead g head rfl)) negative
  obtain rfl := e.blockStates_eq anchored startFirst startSecond agree leftState rightStored
  let seats := yesSeats ∩ noSeats
  have bound : 2 * (N / 2 + 1) ≤ N + seats.card := by
    have union : (yesSeats ∪ noSeats).card ≤ N := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (yesSeats ∪ noSeats)
    have total := Finset.card_union_add_card_inter yesSeats noSeats
    dsimp only [N, seats] at union ⊢
    omega
  have origin (yes : Bool) (i : Fin N) (hi : i ∈ seats) :=
    e.exists_ptcMessage_of_recorded pq (g := g) (u := if yes then u else w)
      (n := if yes then n else k) (x := anchorState) (b := anchorBlock)
      (by cases yes <;> simpa [startFirst, startSecond] using anchored)
      (by cases yes; exacts [rightStored, leftState]) blobs i (yes := yes)
      (by cases yes
          · exact recordedNo i (Finset.mem_inter.mp hi).2
          · exact recordedYes i (Finset.mem_inter.mp hi).1)
  -- Two strict majorities intersect, so one seat gives the committee.
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < seats.card by omega)
  obtain ⟨-, -, committee, -, computed, -⟩ := origin true i hi
  refine ⟨state, committee, blobs, seats, computed, bound, fun yes =>
    ⟨by cases yes; exacts [rightStored, leftState], fun seat member => ?_⟩⟩
  obtain ⟨j, lt, other, m, read, rest⟩ := origin yes seat member
  cases computed.symm.trans read
  exact ⟨j, lt, m, rest⟩

end EthLib.Consensus.Models.Network
