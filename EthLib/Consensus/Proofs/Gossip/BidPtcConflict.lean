module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.StoreReads
public import EthLib.Consensus.Proofs.Gossip.Bid
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# `Consensus.Proofs.Gossip.BidPtcConflict`

From PQ, accepting a bid skipping a certified full head requires conflicting PTC votes.

Each seat in a strict-majority intersection has two validated wire messages disagreeing on one bit.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Base EthLib.Consensus

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {a : BeaconState preset fork} {b : BeaconBlock preset fork}
  {st after : Store preset} {r : Root} {g : .glamsterdam ≤ fork} {blobs yes : Bool}

private theorem negative {slot : Slot}
    (build : st.shouldBuildOnFull { root := r, payloadStatus := .full } slot = .ok false) :
    st.payloadTimeliness r false = .ok true ∨ st.payloadDataAvailability r false = .ok true := by
  simp only [Store.shouldBuildOnFull, reduceCtorEq, ↓reduceIte, bind_ok_iff] at build
  obtain ⟨_, -, _, -, build⟩ := build
  split at build
  · cases build
  obtain ⟨late, timed, build⟩ := bind_ok_iff.mp build
  cases late
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at build
    obtain ⟨missing, checked, build⟩ := build
    cases missing
    · cases build
    · exact .inr checked
  · exact .inl timed

private theorem rejectedFull {block : BeaconBlock preset fork}
    {bid : ExecutionPayloadBid preset fork}
    -- The store chose the full node.
    (head : st.getHead config fork = .ok { root := r, payloadStatus := .full })
    -- The store holds its block.
    (held : st.blocks[r]? = some { fork := fork, value := block })
    -- The bid passes the head check.
    (ok : st.isBidCompatibleWithHead config g bid = .ok true)
    -- The bid does not propose a reorganization.
    (parent : bid.parentBlockRoot ≠ block.parentRoot)
    -- The bid does not extend the head payload.
    (hash : bid.parentBlockHash ≠ (block.body.signedExecutionPayloadBid g).message.blockHash) :
    -- A negative verdict must have stopped the extension.
    ∃ blobs : Bool, (if blobs then st.payloadDataAvailability r false
      else st.payloadTimeliness r false) = .ok true := by
  have h := (isBidCompatibleWithHead_eq_ok_iff g head held).mp ok
  rw [ite_eq_right (fun both => parent both.1)] at h
  split at h
  · cases h
  obtain ⟨full, build, pass⟩ := h
  cases full
  · rcases negative build with late | missing
    · exact ⟨false, late⟩
    · exact ⟨true, missing⟩
  · exact (hash (pass.mp rfl)).elim

private def votes (store : Store preset) (blobs : Bool) :=
  if blobs then store.payloadDataAvailabilityVote else store.payloadTimelinessVote

private def entry (store : Store preset) (r : Root) (blobs : Bool) (i : Nat) :=
  ((votes store blobs)[r]?).bind (fun xs => xs[i]?)

private theorem countSeats {xs : List (Option Bool)} {N : Nat} (size : xs.length = N)
    (win : xs.length / 2 < xs.countP (· == some yes)) :
    ∃ A : Finset (Fin N), N / 2 < A.card ∧ ∀ i ∈ A, xs[i.val]? = some (some yes) := by
  subst N
  let p := fun x : Option Bool => x == some yes
  refine ⟨((List.finRange xs.length).filter (p ∘ xs.get)).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      ← List.countP_eq_length_filter, ← List.countP_map, List.map_get_finRange]
    exact win
  · intro i hi
    have h : (xs.get i == some yes) = true := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    rw [List.getElem?_eq_getElem i.isLt]
    exact congrArg some (beq_iff_eq.mp h)

private theorem winners (gloas : .glamsterdam ≤ fork)
    -- The handlers built the store at the given fork.
    (reach : Store.ReachableAt config a b st)
    -- A negative verdict needs independent confirmation of local verification.
    (localCheck : yes = true ∨ st.isPayloadVerified r = true)
    -- The selected side won the vote on this axis.
    (won : (if blobs then st.payloadDataAvailability r yes
      else st.payloadTimeliness r yes) = .ok true) :
    -- The store holds a post-state and a strict majority of actual committee seats.
    ∃ (s : BeaconState preset fork) (A : Finset (Fin (ptcSize preset fork).toNat)),
      st.blockStates[r]? = some { fork := fork, state := s } ∧
      (ptcSize preset fork).toNat / 2 < A.card ∧
      ∀ i ∈ A, entry st r blobs i.val = some (some yes) := by
  have read : (do
      let xs ← Store.ptcVotes (votes st blobs) r
      if (st.isPayloadVerified r).not then return yes.not
      return ptcMajority 2 xs yes) = .ok true := by
    cases blobs <;> exact won
  rw [bind_ok_iff] at read
  obtain ⟨xs, fetched, win⟩ := read
  have found := Store.ptcVotes_eq_ok_iff.mp fetched
  have majority : ptcMajority 2 xs yes = true := by
    cases h : st.isPayloadVerified r
    · simp [h] at localCheck
      simp [h, localCheck, pure, Except.pure] at win
    · simp [h, pure, Except.pure] at win
      exact win
  have maps : st.payloadTimelinessVote[r]? = some xs ∨
      st.payloadDataAvailabilityVote[r]? = some xs := by
    cases blobs
    · exact .inl found
    · exact .inr found
  have held : ∃ block, st.blocks[r]? = some block ∧ .glamsterdam ≤ block.fork := by
    rcases maps with ht | ha
    · exact reach.reachable.payloadTimelinessVote_fork ht
    · exact reach.reachable.payloadDataAvailabilityVote_fork ha
  obtain ⟨block, known, -⟩ := held
  obtain ⟨_, rfl⟩ := reach.block_of_fork known
  obtain ⟨s, state, -⟩ := reach.blockStatesFromParents known
  have size := reach.votesSized gloas r xs maps
  obtain ⟨A, many, atSeat⟩ := countSeats (Array.length_toList.trans size)
    (yes := yes) (ptcMajority_iff.mp majority)
  refine ⟨s, A, state, many, fun i hi => ?_⟩
  rw [entry, found, Option.bind_some]
  simpa only [Array.getElem?_toList] using atSeat i hi

variable {s : BeaconState preset fork} {i : Fin (ptcSize preset fork).toNat}

private def Recorded (st : Store preset) (r : Root) (s : BeaconState preset fork)
    (blobs yes : Bool) (i : Fin (ptcSize preset fork).toNat) : Prop :=
  st.blockStates[r]? = some { fork := fork, state := s } ∧
    entry st r blobs i.val = some (some yes)

private theorem entry_record {d : PayloadAttestationData}
    {ps : List (Fin (ptcSize preset fork).toNat)} (ok : st.recordPtcVotes d ps = .ok after)
    (r : Root) (blobs : Bool) (x : Nat) :
    entry after r blobs x = if d.beaconBlockRoot = r ∧ x ∈ ps.map Fin.val then
      some (some (if blobs then d.blobDataAvailable else d.payloadPresent))
    else entry st r blobs x := by
  obtain ⟨_, _, _, _, ht, ha, ts, as, rfl⟩ := Store.recordPtcVotes_ok ok
  by_cases same : d.beaconBlockRoot = r
  · subst r
    cases blobs
    · simp [entry, votes, ht, (setPtcVotes_ok ts).2.2]
    · simp [entry, votes, ha, (setPtcVotes_ok as).2.2]
  · cases blobs <;> simp [entry, votes, getElem?_insert_root, same]

variable {view : Set (Message preset fork)}

private def Written (config : Config) (checks : SignatureChecks) (g : .glamsterdam ≤ fork)
    (r : Root) (s : BeaconState preset fork) (blobs yes : Bool)
    (i : Fin (ptcSize preset fork).toNat) (view : Set (Message preset fork))
    (st after : Store preset) : Prop :=
  ∃ c m, getPtc config s g s.slot = .ok c ∧ .payloadAttestation g m ∈ view ∧
    m.data.beaconBlockRoot = r ∧ m.data.slot = s.slot ∧
    i ∈ ptcPositions c m.validatorIndex ∧
    (if blobs then m.data.blobDataAvailable else m.data.payloadPresent) = yes ∧
    st.blockState? fork r = some s ∧ st.validatePtcMessage config checks s m i.pos = .ok () ∧
    st.onPayloadAttestationMessage config checks g m false = .ok after

private theorem wire {m : PayloadAttestationMessage fork}
    (seen : .payloadAttestation g m ∈ view)
    (ok : st.onPayloadAttestationMessage config checks g m false = .ok after)
    (post : Recorded after r s blobs yes i) :
    Recorded st r s blobs yes i ∨ Written config checks g r s blobs yes i view st after := by
  have pre := post.1
  rw [(Store.onPayloadAttestationMessage_onlyPtcVotes ok).frame.2.2] at pre
  have value := post.2
  have run := ok
  simp only [Store.onPayloadAttestationMessage, bind_ok_iff] at run
  obtain ⟨packed, read, run⟩ := run
  cases packed
  dsimp only at run
  split at run
  · cases run
    exact .inl post
  rename_i slot
  split at run
  · simp only [bind_ok_iff, mapError_ok_iff, Bool.false_eq_true, false_and, ↓reduceIte] at run
    obtain ⟨c, committee, first, -, u, checked, recorded⟩ := run
    rw [entry_record recorded] at value
    split at value
    · rename_i changed
      obtain ⟨root, member⟩ := changed
      subst r
      -- Only a write at this root identifies the handler's state with the tracked state.
      cases (Store.forkedBlockState_ok_iff.mp read).symm.trans pre
      cases u
      have same := not_ne_iff.mp slot
      rw [same] at committee
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp member
      have equal : j = i := Fin.ext eq
      exact .inr ⟨c, m, committee, seen, rfl, same, equal ▸ hj,
        Option.some.inj (Option.some.inj value), Store.blockState?_eq_some_iff.mpr pre, checked, ok⟩
    · exact .inl ⟨pre, value⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at run

private theorem rewindTick {ms : UInt64} (ok : st.onTick config ms = .ok after)
    (post : Recorded after r s blobs yes i) : Recorded st r s blobs yes i := by
  have back {x y : Store preset} {time : UInt64} (tick : x.onTickPerSlot config time = .ok y) :
      Recorded y r s blobs yes i → Recorded x r s blobs yes i := by
    simp only [Store.onTickPerSlot, bind_ok_iff] at tick
    obtain ⟨_, -, _, -, tick⟩ := tick
    split at tick <;>
      · obtain ⟨_, -, tick⟩ := tick
        split at tick
        · cases tick
          rw [Store.updateCheckpoints_eq]
          exact id
        · cases tick
          exact id
  obtain ⟨_, _, -, steps, last⟩ := Store.onTick_ok ok
  exact Store.tickToSlot_preserves (P := fun x => Recorded x r s blobs yes i →
    Recorded st r s blobs yes i) (fun ih h v => ih (back h v)) id steps (back last post)

private theorem rewindAttestation {att : Attestation preset fork} {src : AttestationSource fork}
    (ok : st.onAttestation config checks att src = .ok after)
    (post : Recorded after r s blobs yes i) : Recorded st r s blobs yes i := by
  obtain ⟨_, -, _, -, -, cache, -, -, -, -, -, rfl⟩ := Store.onAttestation_steps ok
  simp only [Store.storeTargetCheckpointState] at cache
  split at cache
  · cases cache
    exact post
  · obtain ⟨_, -, cached⟩ := bind_ok_iff.mp cache
    cases cached
    exact post

private theorem rewindBlock (pq : .pq ≤ fork) (gloas : .glamsterdam ≤ fork)
    {signed : SignedBeaconBlock preset fork}
    (ok : st.onBlock config checks sources signed = .ok after)
    (post : Recorded after r s blobs yes i) : Recorded st r s blobs yes i := by
  rcases Store.onBlock_cases ok with rfl | ⟨q, -, -, added, ⟨run⟩⟩
  · exact post
  obtain ⟨ht, ha⟩ := Store.addBlock_votes_of_pq pq added gloas
  have update : votes after blobs = (votes st blobs).insert q
      (Array.replicate (ptcSize preset fork).toNat none) := by
    cases blobs
    · exact ht
    · exact ha
  obtain ⟨state, val⟩ := post
  rw [entry, update, getElem?_insert_root] at val
  split at val
  · simp [i.isLt] at val
  · rename_i other
    rw [run.blockStates, getElem?_insert_root, ite_eq_right other] at state
    exact ⟨state, val⟩

private theorem rewind {time : Nat} (pq : .pq ≤ fork)
    (move : Handles config checks sources time view st after)
    (post : Recorded after r s blobs yes i) :
    Recorded st r s blobs yes i ∨ Written config checks g r s blobs yes i view st after := by
  cases move with
  | tick _ _ ok => exact .inl (rewindTick ok post)
  | block _ ok => exact .inl (rewindBlock pq g ok post)
  | blockAttestation _ _ _ _ ok | attestation _ ok => exact .inl (rewindAttestation ok post)
  | blockAttesterSlashing _ _ _ _ ok | attesterSlashing _ ok =>
    rw [(Store.onAttesterSlashing_eq_ok_iff.mp ok).2.2] at post
    exact .inl post
  | payloadAttestation mem ok => exact wire mem ok post
  | envelope _ ok =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes ok
    exact .inl post

variable {ν κ : Type} [DecidableEq ν] {signed : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset → Message preset fork → Prop}
  {J : Set ν} {e : Execution (forkChoice config checks sources signed sends) J}
  {anchor : Store preset} {v : ν}

private theorem origin (pq : .pq ≤ fork)
    -- The anchor store has no recorded votes.
    (anchored : getForkchoiceStore config a b = .ok anchor)
    -- This is the starting store of the chosen validator.
    (start : e.start v = anchor) {t : Nat}
    -- Its store records this vote after the first `t` events.
    (post : Recorded ((e.world t).state v) r s blobs yes i) :
    -- A wire message in an earlier view wrote the vote.
    ∃ j, j < t ∧ Written config checks g r s blobs yes i ((e.world j).view v)
      ((e.world j).state v) ((e.world (j + 1)).state v) := by
  induction t with
  | zero =>
    have val := post.2
    change entry (e.start v) r blobs i.val = _ at val
    obtain ⟨_, -, -, -, -, -, ht, ha⟩ := getForkchoiceStore_fields anchored
    rw [start, entry, votes, ht, ha, ite_eq_left g] at val
    simp only [ite_self, getElem?_insert_root, Std.TreeMap.getElem?_emptyc] at val
    split at val
    · simp [i.isLt] at val
    · cases val
  | succ t ih =>
    have earlier (old : Recorded ((e.world t).state v) r s blobs yes i) :
        ∃ j, j < t + 1 ∧ Written config checks g r s blobs yes i ((e.world j).view v)
          ((e.world j).state v) ((e.world (j + 1)).state v) := by
      obtain ⟨j, lt, wrote⟩ := ih old
      exact ⟨j, Nat.lt_succ_of_lt lt, wrote⟩
    rcases e.state_succ t v with same | ⟨-, move⟩
    · exact earlier (same ▸ post)
    rcases rewind (g := g) pq move post with old | wrote
    · exact earlier old
    · exact ⟨t, Nat.lt_succ_self t, wrote⟩

end

/-- A PQ bid that skips a full head's payload can expose conflicting committee votes.

Each shared seat has two validated wire messages that disagree on the same bit. -/
theorem exists_conflicting_ptc_of_validateExecutionPayloadBid_eq_accept
    {preset : Preset} {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {a : BeaconState preset fork} {b : BeaconBlock preset fork}
    {ν κ : Type} [DecidableEq ν] {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- The anchor determines the initial store.
    {anchor : Store preset} (anchored : getForkchoiceStore config a b = .ok anchor)
    -- Both peers start from that store.
    {u w : ν} (su : e.start u = anchor) (sw : e.start w = anchor)
    -- From PQ, blocks do not write committee votes.
    {g : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {n k : Nat} {r : Root}
    {block : BeaconBlock preset fork} {bid : SignedExecutionPayloadBid preset fork}
    {seen : Seen} {nowMs : UInt64} :
    -- Compare the two stores at possibly different events.
    let world := e.world
    let left := (world n).state u
    let right := (world k).state w
    let N := (ptcSize preset fork).toNat
    -- The stores agree on the blocks they both hold.
    (∀ (q : Root) x y, left.blocks[q]? = some x → right.blocks[q]? = some y → x = y) →
    -- The first store finds the payload timely.
    left.payloadTimeliness r true = .ok true →
    -- It also finds the blob data available.
    left.payloadDataAvailability r true = .ok true →
    -- The second store selects the full head.
    right.getHead config fork = .ok { root := r, payloadStatus := .full } →
    -- Its head block is known.
    right.blocks[r]? = some { fork := fork, value := block } →
    -- The second store accepts a bid.
    validateExecutionPayloadBid config checks seen right g bid nowMs = .ok .accept →
    -- The bid does not build on the parent of the head.
    bid.message.parentBlockRoot ≠ block.parentRoot →
    -- Nor does it extend the head payload.
    bid.message.parentBlockHash ≠ (block.body.signedExecutionPayloadBid g).message.blockHash →
    -- A common post-state fixes the committee for the disputed vote.
    ∃ (s : BeaconState preset fork) (c : PayloadTimelinessCommittee preset fork)
      (blobs : Bool) (seats : Finset (Fin N)),
      getPtc config s g s.slot = .ok c ∧ 2 * (N / 2 + 1) ≤ N + seats.card ∧
      -- The first store records yes and the second records no.
      ∀ yes : Bool,
        let v := if yes then u else w
        let endAt := if yes then n else k
        (if yes then left else right).blockState? fork r = some s ∧
        -- Each seat in the intersection has a message in the validator's earlier view.
        ∀ i ∈ seats, ∃ (j : Nat) (m : PayloadAttestationMessage fork),
          let wj := world j
          let stj := wj.state v
          j < endAt ∧ .payloadAttestation g m ∈ wj.view v ∧
          -- The message names the same block and slot.
          m.data.beaconBlockRoot = r ∧ m.data.slot = s.slot ∧
          -- Its signer occupies this seat.
          i ∈ ptcPositions c m.validatorIndex ∧
          -- Its bit on the disputed axis is the recorded vote.
          (if blobs then m.data.blobDataAvailable else m.data.payloadPresent) = yes ∧
          -- The validator already held the post-state when checking the message.
          stj.blockState? fork r = some s ∧
          -- The wire check succeeded.
          stj.validatePtcMessage config checks s m i.pos = .ok () ∧
          -- Handling that message produced the next store.
          stj.onPayloadAttestationMessage config checks g m false =
            .ok ((world (j + 1)).state v) := by
  intro world left right N agree timely available head held accepted parent hash
  obtain ⟨blobs, no⟩ := rejectedFull head held
    (isBidCompatibleWithHead_of_validateExecutionPayloadBid_eq_accept accepted) parent hash
  have pos : (if blobs then left.payloadDataAvailability r true
      else left.payloadTimeliness r true) = .ok true := by rw [available, timely, ite_self]
  have hl := e.reachable_of_start (v := u) (su ▸ Store.ReachableAt.anchor anchored) n
  have hr := e.reachable_of_start (v := w) (sw ▸ Store.ReachableAt.anchor anchored) k
  obtain ⟨s, A, ls, manyA, yesA⟩ := winners g hl (.inl rfl) pos
  obtain ⟨s2, B, rs, manyB, noB⟩ := winners g hr
    (.inr (Store.isPayloadVerified_of_getHead g head rfl)) no
  have same := e.blockStates_eq anchored su sw (n := n) (k := k) agree ls rs
  subst s2
  let seats := A ∩ B
  have bound : 2 * (N / 2 + 1) ≤ N + seats.card := by
    have union : (A ∪ B).card ≤ N := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    have total := Finset.card_union_add_card_inter A B
    dsimp only [N, seats] at union ⊢
    omega
  have history (yes : Bool) :
      let v := if yes then u else w
      let t := if yes then n else k
      (if yes then left else right).blockState? fork r = some s ∧
        ∀ i ∈ seats, ∃ j, j < t ∧ Written config checks g r s blobs yes i ((e.world j).view v)
          ((e.world j).state v) ((e.world (j + 1)).state v) := by
    cases yes
    · exact ⟨Store.blockState?_eq_some_iff.mpr rs, fun i hi =>
        origin pq anchored sw ⟨rs, noB i (Finset.mem_inter.mp hi).2⟩⟩
    · exact ⟨Store.blockState?_eq_some_iff.mpr ls, fun i hi =>
        origin pq anchored su ⟨ls, yesA i (Finset.mem_inter.mp hi).1⟩⟩
  -- Two strict majorities intersect even without a separate assumption on the committee size.
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < seats.card by omega)
  obtain ⟨_, -, c, _, committee, -⟩ := (history true).2 i hi
  refine ⟨s, c, blobs, seats, committee, bound, fun yes => ⟨(history yes).1, ?_⟩⟩
  intro seat member
  obtain ⟨j, lt, c2, m, read, evidence⟩ := (history yes).2 seat member
  cases committee.symm.trans read
  exact ⟨j, m, lt, evidence⟩


end EthLib.Consensus.Models.Network
