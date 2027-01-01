module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.PqHandlers
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import Mathlib.Data.Fintype.Fin

/-!
# Proofs: payload committee votes that stay recorded from PQ

Under partial synchrony, an up-to-date honest store records timely honest votes of the committee.

From PQ only a valid negative vote later in the slot can replace such a vote.

From PQ each recorded vote also comes from a wire message that the store validated.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

section

variable {p : Preset} {f : Fork} {c : Config} {z : SignatureChecks} {a : BlockSources p f}
  {x B : BeaconState p f} {b : BeaconBlock p f} {s t : Store p} {r : Root}
  {g : .glamsterdam ≤ f} {C : PayloadTimelinessCommittee p f}
  {l : ℕ} {V : Set (Message p f)} {m : PayloadAttestationMessage f}

/-- Select blob availability when the flag is true and payload presence otherwise. -/
private def bitOf (da : Bool) : PayloadAttestationData → Bool :=
  if da then PayloadAttestationData.blobDataAvailable else PayloadAttestationData.payloadPresent

/-- Distinguish a missing entry from a seat with no vote. -/
private def readSeat (da : Bool) (s : Store p) (r : Root) (i : ℕ) : Option (Option Bool) :=
  (if da then s.payloadDataAvailabilityVote[r]? else s.payloadTimelinessVote[r]?).bind
    fun v => v[i]?

private theorem known_of_state (reach : Store.ReachableAt c x b s)
    (hs : s.blockStates[r]? = some ⟨f, B⟩) : s.blocks.contains r := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact reach.known_of_blockState hs

private theorem readSeat_of_upToDate (da : Bool) (reach : Store.ReachableAt c x b s)
    (ready : UpToDate c z a l V s) (hs : s.blockStates[r]? = some ⟨f, B⟩)
    (seats : getPtc c B g B.slot = .ok C) (i : Fin (ptcSize p f).toNat)
    (member : m.validatorIndex = C.get i) (root : m.data.beaconBlockRoot = r)
    (slot : m.data.slot = B.slot) (valid : s.validatePtcMessage c z B m i.pos = .ok ())
    (seen : Message.payloadAttestation g m ∈ V) :
    readSeat da s r i.val = some (some (bitOf da m.data)) := by
  subst r
  have mem : i ∈ ptcPositions C m.validatorIndex := mem_ptcPositions.mpr member.symm
  -- The handler checks the first position, but its bound only says the committee is nonempty.
  have ok : ∃ t, s.onPayloadAttestationMessage c z g m false = .ok t := by
    obtain ⟨t, recorded⟩ := reach.recordPtcVotes_exists_ok g m.data (known_of_state reach hs)
      (ptcPositions C m.validatorIndex)
    cases ps : ptcPositions C m.validatorIndex with
    | nil => simp [ps] at mem
    | cons first tail =>
      rw [ps] at recorded
      refine ⟨t, ?_⟩
      simp [Store.onPayloadAttestationMessage, Store.forkedBlockState_ok_iff.mpr hs, slot, g,
        seats, ps, valid, recorded, bind, Except.bind, Except.mapError, pure, Except.pure]
  obtain ⟨t, accepted⟩ := ok
  -- A successful move on a visible message must leave this store unchanged.
  have fixed := ready.2 t (.payloadAttestation seen accepted)
  subst t
  obtain ⟨D, tv, av, hD, _, ht, ha, set⟩ := Store.onPayloadAttestationMessage_votes hs slot accepted
  rw [slot, seats] at hD
  cases hD
  obtain ⟨tt, aa⟩ := set i mem
  cases da <;> simp [readSeat, bitOf, ht, ha, tt, aa]

-- A tick, an attestation and an attester slashing leave both vote maps as they are.
private theorem readSeat_onTick {time : UInt64} (da : Bool) (r : Root) (i : ℕ)
    (tick : s.onTick c time = .ok t) : readSeat da t r i = readSeat da s r i := by
  -- A tick can cross several slots, with a checkpoint update at each epoch boundary.
  have part {u v : Store p} {ms : UInt64} (step : u.onTickPerSlot c ms = .ok v) :
      readSeat da v r i = readSeat da u r i := by
    unfold Store.onTickPerSlot at step
    simp only [bind_ok_iff] at step
    obtain ⟨_, _, _, _, step⟩ := step
    split at step <;>
      · obtain ⟨_, _, step⟩ := step
        split at step <;>
          · simp only [pure, Except.pure, Except.ok.injEq] at step
            subst v
            simp [Store.updateCheckpoints_eq, readSeat]
  obtain ⟨_, _, _, caught, step⟩ := Store.onTick_ok tick
  rw [part step]
  exact Store.tickToSlot_preserves (P := fun v => readSeat da v r i = readSeat da s r i)
    (fun h step => (part step).trans h) rfl caught

private theorem readSeat_onAttestation (da : Bool) (r : Root) (i : ℕ)
    {att : Attestation p f} {src : AttestationSource f}
    (ok : s.onAttestation c z att src = .ok t) : readSeat da t r i = readSeat da s r i := by
  obtain ⟨stored, _, _, _, _, store, _, _, _, _, _, rfl⟩ := Store.onAttestation_steps ok
  unfold Store.storeTargetCheckpointState at store
  split at store
  · cases store
    rfl
  · obtain ⟨_, _, h⟩ := bind_ok_iff.mp store
    cases h
    rfl

private theorem readSeat_onSlashing (da : Bool) (r : Root) (i : ℕ) {slash : AttesterSlashing p f}
    (ok : s.onAttesterSlashing c z slash = .ok t) : readSeat da t r i = readSeat da s r i := by
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp ok
  cases h
  rfl

private theorem readSeat_record_cases (da : Bool) (i : Fin (ptcSize p f).toNat)
    (ok : s.recordPtcVotes m.data (ptcPositions C m.validatorIndex) = .ok t) :
    readSeat da t m.data.beaconBlockRoot i.val = readSeat da s m.data.beaconBlockRoot i.val ∨
      m.validatorIndex = C.get i ∧
        readSeat da t m.data.beaconBlockRoot i.val = some (some (bitOf da m.data)) := by
  obtain ⟨_, _, _, _, ht, ha, st, sa, rfl⟩ := Store.recordPtcVotes_ok ok
  have tt := (setPtcVotes_ok st).2.2 i.val
  have aa := (setPtcVotes_ok sa).2.2 i.val
  -- Membership in the update list identifies the validator, not a unique seat for it.
  by_cases h : i.val ∈ (ptcPositions C m.validatorIndex).map Fin.val
  · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
    cases Fin.ext eq
    refine .inr ⟨(mem_ptcPositions.mp hj).symm, ?_⟩
    cases da <;> simp [readSeat, bitOf, tt, aa, h]
  · left
    cases da <;> simp [readSeat, ht, ha, tt, aa, h]

private theorem readSeat_wire_cases (da : Bool) (hs : s.blockStates[r]? = some ⟨f, B⟩)
    (i : Fin (ptcSize p f).toNat) (ok : s.onPayloadAttestationMessage c z g m false = .ok t) :
    readSeat da t r i.val = readSeat da s r i.val ∨
      ∃ C : PayloadTimelinessCommittee p f, getPtc c B g B.slot = .ok C ∧
        m.validatorIndex = C.get i ∧ m.data.beaconBlockRoot = r ∧ m.data.slot = B.slot ∧
        s.validatePtcMessage c z B m i.pos = .ok () ∧
        readSeat da t r i.val = some (some (bitOf da m.data)) := by
  unfold Store.onPayloadAttestationMessage at ok
  obtain ⟨⟨sf, st⟩, found, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  -- A vote for a different slot can succeed without writing anything.
  split at ok
  · cases ok
    exact .inl rfl
  rename_i same
  have slot := Decidable.of_not_not same
  split at ok
  · simp only [bind_ok_iff, mapError_ok_iff, Bool.false_eq_true, false_and, ↓reduceIte] at ok
    obtain ⟨D, hD, first, _, ⟨⟩, valid, recorded⟩ := ok
    by_cases root : m.data.beaconBlockRoot = r
    · subst r
      -- At this root the handler reads the same state and hence the same committee.
      cases (Store.forkedBlockState_ok_iff.mp found).symm.trans hs
      rw [slot] at hD
      rcases readSeat_record_cases da i recorded with keep | ⟨mem, wrote⟩
      · exact .inl keep
      · exact .inr ⟨D, hD, mem, rfl, slot, valid, wrote⟩
    · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Store.recordPtcVotes_ok recorded
      left
      simp [readSeat, getElem?_insert_root, root]
  · simp [throw, throwThe, MonadExceptOf.throw] at ok

private theorem state_and_seats_of_handles (pq : .pq ≤ f) (da : Bool)
    -- The store knows the block and holds its state.
    (known : s.blocks.contains r) (hs : s.blockStates[r]? = some ⟨f, B⟩)
    -- That state determines the committee for its slot.
    (seats : getPtc c B g B.slot = .ok C)
    -- The receiver makes one move with its view.
    (step : Handles c z a l V s t) :
    -- The block state survives the move.
    t.blockStates[r]? = some ⟨f, B⟩ ∧
      -- Each seat keeps its value or takes the bit of a matching vote.
      ∀ i : Fin (ptcSize p f).toNat, readSeat da t r i.val = readSeat da s r i.val ∨
        -- The vote is visible and names the member at this position.
        ∃ m, Message.payloadAttestation g m ∈ V ∧ m.validatorIndex = C.get i ∧
          -- It names this block and slot.
          m.data.beaconBlockRoot = r ∧ m.data.slot = B.slot ∧
          -- It passed validation before the move.
          s.validatePtcMessage c z B m i.pos = .ok () ∧
          -- The seat holds its bit after the move.
          readSeat da t r i.val = some (some (bitOf da m.data)) := by
  cases step with
  | tick _ _ tick =>
    refine ⟨?_, fun i => .inl (readSeat_onTick da r i.val tick)⟩
    rw [(Store.onTick_frame tick).2.2.2, hs]
  | block _ ok =>
    -- A block can only add a fresh root, and from PQ it carries no payload votes.
    constructor
    · rcases Store.onBlock_cases ok with rfl | ⟨root, _, fresh, _, ⟨run⟩⟩
      · exact hs
      · have ne : root ≠ r := fun eq => fresh (eq ▸ known)
        rw [run.blockStates, getElem?_insert_root, ite_eq_right ne, hs]
    · obtain ⟨ht, ha⟩ := Store.onBlock_votes_of_pq pq ok known g
      exact fun i => .inl (by simp only [readSeat, ht, ha])
  | blockAttestation _ _ _ _ ok | attestation _ ok =>
    refine ⟨?_, fun i => .inl (readSeat_onAttestation da r i.val ok)⟩
    rw [(Store.onAttestation_frame ok).2.2.1, hs]
  | blockAttesterSlashing _ _ _ _ ok | attesterSlashing _ ok =>
    refine ⟨?_, fun i => .inl (readSeat_onSlashing da r i.val ok)⟩
    rw [(Store.onAttesterSlashing_frame ok).2.2.1, hs]
  | payloadAttestation seen ok =>
    constructor
    · rw [(Store.onPayloadAttestationMessage_onlyPtcVotes ok).frame.2.2, hs]
    · intro i
      rcases readSeat_wire_cases da hs i ok with same | ⟨D, hD, wrote⟩
      · exact .inl same
      · cases seats.symm.trans hD
        exact .inr ⟨_, seen, wrote⟩
  | envelope _ ok =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes ok
    exact ⟨hs, fun _ => .inl rfl⟩

private theorem readSeat_before_handles (pq : .pq ≤ f) (da : Bool) (i : Fin (ptcSize p f).toNat)
    {yes : Bool}
    -- The receiver makes one move with its view.
    (step : Handles c z a l V s t)
    -- After the move, the store holds the block state and a vote at this seat.
    (hs : t.blockStates[r]? = some ⟨f, B⟩) (recorded : readSeat da t r i.val = some (some yes)) :
    -- The store held the block state before the move.
    s.blockStates[r]? = some ⟨f, B⟩ ∧ (readSeat da s r i.val = some (some yes) ∨
      -- Or the move handled a visible vote of the member at this seat, for this block and slot.
      ∃ C m, getPtc c B g B.slot = .ok C ∧ Message.payloadAttestation g m ∈ V ∧
        m.validatorIndex = C.get i ∧ m.data.beaconBlockRoot = r ∧ m.data.slot = B.slot ∧
        -- Its bit is the recorded vote, and it passed validation before the move.
        bitOf da m.data = yes ∧ s.validatePtcMessage c z B m i.pos = .ok () ∧
        s.onPayloadAttestationMessage c z g m false = .ok t) := by
  cases step with
  | tick _ _ tick =>
    exact ⟨(Store.onTick_frame tick).2.2.2 ▸ hs, .inl (readSeat_onTick da r i.val tick ▸ recorded)⟩
  | block _ ok =>
    rcases Store.onBlock_cases ok with rfl | ⟨q, -, -, added, ⟨run⟩⟩
    · exact ⟨hs, .inl recorded⟩
    -- From PQ a fresh block starts with no vote at any seat.
    obtain ⟨ht, ha⟩ := Store.addBlock_votes_of_pq pq added g
    by_cases fresh : q = r
    · subst q
      cases da <;> simp [readSeat, ht, ha, i.isLt] at recorded
    · rw [run.blockStates, getElem?_insert_root, ite_eq_right fresh] at hs
      refine ⟨hs, .inl ?_⟩
      cases da <;> simpa [readSeat, ht, ha, getElem?_insert_root, fresh] using recorded
  | blockAttestation _ _ _ _ ok | attestation _ ok =>
    exact ⟨(Store.onAttestation_frame ok).2.2.1 ▸ hs,
      .inl (readSeat_onAttestation da r i.val ok ▸ recorded)⟩
  | blockAttesterSlashing _ _ _ _ ok | attesterSlashing _ ok =>
    exact ⟨(Store.onAttesterSlashing_frame ok).2.2.1 ▸ hs,
      .inl (readSeat_onSlashing da r i.val ok ▸ recorded)⟩
  | payloadAttestation seen ok =>
    have before := (Store.onPayloadAttestationMessage_onlyPtcVotes ok).frame.2.2 ▸ hs
    refine ⟨before, ?_⟩
    rcases readSeat_wire_cases da before i ok with same | ⟨C, hC, member, root, slot, valid, wrote⟩
    · exact .inl (same ▸ recorded)
    · exact .inr ⟨C, _, hC, seen, member, root, slot,
        Option.some.inj (Option.some.inj (wrote.symm.trans recorded)), valid, ok⟩
  | envelope _ ok =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes ok
    exact ⟨hs, .inl recorded⟩

private theorem card_le_countP {N : ℕ} {v : Array (Option Bool)} {X : Finset (Fin N)}
    (size : v.size = N) (held : ∀ i ∈ X, v[i.val]? = some (some true)) :
    X.card ≤ v.toList.countP (· == some true) := by
  have len : v.toList.length = N := Array.length_toList.trans size
  subst N
  -- Count indices rather than distinct validators or distinct messages.
  rw [← List.ofFn_get v.toList, List.countP_ofFn]
  apply Finset.card_le_card
  intro i hi
  have h : v.toList[i.val]? = some (some true) := Array.getElem?_toList.trans (held i hi)
  rw [List.getElem?_eq_getElem i.isLt, Option.some.injEq] at h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (v.toList[i.val] == some true) = true
  rw [h]
  rfl

private theorem exists_votes_of_seats (da : Bool) (g : .glamsterdam ≤ f)
    -- A reachable store holds the block state.
    (reach : Store.ReachableAt c x b s) (hs : s.blockStates[r]? = some ⟨f, B⟩)
    (Y : Finset (Fin (ptcSize p f).toNat))
    -- Each selected position holds a positive vote.
    (retained : ∀ i ∈ Y, readSeat da s r i.val = some (some true)) :
    -- The selected map contains a vote array for the root.
    ∃ v : Array (Option Bool),
      (if da then s.payloadDataAvailabilityVote else s.payloadTimelinessVote).get? r = some v ∧
      -- The array has one entry per seat.
      v.size = (ptcSize p f).toNat ∧
      -- Its positive entries include all selected positions.
      (∀ i ∈ Y, v[i.val]? = some (some true)) ∧
      -- Each such entry contributes to the tally.
      Y.card ≤ v.toList.countP (· == some true) := by
  -- Reachability supplies the array even if no positions remain.
  have known := known_of_state reach hs
  cases da
  · obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp (reach.payloadTimelinessVote_isSome known g)
    have size := reach.votesSized g _ _ (.inl h)
    have values : ∀ i ∈ Y, v[i.val]? = some (some true) := by simpa [readSeat, h] using retained
    exact ⟨v, h, size, values, card_le_countP size values⟩
  · obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp (reach.payloadDataAvailabilityVote_isSome known g)
    have size := reach.votesSized g _ _ (.inr h)
    have values : ∀ i ∈ Y, v[i.val]? = some (some true) := by simpa [readSeat, h] using retained
    exact ⟨v, h, size, values, card_le_countP size values⟩

end

/-- From PQ, an up-to-date store under partial synchrony keeps honest payload committee votes.

Each vote must be timely, and a valid negative vote later in the slot excludes its position. -/
theorem Models.Network.Execution.ptcVotes_retained_of_partiallySynchronous {p : Preset} {f : Fork}
    -- The fork is from PQ on.
    (pq : .pq ≤ f) {g : .glamsterdam ≤ f}
    {c : Config} {z : SignatureChecks} {a : BlockSources p f}
    {x : BeaconState p f} {b : BeaconBlock p f} {d : Assignment p} {τ : UInt64}
    -- The honest validators run the fork choice.
    {J : Set ValidatorIndex} (e : Execution (honestForkChoice c z a x b d τ) J)
    -- After time G the network bounds the delivery delay.
    {G Δ k n : ℕ} (sync : e.PartiallySynchronous G Δ)
    -- Read the receiver's store at n, at or after k.
    (later : k ≤ n)
    -- The honest receiver starts from a reachable store.
    {u : ValidatorIndex} (honest : u ∈ J) (start : Store.ReachableAt c x b (e.start u))
    {r : Root} {B : BeaconState p f} {C : PayloadTimelinessCommittee p f}
    -- The block state gives the payload committee for its slot.
    (seats : getPtc c B g B.slot = .ok C)
    -- Choose one bit and any set of committee positions.
    (da : Bool) (X : Finset (Fin (ptcSize p f).toNat)) :
    -- Use the same committee size and receiver throughout the execution.
    let N := (ptcSize p f).toNat
    let w := e.world
    let time := fun j => (w j).time
    let store := fun j => (w j).state u
    let s := store k
    let view := fun j => (w j).view u
    -- The two bits can have different senders and different losses.
    let bit := if da then PayloadAttestationData.blobDataAvailable
               else PayloadAttestationData.payloadPresent
    -- Test both positive and negative votes against the state and checks at k.
    let valid := fun (i : Fin N) (m : PayloadAttestationMessage f) =>
      m.validatorIndex = C.get i ∧ m.data.beaconBlockRoot = r ∧ m.data.slot = B.slot ∧
        s.validatePtcMessage c z B m i.pos = .ok ()
    -- At k every allowed move leaves the receiver's store unchanged.
    UpToDate c z a (time k) (view k) s →
    -- The store holds this state at the given root.
    s.blockState f r = .ok B →
    -- Each selected member is honest and sent a valid positive vote.
    (∀ i ∈ X, C.get i ∈ J ∧ ∃ j m, valid i m ∧ bit m.data = true ∧
      e.events j = .send (C.get i) (.payloadAttestation g m) ∧
      -- The delivery deadline has passed or falls exactly at k.
      max (time j) G + Δ ≤ time k) →
    -- A possible loss needs a matching negative absent at k but visible in the slot before n.
    --
    -- The model leaves committee votes free, so the adversary can make every position lost.
    let lost := fun i => ∃ l, k ≤ l ∧ l < n ∧
      (store l).getCurrentSlot c = .ok B.slot ∧
      ∃ m, valid i m ∧ bit m.data = false ∧ Message.payloadAttestation g m ∈ view l \ view k
    -- Exclude those positions whether or not the receiver processed the negative.
    let kept := X \ (Set.toFinite {i | lost i}).toFinset
    let last := store n
    -- The receiver holds the selected array at n.
    ∃ v : Array (Option Bool),
      (if da then last.payloadDataAvailabilityVote else last.payloadTimelinessVote).get? r =
        some v ∧
      -- It has one entry per seat.
      v.size = N ∧
      -- All remaining positions hold a positive vote.
      (∀ i ∈ kept, v[i.val]? = some (some true)) ∧
      -- The positive count is at least the number of those positions.
      kept.card ≤ v.toList.countP (· == some true) := by
  intro N w time store s view bit valid ready held sent lost kept last
  have hs := Store.blockState_ok_iff.mp held
  have mem_kept {i : Fin N} : i ∈ kept ↔ i ∈ X ∧ ¬ lost i := by
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset]
    rfl
  -- This applies to every valid message in the view at k, not just the sends in X.
  have fixed (i : Fin N) (m : PayloadAttestationMessage f) (h : valid i m)
      (seen : Message.payloadAttestation g m ∈ view k) :
      readSeat da s r i.val = some (some (bit m.data)) :=
    readSeat_of_upToDate da (e.reachable_of_start start k) ready hs seats i
      h.1 h.2.1 h.2.2.1 h.2.2.2 seen
  have base (i : Fin N) (hi : i ∈ kept) : readSeat da s r i.val = some (some true) := by
    obtain ⟨good, j, m, h, yes, event, late⟩ := sent i (mem_kept.mp hi).1
    rw [fixed i m h (e.mem_view_of_send sync event good honest late), yes]
  have inv (l : ℕ) (le : k ≤ l) (bound : l ≤ n) :
      (store l).blockStates[r]? = some ⟨f, B⟩ ∧
        ∀ i ∈ kept, readSeat da (store l) r i.val = some (some true) := by
    induction l, le using Nat.le_induction with
    | base => exact ⟨hs, base⟩
    | succ l le ih =>
      obtain ⟨found, yes⟩ := ih (Nat.le_of_succ_le bound)
      rcases e.state_succ l u with same | ⟨_, moved⟩
      · change store (l + 1) = store l at same
        rw [same]
        exact ⟨found, yes⟩
      · have known := known_of_state (e.reachable_of_start start l) found
        obtain ⟨next, steps⟩ := state_and_seats_of_handles pq da known found seats moved
        refine ⟨next, fun i hi => ?_⟩
        rcases steps i with unchanged | ⟨m, seen, member, root, slot, checked, write⟩
        · exact unchanged.trans (yes i hi)
        -- With the same block state, only the current slot check depends on the store.
        have details := (Store.validatePtcMessage_eq_ok_iff_of_pq c (store l) pq).mp checked
        -- The valid positive vote at this position puts the clock at k in the slot of the block.
        have current : s.getCurrentSlot c = .ok B.slot := by
          obtain ⟨-, -, sentVote, sentValid, -⟩ := sent i (mem_kept.mp hi).1
          rw [← sentValid.2.2.1]
          exact ((Store.validatePtcMessage_eq_ok_iff_of_pq c s pq).mp sentValid.2.2.2).1
        have h : valid i m := by
          refine ⟨member, root, slot, (Store.validatePtcMessage_eq_ok_iff_of_pq c s pq).mpr ?_⟩
          exact ⟨by rw [slot, current], details.2⟩
        change readSeat da (store (l + 1)) r i.val = some (some (bit m.data)) at write
        -- A replay agrees with the bit at k, even if its sender was not honest.
        by_cases old : Message.payloadAttestation g m ∈ view k
        · exact write.trans ((fixed i m h old).symm.trans (base i hi))
        · cases value : bit m.data with
          | true => rw [write, value]
          | false =>
            -- The view and slot before this move witness a possible loss.
            have atSlot : (store l).getCurrentSlot c = .ok B.slot := by rw [details.1, slot]
            exact ((mem_kept.mp hi).2 ⟨l, le, bound, atSlot, m, h, value, seen, old⟩).elim
  obtain ⟨found, retained⟩ := inv n later le_rfl
  exact exists_votes_of_seats da g (e.reachable_of_start start n) found kept retained

/-- From PQ, each vote that a store records at a committee seat came from a wire message.

It names the member at that seat as its validator, and the block and its slot.

The store validated and handled it on an earlier move. -/
theorem Models.Network.Execution.exists_ptcMessage_of_recorded {p : Preset} {f : Fork}
    -- The fork is from PQ on.
    (pq : .pq ≤ f) {g : .glamsterdam ≤ f}
    {c : Config} {z : SignatureChecks} {a : BlockSources p f}
    {x : BeaconState p f} {b : BeaconBlock p f}
    {ν κ : Type} [DecidableEq ν] {signed : Message p f → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message p f) → Store p → Message p f → Prop}
    {J : Set ν} (e : Execution (forkChoice c z a signed sends) J) {u : ν}
    -- The validator starts from the anchor's store.
    (anchored : getForkchoiceStore c x b = .ok (e.start u)) {n : ℕ}
    {r : Root} {B : BeaconState p f}
    -- After `n` events its store holds the block state at the root.
    (hs : ((e.world n).state u).blockStates[r]? = some ⟨f, B⟩)
    -- Choose one bit and one seat.
    (da : Bool) (i : Fin (ptcSize p f).toNat) {yes : Bool} :
    -- Name the store and the view of the validator after each event.
    let store := fun j => (e.world j).state u
    let view := fun j => (e.world j).view u
    -- The store records the vote `yes` at this seat.
    (if da then (store n).payloadDataAvailabilityVote[r]?
      else (store n).payloadTimelinessVote[r]?).bind (·[i.val]?) = some (some yes) →
    -- An earlier move handled a vote in the view that names this block and slot.
    ∃ j < n, ∃ C m, getPtc c B g B.slot = .ok C ∧ Message.payloadAttestation g m ∈ view j ∧
      m.data.beaconBlockRoot = r ∧ m.data.slot = B.slot ∧
      -- It names the member at this seat as its validator.
      m.validatorIndex = C.get i ∧
      -- Its bit is the recorded vote.
      (if da then m.data.blobDataAvailable else m.data.payloadPresent) = yes ∧
      -- The store held the block state and validated the vote before the move.
      (store j).blockStates[r]? = some ⟨f, B⟩ ∧
      (store j).validatePtcMessage c z B m i.pos = .ok () ∧
      -- Handling the vote gave the next store.
      (store j).onPayloadAttestationMessage c z g m false = .ok (store (j + 1)) := by
  intro store view recorded
  change (store n).blockStates[r]? = _ at hs
  change readSeat da (store n) r i.val = some (some yes) at recorded
  induction n with
  | zero =>
    -- The anchor's store has only empty seats.
    obtain ⟨_, -, -, -, -, -, ht, ha⟩ := getForkchoiceStore_fields anchored
    have start : store 0 = e.start u := rfl
    rw [start, readSeat, ht, ha, ite_eq_left g] at recorded
    cases da <;> simp [getElem?_insert_root] at recorded <;>
      split at recorded <;> simp_all
  | succ n ih =>
    rcases e.state_succ n u with same | ⟨-, move⟩
    · change store (n + 1) = store n at same
      rw [same] at hs recorded
      obtain ⟨j, lt, rest⟩ := ih hs recorded
      exact ⟨j, Nat.lt_succ_of_lt lt, rest⟩
    rcases readSeat_before_handles (g := g) pq da i move hs recorded with ⟨before, old | wrote⟩
    · obtain ⟨j, lt, rest⟩ := ih before old
      exact ⟨j, Nat.lt_succ_of_lt lt, rest⟩
    · obtain ⟨C, m, hC, seen, member, root, slot, bit, valid, ok⟩ := wrote
      exact ⟨n, Nat.lt_succ_self n, C, m, hC, seen, root, slot, member,
        by cases da <;> exact bit, before, valid, ok⟩

end EthLib.Consensus
