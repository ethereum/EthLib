module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsPq

/-!
# Proofs: queued builder withdrawals match distinct bids through PQ

Along any chain that starts before Gloas, queued builder withdrawals match distinct earlier bids.

[EIP-7732] adds the bids and their payments, and [EIP-8530] queues them at the upgrade to PQ.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {fork next : Fork} {config : Config} {checks : SignatureChecks}

/-- The facts on the payments that each step keeps from Gloas on, the upgrade to PQ included.

They leave out that the balance of a builder covers its debt. -/
private structure Kept (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) : Prop where
  fresh : ParentPaymentFresh state gloas
  later : LaterPaymentsEmpty state gloas
  funded : WeightedPaymentsFunded state gloas
  genesis : GenesisFirstHalfEmpty state gloas
  bidAt : ValuedBidAtLatestBlock state gloas

/-- A step, possibly into a later fork, that queues the withdrawals of open payments.

`queue` is the queue once the step has queued them, before a block pays out a part of it.

`new` says which payments the step may open. -/
private structure Moves (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (after : BeaconState preset next) (gloas' : .glamsterdam ≤ next) (released : List Slot)
    (queue : List BuilderPendingWithdrawal) (new : Slot → Prop) : Prop where
  nodup : released.Nodup
  queued : queue = (state.builderPendingWithdrawals gloas).data.toList ++
    released.map (openWithdrawal state gloas)
  opened : ∀ slot ∈ released, PaymentOpen state gloas slot
  closes : ∀ slot ∈ released, ¬ PaymentOpen after gloas' slot
  past : ∀ slot ∈ released, slot < after.slot
  kept : ∀ slot, PaymentOpen after gloas' slot → new slot ∨
    (PaymentOpen state gloas slot ∧
      openWithdrawal after gloas' slot = openWithdrawal state gloas slot)
  forward : state.slot ≤ after.slot

/-- In the first slot of an epoch, the second half of the window is empty. -/
private def Shifted (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) : Prop :=
  state.slot % preset.SLOTS_PER_EPOCH = 0 →
    ∀ position, preset.SLOTS_PER_EPOCH.toNat ≤ position → paymentAt state gloas position = .empty

/-- A step that keeps the builder fields keeps the facts on the payments. -/
private theorem Kept.of_frame {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    (frame : BuilderFrame state after) (holds : Kept state gloas) : Kept after gloas := by
  refine ⟨holds.fresh.of_frame frame, fun k past => ?_, holds.funded.of_frame frame,
    holds.genesis.of_frame frame, holds.bidAt.of_fields frame.headerSlot frame.bid⟩
  rw [frame.paymentAt gloas]
  exact holds.later k fun parent found =>
    past parent (parentPaymentPosition_congr frame.slot frame.headerSlot ▸ found)

/-- The epoch step of the payments keeps the parent payment fresh and the later ones empty. -/
private theorem shift_parent {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    -- Slots per epoch is positive and twice it fits in 64 bits.
    (bounds : 1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The parent payment is fresh before the epoch step.
    (fresh : ParentPaymentFresh state gloas)
    -- Slots after the parent slot hold empty payments before the step.
    (later : LaterPaymentsEmpty state gloas)
    -- The state advances by one epoch.
    (epoch : after.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1)
    -- The latest block header slot stays unchanged.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- The latest execution payload bid stays unchanged.
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    -- The first half of the window shifts from the second half.
    (early : ∀ k < preset.SLOTS_PER_EPOCH.toNat,
      paymentAt after gloas k = paymentAt state gloas (k + preset.SLOTS_PER_EPOCH.toNat))
    -- The second half of the window is cleared.
    (late : ∀ k, preset.SLOTS_PER_EPOCH.toNat ≤ k → paymentAt after gloas k = .empty) :
    -- Both payment freshness and later emptiness hold after the shift.
    ParentPaymentFresh after gloas ∧ LaterPaymentsEmpty after gloas := by
  have before := slotPaymentPosition_map_toNat bounds state state.latestBlockHeader.slot
  have behind := slotPaymentPosition_map_toNat bounds after state.latestBlockHeader.slot
  have low := Nat.mod_lt state.latestBlockHeader.slot.toNat bounds.1
  rw [epoch, Nat.add_sub_cancel] at behind
  generalize state.latestBlockHeader.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = parent
    at before behind
  generalize state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = current at before behind
  unfold ParentPaymentFresh LaterPaymentsEmpty at *
  unfold parentPaymentPosition at *
  rw [header, latestBidWithdrawal_congr bid]
  constructor
  · intro p found
    rw [found, Option.map_some] at behind
    by_cases inLate : preset.SLOTS_PER_EPOCH.toNat ≤ p.toNat
    · rw [late _ inLate]
      exact ⟨rfl, .inl rfl⟩
    · split at behind
      · simp only [Option.some.injEq] at behind
        omega
      · split at behind
        · rename_i atEpoch
          rw [ite_eq_left (by omega)] at before
          obtain ⟨q, atQ, value⟩ := Option.map_eq_some_iff.mp before
          rw [early _ (by omega), show p.toNat + preset.SLOTS_PER_EPOCH.toNat = q.toNat by
            simp only [Option.some.injEq] at behind; omega]
          exact fresh q atQ
        · cases behind
  · intro k past
    by_cases inLate : preset.SLOTS_PER_EPOCH.toNat ≤ k
    · exact late _ inLate
    · rw [early _ (by omega)]
      refine later _ fun q atQ => ?_
      rw [atQ, Option.map_some] at before
      split at before
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at behind
        obtain ⟨p, atP, value⟩ := Option.map_eq_some_iff.mp behind
        have := past p atP
        simp only [Option.some.injEq] at before
        omega
      · split at before
        · simp only [Option.some.injEq] at before
          omega
        · cases before

/-- One slot keeps the facts and opens no payment.

At the end of an epoch it releases the payments that reached the quorum. -/
private theorem advanceSlot_moves (positive : preset.PaymentQuorumPositive)
    {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (holds : Kept state gloas)
    (computed : advanceSlot config checks state = .ok after) :
    Kept after gloas ∧ Shifted after gloas ∧ state.slot < after.slot ∧
      ∃ released, Moves state gloas after gloas released
        (after.builderPendingWithdrawals gloas).data.toList fun _ => False := by
  have bounds := positive.slotsPerEpoch_bounds
  have funded := holds.funded.advanceSlot computed
  have genesis := holds.genesis.advanceSlot computed
  have bidAt := holds.bidAt.advanceSlot computed
  obtain ⟨released, release, closes, -, -⟩ :=
    advanceSlot_release positive holds.fresh holds.funded holds.genesis computed
  obtain ⟨sum, parts, shifted, opens⟩ : after.slot.toNat = state.slot.toNat + 1 ∧
      (ParentPaymentFresh after gloas ∧ LaterPaymentsEmpty after gloas) ∧ Shifted after gloas ∧
      ∀ slot, PaymentInWindow after gloas slot → PaymentInWindow state gloas slot := by
    obtain ⟨next, cached, sum, -, frame, ⟨inside, rfl⟩ |
      ⟨boundary, pending, paid, -, before, paidOk, tail⟩⟩ :=
      advanceSlot_builderSplit (gloas := gloas) computed
    · have same := nextSlot_epoch_of_inside sum inside
      have positions := slotPaymentPosition_congr_epoch (state := state)
        (after := { cached with slot := next }) same
      have parent : parentPaymentPosition { cached with slot := next } =
          parentPaymentPosition state := by
        unfold parentPaymentPosition
        rw [← frame.headerSlot]
        exact positions _
      have read : ∀ k, paymentAt { cached with slot := next } gloas k = paymentAt state gloas k :=
        frame.paymentAt gloas
      have bid : latestBidWithdrawal { cached with slot := next } gloas =
          latestBidWithdrawal state gloas := latestBidWithdrawal_congr (congrFun frame.bid gloas)
      refine ⟨sum, ⟨fun p found => ?_, fun k past => ?_⟩, fun first => absurd first inside, ?_⟩
      · rw [read, bid]
        exact holds.fresh p (parent ▸ found)
      · rw [read]
        exact holds.later k fun p found => past p (parent ▸ found)
      · rintro slot ⟨p, found, amount⟩
        exact ⟨p, positions slot ▸ found, read _ ▸ amount⟩
    · have whole := frame.trans before
      obtain ⟨_, -, -, payments⟩ := processBuilderPendingPayments_spec paidOk
      have fields := processBuilderPendingPayments_eq paidOk
      have epoch := nextSlot_epoch_of_boundary sum boundary
      have slotEq : after.slot = next := tail.slot
      have early : ∀ k < preset.SLOTS_PER_EPOCH.toNat,
          paymentAt after gloas k = paymentAt state gloas (k + preset.SLOTS_PER_EPOCH.toNat) :=
        fun k low => (tail.paymentAt gloas k).trans
          ((paymentAt_shiftPayments_early payments low).trans (whole.paymentAt gloas _))
      have late : ∀ k, preset.SLOTS_PER_EPOCH.toNat ≤ k → paymentAt after gloas k = .empty :=
        fun k high => (tail.paymentAt gloas k).trans (paymentAt_shiftPayments_late payments high)
      refine ⟨slotEq ▸ sum, shift_parent bounds holds.fresh holds.later (slotEq ▸ epoch)
        (tail.headerSlot.trans ?_) ((congrFun tail.bid gloas).trans ?_) early late,
        fun _ => late, ?_⟩
      · rw [← whole.headerSlot, fields]
      · rw [← whole.bid, fields]
      · rintro slot ⟨p, found, amount⟩
        have behind := slotPaymentPosition_map_toNat bounds after slot
        have here := slotPaymentPosition_map_toNat bounds state slot
        have low := Nat.mod_lt slot.toNat bounds.1
        by_cases inLate : preset.SLOTS_PER_EPOCH.toNat ≤ p.toNat
        · rw [late _ inLate] at amount
          exact absurd amount (by decide)
        rw [early _ (by omega)] at amount
        rw [found, Option.map_some, slotEq, epoch, Nat.add_sub_cancel] at behind
        split at behind
        · simp only [Option.some.injEq] at behind
          omega
        split at behind
        · rw [ite_eq_left (by omega)] at here
          obtain ⟨q, atQ, value⟩ := Option.map_eq_some_iff.mp here
          simp only [Option.some.injEq] at behind
          exact ⟨q, atQ, by rwa [show q.toNat = p.toNat + preset.SLOTS_PER_EPOCH.toNat by omega]⟩
        · cases behind
  have forward : state.slot < after.slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨⟨parts.1, parts.2, funded, genesis, bidAt⟩, shifted, forward, released,
    release.nodup, release.queue, release.opened, closes,
    fun slot member => UInt64.lt_trans (release.past slot member) forward, fun slot opened => ?_,
    release.forward⟩
  -- A slot opens no payment: the late path pays the latest bid, which was open before.
  have openBefore : PaymentOpen state gloas slot := by
    rcases opened with window | ⟨atHeader, atBid, -, value⟩
    · exact .inl (opens slot window)
    · obtain ⟨_, _, _, _, frame, rest⟩ := advanceSlot_builderSplit (gloas := gloas) computed
      have fields : after.latestBlockHeader.slot = state.latestBlockHeader.slot ∧
          after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas := by
        rcases rest with ⟨-, rfl⟩ | ⟨-, _, _, -, before, paidOk, tail⟩
        · exact ⟨frame.headerSlot, congrFun frame.bid gloas⟩
        · have whole := frame.trans before
          have fields := processBuilderPendingPayments_eq paidOk
          constructor
          · rw [tail.headerSlot, ← whole.headerSlot, fields]
          · rw [tail.bid, ← whole.bid, fields]
      rw [fields.1] at atHeader
      rw [fields.2] at atBid value
      exact atHeader ▸ paymentOpen_latestBlock (atBid.trans atHeader) value
  exact .inr ⟨openBefore, release.stable slot opened openBefore⟩

/-- An upgrade that copies the slots and the latest bid, and keeps or empties each payment.

It keeps the facts on the payments, and opens no payment. -/
private theorem upgrade_keeps {state : BeaconState preset fork} {after : BeaconState preset next}
    -- The payment invariants hold before the upgrade.
    {gloas : .glamsterdam ≤ fork} {gloas' : .glamsterdam ≤ next} (holds : Kept state gloas)
    -- At an epoch boundary, the second half of the payment window is empty.
    (shifted : Shifted state gloas)
    -- The upgrade preserves the slot.
    (slot : after.slot = state.slot)
    -- The upgrade preserves the latest block header slot.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- The upgrade preserves the latest execution payload bid slot.
    (bidSlot : (after.latestExecutionPayloadBid gloas').slot =
      (state.latestExecutionPayloadBid gloas).slot)
    -- The upgrade preserves the latest bid withdrawal.
    (bidPays : latestBidWithdrawal after gloas' = latestBidWithdrawal state gloas)
    -- Each payment entry is either kept or emptied.
    (each : ∀ k, paymentAt after gloas' k = paymentAt state gloas k ∨
      paymentAt after gloas' k = .empty) :
    -- The facts hold after the upgrade, and an epoch start has an empty second half.
    Kept after gloas' ∧ Shifted after gloas' ∧
      -- Each payment open after the upgrade was open before it, with the same withdrawal.
      ∀ slot, PaymentOpen after gloas' slot → PaymentOpen state gloas slot ∧
        openWithdrawal after gloas' slot = openWithdrawal state gloas slot := by
  have value : (after.latestExecutionPayloadBid gloas').value =
      (state.latestExecutionPayloadBid gloas).value := congrArg (·.amount) bidPays
  have positions : ∀ s, slotPaymentPosition after s = slotPaymentPosition state s := fun s => by
    unfold slotPaymentPosition getPreviousEpoch getCurrentEpoch
    rw [slot]
  have parent : parentPaymentPosition after = parentPaymentPosition state := by
    unfold parentPaymentPosition
    rw [header]
    exact positions _
  have fresh : ParentPaymentFresh after gloas' := fun p found => by
    rcases each p.toNat with same | empty
    · rw [same, bidPays]
      exact holds.fresh p (parent ▸ found)
    · rw [empty]
      exact ⟨rfl, .inl rfl⟩
  refine ⟨⟨fresh, fun k past => ?_, fun k weighted => ?_, fun genesis k low => ?_, ?_⟩,
    fun first k high => ?_, fun s opened => ?_⟩
  · exact (each k).elim (·.trans (holds.later k fun p found => past p (parent ▸ found))) id
  · rcases each k with same | empty
    · rw [same] at weighted ⊢
      exact holds.funded k weighted
    · rw [empty] at weighted
      exact absurd weighted (by decide)
  · rw [getCurrentEpoch, slot] at genesis
    exact (each k).elim (·.trans (holds.genesis genesis k low)) id
  · intro paid
    rw [bidSlot, header]
    exact holds.bidAt (value ▸ paid)
  · exact (each k).elim (·.trans (shifted (slot ▸ first) k high)) id
  · by_cases atHeader : s = state.latestBlockHeader.slot
    · subst atHeader
      rw [openWithdrawal_eq_latestBidWithdrawal fresh (by rw [← header]; rfl),
        openWithdrawal_eq_latestBidWithdrawal holds.fresh rfl]
      refine ⟨?_, bidPays⟩
      rcases opened with ⟨p, found, amount⟩ | ⟨-, atBid, -, paid⟩
      · rcases each p.toNat with same | empty
        · exact .inl ⟨p, positions _ ▸ found, same ▸ amount⟩
        · rw [empty] at amount
          exact absurd amount (by decide)
      · exact paymentOpen_latestBlock (bidSlot ▸ atBid) (value ▸ paid)
    · rcases opened with ⟨p, found, amount⟩ | ⟨isHeader, -⟩
      · rcases each p.toNat with same | empty
        · rw [same] at amount
          rw [positions] at found
          exact ⟨.inl ⟨p, found, amount⟩, by
            simp only [openWithdrawal, positions, found, same, amount, ↓reduceIte]⟩
        · rw [empty] at amount
          exact absurd amount (by decide)
      · exact absurd (isHeader.trans header) atHeader

/-- The upgrade to Heze copies the payments, so it keeps the facts and opens no payment. -/
private theorem upgradeToHeze_moves {state : BeaconState preset .glamsterdam}
    {after : BeaconState preset .hegota} (holds : Kept state (by decide))
    (shifted : Shifted state (by decide)) (computed : upgradeToHeze config state = .ok after) :
    Kept after (by decide) ∧ Shifted after (by decide) ∧ after.slot = state.slot ∧
      ∃ released, Moves state (by decide) after (by decide) released
        (after.builderPendingWithdrawals (by decide)).data.toList fun _ => False := by
  obtain rfl := upgradeToHeze_ok_iff.mp computed
  obtain ⟨kept, moved, opens⟩ := upgrade_keeps (after := upgradeHezeFields config state)
    (gloas' := by decide) holds shifted rfl rfl rfl rfl fun _ => .inl rfl
  exact ⟨kept, moved, rfl, [], List.nodup_nil, by simp; rfl, nofun, nofun, nofun,
    fun slot opened => .inr (opens slot opened), UInt64.le_refl _⟩

/-- The pending payments in the order of the window. -/
private theorem payments_eq_map (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    (state.builderPendingPayments gloas).elements.toList =
      (List.range (2 * preset.SLOTS_PER_EPOCH.toNat)).map (paymentAt state gloas) := by
  apply List.ext_getElem (by simp)
  intro k inside _
  rw [Vector.length_toList] at inside
  rw [Vector.getElem_toList, List.getElem_map, List.getElem_range, paymentAt_of_lt inside]
  rfl

/-- The upgrade to PQ is a release.

It queues the payments of unregistered builders that reached the quorum, and closes them. -/
private theorem upgradeToPq_moves
    -- The preset payment quorum threshold is positive.
    (positive : preset.PaymentQuorumPositive)
    {state : BeaconState preset .hegota} {after : BeaconState preset .pq}
    -- The payment invariants hold before the upgrade.
    (holds : Kept state (by decide))
    -- At the epoch boundary, the second half of the payment window is empty.
    (shifted : Shifted state (by decide))
    -- The upgrade happens at an epoch boundary.
    (boundary : state.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The upgrade to PQ succeeds.
    (computed : upgradeToPq config state = .ok after) :
    -- The facts hold after the upgrade, at the same slot.
    Kept after (by decide) ∧ Shifted after (by decide) ∧ after.slot = state.slot ∧
      -- The upgrade queues the payments it releases and opens none.
      ∃ released, Moves state (by decide) after (by decide) released
        (after.builderPendingWithdrawals (by decide)).data.toList fun _ => False := by
  have bounds := positive.slotsPerEpoch_bounds
  have payments := upgradeToPq_builderPendingPayments computed
  obtain ⟨quorum, quorumOk, queue⟩ := upgradeToPq_builderPendingWithdrawals computed
  have least := getBuilderPaymentQuorumThreshold_pos positive quorumOk
  obtain ⟨slot, header, bidSlot, bidPays⟩ : after.slot = state.slot ∧
      after.latestBlockHeader.slot = state.latestBlockHeader.slot ∧
      (after.latestExecutionPayloadBid (by decide)).slot =
        (state.latestExecutionPayloadBid (by decide)).slot ∧
      latestBidWithdrawal after (by decide) = latestBidWithdrawal state (by decide) := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- A settled payment has an amount and the quorum, and the upgrade empties it.
  have settled : ∀ k, k < 2 * preset.SLOTS_PER_EPOCH.toNat →
      settlesAtPq state ((getBuilderPqRegistrations state).map (·.builderPubkey)) quorum
        (paymentAt state (by decide) k) = true →
      (paymentAt state (by decide) k).withdrawal.amount ≠ 0 ∧
        quorum ≤ (paymentAt state (by decide) k).weight ∧
        paymentAt after (by decide) k = .empty := by
    intro k inside settles
    have entry := payments k inside
    rw [paymentAt_of_lt inside] at settles ⊢
    rw [paymentAt_of_lt inside]
    change settlesAtPq _ _ _ (state.builderPendingPayments _).elements[k] = true at settles
    change (state.builderPendingPayments _).elements[k].withdrawal.amount ≠ 0 ∧
      quorum ≤ (state.builderPendingPayments _).elements[k].weight ∧
      (after.builderPendingPayments _).elements[k] = .empty
    simp only [settlesAtPq, Bool.and_eq_true, bne_iff_ne, ne_eq] at settles
    rcases entry with ⟨zero, -⟩ | ⟨-, builder, found, same⟩
    · exact absurd zero settles.1
    · rw [found] at settles
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at settles
      rw [settles.2.1] at same
      exact ⟨settles.1, settles.2.2, same⟩
  obtain ⟨kept, moved, opens⟩ :=
    upgrade_keeps holds shifted slot header bidSlot bidPays (paymentAt_upgradeToPq computed)
  -- The slot of the block whose payment is at a position of the first half of the window.
  let slotOf := fun k : Nat => UInt64.ofNat (state.slot.toNat - preset.SLOTS_PER_EPOCH.toNat + k)
  let chosen := (List.range (2 * preset.SLOTS_PER_EPOCH.toNat)).filter fun k =>
    settlesAtPq state ((getBuilderPqRegistrations state).map (·.builderPubkey)) quorum
      (paymentAt state (by decide) k)
  have place : ∀ k ∈ chosen, (slotOf k).toNat + preset.SLOTS_PER_EPOCH.toNat =
        state.slot.toNat + k ∧ k < preset.SLOTS_PER_EPOCH.toNat ∧
      (∃ p, slotPaymentPosition state (slotOf k) = some p ∧ p.toNat = k) ∧
      0 < (paymentAt state (by decide) k).withdrawal.amount ∧
      0 < (paymentAt state (by decide) k).weight ∧ paymentAt after (by decide) k = .empty := by
    intro k member
    obtain ⟨inside, settles⟩ := List.mem_filter.mp member
    obtain ⟨amount, weight, empty⟩ := settled k (List.mem_range.mp inside) settles
    have low : k < preset.SLOTS_PER_EPOCH.toNat := by
      by_contra high
      exact amount (by rw [shifted boundary k (by omega)]; rfl)
    have first : state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat boundary
    have split := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have later : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≠ 0 := by
      intro zero
      have genesis : getCurrentEpoch state = GENESIS_EPOCH :=
        UInt64.toNat_inj.mp ((getCurrentEpoch_toNat state).trans zero)
      exact amount (by rw [holds.genesis genesis k low]; rfl)
    obtain ⟨epoch, atEpoch⟩ := Nat.exists_eq_succ_of_ne_zero later
    have total : state.slot.toNat =
        preset.SLOTS_PER_EPOCH.toNat * epoch + preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.mul_succ, ← atEpoch]
      omega
    have small := state.slot.toNat_lt
    have value : (slotOf k).toNat = k + preset.SLOTS_PER_EPOCH.toNat * epoch := by
      simp only [slotOf, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have at' := slotPaymentPosition_map_toNat bounds state (slotOf k)
    rw [value, Nat.add_mul_div_left _ _ bounds.1, Nat.div_eq_of_lt low, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt low, atEpoch, ite_eq_right (by omega), ite_eq_left (by omega)] at at'
    obtain ⟨p, found, atK⟩ := Option.map_eq_some_iff.mp at'
    exact ⟨by omega, low, ⟨p, found, atK⟩, UInt64.pos_iff_ne_zero.mpr amount,
      UInt64.lt_of_lt_of_le least weight, empty⟩
  refine ⟨kept, moved, slot, chosen.map slotOf, ?_, ?_, ?_, ?_, ?_,
    fun s opened => .inr (opens s opened), slot ▸ UInt64.le_refl _⟩
  · refine List.Nodup.map_on (fun a inA b inB same => ?_) (List.nodup_range.filter _)
    have one := (place a inA).1
    have two := (place b inB).1
    rw [same] at one
    omega
  · rw [queue, payments_eq_map, List.filter_map, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun k member => ?_)
    obtain ⟨-, -, ⟨p, found, atK⟩, amount, -⟩ := place k member
    simp only [Function.comp_apply, openWithdrawal, found, atK, amount, ↓reduceIte]
  · intro s member
    obtain ⟨k, inK, rfl⟩ := List.mem_map.mp member
    obtain ⟨-, -, ⟨p, found, atK⟩, amount, -⟩ := place k inK
    exact .inl ⟨p, found, atK ▸ amount⟩
  · intro s member opened
    obtain ⟨k, inK, rfl⟩ := List.mem_map.mp member
    obtain ⟨-, -, ⟨p, found, atK⟩, -, weight, empty⟩ := place k inK
    have positions : slotPaymentPosition after (slotOf k) = slotPaymentPosition state (slotOf k) :=
      by unfold slotPaymentPosition getPreviousEpoch getCurrentEpoch; rw [slot]
    rcases opened with ⟨q, atQ, amount⟩ | ⟨isHeader, -⟩
    · rw [positions, found] at atQ
      cases atQ
      rw [atK, empty] at amount
      exact absurd amount (by decide)
    -- The payment of the latest block has no weight, so it does not reach the quorum.
    · rw [header] at isHeader
      rw [← atK, (holds.fresh p (by rw [parentPaymentPosition, ← isHeader]; exact found)).1]
        at weight
      exact absurd weight (by decide)
  · intro s member
    obtain ⟨k, inK, rfl⟩ := List.mem_map.mp member
    have := place k inK
    rw [slot]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- When the latest header is at the slot of the state, the parent payment is at its position. -/
private theorem parentPaymentPosition_of_header
    (bounds : 1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {state : BeaconState preset fork} (header : state.latestBlockHeader.slot = state.slot) :
    ∃ p, parentPaymentPosition state = some p ∧ p.toNat =
      preset.SLOTS_PER_EPOCH.toNat + state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
  have located := slotPaymentPosition_map_toNat bounds state state.slot
  rw [ite_eq_left rfl] at located
  unfold parentPaymentPosition
  rw [header]
  exact Option.map_eq_some_iff.mp located

/-- The facts on the parent payment after the header of a block, at a slot after the first. -/
private structure Headed (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop where
  header : state.latestBlockHeader.slot = state.slot
  started : state.slot ≠ 0
  fresh : ParentPaymentFresh state gloas
  later : LaterPaymentsEmpty state gloas

/-- A step that keeps or empties each payment, and the slots and the bid, keeps the facts. -/
private theorem Headed.of_cancel {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork}
    (holds : Headed state gloas) (slot : after.slot = state.slot)
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    (each : ∀ k, paymentAt after gloas k = paymentAt state gloas k ∨
      paymentAt after gloas k = .empty) : Headed after gloas := by
  have parent := parentPaymentPosition_congr slot header
  refine ⟨by rw [header, slot, holds.header], slot ▸ holds.started, fun p found => ?_,
    fun k past => (each k).elim
      (·.trans (holds.later k fun p found => past p (parent ▸ found))) id⟩
  rcases each p.toNat with same | empty
  · rw [same, latestBidWithdrawal_congr bid]
    exact holds.fresh p (parent ▸ found)
  · rw [empty]
    exact ⟨rfl, .inl rfl⟩

/-- A step that keeps the builder fields keeps the facts after the header. -/
private theorem Headed.of_frame {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork}
    (holds : Headed state gloas) (frame : BuilderFrame state after) : Headed after gloas :=
  holds.of_cancel frame.slot frame.headerSlot (congrFun frame.bid gloas) fun k =>
    .inl (frame.paymentAt gloas k)

/-- A slashing keeps the facts after the header. -/
private theorem Headed.slash {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex} (holds : Headed state gloas)
    (computed : slashValidator config state index whistleblower = .ok after) :
    Headed after gloas := by
  have inputs := payloadInputs_slashValidator computed
  exact holds.of_cancel inputs.slot (congrArg _ inputs.latestBlockHeader)
    (congrFun inputs.latestExecutionPayloadBid gloas) (paymentAt_slashValidator computed)

/-- Weighing a vote keeps the facts after the header, since it never weighs the block's payment. -/
private theorem Headed.recordPaymentWeight (positive : preset.PaymentQuorumPositive)
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (epoch : current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch state)
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (holds : Headed state gloas) : Headed after gloas := by
  have fields := recordPaymentWeight_eq computed
  have parent : parentPaymentPosition after = parentPaymentPosition state := by
    rw [fields]
    rfl
  have own : parentPaymentPosition state =
      some (preset.SLOTS_PER_EPOCH + state.slot % preset.SLOTS_PER_EPOCH) := by
    simp [parentPaymentPosition, slotPaymentPosition, holds.header, getCurrentEpoch]
  refine ⟨by rw [fields]; exact holds.header, by rw [fields]; exact holds.started,
    fun p found => ?_, fun k past => paymentAt_recordPaymentWeight_empty computed
      (holds.later k fun p found => past p (parent ▸ found))⟩
  rw [parent, own] at found
  cases found
  rw [paymentAt_recordPaymentWeight_other computed
      (attestationPaymentPosition_ne_of_recordPaymentWeight positive holds.started epoch computed),
    latestBidWithdrawal_congr (congrArg (·.latestExecutionPayloadBid gloas) fields)]
  exact holds.fresh _ own

/-- The operations of a block keep the payment of its bid without weight. -/
private theorem Headed.operations (positive : preset.PaymentQuorumPositive)
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot} (holds : Headed state gloas)
    (computed : processOperations config checks state body parentSlot = .ok after) :
    Headed after gloas :=
  processOperations_of_steps (gloas := gloas) (fun first second => Headed first gloas →
    Headed second gloas) (fun one two kept => two (one kept))
    (fun frame kept => kept.of_frame frame)
    (fun slashed kept => kept.slash slashed)
    (fun _ epoch weighed kept => kept.recordPaymentWeight positive epoch weighed) computed holds

/-- A block keeps the facts, and opens only the payment of its own bid.

It releases at most the payment of its parent.

It needs no bound on the registries. -/
private theorem processBlock_moves {state after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The preset payment quorum threshold is positive.
    {gloas : .glamsterdam ≤ fork} (positive : preset.PaymentQuorumPositive)
    -- The payment invariants hold before the block.
    (holds : Kept state gloas)
    -- Processing the block succeeds.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The facts hold after the block, at the same slot.
    Kept after gloas ∧ after.slot = state.slot ∧ ∃ parented headed,
      -- The payload of the parent and the header run, and the header keeps the queue.
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      headed.builderPendingWithdrawals = parented.builderPendingWithdrawals ∧
      -- The withdrawals of the block then take the entries they count from the front.
      (∀ capella : .shapella ≤ fork,
        if isParentBlockFull headed gloas then
          ∃ expected, getExpectedWithdrawals headed capella = .ok expected ∧
            (after.builderPendingWithdrawals gloas).data.toList =
              (parented.builderPendingWithdrawals gloas).data.toList.drop
                expected.processedBuilderWithdrawalsCount.toNat
        else (after.builderPendingWithdrawals gloas).data.toList =
          (parented.builderPendingWithdrawals gloas).data.toList) ∧
      -- The payload of the parent releases its payments, and only the bid of the block opens one.
      ∃ released, Moves state gloas after gloas released
        (parented.builderPendingWithdrawals gloas).data.toList fun slot =>
          slot = state.slot ∧ openWithdrawal after gloas slot = latestBidWithdrawal after gloas ∧
            0 < (after.latestExecutionPayloadBid gloas).value := by
  have bounds := positive.slotsPerEpoch_bounds
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨released, release, closed, -⟩ :=
    parentPayload_release holds.fresh holds.bidAt parentOk headedOk
  have older := latestBlockHeader_slot_lt_of_processBlockHeader parentOk headedOk
  have headedSlot : headed.slot = state.slot :=
    (payloadInputs_processBlockHeader headedOk).slot.trans
      (payloadInputs_processParentExecutionPayload parentOk).slot
  have headedHeader : headed.latestBlockHeader.slot = state.slot := by
    obtain ⟨same, -⟩ := processBlockHeader_checks headedOk
    obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
    exact same.trans (payloadInputs_processParentExecutionPayload parentOk).slot
  have inputs := payloadInputs_processWithdrawals withdrawnOk
  -- Through the header, each payment stays or is emptied, so those after the parent are empty.
  have each : ∀ k, paymentAt headed gloas k = paymentAt state gloas k ∨
      paymentAt headed gloas k = .empty := by
    have settled := paymentAt_processParentExecutionPayload parentOk
    obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
    exact settled
  have same : ∀ k, paymentAt withdrawn gloas k = paymentAt headed gloas k := fun k => by
    simp only [paymentAt, processWithdrawals_payments gloas withdrawnOk]
  have empty : ∀ k, preset.SLOTS_PER_EPOCH.toNat + state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat
      ≤ k → paymentAt withdrawn gloas k = .empty := fun k past => (same k).trans <|
    (each k).elim (·.trans (holds.later k (parentPaymentPosition_lt older past))) id
  -- The bid writes only the payment of the slot of the state, with no weight.
  obtain ⟨biddedHolds, biddedSlot, biddedQueue, biddedOther⟩ : Headed bidded gloas ∧
      bidded.slot = state.slot ∧
      bidded.builderPendingWithdrawals gloas = withdrawn.builderPendingWithdrawals gloas ∧
      ∀ k, k ≠ preset.SLOTS_PER_EPOCH.toNat + state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat →
        paymentAt bidded gloas k = paymentAt withdrawn gloas k := by
    have bidInputs := payloadInputs_processExecutionPayloadBid biddedOk
    have slot : bidded.slot = state.slot := bidInputs.slot.trans (inputs.slot.trans headedSlot)
    have header : bidded.latestBlockHeader.slot = bidded.slot := by
      rw [bidInputs.latestBlockHeader, inputs.latestBlockHeader, headedHeader, slot]
    obtain ⟨own, ownAt, ownValue⟩ := parentPaymentPosition_of_header bounds header
    rw [slot] at ownValue
    obtain ⟨checked, recorded, record, rfl⟩ := processExecutionPayloadBid_ok biddedOk
    obtain ⟨-, -, bidSlot, -⟩ := checkExecutionPayloadBid_ok_iff.mp checked
    have started : state.slot ≠ 0 := fun zero => by
      rw [zero] at older
      exact absurd older (by simp)
    by_cases paid : 0 < (block.body.signedExecutionPayloadBid gloas).message.value
    · obtain ⟨proposer, place, -, placed, rfl⟩ := recordBidPayment_of_pos paid record
      rw [bidSlot, inputs.slot, headedSlot, UInt64.toNat_mod] at placed
      have write := fun k => paymentAt_set (state := withdrawn) (after :=
        { withdrawn with
          builderPendingPayments := fun _ => (withdrawn.builderPendingPayments gloas).set place
            (bidPayment (block.body.signedExecutionPayloadBid gloas).message proposer)
          latestExecutionPayloadBid := fun _ =>
            (block.body.signedExecutionPayloadBid gloas).message }) (gloas := gloas) rfl k
      refine ⟨⟨header, slot ▸ started, fun p found => ?_, fun k past => ?_⟩, slot, rfl,
        fun k other => ?_⟩
      · cases ownAt.symm.trans found
        rw [write, ite_eq_left (ownValue.trans placed.symm)]
        exact ⟨rfl, .inr rfl⟩
      · have := past own ownAt
        rw [write, ite_eq_right (by omega)]
        exact empty k (by omega)
      · rw [write, ite_eq_right (by omega)]
    · rw [recordBidPayment_of_value_eq_zero (UInt64.le_zero_iff.mp (UInt64.not_lt.mp paid)),
        Except.ok.injEq] at record
      subst record
      refine ⟨⟨header, slot ▸ started, fun p found => ?_, fun k past => ?_⟩, slot, rfl,
        fun _ _ => rfl⟩
      · cases ownAt.symm.trans found
        have gone := empty own.toNat (by omega)
        change (paymentAt withdrawn gloas own.toNat).weight = 0 ∧
          ((paymentAt withdrawn gloas own.toNat).withdrawal.amount = 0 ∨ _)
        rw [gone]
        exact ⟨rfl, .inl rfl⟩
      · have := past own ownAt
        exact empty k (by omega)
  have final := ((biddedHolds.of_frame votedFrame).operations positive operatedOk).of_frame
    syncedFrame
  have cancel : PaymentCancel bidded after gloas :=
    ((PaymentCancel.of_frame votedFrame).trans (.processOperations operatedOk)).trans
      (.of_frame syncedFrame)
  have slot : after.slot = state.slot := cancel.slot.trans biddedSlot
  obtain ⟨own, ownAt, ownValue⟩ := parentPaymentPosition_of_header bounds final.header
  have ownSlot : slotPaymentPosition after state.slot = some own := by
    rw [← slot, ← final.header]
    exact ownAt
  -- Any other payment open after the block was in the window after the header, and is unchanged.
  have window : ∀ s, PaymentOpen after gloas s → s ≠ state.slot →
      ∃ p, slotPaymentPosition state s = some p ∧
        0 < (paymentAt after gloas p.toNat).withdrawal.amount ∧
        (paymentAt after gloas p.toNat).withdrawal =
          (paymentAt headed gloas p.toNat).withdrawal := by
    rintro s (⟨p, found, amount⟩ | ⟨atHeader, -⟩) other
    · refine ⟨p, (slotPaymentPosition_congr slot s).symm.trans found, amount, ?_⟩
      have apart : p.toNat ≠ preset.SLOTS_PER_EPOCH.toNat +
          state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat := fun atOwn =>
        other (slotPaymentPosition_injective bounds found (by
          rw [ownSlot, UInt64.toNat_inj.mp (ownValue.trans (slot ▸ atOwn.symm))]))
      rcases cancel.read p.toNat with kept | zero
      · rw [kept, biddedOther _ apart, same]
      · rw [zero] at amount
        exact absurd amount (by decide)
    · exact absurd (atHeader.trans (final.header.trans slot)) other
  have past : ∀ s ∈ released, s < state.slot := release.past
  have queue : after.builderPendingWithdrawals gloas = withdrawn.builderPendingWithdrawals gloas :=
    cancel.withdrawals.trans biddedQueue
  have headedQueue : headed.builderPendingWithdrawals = parented.builderPendingWithdrawals := by
    obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  refine ⟨⟨final.fresh, final.later, holds.funded.processBlock computed,
    holds.genesis.processBlock computed, .processBlock gloas computed⟩, slot, parented,
    headed, parentOk, headedOk, headedQueue, fun capella => ?_, released, release.nodup,
    release.queue,
    release.opened, fun s member opened => ?_, slot ▸ past, fun s opened => ?_,
    slot ▸ UInt64.le_refl _⟩
  -- Only the withdrawals of the block remove entries, as many as they count.
  · rw [queue, ← headedQueue]
    by_cases full : isParentBlockFull headed gloas = true
    · rw [ite_eq_left full]
      obtain ⟨expected, expectedOk, appliedOk, -⟩ :=
        processWithdrawals_recorded gloas full withdrawnOk
      exact ⟨expected, expectedOk, (applyExpectedWithdrawals_builderQueues gloas appliedOk).2⟩
    · rw [ite_eq_right full]
      rw [processWithdrawals_of_parentEmpty _ gloas (by simpa using full)] at withdrawnOk
      rw [Except.ok.inj withdrawnOk]
  · obtain ⟨p, found, amount, read⟩ := window s opened (UInt64.ne_of_lt (past s member))
    exact closed s member
      (.inl ⟨p, (slotPaymentPosition_congr headedSlot s).trans found, read ▸ amount⟩)
  · by_cases atState : s = state.slot
    · subst atState
      refine .inl ⟨rfl, openWithdrawal_eq_latestBidWithdrawal final.fresh
        (ownSlot.trans ownAt.symm), ?_⟩
      rcases opened with ⟨p, found, amount⟩ | ⟨-, -, -, value⟩
      · cases ownSlot.symm.trans found
        rcases (final.fresh own ownAt).2 with zero | pays
        · rw [zero] at amount
          exact absurd amount (by decide)
        · rw [pays] at amount
          exact amount
      · exact value
    · obtain ⟨p, found, amount, read⟩ := window s opened atState
      have positions := (slotPaymentPosition_congr slot s).trans found
      rw [read] at amount
      rcases each p.toNat with unchanged | gone
      · rw [unchanged] at amount read
        exact .inr ⟨.inl ⟨p, found, amount⟩, by
          simp only [openWithdrawal, positions, found, read, amount, ↓reduceIte]⟩
      · rw [gone] at amount
        exact absurd amount (by decide)

/-- The queue of the withdrawals of the builders, oldest first, and the empty list before Gloas. -/
def builderQueue (forked : ForkedBeaconState preset) : List BuilderPendingWithdrawal :=
  if gloas : .glamsterdam ≤ forked.fork then
    (forked.state.builderPendingWithdrawals gloas).data.toList
  else []

/-- The payment of the bid at a slot is open, and this withdrawal pays it. -/
private def Pays (forked : ForkedBeaconState preset) (slot : Slot)
    (withdrawal : BuilderPendingWithdrawal) : Prop :=
  ∃ gloas, PaymentOpen forked.state gloas slot ∧
    withdrawal = openWithdrawal forked.state gloas slot

/-- A step between forked states that queues the withdrawals of open payments. -/
private structure Passes (x y : ForkedBeaconState preset) (released : List Slot)
    (queued queue : List BuilderPendingWithdrawal)
    (new : Slot → BuilderPendingWithdrawal → Prop) : Prop where
  nodup : released.Nodup
  appends : queue = builderQueue x ++ queued
  pays : List.Forall₂ (Pays x) released queued
  closes : ∀ slot ∈ released, slot < y.state.slot ∧ ∀ withdrawal, ¬ Pays y slot withdrawal
  kept : ∀ slot withdrawal, Pays y slot withdrawal →
    new slot withdrawal ∨ Pays x slot withdrawal
  forward : x.state.slot ≤ y.state.slot

/-- A step that moves the payments of one state also moves them between forked states. -/
private theorem Moves.passes {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {after : BeaconState preset next} {gloas' : .glamsterdam ≤ next} {released : List Slot}
    {queue : List BuilderPendingWithdrawal} {new : Slot → Prop}
    (moves : Moves state gloas after gloas' released queue new) :
    Passes ⟨fork, state⟩ ⟨next, after⟩ released (released.map (openWithdrawal state gloas)) queue
      fun slot withdrawal => new slot ∧ withdrawal = openWithdrawal after gloas' slot := by
  refine ⟨moves.nodup, ?_, ?_, fun slot member => ⟨moves.past slot member, ?_⟩, ?_, moves.forward⟩
  · simp only [builderQueue, gloas, ↓reduceDIte]
    exact moves.queued
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun slot member => ⟨gloas, moves.opened slot member, rfl⟩
  · rintro _ ⟨_, opened, -⟩
    exact moves.closes slot member opened
  · rintro slot _ ⟨_, opened, rfl⟩
    exact (moves.kept slot opened).imp (⟨·, rfl⟩) fun ⟨before, same⟩ => ⟨gloas, before, same⟩

/-- Each item of the left list of a pairwise relation is related to some item. -/
private theorem exists_right {α β : Type*} {R : α → β → Prop} {first : List α} {second : List β}
    (all : List.Forall₂ R first second) {a : α} (member : a ∈ first) : ∃ b, R a b := by
  induction all with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_, head⟩
    · exact ih rest

/-- Two steps that open no payment and only append to the queue are one such step. -/
private theorem Passes.trans {x y z : ForkedBeaconState preset} {released more : List Slot}
    {queued extra : List BuilderPendingWithdrawal}
    (one : Passes x y released queued (builderQueue y) fun _ _ => False)
    (two : Passes y z more extra (builderQueue z) fun _ _ => False) :
    Passes x z (released ++ more) (queued ++ extra) (builderQueue z) fun _ _ => False := by
  have back : ∀ slot withdrawal, Pays y slot withdrawal → Pays x slot withdrawal :=
    fun slot withdrawal pays => (one.kept slot withdrawal pays).elim False.elim id
  have again : ∀ slot withdrawal, Pays z slot withdrawal → Pays y slot withdrawal :=
    fun slot withdrawal pays => (two.kept slot withdrawal pays).elim False.elim id
  refine ⟨List.nodup_append.mpr ⟨one.nodup, two.nodup, ?_⟩, ?_,
    List.rel_append one.pays (two.pays.imp back), fun slot member => ?_,
    fun slot withdrawal pays => .inr (back _ _ (again _ _ pays)),
    UInt64.le_trans one.forward two.forward⟩
  · rintro slot old _ new rfl
    obtain ⟨withdrawal, pays⟩ := exists_right two.pays new
    exact (one.closes slot old).2 withdrawal pays
  · rw [two.appends, one.appends, List.append_assoc]
  · rcases List.mem_append.mp member with old | new
    · obtain ⟨past, closed⟩ := one.closes slot old
      exact ⟨UInt64.lt_of_lt_of_le past two.forward, fun _ pays => closed _ (again _ _ pays)⟩
    · exact two.closes slot new

/-- The facts on the payments of a forked state, from Gloas on. -/
private def AllKept (forked : ForkedBeaconState preset) : Prop := ∀ gloas, Kept forked.state gloas

/-- A slot with the upgrades due at it, the upgrade to PQ included, opens no payment. -/
private theorem advanceSlotAcross_moves (positive : preset.PaymentQuorumPositive)
    {x y : ForkedBeaconState preset}
    (holds : AllKept x) (computed : advanceSlotAcross config checks x = .ok y) :
    AllKept y ∧ x.state.slot < y.state.slot ∧
      ∃ released queued, Passes x y released queued (builderQueue y) fun _ _ => False := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  suffices all : (AllKept y ∧ ∀ gloas, Shifted y.state gloas) ∧ x.state.slot < y.state.slot ∧
      ∃ released queued, Passes x y released queued (builderQueue y) fun _ _ => False
    from ⟨all.1.1, all.2⟩
  refine processUpgrades_induction_due (forked := ⟨x.fork, advanced⟩) (property := fun z =>
    (AllKept z ∧ ∀ gloas, Shifted z.state gloas) ∧ x.state.slot < z.state.slot ∧
      ∃ released queued, Passes x z released queued (builderQueue z) fun _ _ => False)
    ?_ ?_ upgraded
  · rintro ⟨fork, state⟩ post due ⟨⟨held, shifted⟩, forward, _, _, passes⟩ nextOk
    have slot : post.val.state.slot = state.slot := (upgradeFrame_upgradeNext nextOk).slot
    have boundary : state.slot % preset.SLOTS_PER_EPOCH = 0 := by
      simp only [upgradeDue, Bool.and_eq_true, beq_iff_eq] at due
      exact due.1
    suffices step : (AllKept post.val ∧ ∀ gloas, Shifted post.val.state gloas) ∧
        ∃ released queued,
          Passes ⟨fork, state⟩ post.val released queued (builderQueue post.val) fun _ _ => False by
      obtain ⟨kept, _, _, more⟩ := step
      exact ⟨kept, slot ▸ forward, _, _, passes.trans more⟩
    -- Before Gloas, and at the upgrade to Gloas, the queue is empty and nothing is open.
    have still : ¬ .glamsterdam ≤ fork → builderQueue post.val = [] →
        (∀ s withdrawal, ¬ Pays post.val s withdrawal) →
        ∃ released queued,
          Passes ⟨fork, state⟩ post.val released queued (builderQueue post.val) fun _ _ => False :=
      fun early empty none => ⟨[], [], List.nodup_nil,
        by rw [empty]; simp [builderQueue, early], .nil,
        nofun, fun s w pays => absurd pays (none s w), slot ▸ UInt64.le_refl _⟩
    by_cases late : .glamsterdam ≤ post.val.fork
    swap
    · exact ⟨⟨fun gloas => absurd gloas late, fun gloas => absurd gloas late⟩,
        still (fun gloas => late (Nat.le_trans gloas (Nat.le_of_lt post.2)))
          (by simp [builderQueue, late]) fun _ _ ⟨gloas, _⟩ => absurd gloas late⟩
    clear passes forward due
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at nextOk
    case fusaka =>
      obtain ⟨after, afterOk, rfl⟩ := nextOk
      have facts := paymentFacts_upgradeToGloas afterOk
      have fields := upgradeToGloas_builderFields afterOk
      have empty := paymentAt_of_replicate fields.1
      refine ⟨⟨fun _ => ⟨facts.covered.parentFresh, facts.covered.laterEmpty, facts.funded,
        facts.genesis, facts.bidAt⟩, fun _ _ k _ => empty k⟩, still (by decide) ?_ ?_⟩
      · simp only [builderQueue, fields.2.1]
        rfl
      · rintro s _ ⟨_, ⟨p, -, amount⟩ | ⟨-, -, -, value⟩, -⟩
        · rw [empty] at amount
          exact absurd amount (by decide)
        · rw [fields.2.2] at value
          exact absurd value (by decide)
    case glamsterdam =>
      obtain ⟨after, afterOk, rfl⟩ := nextOk
      obtain ⟨kept, moved, -, _, moves⟩ := upgradeToHeze_moves (held _) (shifted _) afterOk
      exact ⟨⟨fun _ => kept, fun _ => moved⟩, _, _, by
        simpa only [false_and] using! moves.passes⟩
    case hegota =>
      obtain ⟨after, afterOk, rfl⟩ := nextOk
      obtain ⟨kept, moved, -, _, moves⟩ :=
        upgradeToPq_moves positive (held _) (shifted _) boundary afterOk
      exact ⟨⟨fun _ => kept, fun _ => moved⟩, _, _, by
        simpa only [false_and] using! moves.passes⟩
    all_goals
      first
      | subst nextOk
      | obtain ⟨_, -, rfl⟩ := nextOk
      dsimp only at late
      exact absurd late (by decide)
  · by_cases gloas : .glamsterdam ≤ x.fork
    · obtain ⟨kept, shifted, forward, _, moves⟩ :=
        advanceSlot_moves positive (holds gloas) advancedOk
      exact ⟨⟨fun _ => kept, fun _ => shifted⟩, forward, _, _,
        by simpa only [false_and, builderQueue, gloas, ↓reduceDIte] using moves.passes⟩
    · obtain ⟨step, rfl⟩ := advanceSlot_steps advancedOk
      have forward : x.state.slot < step.next := UInt64.lt_iff_toNat_lt.mpr (by
        rw [step.next_toNat]
        omega)
      exact ⟨⟨fun late => absurd late gloas, fun late => absurd late gloas⟩, forward, [], [],
        List.nodup_nil, by simp [builderQueue, gloas], .nil, nofun,
        fun _ _ ⟨late, _⟩ => absurd late gloas, UInt64.le_of_lt forward⟩

/-- Each step of a chain is a slot with its upgrades, or a block that a choice per step names. -/
theorem chainSteps_signedBlocks
    -- The states along the chain and its length.
    (run : ℕ → ForkedBeaconState preset) (steps : ℕ)
    -- Each step is a step of a chain.
    (chain : ∀ i < steps, ChainStep config checks (run i) (run (i + 1))) :
    -- A choice names the block of each step, and none for a slot.
    ∃ signed : ∀ i, Option (SignedBeaconBlock preset (run i).fork), ∀ i < steps,
      -- A slot runs with the upgrades due at the slot it reaches.
      (signed i = none ∧ advanceSlotAcross config checks (run i) = .ok (run (i + 1))) ∨
      -- Or the named block applies, and the chain goes on in the same fork.
      ∃ block engine validateResult after, signed i = some block ∧
        applySignedBlock config checks engine (run i).state block validateResult = .ok after ∧
        run (i + 1) = ⟨(run i).fork, after⟩ := by
  have each : ∀ i, ∃ signed : Option (SignedBeaconBlock preset (run i).fork), i < steps →
      (signed = none ∧ advanceSlotAcross config checks (run i) = .ok (run (i + 1))) ∨
      ∃ block engine validateResult after, signed = some block ∧
        applySignedBlock config checks engine (run i).state block validateResult = .ok after ∧
        run (i + 1) = ⟨(run i).fork, after⟩ := by
    intro i
    by_cases inside : i < steps
    · have step := chain i inside
      generalize run i = x at step ⊢
      generalize run (i + 1) = y at step ⊢
      rcases step with computed | ⟨engine, block, validateResult, computed⟩
      · exact ⟨none, fun _ => .inl ⟨rfl, computed⟩⟩
      · exact ⟨some block, fun _ => .inr ⟨block, engine, validateResult, _, rfl, computed, rfl⟩⟩
    · exact ⟨none, fun below => absurd below inside⟩
  choose signed holds using each
  exact ⟨signed, holds⟩

/-- Along a chain through PQ, queued builder withdrawals match the bids of distinct earlier blocks.

Each is the withdrawal that the bid with a value of its block owes, closed by the step queuing it.

The chain starts at any state before Gloas and may end at any fork, PQ included. -/
theorem builderWithdrawals_matchDistinctBids
    -- The preset payment quorum threshold is positive.
    (positive : preset.PaymentQuorumPositive)
    -- The states along the chain, its length, and that it starts before Gloas.
    (run : ℕ → ForkedBeaconState preset) (steps : ℕ) (start : (run 0).fork < .glamsterdam)
    -- The block of each step, and none for a slot.
    (signed : ∀ i, Option (SignedBeaconBlock preset (run i).fork))
    -- Each step is either a slot advance with upgrades or an applied signed block.
    (chain : ∀ i < steps,
      -- A slot runs with the upgrades due at the slot it reaches.
      (signed i = none ∧ advanceSlotAcross config checks (run i) = .ok (run (i + 1))) ∨
      -- Or the named block applies, and the chain goes on in the same fork.
      ∃ block engine validateResult after, signed i = some block ∧
        applySignedBlock config checks engine (run i).state block validateResult = .ok after ∧
        run (i + 1) = ⟨(run i).fork, after⟩) :
    -- The withdrawals of step `i` match the bids of the blocks at the steps `paid i`.
    --
    -- No step is twice in all these lists together.
    ∃ paid : ℕ → List ℕ, ((List.range steps).flatMap paid).Nodup ∧
      ∀ i < steps, ∃ queued,
        -- A slot, with its upgrades, appends these withdrawals to the queue.
        (signed i = none → builderQueue (run (i + 1)) = builderQueue (run i) ++ queued) ∧
        -- A block appends them while it processes the payload of its parent.
        (∀ block, signed i = some block → ∀ gloas : .glamsterdam ≤ (run i).fork,
          ∃ parented headed,
            processParentExecutionPayload config checks (run i).state gloas block.message.body =
              .ok parented ∧
            processBlockHeader parented block.message = .ok headed ∧
            builderQueue ⟨_, parented⟩ = builderQueue (run i) ++ queued ∧
            -- The header of the block keeps the queue.
            builderQueue ⟨_, headed⟩ = builderQueue ⟨_, parented⟩ ∧
            -- Its withdrawals then take the entries they count from the front, and no others.
            if isParentBlockFull headed gloas then
              -- Gloas comes after Capella, so the withdrawals of Capella apply.
              ∃ expected, getExpectedWithdrawals headed (Nat.le_trans (by decide) gloas) =
                  .ok expected ∧
                builderQueue (run (i + 1)) =
                  (builderQueue ⟨_, parented⟩).drop expected.processedBuilderWithdrawalsCount.toNat
            else builderQueue (run (i + 1)) = builderQueue ⟨_, parented⟩) ∧
        -- Each of these withdrawals is the one of the bid, with a value, of an earlier block.
        --
        -- The converse is not claimed: a bid need not be paid.
        --
        -- The payment of that block is open before the step, and closed after it.
        --
        -- Open means in the window with an amount, or owed late by the latest bid.
        List.Forall₂ (fun j withdrawal => j < i ∧
          (∃ gloas, PaymentOpen (run i).state gloas (run j).state.slot) ∧
          (∀ gloas, ¬ PaymentOpen (run (i + 1)).state gloas (run j).state.slot) ∧
          ∃ block, signed j = some block ∧
          ∃ gloas : .glamsterdam ≤ (run j).fork,
            0 < (block.message.body.signedExecutionPayloadBid gloas).message.value ∧
            -- The proposer index does not enter the withdrawal of a bid, so any index fits.
            withdrawal = (bidPayment
              (block.message.body.signedExecutionPayloadBid gloas).message 0).withdrawal)
          (paid i) queued := by
  -- The block at step `j` carries a bid with a value that this withdrawal pays.
  let Bid := fun (j : ℕ) (withdrawal : BuilderPendingWithdrawal) =>
    ∃ block, signed j = some block ∧ ∃ gloas : .glamsterdam ≤ (run j).fork,
      0 < (block.message.body.signedExecutionPayloadBid gloas).message.value ∧
      withdrawal = (bidPayment
        (block.message.body.signedExecutionPayloadBid gloas).message 0).withdrawal
  -- Step `i` closes the open payment of the block at step `j`.
  let Closes := fun i j : ℕ => (∃ gloas, PaymentOpen (run i).state gloas (run j).state.slot) ∧
    ∀ gloas, ¬ PaymentOpen (run (i + 1)).state gloas (run j).state.slot
  -- How step `i` appends the withdrawals to the queue, and what a block then takes from it.
  let Queues := fun (i : ℕ) (queued : List BuilderPendingWithdrawal) =>
    (signed i = none → builderQueue (run (i + 1)) = builderQueue (run i) ++ queued) ∧
    ∀ block, signed i = some block → ∀ gloas : .glamsterdam ≤ (run i).fork,
      ∃ parented headed,
        processParentExecutionPayload config checks (run i).state gloas block.message.body =
          .ok parented ∧
        processBlockHeader parented block.message = .ok headed ∧
        builderQueue ⟨_, parented⟩ = builderQueue (run i) ++ queued ∧
        builderQueue ⟨_, headed⟩ = builderQueue ⟨_, parented⟩ ∧
        if isParentBlockFull headed gloas then
          ∃ expected, getExpectedWithdrawals headed (Nat.le_trans (by decide) gloas) =
              .ok expected ∧
            builderQueue (run (i + 1)) =
              (builderQueue ⟨_, parented⟩).drop expected.processedBuilderWithdrawalsCount.toNat
        else builderQueue (run (i + 1)) = builderQueue ⟨_, parented⟩
  suffices all : ∀ n ≤ steps, AllKept (run n) ∧ ∃ paid : ℕ → List ℕ,
      ((List.range n).flatMap paid).Nodup ∧
      (∀ i < n, ∃ queued, Queues i queued ∧
        List.Forall₂ (fun j withdrawal => (j < i ∧ Closes i j) ∧ Bid j withdrawal)
          (paid i) queued) ∧
      (∀ j ∈ (List.range n).flatMap paid, (run j).state.slot < (run n).state.slot) ∧
      ∀ slot withdrawal, Pays (run n) slot withdrawal →
        ∃ j < n, (run j).state.slot = slot ∧ j ∉ (List.range n).flatMap paid ∧
          Bid j withdrawal by
    obtain ⟨-, paid, nodup, each, -⟩ := all steps (Nat.le_refl _)
    refine ⟨paid, nodup, fun i inside => ?_⟩
    obtain ⟨queued, ⟨slots, blocks⟩, pays⟩ := each i inside
    exact ⟨queued, slots, blocks, pays.imp fun j withdrawal ⟨⟨earlier, before, later⟩, bid⟩ =>
      ⟨earlier, before, later, bid⟩⟩
  intro n
  induction n with
  | zero =>
    have early : ¬ .glamsterdam ≤ (run 0).fork := Nat.not_le.mpr start
    exact fun _ => ⟨fun gloas => absurd gloas early, fun _ => [], by simp, nofun, by simp,
      fun _ _ ⟨gloas, _⟩ => absurd gloas early⟩
  | succ n ih =>
    intro inside
    obtain ⟨holds, paid, nodup, each, older, source⟩ := ih (Nat.le_of_succ_le inside)
    obtain ⟨kept, released, queued, middle, queues, passes⟩ : AllKept (run (n + 1)) ∧
        ∃ released queued middle, Queues n queued ∧
          Passes (run n) (run (n + 1)) released queued middle fun slot withdrawal =>
            slot = (run n).state.slot ∧ Bid n withdrawal := by
      rcases chain n inside with ⟨isSlot, computed⟩ |
        ⟨block, engine, validateResult, after, isBlock, computed, next⟩
      · obtain ⟨kept, -, _, queued, passes⟩ := advanceSlotAcross_moves positive holds computed
        refine ⟨kept, _, queued, _, ⟨fun _ => passes.appends, fun _ found => ?_⟩, passes.nodup,
          passes.appends, passes.pays, passes.closes,
          fun s w pays => .inr ((passes.kept s w pays).elim False.elim id), passes.forward⟩
        rw [isSlot] at found
        cases found
      · obtain ⟨step, rfl⟩ := applySignedBlock_steps computed
        have processed := step.processedOk
        by_cases gloas : .glamsterdam ≤ (run n).fork
        · obtain ⟨kept, slot, parented, headed, parentOk, headedOk, same, takes, _, moves⟩ :=
            processBlock_moves positive (holds gloas) processed
          have passes := moves.passes
          have bid := latestExecutionPayloadBid_processBlock gloas processed
          rw [next]
          refine ⟨fun _ => kept, _, _, _, ⟨fun isSlot => ?_, fun other found gloas => ?_⟩,
            passes.nodup, passes.appends, passes.pays, passes.closes,
            fun s w pays => (passes.kept s w pays).imp_left
              fun ⟨⟨atSlot, same, value⟩, pay⟩ => ⟨atSlot, block, isBlock, gloas, bid ▸ value,
                pay.trans (same.trans (by rw [latestBidWithdrawal, bid]))⟩,
            passes.forward⟩
          · rw [isBlock] at isSlot
            cases isSlot
          · cases isBlock.symm.trans found
            refine ⟨parented, headed, parentOk, headedOk, ?_, by simp only [builderQueue, same], ?_⟩
            · simp only [builderQueue, gloas, ↓reduceDIte]
              exact moves.queued
            · rw [next]
              simp only [builderQueue, gloas, ↓reduceDIte]
              exact takes _
        · rw [next]
          exact ⟨fun late => absurd late gloas, [], [], _,
            ⟨fun _ => by rw [next]; simp [builderQueue, gloas], fun _ _ late => absurd late gloas⟩,
            List.nodup_nil, rfl, .nil, nofun, fun _ _ ⟨late, _⟩ => absurd late gloas,
            UInt64.le_of_eq (frame_processBlock processed).slot.symm⟩
    -- The slot of an open payment names the block that opened it.
    have named : ∀ slot, ∃ j, ∀ withdrawal, Pays (run n) slot withdrawal → j < n ∧
        (run j).state.slot = slot ∧ j ∉ (List.range n).flatMap paid ∧ Bid j withdrawal := by
      intro slot
      by_cases opened : ∃ withdrawal, Pays (run n) slot withdrawal
      · obtain ⟨_, gloas, isOpen, rfl⟩ := opened
        obtain ⟨j, found⟩ := source slot _ ⟨gloas, isOpen, rfl⟩
        exact ⟨j, fun _ ⟨_, _, same⟩ => same ▸ found⟩
      · exact ⟨0, fun withdrawal pays => absurd ⟨withdrawal, pays⟩ opened⟩
    choose block opens using named
    have chosen : ∀ slot ∈ released, block slot < n ∧ (run (block slot)).state.slot = slot ∧
        block slot ∉ (List.range n).flatMap paid := fun slot member => by
      obtain ⟨withdrawal, pays⟩ := exists_right passes.pays member
      obtain ⟨below, atSlot, unpaid, -⟩ := opens slot withdrawal pays
      exact ⟨below, atSlot, unpaid⟩
    have old : (List.range n).flatMap (Function.update paid n (released.map block)) =
        (List.range n).flatMap paid := List.flatMap_congr fun i member =>
      Function.update_of_ne (Nat.ne_of_lt (List.mem_range.mp member)) _ _
    have whole : (List.range (n + 1)).flatMap (Function.update paid n (released.map block)) =
        (List.range n).flatMap paid ++ released.map block := by
      rw [List.range_succ, List.flatMap_append, old]
      simp
    refine ⟨kept, Function.update paid n (released.map block), ?_, fun i below => ?_, ?_, ?_⟩
    · rw [whole]
      refine List.nodup_append.mpr ⟨nodup, passes.nodup.map_on fun a inA b inB same => ?_, ?_⟩
      · rw [← (chosen a inA).2.1, same, (chosen b inB).2.1]
      · rintro j before _ now rfl
        obtain ⟨slot, member, rfl⟩ := List.mem_map.mp now
        exact (chosen slot member).2.2 before
    · rcases Nat.lt_succ_iff_lt_or_eq.mp below with before | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt before)]
        exact each i before
      · rw [Function.update_self]
        refine ⟨queued, queues, List.forall₂_map_left_iff.mpr <|
          ((List.forall₂_and_left _ _).mpr ⟨passes.closes, passes.pays⟩).imp
            fun slot withdrawal ⟨⟨_, closed⟩, pays⟩ => ?_⟩
        obtain ⟨below, atSlot, -, bid⟩ := opens slot withdrawal pays
        refine ⟨⟨below, ?_, fun gloas opened => ?_⟩, bid⟩
        · obtain ⟨gloas, opened, -⟩ := pays
          exact ⟨gloas, by rw [atSlot]; exact opened⟩
        · rw [atSlot] at opened
          exact closed _ ⟨gloas, opened, rfl⟩
    · intro j member
      rw [whole] at member
      rcases List.mem_append.mp member with before | now
      · exact UInt64.lt_of_lt_of_le (older j before) passes.forward
      · obtain ⟨slot, charged, rfl⟩ := List.mem_map.mp now
        rw [(chosen slot charged).2.1]
        exact (passes.closes slot charged).1
    · intro slot withdrawal pays
      rw [whole]
      rcases passes.kept slot withdrawal pays with ⟨atSlot, bid⟩ | before
      -- A block opens the payment of its own bid, which no step paid before.
      · refine ⟨n, Nat.lt_succ_self n, atSlot.symm, fun member => ?_, bid⟩
        rcases List.mem_append.mp member with before | now
        · exact UInt64.lt_irrefl _ (older n before)
        · obtain ⟨other, charged, same⟩ := List.mem_map.mp now
          exact absurd same (Nat.ne_of_lt (chosen other charged).1)
      · obtain ⟨below, atSlot, unpaid, bid⟩ := opens slot withdrawal before
        refine ⟨block slot, Nat.lt_succ_of_lt below, atSlot, fun member => ?_, bid⟩
        rcases List.mem_append.mp member with before | now
        · exact unpaid before
        · obtain ⟨other, charged, same⟩ := List.mem_map.mp now
          rw [← same, (chosen other charged).2.1] at atSlot
          exact (passes.closes slot (atSlot ▸ charged)).2 withdrawal pays

end EthLib.Consensus
