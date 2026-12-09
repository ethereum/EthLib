module

public import EthLib.Consensus.Proofs.Transition.BuilderDebt
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradePq.BuilderPayments

/-!
# Proofs: builder debt coverage at the PQ upgrade

The upgrade to PQ keeps every builder's balance covering its pending debt and late-path reserve.

It never increases the sum of debt and reserve, and preserves the parent-payment invariants.

An exiting builder owes nothing after the upgrade unless the upgrade itself made it withdrawable.

In that case, its pending payments clear and its debt equals its queue plus quorum payments.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Cryptography.Bls

variable {preset : Preset} {config : Config}

private def Cleared (pre : BeaconState preset .hegota) (x : BuilderPendingPayment) : Bool :=
  x.withdrawal.amount != 0 &&
    match (pre.builders (by decide)).data[x.withdrawal.builderIndex.toNat]? with
    | some b => !((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains b.pubkey
    | none => false

private theorem cleared_of_zero {pre : BeaconState preset .hegota} {x : BuilderPendingPayment}
    (zero : x.withdrawal.amount = 0) : Cleared pre x = false := by
  have z : (x.withdrawal.amount != 0) = false := by simp [zero]
  rw [Cleared, z]
  rfl

private theorem cleared_of_found {pre : BeaconState preset .hegota}
    {x : BuilderPendingPayment} {b : Builder}
    (zero : ¬x.withdrawal.amount = 0)
    (found : (pre.builders (by decide)).data[x.withdrawal.builderIndex.toNat]? = some b) :
    Cleared pre x = !((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains b.pubkey := by
  have nz : (x.withdrawal.amount != 0) = true := bne_iff_ne.mpr zero
  rw [Cleared, nz, found]
  rfl

private def clear (pre : BeaconState preset .hegota) (x : BuilderPendingPayment) :
    BuilderPendingPayment :=
  if Cleared pre x then .empty else x

private def pushed (pre : BeaconState preset .hegota) (quorum : Gwei)
    (x : BuilderPendingPayment) : Bool :=
  Cleared pre x && decide (quorum ≤ x.weight)

private theorem clear_empty (pre : BeaconState preset .hegota) : clear pre .empty = .empty := by
  simp [clear, Cleared, BuilderPendingPayment.empty]

private def migrateWith (pre : BeaconState preset .hegota) (builder : Builder) :
    Option BuilderPQRegistration → Builder
  | some registration =>
    { builder with
      pubkey := requestPubkey ⟨registration.pqData⟩
      xmssPubkey := ⟨registration.pqData⟩ }
  | none =>
    { builder with
      pubkey := requestPubkey (computeLegacyXmssPubkey builder.pubkey.bytes)
      withdrawableEpoch := min builder.withdrawableEpoch (getCurrentEpoch pre)
      xmssPubkey := computeLegacyXmssPubkey builder.pubkey.bytes }

private def migrate (pre : BeaconState preset .hegota) (builder : Builder) : Builder :=
  migrateWith pre builder
    ((getBuilderPqRegistrations pre).findRev? (·.builderPubkey == builder.pubkey))

private theorem migrate_balance (pre : BeaconState preset .hegota) (builder : Builder) :
    (migrate pre builder).balance = builder.balance := by
  rw [migrate]
  cases (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == builder.pubkey) <;>
    simp only [migrateWith]

private theorem computeBuilders_getElem? (pre : BeaconState preset .hegota) (i : Nat) :
    (computeBuilders pre).data[i]? = ((pre.builders (by decide)).data[i]?).map (migrate pre) := by
  show ((pre.builders (by decide)).data.map (migrate pre))[i]? = _
  exact Array.getElem?_map

private theorem builderBalance_eq {fork : Fork} (s : BeaconState preset fork)
    (g : .glamsterdam ≤ fork)
    (index : BuilderIndex) :
    builderBalance s g index =
      (((s.builders g).data[index.toNat]?).map (·.balance.toNat)).getD 0 := by
  show (match (s.builders g).data[index.toNat]? with
    | some builder => builder.balance.toNat
    | none => 0) = _
  cases (s.builders g).data[index.toNat]? <;> rfl

private theorem latePaymentOpen_eq {fork : Fork} (s : BeaconState preset fork)
    (g : .glamsterdam ≤ fork) :
    latePaymentOpen s g = ((parentPaymentPosition s).map
      fun p => (paymentAt s g p.toNat).withdrawal.amount == 0).getD true := by
  show (match parentPaymentPosition s with
    | none => true
    | some position => (paymentAt s g position.toNat).withdrawal.amount == 0) = _
  cases parentPaymentPosition s <;> rfl

private theorem lateBidValue_eq {fork : Fork} (s : BeaconState preset fork)
    (g : .glamsterdam ≤ fork)
    (index : BuilderIndex) :
    lateBidValue s g index = if (s.latestExecutionPayloadBid g).builderIndex = index ∧
        latePaymentOpen s g = true then (s.latestExecutionPayloadBid g).value.toNat else 0 := rfl

private theorem owedBy_cons (index : BuilderIndex) (w : BuilderPendingWithdrawal)
    (rest : List BuilderPendingWithdrawal) :
    owedBy index (w :: rest) =
      (if w.builderIndex = index then w.amount.toNat else 0) + owedBy index rest := by
  simp [owedBy]

private theorem cleared_of_none {pre : BeaconState preset .hegota} {x : BuilderPendingPayment}
    (zero : ¬x.withdrawal.amount = 0)
    (found : (pre.builders (by decide)).data[x.withdrawal.builderIndex.toNat]? = none) :
    Cleared pre x = false := by
  have nz : (x.withdrawal.amount != 0) = true := bne_iff_ne.mpr zero
  rw [Cleared, nz, found]
  rfl

private theorem payments_toList {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post) :
    (post.builderPendingPayments (by decide)).elements.toList =
      (pre.builderPendingPayments (by decide)).elements.toList.map (clear pre) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.length_toList] at h1
  simp only [Vector.getElem_toList, List.getElem_map]
  rcases upgradeToPq_builderPendingPayments upgraded i h1 with ⟨zero, kept⟩ | ⟨zero, b, found, slot⟩
  · rw [kept, clear, cleared_of_zero zero]
    rfl
  · rw [slot, clear, cleared_of_found zero (getBuilder_eq_ok_iff.mp found)]
    generalize ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains b.pubkey = cb
    cases cb <;> rfl

private theorem settles_eq (pre : BeaconState preset .hegota) (quorum : Gwei) :
    settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum =
      pushed pre quorum := by
  funext x
  show (x.withdrawal.amount != (0 : Gwei) &&
    match getBuilder pre (by decide) x.withdrawal.builderIndex with
    | .ok builder =>
      !((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains builder.pubkey &&
        decide (quorum ≤ x.weight)
    | .error _ => false) = (Cleared pre x && decide (quorum ≤ x.weight))
  by_cases zero : x.withdrawal.amount = 0
  · have z : (x.withdrawal.amount != (0 : Gwei)) = false := by simp [zero]
    rw [z, cleared_of_zero zero]
    rfl
  · have nz : (x.withdrawal.amount != (0 : Gwei)) = true := bne_iff_ne.mpr zero
    cases hg : getBuilder pre (by decide) x.withdrawal.builderIndex with
    | ok b =>
      rw [nz, cleared_of_found zero (getBuilder_eq_ok_iff.mp hg)]
      rfl
    | error e =>
      cases found : (pre.builders (by decide)).data[x.withdrawal.builderIndex.toNat]? with
      | some b =>
        have := getBuilder_eq_ok_iff.mpr found
        rw [hg] at this
        cases this
      | none =>
        rw [nz, cleared_of_none zero found]
        rfl

private theorem owedBy_split (index : BuilderIndex) (c k : BuilderPendingPayment → Bool)
    (clr : BuilderPendingPayment → BuilderPendingPayment)
    (isClr : ∀ x, clr x = if c x then .empty else x)
    (sub : ∀ x, k x = true → c x = true) :
    ∀ xs : List BuilderPendingPayment,
      owedBy index ((xs.filter k).map (·.withdrawal)) +
          owedBy index ((xs.map clr).map (·.withdrawal)) +
          owedBy index ((xs.filter fun x => c x && !k x).map (·.withdrawal)) =
        owedBy index (xs.map (·.withdrawal))
  | [] => by simp [owedBy]
  | x :: rest => by
    have ih := owedBy_split index c k clr isClr sub rest
    have hx := isClr x
    cases hk : k x <;> cases hc : c x
    · simp [owedBy, hk, hc, hx] at ih ⊢; omega
    · simp [owedBy, hk, hc, hx, BuilderPendingPayment.empty] at ih ⊢; omega
    · exact absurd (sub x hk) (by simp [hc])
    · simp [owedBy, hk, hc, hx, BuilderPendingPayment.empty] at ih ⊢; omega

private theorem owedBy_le_filter (index : BuilderIndex) (r : BuilderPendingPayment → Bool) :
    ∀ {xs : List BuilderPendingPayment} {p : Nat} (inside : p < xs.length), r xs[p] = true →
      owedBy index [xs[p].withdrawal] ≤ owedBy index ((xs.filter r).map (·.withdrawal))
  | [], _, inside, _ => absurd inside (Nat.not_lt_zero _)
  | x :: rest, 0, _, passes => by
    simp only [List.getElem_cons_zero] at passes
    simp [owedBy, passes]
  | x :: rest, p + 1, inside, passes => by
    have := owedBy_le_filter index r (xs := rest) (p := p)
      (by simpa using inside) (by simpa using passes)
    cases hr : r x <;> simp [owedBy, hr] at this ⊢ <;> omega

private theorem owedBy_all_cleared (index : BuilderIndex) (c q k : BuilderPendingPayment → Bool)
    (clr : BuilderPendingPayment → BuilderPendingPayment)
    (isClr : ∀ x, clr x = if c x then .empty else x)
    (isK : ∀ x, k x = (c x && q x)) :
    ∀ xs : List BuilderPendingPayment,
      (∀ x ∈ xs, x.withdrawal.builderIndex = index → x.withdrawal.amount ≠ 0 → c x = true) →
      owedBy index ((xs.map clr).map (·.withdrawal)) = 0 ∧
        owedBy index ((xs.filter k).map (·.withdrawal)) =
          owedBy index ((xs.filter q).map (·.withdrawal))
  | [], _ => by simp [owedBy]
  | x :: rest, all => by
    obtain ⟨ih1, ih2⟩ := owedBy_all_cleared index c q k clr isClr isK rest
      fun y mem => all y (List.mem_cons_of_mem x mem)
    have hx := all x List.mem_cons_self
    -- A payment that is not cleared adds nothing for this builder.
    have unclearedZero : c x = false →
        (if x.withdrawal.builderIndex = index then x.withdrawal.amount.toNat else 0) = 0 := by
      intro hc
      by_cases same : x.withdrawal.builderIndex = index
      · by_cases zero : x.withdrawal.amount = 0
        · simp [same, zero]
        · exact absurd (hx same zero) (by simp [hc])
      · simp [same]
    have clrZero : (if (clr x).withdrawal.builderIndex = index then
        (clr x).withdrawal.amount.toNat else 0) = 0 := by
      rw [isClr x]
      cases hc : c x
      · simpa using unclearedZero hc
      · show (if (0 : BuilderIndex) = index then (0 : Gwei).toNat else 0) = 0
        by_cases e : (0 : BuilderIndex) = index
        · subst e
          rfl
        · simp only [e, ↓reduceIte]
    have first : owedBy index ((List.map clr (x :: rest)).map (·.withdrawal)) = 0 := by
      rw [List.map_cons, List.map_cons, owedBy_cons, clrZero, ih1]
    refine ⟨first, ?_⟩
    cases hc : c x <;> cases hq : q x
    · have hk : k x = false := by rw [isK, hc, hq]; rfl
      rw [List.filter_cons_of_neg (by simp [hk]), List.filter_cons_of_neg (by simp [hq])]
      exact ih2
    · have hk : k x = false := by rw [isK, hc, hq]; rfl
      rw [List.filter_cons_of_neg (by simp [hk]), List.filter_cons_of_pos hq, List.map_cons,
        owedBy_cons, unclearedZero hc, Nat.zero_add]
      exact ih2
    · have hk : k x = false := by rw [isK, hc, hq]; rfl
      rw [List.filter_cons_of_neg (by simp [hk]), List.filter_cons_of_neg (by simp [hq])]
      exact ih2
    · have hk : k x = true := by rw [isK, hc, hq]; rfl
      rw [List.filter_cons_of_pos hk, List.filter_cons_of_pos hq, List.map_cons, List.map_cons,
        owedBy_cons, owedBy_cons, ih2]

/-- The PQ upgrade keeps debt and reserve covered and preserves the parent-payment invariants.

An exiting builder owes nothing unless the upgrade itself made it withdrawable. -/
theorem builderDebt_upgradeToPq (positive : preset.PaymentQuorumPositive)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (holds : BuilderDebtCovered pre (by decide)) (upgraded : upgradeToPq config pre = .ok post) :
    (∀ index, pendingBuilderTotal post (by decide) index + lateBidValue post (by decide) index ≤
        builderBalance post (by decide) index) ∧
    (∀ index, pendingBuilderTotal post (by decide) index + lateBidValue post (by decide) index ≤
        pendingBuilderTotal pre (by decide) index + lateBidValue pre (by decide) index ∧
      builderBalance post (by decide) index = builderBalance pre (by decide) index) ∧
    ParentPaymentFresh post (by decide) ∧ LaterPaymentsEmpty post (by decide) ∧
    (∀ index builder, (post.builders (by decide)).data[index.toNat]? = some builder →
      builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH →
      pendingBuilderTotal post (by decide) index + lateBidValue post (by decide) index = 0 ∨
      ∃ heze, (pre.builders (by decide)).data[index.toNat]? = some heze ∧
        heze.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
        heze.pubkey ∉ (getBuilderPqRegistrations pre).map (·.builderPubkey) ∧
        owedBy index
          ((post.builderPendingPayments (by decide)).elements.toList.map (·.withdrawal)) = 0 ∧
        ∃ quorum, getBuilderPaymentQuorumThreshold pre = .ok quorum ∧
          pendingBuilderTotal post (by decide) index =
            owedBy index (pre.builderPendingWithdrawals (by decide)).data.toList +
              owedBy index (((pre.builderPendingPayments (by decide)).elements.toList.filter
                fun x => decide (quorum ≤ x.weight)).map (·.withdrawal))) := by
  obtain ⟨validators, payments, withdrawals, ptcWindow, window, -, -, -, -, -, hpost⟩ :=
    upgradeToPq_ok_iff.mp upgraded
  obtain ⟨quorum, quorumOk, wsEq⟩ := upgradeToPq_builderPendingWithdrawals upgraded
  rw [settles_eq] at wsEq
  have psEq := payments_toList upgraded
  have qpos := getBuilderPaymentQuorumThreshold_pos positive quorumOk
  -- The upgraded state, field by field.
  have hB : (post.builders (by decide)).data = (computeBuilders pre).data := by
    subst hpost; rfl
  have hBidIndex : (post.latestExecutionPayloadBid (by decide)).builderIndex =
      (pre.latestExecutionPayloadBid (by decide)).builderIndex := by
    subst hpost; rfl
  have hBidValue : (post.latestExecutionPayloadBid (by decide)).value =
      (pre.latestExecutionPayloadBid (by decide)).value := by
    subst hpost; rfl
  have hPos : parentPaymentPosition post = parentPaymentPosition pre := by
    subst hpost; rfl
  have hLatest : latestBidWithdrawal post (by decide) = latestBidWithdrawal pre (by decide) := by
    subst hpost; rfl
  have counted := fun index => owedBy_split index (Cleared pre) (pushed pre quorum) (clear pre)
    (fun _ => rfl) (fun x hx => by
      simp only [pushed, Bool.and_eq_true] at hx
      exact hx.1)
  have total : ∀ index, pendingBuilderTotal pre (by decide) index =
      owedBy index (pre.builderPendingWithdrawals (by decide)).data.toList +
        owedBy index
          ((pre.builderPendingPayments (by decide)).elements.toList.map (·.withdrawal)) :=
    fun _ => rfl
  have totalPost : ∀ index, pendingBuilderTotal post (by decide) index =
      owedBy index (pre.builderPendingWithdrawals (by decide)).data.toList +
        owedBy index (((pre.builderPendingPayments (by decide)).elements.toList.filter
          (pushed pre quorum)).map (·.withdrawal)) +
        owedBy index (((pre.builderPendingPayments (by decide)).elements.toList.map (clear pre)).map
          (·.withdrawal)) := by
    intro index
    show owedBy index (post.builderPendingWithdrawals (by decide)).data.toList +
      owedBy index
        ((post.builderPendingPayments (by decide)).elements.toList.map (·.withdrawal)) = _
    rw [wsEq, psEq, owedBy_append]
  have paymentPost : ∀ p,
      paymentAt post (by decide) p = clear pre (paymentAt pre (by decide) p) := by
    intro p
    show ((post.builderPendingPayments (by decide)).elements[p]?).getD .empty =
      clear pre (((pre.builderPendingPayments (by decide)).elements[p]?).getD .empty)
    rw [← Vector.getElem?_toList, psEq, List.getElem?_map, Vector.getElem?_toList]
    cases (pre.builderPendingPayments (by decide)).elements[p]? with
    | none => exact (clear_empty pre).symm
    | some x => rfl
  have balancePost : ∀ index,
      builderBalance post (by decide) index = builderBalance pre (by decide) index := by
    intro index
    rw [builderBalance_eq, builderBalance_eq, hB, computeBuilders_getElem?]
    cases (pre.builders (by decide)).data[index.toNat]? with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.getD_some, migrate_balance]
  -- The upgrade never raises debt plus reserve.
  have noMore : ∀ index,
      pendingBuilderTotal post (by decide) index + lateBidValue post (by decide) index ≤
      pendingBuilderTotal pre (by decide) index + lateBidValue pre (by decide) index := by
    intro index
    have sum := counted index (pre.builderPendingPayments (by decide)).elements.toList
    rw [totalPost, total, lateBidValue_eq, lateBidValue_eq, latePaymentOpen_eq,
      latePaymentOpen_eq, hPos,
      hBidIndex, hBidValue]
    by_cases bidder : (pre.latestExecutionPayloadBid (by decide)).builderIndex = index
    · cases position : parentPaymentPosition pre with
      | none => simp only [Option.map_none, Option.getD_none, bidder, and_self, ↓reduceIte]; omega
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        simp only [paymentPost]
        by_cases openPre : (paymentAt pre (by decide) p.toNat).withdrawal.amount = 0
        · have closed : (clear pre (paymentAt pre (by decide) p.toNat)).withdrawal.amount = 0 := by
            simp only [clear]
            cases Cleared pre (paymentAt pre (by decide) p.toNat) <;>
              simp [openPre, BuilderPendingPayment.empty]
          simp only [closed, openPre, beq_self_eq_true, bidder, and_self, ↓reduceIte]
          omega
        · by_cases cl : Cleared pre (paymentAt pre (by decide) p.toNat) = true
          · -- The parent payment belonged to the latest bid and was cleared without settling.
            obtain ⟨weightless, paysBid⟩ := holds.parentFresh p position
            have bidPaid := paysBid.resolve_left openPre
            have inside :
                p.toNat < (pre.builderPendingPayments (by decide)).elements.toList.length := by
              rw [Vector.length_toList]
              refine Nat.lt_of_not_le fun outside => openPre ?_
              show (((pre.builderPendingPayments (by decide)).elements[p.toNat]?).getD
                .empty).withdrawal.amount = 0
              rw [Vector.getElem?_eq_none outside]
              rfl
            have atP : (pre.builderPendingPayments (by decide)).elements.toList[p.toNat] =
                paymentAt pre (by decide) p.toNat := by
              rw [Vector.length_toList] at inside
              show _ = ((pre.builderPendingPayments (by decide)).elements[p.toNat]?).getD .empty
              rw [Vector.getElem?_eq_getElem inside, Vector.getElem_toList]
              rfl
            have dropped := owedBy_le_filter index (fun x => Cleared pre x && !pushed pre quorum x)
              inside (by
                rw [atP]
                simp only [pushed, cl, weightless, Bool.true_and, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                exact Nat.not_le.mpr (by simpa [UInt64.lt_iff_toNat_lt] using qpos))
            rw [atP, bidPaid] at dropped
            have bidOwed : owedBy index [(latestBidWithdrawal pre (by decide))] =
                (pre.latestExecutionPayloadBid (by decide)).value.toNat := by
              rw [owedBy_cons]
              simp [latestBidWithdrawal, bidPayment, bidder, owedBy]
            have cleared :
                (clear pre (paymentAt pre (by decide) p.toNat)).withdrawal.amount = 0 := by
              simp [clear, cl, BuilderPendingPayment.empty]
            simp only [cleared, beq_self_eq_true, bidder, and_self, ↓reduceIte]
            omega
          · have kept : ((clear pre (paymentAt pre (by decide) p.toNat)).withdrawal.amount == 0) =
                false := by
              simp [clear, cl, openPre]
            have openB : ((paymentAt pre (by decide) p.toNat).withdrawal.amount == 0) = false := by
              simp [openPre]
            simp only [kept, openB, Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero]
            omega
    · simp only [bidder, false_and, ↓reduceIte, Nat.add_zero]
      omega
  refine ⟨fun index => ?_, fun index => ⟨noMore index, balancePost index⟩, fun p position => ?_,
    fun p later => ?_, fun index builder found exiting => ?_⟩
  · have := holds.covered index
    have := noMore index
    rw [balancePost]
    omega
  · -- The parent payment is cleared, or kept as it was.
    rw [hPos] at position
    have fresh := holds.parentFresh p position
    rw [paymentPost, hLatest]
    simp only [clear]
    cases Cleared pre (paymentAt pre (by decide) p.toNat)
    · exact fresh
    · exact ⟨rfl, .inl rfl⟩
  · rw [paymentPost, holds.laterEmpty p (fun parent found => later parent (hPos ▸ found)),
      clear_empty]
  · -- The builder after the upgrade is the Heze builder at its index, migrated.
    rw [hB, computeBuilders_getElem?] at found
    cases hz : (pre.builders (by decide)).data[index.toNat]? with
    | none => rw [hz] at found; cases found
    | some heze =>
      rw [hz, Option.map_some, Option.some.injEq] at found
      subst found
      by_cases old : heze.withdrawableEpoch = FAR_FUTURE_EPOCH
      · cases hf : (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == heze.pubkey) with
        | some r =>
          have same : (migrate pre heze).withdrawableEpoch = heze.withdrawableEpoch := by
            rw [migrate, hf]
            simp only [migrateWith]
          exact absurd (same.trans old) exiting
        | none =>
          right
          have unnamed : heze.pubkey ∉ (getBuilderPqRegistrations pre).map (·.builderPubkey) := by
            intro named
            obtain ⟨r, member, same⟩ := Array.mem_map.mp named
            rw [Array.findRev?_eq_find?_reverse, Array.find?_eq_none] at hf
            exact hf r (Array.mem_reverse.mpr member) (by simp [same])
          have notContained :
              ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains heze.pubkey =
                false := by
            cases c : ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains heze.pubkey
            · rfl
            · exact absurd (Array.contains_iff_mem.mp c) unnamed
          have allCleared : ∀ x ∈ (pre.builderPendingPayments (by decide)).elements.toList,
              x.withdrawal.builderIndex = index → x.withdrawal.amount ≠ 0 →
                Cleared pre x = true := by
            intro x _ same nonzero
            have at' : (pre.builders (by decide)).data[x.withdrawal.builderIndex.toNat]? =
                some heze := by
              rw [same]
              exact hz
            rw [cleared_of_found nonzero at', notContained]
            rfl
          obtain ⟨nothingKept, pushedEq⟩ := owedBy_all_cleared index (Cleared pre)
            (fun x => decide (quorum ≤ x.weight)) (pushed pre quorum) (clear pre) (fun _ => rfl)
            (fun _ => rfl) _ allCleared
          refine ⟨heze, rfl, old, unnamed, ?_, quorum, quorumOk, ?_⟩
          · rw [psEq]
            exact nothingKept
          · rw [totalPost, nothingKept, pushedEq, Nat.add_zero]
      · left
        have := (BuilderDebtCovered.exitedClear_iff_of_lt_pq (by decide)).mp holds.exitedClear
          index heze hz old
        have := noMore index
        omega


end EthLib.Consensus
