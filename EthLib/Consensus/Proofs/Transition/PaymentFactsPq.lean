module

public import EthLib.Consensus.Proofs.Transition.PaymentReleaseRun
public import EthLib.Consensus.Proofs.Transition.UpgradePq.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.UpgradePq.Builders

/-!
# Proofs: the upgrade to PQ keeps the facts on the payments

[EIP-8530] clears each pending payment of a builder that did not register.

Such a payment joins the builder withdrawals if it reached the quorum.

The builder also becomes withdrawable.

So, from PQ, a builder that has started to exit may still owe queued withdrawals and the reserve.

It owes no pending payment.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-- A list of payments with no amount owes nothing to a builder. -/
private theorem owedBy_eq_zero_of_forall {index : BuilderIndex} :
    ∀ {withdrawals : List BuilderPendingWithdrawal},
      (∀ w ∈ withdrawals, w.builderIndex = index → w.amount = 0) → owedBy index withdrawals = 0
  | [], _ => rfl
  | w :: rest, each => by
    have tail := owedBy_eq_zero_of_forall (withdrawals := rest) fun x member =>
      each x (List.mem_cons_of_mem _ member)
    simp only [owedBy, List.map_cons, List.sum_cons] at tail ⊢
    rw [tail]
    split
    · rename_i same
      simp [each w List.mem_cons_self same]
    · rfl

/-- The settled withdrawals and the payments left owe at most what the payments owed.

At each position, a payment stays and does not settle, or is left with no amount. -/
private theorem owedBy_settled_le {index : BuilderIndex} {settles : BuilderPendingPayment → Bool} :
    ∀ {before after : List BuilderPendingPayment}, after.length = before.length →
      (∀ k (inAfter : k < after.length) (inBefore : k < before.length),
        (after[k].withdrawal = before[k].withdrawal ∧ settles before[k] = false) ∨
          after[k].withdrawal.amount = 0) →
      owedBy index ((before.filter settles).map (·.withdrawal)) +
          owedBy index (after.map (·.withdrawal)) ≤
        owedBy index (before.map (·.withdrawal))
  | [], [], _, _ => by simp [owedBy]
  | [], _ :: _, same, _ => by simp at same
  | _ :: _, [], same, _ => by simp at same
  | first :: before, second :: after, same, each => by
    have tail := owedBy_settled_le (settles := settles) (index := index) (before := before)
      (after := after) (by simpa using same) fun k inAfter inBefore =>
        each (k + 1) (by simpa using inAfter) (by simpa using inBefore)
    have head := each 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at head
    rcases head with ⟨kept, stays⟩ | zero
    · rw [List.filter_cons_of_neg (by simp [stays])]
      simp only [owedBy, List.map_cons, List.sum_cons, kept] at tail ⊢
      omega
    · by_cases settled : settles first = true
      · rw [List.filter_cons_of_pos settled]
        simp only [owedBy, List.map_cons, List.sum_cons, zero, UInt64.toNat_zero, ite_self]
          at tail ⊢
        omega
      · rw [List.filter_cons_of_neg settled]
        simp only [owedBy, List.map_cons, List.sum_cons, zero, UInt64.toNat_zero, ite_self]
          at tail ⊢
        omega

/-- The upgrade to PQ keeps each pending payment, or empties it. -/
private theorem paymentAt_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (position : Nat) :
    paymentAt post (by decide) position = paymentAt pre (by decide) position ∨
      paymentAt post (by decide) position = .empty := by
  by_cases inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat
  · rw [paymentAt_of_lt inside, paymentAt_of_lt inside]
    rcases upgradeToPq_builderPendingPayments upgraded position inside with
      ⟨-, kept⟩ | ⟨-, builder, -, cleared⟩
    · exact .inl kept
    · split at cleared
      · exact .inl cleared
      · exact .inr cleared
  · left
    simp [paymentAt, Nat.not_lt.mp inside]

/-- At the upgrade to PQ, a payment that settles has an amount, the quorum and a registry builder.

Its builder did not register. -/
private theorem settlesAtPq_spec {pre : BeaconState preset .hegota}
    {registered : Array Cryptography.Bls.BLSPubkey} {quorum : Gwei}
    {payment : BuilderPendingPayment} (settled : settlesAtPq pre registered quorum payment = true) :
    payment.withdrawal.amount ≠ 0 ∧ quorum ≤ payment.weight ∧ ∃ builder,
      getBuilder pre (by decide) payment.withdrawal.builderIndex = .ok builder ∧
        registered.contains builder.pubkey = false := by
  unfold settlesAtPq at settled
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at settled
  obtain ⟨amount, rest⟩ := settled
  split at rest
  · rename_i builder found
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at rest
    exact ⟨amount, rest.2, builder, found, rest.1⟩
  · cases rest

/-- The upgrade to PQ keeps the balance of each builder. -/
private theorem builderBalance_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (index : BuilderIndex) :
    builderBalance post (by decide) index = builderBalance pre (by decide) index := by
  obtain ⟨size, each⟩ := upgradeToPq_builders upgraded
  unfold builderBalance
  by_cases inside : index.toNat < (pre.builders (by decide)).data.size
  · have entry := each ⟨index.toNat, inside⟩
    simp only [Fin.getElem_fin] at entry
    rw [Array.getElem?_eq_getElem inside]
    split at entry <;> rw [entry]
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp inside),
      Array.getElem?_eq_none (by rw [size]; exact Nat.not_lt.mp inside)]

/-- With a positive quorum, the upgrade to PQ raises no builder's debt plus reserve.

The parent payment must be fresh before the upgrade. -/
theorem pendingBuilderTotal_add_lateBidValue_upgradeToPq_le
    (positive : preset.PaymentQuorumPositive)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (fresh : ParentPaymentFresh pre (by decide))
    (upgraded : Consensus.upgradeToPq config pre = .ok post) (index : BuilderIndex) :
    pendingBuilderTotal post (by decide) index + lateBidValue post (by decide) index ≤
      pendingBuilderTotal pre (by decide) index + lateBidValue pre (by decide) index := by
  have read := paymentAt_upgradeToPq upgraded
  obtain ⟨quorum, found, queue⟩ := upgradeToPq_builderPendingWithdrawals upgraded
  have least := getBuilderPaymentQuorumThreshold_pos positive found
  have payments := upgradeToPq_builderPendingPayments upgraded
  -- The upgrade keeps the slot, the latest block and the latest bid.
  obtain ⟨position, bidWithdrawal, bidValue, bidIndex⟩ :
      parentPaymentPosition post = parentPaymentPosition pre ∧
        latestBidWithdrawal post (by decide) = latestBidWithdrawal pre (by decide) ∧
        (post.latestExecutionPayloadBid (by decide)).value =
          (pre.latestExecutionPayloadBid (by decide)).value ∧
        (post.latestExecutionPayloadBid (by decide)).builderIndex =
          (pre.latestExecutionPayloadBid (by decide)).builderIndex := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- A payment of a registered builder, or with no amount, does not settle.
  have stays : ∀ payment : BuilderPendingPayment, (payment.withdrawal.amount = 0 ∨
      ∃ builder, getBuilder pre (by decide) payment.withdrawal.builderIndex = .ok builder ∧
        ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains builder.pubkey = true) →
      settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum payment =
        false := by
    intro payment why
    cases settled : settlesAtPq pre _ quorum payment
    · rfl
    obtain ⟨amount, -, builder, builderOk, absent⟩ := settlesAtPq_spec settled
    rcases why with zero | ⟨other, otherOk, present⟩
    · exact absurd zero amount
    · rw [otherOk, Except.ok.injEq] at builderOk
      subst builderOk
      rw [present] at absent
      cases absent
  -- A payment with no weight does not settle, since the quorum is positive.
  have light : ∀ payment : BuilderPendingPayment, payment.weight = 0 →
      settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum payment =
        false := by
    intro payment weight
    cases settled : settlesAtPq pre _ quorum payment
    · rfl
    obtain ⟨-, reached, -⟩ := settlesAtPq_spec settled
    rw [weight] at reached
    have := UInt64.le_iff_toNat_le.mp reached
    have := UInt64.lt_iff_toNat_lt.mp least
    simp only [UInt64.toNat_zero] at *
    omega
  -- At each position, a payment stays and does not settle, or is left with no amount.
  have each : ∀ k (inAfter : k < (post.builderPendingPayments (by decide)).elements.toList.length)
      (inBefore : k < (pre.builderPendingPayments (by decide)).elements.toList.length),
      ((post.builderPendingPayments (by decide)).elements.toList[k].withdrawal =
          (pre.builderPendingPayments (by decide)).elements.toList[k].withdrawal ∧
        settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum
          (pre.builderPendingPayments (by decide)).elements.toList[k] = false) ∨
        (post.builderPendingPayments (by decide)).elements.toList[k].withdrawal.amount = 0 := by
    intro k _ inBefore
    have inside : k < 2 * preset.SLOTS_PER_EPOCH.toNat := by simpa using inBefore
    simp only [Vector.getElem_toList]
    have entry := payments k inside
    simp only at entry
    rcases entry with ⟨zero, kept⟩ | ⟨-, builder, builderOk, cleared⟩
    · exact .inl ⟨by rw [kept], stays _ (.inl zero)⟩
    · by_cases present :
          ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains builder.pubkey = true
      · simp only [present, ↓reduceIte] at cleared
        exact .inl ⟨by rw [cleared], stays _ (.inr ⟨builder, builderOk, present⟩)⟩
      · simp only [present, Bool.false_eq_true, ↓reduceIte] at cleared
        exact .inr (by rw [cleared]; rfl)
  -- The settled payments and the payments left owe at most what the payments owed.
  have base := owedBy_settled_le (index := index) (by simp) each
  have total : pendingBuilderTotal post (by decide) index =
      owedBy index (pre.builderPendingWithdrawals (by decide)).data.toList +
        owedBy index (((pre.builderPendingPayments (by decide)).elements.toList.filter
          (settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum)).map
          (·.withdrawal)) +
        pendingPaymentsOwed post (by decide) index := by
    rw [pendingBuilderTotal_eq, queue, owedBy_append]
  rw [total, pendingBuilderTotal_eq]
  unfold pendingPaymentsOwed at base ⊢
  by_cases sameOpen : latePaymentOpen post (by decide) = latePaymentOpen pre (by decide)
  · have late : lateBidValue post (by decide) index = lateBidValue pre (by decide) index := by
      simp only [lateBidValue, sameOpen, bidValue, bidIndex]
    omega
  -- The reserve opens only when the upgrade empties the parent payment.
  --
  -- That payment paid the latest bid, with no weight, so it does not settle.
  unfold latePaymentOpen at sameOpen
  rw [position] at sameOpen
  rcases parentFound : parentPaymentPosition pre with _ | parent
  · simp [parentFound] at sameOpen
  rw [parentFound] at sameOpen
  dsimp only at sameOpen
  rcases read parent.toNat with same | empty
  · exact absurd (by rw [same]) sameOpen
  rw [empty] at sameOpen
  have amount : (paymentAt pre (by decide) parent.toNat).withdrawal.amount ≠ 0 :=
    fun zero => sameOpen (by simp [zero, BuilderPendingPayment.empty])
  obtain ⟨weight, pays⟩ := fresh parent parentFound
  replace pays := pays.resolve_left amount
  have closed : lateBidValue pre (by decide) index = 0 := by
    simp [lateBidValue, latePaymentOpen, parentFound, amount]
  have opened : latePaymentOpen post (by decide) = true := by
    simp [latePaymentOpen, position, parentFound, empty, BuilderPendingPayment.empty]
  have late : lateBidValue post (by decide) index =
      owedBy index [(paymentAt pre (by decide) parent.toNat).withdrawal] := by
    rw [pays]
    simp [lateBidValue, opened, owedBy, latestBidWithdrawal, bidPayment, bidValue, bidIndex]
  have inside : parent.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.lt_of_not_le fun outside => amount ?_
    simp [paymentAt, outside, BuilderPendingPayment.empty]
  -- Put the parent payment back, then compare position by position.
  have refilled := owedBy_settled_le (index := index)
    (settles := settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum)
    (before := (pre.builderPendingPayments (by decide)).elements.toList)
    (after := (post.builderPendingPayments (by decide)).elements.toList.set parent.toNat
      (paymentAt pre (by decide) parent.toNat)) (by simp) fun k inAfter inBefore => by
      rw [List.getElem_set]
      split
      · rename_i same
        subst same
        rw [paymentAt_of_lt inside]
        refine .inl ⟨rfl, light _ ?_⟩
        have heavy := weight
        rw [paymentAt_of_lt inside] at heavy
        exact heavy
      · exact each k (by simpa using inAfter) inBefore
  have moved := owedBy_set (index := index)
    (withdrawals := (post.builderPendingPayments (by decide)).elements.toList.map
      (·.withdrawal)) (k := parent.toNat) (by simpa using inside)
    (paymentAt pre (by decide) parent.toNat).withdrawal
  have gone : ((post.builderPendingPayments (by decide)).elements.toList.map
      (·.withdrawal))[parent.toNat]'(by simpa using inside) =
      BuilderPendingPayment.empty.withdrawal := by
    simp only [List.getElem_map, Vector.getElem_toList]
    exact congrArg (·.withdrawal) ((paymentAt_of_lt inside).symm.trans empty)
  rw [gone, ← List.map_set] at moved
  have zero : owedBy index [BuilderPendingPayment.empty.withdrawal] = 0 := by
    simp [owedBy, BuilderPendingPayment.empty]
  rw [late, closed]
  omega

/-- With a positive quorum, the upgrade to PQ keeps the builder debt invariant.

From PQ, a builder that has started to exit owes no pending payment.

A builder that did not register may still owe the withdrawals that the upgrade queues. -/
theorem BuilderDebtCovered.upgradeToPq (positive : preset.PaymentQuorumPositive)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (holds : BuilderDebtCovered pre (by decide))
    (upgraded : Consensus.upgradeToPq config pre = .ok post) :
    BuilderDebtCovered post (by decide) := by
  have read := paymentAt_upgradeToPq upgraded
  have payments := upgradeToPq_builderPendingPayments upgraded
  -- The upgrade keeps the slot and the latest block.
  obtain ⟨position, bidWithdrawal⟩ :
      parentPaymentPosition post = parentPaymentPosition pre ∧
        latestBidWithdrawal post (by decide) = latestBidWithdrawal pre (by decide) := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact ⟨rfl, rfl⟩
  refine ⟨fun index => ?_, fun index builder present exited => ?_, fun parent parentAt => ?_,
    fun k later => ?_⟩
  · -- The upgrade raises no debt plus reserve, and keeps the balance.
    have := pendingBuilderTotal_add_lateBidValue_upgradeToPq_le positive holds.parentFresh upgraded
      index
    have := holds.covered index
    rw [builderBalance_upgradeToPq upgraded]
    omega
  · -- From PQ, the builder owes no pending payment.
    refine ⟨fun beforePq => absurd beforePq (by decide), ?_⟩
    obtain ⟨old, oldFound, why⟩ := upgradeToPq_exited upgraded present exited
    rcases why with oldExited | absent
    · -- A builder that had started to exit owed nothing, and the upgrade adds no payment.
      have zero := (holds.exitedClear index old oldFound oldExited).1 (by decide)
      have part := pendingPaymentsOwed_le_total pre (by decide) index
      have lower := pendingPaymentsOwed_le_of_read (state := pre) (gloas := by decide)
        (next := post) (since := by decide) (fun k => ?_) index
      · omega
      rcases read k with same | empty
      · exact .inl (by rw [same])
      · exact .inr (by rw [empty]; rfl)
    · -- Each payment of a builder that did not register is cleared.
      unfold pendingPaymentsOwed
      refine owedBy_eq_zero_of_forall fun withdrawal member named => ?_
      obtain ⟨payment, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨k, inList, rfl⟩ := List.getElem_of_mem listed
      have inside : k < 2 * preset.SLOTS_PER_EPOCH.toNat := by simpa using inList
      simp only [Vector.getElem_toList] at named ⊢
      have entry := payments k inside
      simp only at entry
      rcases entry with ⟨zero, kept⟩ | ⟨-, other, otherOk, cleared⟩
      · rw [kept]
        exact zero
      · by_cases kept :
            ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains other.pubkey = true
        · simp only [kept, ↓reduceIte] at cleared
          rw [cleared] at named
          rw [named] at otherOk
          have oldOk : getBuilder pre (by decide) index = .ok old := by
            simp [getBuilder, oldFound]
          rw [oldOk, Except.ok.injEq] at otherOk
          subst otherOk
          rw [absent] at kept
          cases kept
        · simp only [kept, Bool.false_eq_true, ↓reduceIte] at cleared
          rw [cleared]
          rfl
  · -- The parent payment stays, or is emptied.
    obtain ⟨weight, pays⟩ := holds.parentFresh parent (position.symm.trans parentAt)
    rcases read parent.toNat with same | empty
    · rw [same, bidWithdrawal]
      exact ⟨weight, pays⟩
    · rw [empty]
      exact ⟨rfl, .inl rfl⟩
  · rcases read k with same | empty
    · rw [same]
      exact holds.laterEmpty k fun parent parentAt => later parent (position.trans parentAt)
    · exact empty

/-- With a positive quorum, the upgrade to PQ keeps the facts on the payments. -/
theorem PaymentFacts.upgradeToPq (positive : preset.PaymentQuorumPositive)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (holds : PaymentFacts pre (by decide))
    (upgraded : Consensus.upgradeToPq config pre = .ok post) :
    PaymentFacts post (by decide) := by
  have read := paymentAt_upgradeToPq upgraded
  obtain ⟨quorum, -, queue⟩ := upgradeToPq_builderPendingWithdrawals upgraded
  obtain ⟨epoch, bidValue, bidSlot, header⟩ :
      getCurrentEpoch post = getCurrentEpoch pre ∧
        (post.latestExecutionPayloadBid (by decide)).value =
          (pre.latestExecutionPayloadBid (by decide)).value ∧
        (post.latestExecutionPayloadBid (by decide)).slot =
          (pre.latestExecutionPayloadBid (by decide)).slot ∧
        post.latestBlockHeader.slot = pre.latestBlockHeader.slot := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨holds.covered.upgradeToPq positive upgraded, fun k heavy => ?_, fun current k early => ?_,
    fun valued => ?_, fun pending member => ?_⟩
  · -- A payment with weight was kept.
    rcases read k with same | empty
    · rw [same] at heavy ⊢
      exact holds.funded k heavy
    · rw [empty] at heavy
      exact absurd heavy (by decide)
  · rcases read k with same | empty
    · rw [same]
      exact holds.genesis (epoch ▸ current) k early
    · exact empty
  · rw [bidValue] at valued
    rw [bidSlot, header]
    exact holds.bidAt valued
  · -- A queued withdrawal was queued before, or is a settled payment with an amount.
    rw [queue, List.mem_append] at member
    rcases member with old | settled
    · exact holds.queued pending old
    · obtain ⟨payment, listed, rfl⟩ := List.mem_map.mp settled
      obtain ⟨amount, -⟩ := settlesAtPq_spec (List.of_mem_filter listed)
      exact UInt64.pos_iff_ne_zero.mpr amount

end EthLib.Consensus
