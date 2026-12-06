module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq

/-!
# Proofs: the builder payments at the upgrade to PQ

The builder withdrawals and payment slots of the PQ state that the upgrade of a Heze state returns.

[EIP-8530] states the rule for an unsettled payment of a builder that did not register.

It is settled at the fork if it reached the payment quorum, and dropped otherwise.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset}

/-- The fold over the payment slots appends, in order, the withdrawal of each payment that settles.

A payment settles if it holds a bid, its builder did not register and it reaches the quorum. -/
private theorem foldlM_builderPendingWithdrawals {pre : BeaconState preset .hegota}
    {registered : Array BLSPubkey} {quorum : Gwei} :
    ∀ {payments : List BuilderPendingPayment} {init out : Array BuilderPendingWithdrawal},
      payments.foldlM (m := Except TransitionError) (fun withdrawals payment => do
          if payment.withdrawal.amount == 0 then return withdrawals
          let builder ← liftAccessor (getBuilder pre (by decide) payment.withdrawal.builderIndex)
          if !registered.contains builder.pubkey && quorum ≤ payment.weight then
            return withdrawals.push payment.withdrawal
          return withdrawals) init = .ok out →
      out.toList = init.toList ++ (payments.filter fun (payment : BuilderPendingPayment) =>
        payment.withdrawal.amount != (0 : Gwei) &&
          match getBuilder pre (by decide) payment.withdrawal.builderIndex with
          | .ok builder => !registered.contains builder.pubkey && decide (quorum ≤ payment.weight)
          | .error _ => false).map (·.withdrawal)
  | [], init, out, computed => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at computed
    simp [computed]
  | payment :: payments, init, out, computed => by
    simp only [List.foldlM, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i next step
    have rest := foldlM_builderPendingWithdrawals computed
    by_cases empty : payment.withdrawal.amount = 0
    · simp only [empty, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
      subst step
      rw [rest, List.filter_cons]
      simp [empty]
    · simp only [beq_iff_eq, empty, ↓reduceIte] at step
      cases read : getBuilder pre (by decide) payment.withdrawal.builderIndex with
      | error e => simp [read, liftAccessor, Except.mapError] at step
      | ok builder =>
        simp only [read, liftAccessor, Except.mapError] at step
        by_cases settled : !registered.contains builder.pubkey && quorum ≤ payment.weight
        · simp only [settled, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
          subst step
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_true_eq] at settled
          rw [rest, List.filter_cons]
          have fresh : builder.pubkey ∉ registered := by simpa using settled.1
          simp [empty, read, settled, fresh]
        · simp only [settled, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq] at step
          subst step
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            not_and] at settled
          by_cases inRegistered : registered.contains builder.pubkey
          · rw [rest, List.filter_cons]
            have member : builder.pubkey ∈ registered := by simpa using inRegistered
            simp [read, member]
          · rw [rest, List.filter_cons]
            have fresh : builder.pubkey ∉ registered := by simpa using inRegistered
            have below := settled (by simpa using inRegistered)
            simp [read, fresh, below]

/-- The withdrawals of a successful step: the existing ones, then each payment that settles. -/
private theorem computeBuilderPendingWithdrawals_eq {pre : BeaconState preset .hegota}
    {out : BuilderPendingWithdrawals} (computed : computeBuilderPendingWithdrawals pre = .ok out) :
    ∃ quorum, getBuilderPaymentQuorumThreshold pre = .ok quorum ∧
      out.data.toList = (pre.builderPendingWithdrawals (by decide)).data.toList ++
        ((pre.builderPendingPayments (by decide)).elements.toList.filter
          fun (payment : BuilderPendingPayment) =>
            payment.withdrawal.amount != (0 : Gwei) &&
              match getBuilder pre (by decide) payment.withdrawal.builderIndex with
              | .ok builder =>
                !((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains
                    builder.pubkey &&
                  decide (quorum ≤ payment.weight)
              | .error _ => false).map (·.withdrawal) := by
  unfold computeBuilderPendingWithdrawals at computed
  simp only [bind, Except.bind] at computed
  split at computed
  · cases computed
  rename_i quorum threshold
  split at computed
  · cases computed
  rename_i withdrawals folded
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  simp only [liftAccessor, Except.mapError] at threshold
  split at threshold
  · cases threshold
  rename_i q read
  simp only [Except.ok.injEq] at threshold
  subst threshold
  refine ⟨_, read, ?_⟩
  rw [← Array.foldlM_toList, Vector.toList_toArray] at folded
  exact foldlM_builderPendingWithdrawals folded

/-- The payment slots of a successful step: a slot without a bid stays as it was.

A slot with a bid stays if its builder registered, and becomes empty otherwise. -/
private theorem computeBuilderPendingPayments_get {pre : BeaconState preset .hegota}
    {out : BuilderPendingPayments preset} (computed : computeBuilderPendingPayments pre = .ok out)
    (i : Nat) (inside : i < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    let payment := (pre.builderPendingPayments (by decide)).elements[i]
    (payment.withdrawal.amount = 0 ∧ out.elements[i] = payment) ∨
      (payment.withdrawal.amount ≠ 0 ∧ ∃ builder,
        getBuilder pre (by decide) payment.withdrawal.builderIndex = .ok builder ∧
        out.elements[i] =
          if ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains builder.pubkey then
            payment
          else .empty) := by
  intro payment
  unfold computeBuilderPendingPayments at computed
  simp only [bind, Except.bind] at computed
  split at computed
  · cases computed
  rename_i payments mapped
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  -- Slot `i` of the result is the step at slot `i`.
  have step := vector_mapM_ok_getElem mapped i inside
  change _ = Except.ok payments[i] at step
  show _ ∨ _
  by_cases empty : payment.withdrawal.amount = 0
  · left
    refine ⟨empty, ?_⟩
    simp only [payment, empty, beq_self_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at step
    exact step.symm
  · right
    refine ⟨empty, ?_⟩
    simp only [payment, beq_iff_eq, empty, ↓reduceIte] at step
    cases read : getBuilder pre (by decide) payment.withdrawal.builderIndex with
    | error e => simp [payment, read, liftAccessor, Except.mapError] at step
    | ok builder =>
      simp only [payment, read, liftAccessor, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at step
      exact ⟨builder, rfl, step.symm⟩

/-- A successful upgrade to PQ stores the builder payments and withdrawals that its steps compute.
-/
private theorem upgradeToPq_builderPieces {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    ∃ payments withdrawals, computeBuilderPendingPayments pre = .ok payments ∧
      computeBuilderPendingWithdrawals pre = .ok withdrawals ∧
      post.builderPendingPayments (by decide) = payments ∧
      post.builderPendingWithdrawals (by decide) = withdrawals := by
  unfold upgradeToPq at upgraded
  simp only [bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  split at upgraded
  · cases upgraded
  rename_i payments computedPayments
  split at upgraded
  · cases upgraded
  rename_i withdrawals computedWithdrawals
  split at upgraded
  · cases upgraded
  simp only [pure, Except.pure, Except.ok.injEq] at upgraded
  subst upgraded
  exact ⟨payments, withdrawals, computedPayments, computedWithdrawals, rfl, rfl⟩

/-- After a successful upgrade to PQ, the builder withdrawals keep the existing ones, in order.

The withdrawal of each payment slot that settles follows them, in slot order.

A slot settles if it holds a bid, its builder did not register, and it reaches the payment quorum.

This is the settlement rule of [EIP-8530] at the fork.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/
theorem upgradeToPq_builderPendingWithdrawals {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    ∃ quorum, getBuilderPaymentQuorumThreshold pre = .ok quorum ∧
      (post.builderPendingWithdrawals (by decide)).data.toList =
        (pre.builderPendingWithdrawals (by decide)).data.toList ++
          ((pre.builderPendingPayments (by decide)).elements.toList.filter
            fun (payment : BuilderPendingPayment) =>
              payment.withdrawal.amount != (0 : Gwei) &&
                match getBuilder pre (by decide) payment.withdrawal.builderIndex with
                | .ok builder =>
                  !((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains
                      builder.pubkey &&
                    decide (quorum ≤ payment.weight)
                | .error _ => false).map (·.withdrawal) := by
  obtain ⟨_, withdrawals, _, computed, _, stored⟩ := upgradeToPq_builderPieces upgraded
  rw [stored]
  exact computeBuilderPendingWithdrawals_eq computed

/-- After a successful upgrade to PQ, a payment slot without a bid stays as it was.

A slot with a bid stays if its builder registered.

Otherwise it becomes the empty payment, whatever its weight.

This is the clearing rule of [EIP-8530] at the fork.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/
theorem upgradeToPq_builderPendingPayments {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (i : Nat) (inside : i < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    let payment := (pre.builderPendingPayments (by decide)).elements[i]
    (payment.withdrawal.amount = 0 ∧
        (post.builderPendingPayments (by decide)).elements[i] = payment) ∨
      (payment.withdrawal.amount ≠ 0 ∧ ∃ builder,
        getBuilder pre (by decide) payment.withdrawal.builderIndex = .ok builder ∧
        (post.builderPendingPayments (by decide)).elements[i] =
          if ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains builder.pubkey then
            payment
          else .empty) := by
  obtain ⟨payments, _, computed, _, stored, _⟩ := upgradeToPq_builderPieces upgraded
  rw [stored]
  exact computeBuilderPendingPayments_get computed i inside

end EthLib.Consensus
