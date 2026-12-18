module

public import EthLib.Base.Except
public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Transition.BuilderPayments
public import EthLib.Serialization.Proofs.Ssz.Typed.Rooted

/-!
# Proofs: the epoch step of the builder payments

After the step, the first half of the payments is the old second half.

The second half then holds the payment of no bid.

The withdrawals queue gains the withdrawals of the old first half that reach the quorum, in order.

The step keeps every other field of the state.

With no block in between, the next step pays the old second half at its quorum and empties all.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- A position of the first epoch takes the payment one epoch later. -/
theorem getElem_shiftPayments_early (payments : BuilderPendingPayments preset) {position : Nat}
    (early : position < preset.SLOTS_PER_EPOCH.toNat) :
    (shiftPayments payments)[position]'(by omega) =
      payments[position + preset.SLOTS_PER_EPOCH.toNat]'(by omega) := by
  change (shiftPayments payments).elements[position] = _
  simp [shiftPayments, early]

/-- A position of the second epoch holds the payment of no bid. -/
theorem getElem_shiftPayments_late (payments : BuilderPendingPayments preset) {position : Nat}
    (late : preset.SLOTS_PER_EPOCH.toNat ≤ position)
    (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    (shiftPayments payments)[position] = BuilderPendingPayment.empty := by
  change (shiftPayments payments).elements[position] = _
  simp [shiftPayments, Nat.not_lt.mpr late]

/-- The step appends the released withdrawals to the queue and moves the payments by one epoch. -/
theorem processBuilderPendingPayments_spec {state after : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The step on the pending payments takes `state` to `after`.
    (computed : processBuilderPendingPayments state gloas = .ok after) :
    -- The quorum of `state` is some `quorum`.
    ∃ quorum, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- The queue gains the withdrawals of the payments of the first epoch that reach the quorum.
      (after.builderPendingWithdrawals gloas).data.toList =
        (state.builderPendingWithdrawals gloas).data.toList ++
          releasedPayments (state.builderPendingPayments gloas).elements.toList
            preset.SLOTS_PER_EPOCH.toNat quorum ∧
      -- The payments move by one epoch.
      after.builderPendingPayments gloas = shiftPayments (state.builderPendingPayments gloas) := by
  unfold processBuilderPendingPayments at computed
  obtain ⟨quorum, found, rest⟩ := bind_ok_iff.mp computed
  cases rest
  exact ⟨quorum, found, by simp, rfl⟩

/-- With a quorum, the step appends the released withdrawals and moves the payments by one epoch. -/
theorem processBuilderPendingPayments_eq_ok_of_quorum {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {quorum : Gwei}
    -- The quorum of `state` is `quorum`.
    (computed : getBuilderPaymentQuorumThreshold state = .ok quorum) :
    -- The step succeeds, and every field of the state but the two below stays.
    processBuilderPendingPayments state gloas = .ok { state with
      -- The queue gains the withdrawals of the payments of the first epoch that reach the quorum.
      builderPendingWithdrawals := fun _ => ⟨(state.builderPendingWithdrawals gloas).data ++
        (releasedPayments (state.builderPendingPayments gloas).elements.toList
          preset.SLOTS_PER_EPOCH.toNat quorum).toArray⟩
      -- The payments move by one epoch.
      builderPendingPayments := fun _ => shiftPayments (state.builderPendingPayments gloas) } := by
  simp [processBuilderPendingPayments, computed, bind, Except.bind, pure, Except.pure]

/-- When the quorum fails, the step fails with its error. -/
theorem processBuilderPendingPayments_eq_error {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {error : AccessorError}
    (failed : getBuilderPaymentQuorumThreshold state = .error error) :
    processBuilderPendingPayments state gloas = .error error := by
  simp [processBuilderPendingPayments, failed, bind, Except.bind]

/-- The step changes only the queue of builder withdrawals and the pending payments. -/
theorem processBuilderPendingPayments_eq {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork}
    (computed : processBuilderPendingPayments state gloas = .ok after) :
    after = { state with
      builderPendingWithdrawals := after.builderPendingWithdrawals
      builderPendingPayments := after.builderPendingPayments } := by
  unfold processBuilderPendingPayments at computed
  obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rfl

/-- The payments after one shift are the old second epoch, then empty payments. -/
theorem shiftPayments_elements_toList (payments : BuilderPendingPayments preset) :
    (shiftPayments payments).elements.toList =
      payments.elements.toList.drop preset.SLOTS_PER_EPOCH.toNat ++
        List.replicate preset.SLOTS_PER_EPOCH.toNat BuilderPendingPayment.empty := by
  apply List.ext_getElem (by simp [Nat.two_mul])
  intro position inside _
  simp only [Vector.length_toList] at inside
  rw [Vector.getElem_toList, List.getElem_append]
  split
  · rename_i early
    simp only [List.length_drop, Vector.length_toList] at early
    have moved := getElem_shiftPayments_early payments
      (by omega : position < preset.SLOTS_PER_EPOCH.toNat)
    simp only [List.getElem_drop, Vector.getElem_toList,
      Nat.add_comm preset.SLOTS_PER_EPOCH.toNat position]
    exact moved
  · rename_i late
    simp only [List.length_drop, Vector.length_toList] at late
    simp only [List.getElem_replicate]
    exact getElem_shiftPayments_late payments (by omega) inside

/-- After a shift, the payments released at a quorum are those of the old second epoch. -/
theorem releasedPayments_shiftPayments (payments : BuilderPendingPayments preset)
    (quorum : Gwei) :
    releasedPayments (shiftPayments payments).elements.toList
        preset.SLOTS_PER_EPOCH.toNat quorum =
      releasedPayments (payments.elements.toList.drop preset.SLOTS_PER_EPOCH.toNat)
        preset.SLOTS_PER_EPOCH.toNat quorum := by
  have length_drop :
      (payments.elements.toList.drop preset.SLOTS_PER_EPOCH.toNat).length =
        preset.SLOTS_PER_EPOCH.toNat := by
    simp only [List.length_drop, Vector.length_toList]
    omega
  unfold releasedPayments
  rw [shiftPayments_elements_toList, List.take_left' length_drop,
    List.take_of_length_le (by omega)]

/-- Two shifts empty every payment. -/
theorem getElem_shiftPayments_shiftPayments (payments : BuilderPendingPayments preset)
    {position : Nat} (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    (shiftPayments (shiftPayments payments))[position] = BuilderPendingPayment.empty := by
  by_cases early : position < preset.SLOTS_PER_EPOCH.toNat
  · rw [getElem_shiftPayments_early _ early]
    exact getElem_shiftPayments_late payments (by omega) (by omega)
  · exact getElem_shiftPayments_late _ (by omega) inside

/-- Payments that are all empty have the list of empty payments. -/
private theorem elements_toList_eq_replicate_empty {payments : BuilderPendingPayments preset}
    (empty : ∀ position (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
      payments[position] = BuilderPendingPayment.empty) :
    payments.elements.toList =
      List.replicate (2 * preset.SLOTS_PER_EPOCH.toNat) BuilderPendingPayment.empty := by
  apply List.ext_getElem (by simp)
  intro position inside _
  simp only [Vector.length_toList] at inside
  rw [Vector.getElem_toList, List.getElem_replicate]
  exact empty position inside

/-- A shift keeps payments that are all empty. -/
theorem shiftPayments_eq_self_of_empty {payments : BuilderPendingPayments preset}
    (empty : ∀ position (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
      payments[position] = BuilderPendingPayment.empty) :
    shiftPayments payments = payments := by
  apply Serialization.Ssz.RootedVector.ext
  apply Vector.toList_inj.mp
  rw [shiftPayments_elements_toList, elements_toList_eq_replicate_empty empty,
    List.drop_replicate, List.replicate_append_replicate]
  congr 1
  omega

/-- At the next step, the queue gains the payments of the old second epoch that reach the quorum. -/
theorem builderPendingWithdrawals_of_processBuilderPendingPayments_twice
    {state after mid next : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first step on the pending payments takes `state` to `after`.
    (first : processBuilderPendingPayments state gloas = .ok after)
    -- The payments of `mid` are those of `after`, as in an epoch with no block.
    (kept : mid.builderPendingPayments gloas = after.builderPendingPayments gloas)
    -- The next step takes `mid` to `next`.
    (step : processBuilderPendingPayments mid gloas = .ok next) {quorum : Gwei}
    -- The quorum of `mid`, the state at the next step, is `quorum`.
    (found : getBuilderPaymentQuorumThreshold mid = .ok quorum) :
    -- The queue of `next` is that of `mid`, then the withdrawals released below.
    (next.builderPendingWithdrawals gloas).data.toList =
      (mid.builderPendingWithdrawals gloas).data.toList ++
        -- They are of the payments of the second epoch of `state` that reach the quorum.
        releasedPayments
          ((state.builderPendingPayments gloas).elements.toList.drop
            preset.SLOTS_PER_EPOCH.toNat)
          preset.SLOTS_PER_EPOCH.toNat quorum := by
  obtain ⟨-, -, -, shifted⟩ := processBuilderPendingPayments_spec first
  obtain ⟨quorum', found', withdrawals, -⟩ := processBuilderPendingPayments_spec step
  rw [found] at found'
  cases found'
  rw [withdrawals, kept, shifted, releasedPayments_shiftPayments]

/-- At the next step every payment becomes empty, when nothing in between changes the payments. -/
theorem getElem_builderPendingPayments_of_processBuilderPendingPayments_twice
    {state after mid next : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    (first : processBuilderPendingPayments state gloas = .ok after)
    (kept : mid.builderPendingPayments gloas = after.builderPendingPayments gloas)
    (step : processBuilderPendingPayments mid gloas = .ok next)
    {position : Nat} (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    (next.builderPendingPayments gloas)[position] = BuilderPendingPayment.empty := by
  obtain ⟨-, -, -, shifted⟩ := processBuilderPendingPayments_spec first
  obtain ⟨-, -, -, shiftedAgain⟩ := processBuilderPendingPayments_spec step
  rw [shiftedAgain, kept, shifted]
  exact getElem_shiftPayments_shiftPayments _ inside

/-- With a positive quorum, the step keeps a state whose payments are all empty. -/
theorem processBuilderPendingPayments_eq_ok_self_of_empty_of_pos
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {quorum : Gwei}
    (found : getBuilderPaymentQuorumThreshold state = .ok quorum) (least : 0 < quorum)
    (empty : ∀ position (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
      (state.builderPendingPayments gloas)[position] = BuilderPendingPayment.empty) :
    processBuilderPendingPayments state gloas = .ok state := by
  -- No empty payment reaches a positive quorum, so nothing is released.
  have none :
      releasedPayments (state.builderPendingPayments gloas).elements.toList
        preset.SLOTS_PER_EPOCH.toNat quorum = [] := by
    have below : ¬ quorum ≤ BuilderPendingPayment.empty.weight := UInt64.not_le.mpr least
    simp [releasedPayments, elements_toList_eq_replicate_empty empty, List.take_replicate, below]
  rw [processBuilderPendingPayments_eq_ok_of_quorum found, none,
    shiftPayments_eq_self_of_empty empty]
  simp

/-- On a preset with a positive quorum, the step keeps a state whose payments are all empty. -/
theorem processBuilderPendingPayments_eq_ok_self_of_empty
    (positive : preset.PaymentQuorumPositive)
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {quorum : Gwei}
    (found : getBuilderPaymentQuorumThreshold state = .ok quorum)
    (empty : ∀ position (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
      (state.builderPendingPayments gloas)[position] = BuilderPendingPayment.empty) :
    processBuilderPendingPayments state gloas = .ok state :=
  processBuilderPendingPayments_eq_ok_self_of_empty_of_pos found
    (getBuilderPaymentQuorumThreshold_pos positive found) empty

end EthLib.Consensus
