module

public import EthLib.Consensus.Proofs.Transition.ParentPayload

/-!
# Proofs: the order of the requests of a parent payload

The requests of a full parent payload run as lists, each list after the one before.

The deposits run first, then the withdrawals and the consolidations.

The builder deposits and the builder exits follow.

At Heze the PQ registrations follow, and from PQ the preregistrations, then the voluntary exits.

So from PQ the deposit requests leave only preregistrations stored before the payload.

[EIP-7732][gloas] runs the requests of the parent payload.

[EIP-8205][prereg] adds the preregistrations after the deposits.

[gloas]: https://eips.ethereum.org/EIPS/eip-7732#state-transition
[prereg]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The requests of a parent payload succeed exactly when each list succeeds in its turn.

Each list starts from the state that the list before it leaves. -/
theorem processParentRequests_eq_ok_iff {checks : SignatureChecks}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork} :
    processParentRequests config checks state gloas requests = .ok after ↔
      ∃ deposited withdrawn consolidated builderDeposited exited registered preregistered,
        requests.deposits.data.foldlM
            (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) state = .ok deposited ∧
          requests.withdrawals.data.foldlM
            (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
              .ok withdrawn ∧
          requests.consolidations.data.foldlM
            (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
              .ok consolidated ∧
          (requests.builderDeposits gloas).data.foldlM
            (processBuilderDepositRequest config checks · gloas ·) consolidated =
              .ok builderDeposited ∧
          (requests.builderExits gloas).data.foldlM
            (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
          processParentPqRegistrations exited requests = .ok registered ∧
          processParentPreregistrations registered requests = .ok preregistered ∧
          processParentVoluntaryExits config preregistered requests = .ok after := by
  simp only [processParentRequests, bind_ok_iff]
  constructor
  · rintro ⟨a, h1, b, h2, c, h3, d, h4, e, h5, f, h6, g, h7, h8⟩
    exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨a, h1, b, h2, c, h3, d, h4, e, h5, f, h6, g, h7, h8⟩

/-- From PQ, a deposit request keeps only preregistrations that the state held before it. -/
private theorem processDepositRequest_records_subset (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ∀ record ∈ (after.validatorPreregistrations pq).data,
      record ∈ (state.validatorPreregistrations pq).data := by
  intro record kept
  -- Recording the start index leaves the preregistrations as they are.
  have recordedEq : (recordDepositRequestsStart state request.index).validatorPreregistrations pq =
      state.validatorPreregistrations pq := by
    unfold recordDepositRequestsStart
    split <;> (try split) <;> rfl
  unfold processDepositRequest at computed
  generalize recordDepositRequestsStart state request.index = recorded at computed recordedEq
  rw [← recordedEq]
  dsimp only at computed
  rcases used : usePreregistration recorded request with _ | usedState <;>
    rw [used] at computed
  · -- A rejected deposit leaves the state as it is.
    cases computed
    exact kept
  · -- The pending deposit changes no preregistration.
    obtain ⟨pending, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    -- A preregistration that is used up leaves the others.
    simp only [usePreregistration, pq, ↓reduceDIte] at used
    split at used
    · split at used
      · cases used
        exact (Array.mem_filter.mp kept).1
      · cases used
    · cases used
      exact kept

/-- From PQ, the deposit requests of a payload only use up preregistrations stored before it.

They run before the preregistration requests of the same payload, and add no record.

So the state after the deposits holds only records stored before the payload. -/
theorem processParentRequests_deposits_records (pq : .pq ≤ fork) {checks : SignatureChecks}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    ∃ deposited,
      requests.deposits.data.foldlM
          (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) state = .ok deposited ∧
        ∀ record ∈ (deposited.validatorPreregistrations pq).data,
          record ∈ (state.validatorPreregistrations pq).data := by
  simp only [processParentRequests, bind_ok_iff] at computed
  obtain ⟨deposited, depositsOk, -⟩ := computed
  refine ⟨deposited, depositsOk, ?_⟩
  rw [← Array.foldlM_toList] at depositsOk
  exact foldlM_ok_rel
    (fun a b => ∀ record ∈ (b.validatorPreregistrations pq).data,
      record ∈ (a.validatorPreregistrations pq).data)
    (fun _ _ kept => kept) (fun first second record kept => first record (second record kept))
    (fun _ _ _ step => processDepositRequest_records_subset pq step) depositsOk

end EthLib.Consensus
