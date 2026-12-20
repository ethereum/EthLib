module

public import EthLib.Consensus.Proofs.Transition.ParentPayload

/-!
# Proofs: the order of the requests of a parent payload

The requests of a full parent payload run as lists, each list after the one before.

The deposits run first, then the withdrawals and the consolidations.

The builder deposits and the builder exits follow.

At Heze the PQ registrations follow, and from PQ the voluntary exits run last.

[EIP-7732][gloas] runs the requests of the parent payload.

[gloas]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-7732.md#state-transition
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
      ∃ deposited withdrawn consolidated builderDeposited exited registered,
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
          processParentVoluntaryExits config registered requests = .ok after := by
  simp only [processParentRequests, bind_ok_iff]
  constructor
  · rintro ⟨a, h1, b, h2, c, h3, d, h4, e, h5, f, h6, h7⟩
    exact ⟨a, b, c, d, e, f, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨a, b, c, d, e, f, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨a, h1, b, h2, c, h3, d, h4, e, h5, f, h6, h7⟩

end EthLib.Consensus
