module

public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
import EthLib.Consensus.Proofs.Transition.ParentPayload

/-!
# Proofs: the honest block within the limits on a block

The honest block of the liveness model carries no slashing.

Before PQ it carries no request, and from Fulu no deposit.

So before PQ it is within limits that bound its deposits, and from Fulu within any limits.

From PQ it may carry the requests of a full parent payload.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config}

variable {fork : Fork} {state : BeaconState preset fork} {key : Signatures.SecretKey}
  {vrfSeed : Bytes32} {block : BeaconBlock preset fork}

/-- An honest block names no validator in a slashing. -/
theorem HonestBlock.blockSlashingCount_eq_zero
    (honest : HonestBlock config state key vrfSeed block) : blockSlashingCount block.body = 0 := by
  simp [blockSlashingCount, honest.proposerSlashings, honest.attesterSlashings]

/-- Before PQ, an honest block carries no withdrawal request.

From Gloas the requests are those of the payload of its parent, and it carries none of them. -/
theorem HonestBlock.blockWithdrawalRequests_eq_nil
    (honest : HonestBlock config state key vrfSeed block) (before : fork < .pq) :
    blockWithdrawalRequests block.body = [] := by
  unfold blockWithdrawalRequests
  split
  · rename_i gloas
    obtain ⟨-, withdrawals, -⟩ :=
      ExecutionRequests.isEmpty_iff.mp (honest.noParentRequestsBeforePq gloas before)
    simp [withdrawals]
  · split
    · rename_i gloas electra
      simp [(honest.requests ⟨electra, Nat.lt_of_not_le gloas⟩).2.1]
    · rfl

/-- Before PQ, an honest block runs no deposit request and no consolidation request. -/
theorem HonestBlock.blockRequestCount_eq_zero
    (honest : HonestBlock config state key vrfSeed block) (before : fork < .pq) :
    blockRequestCount block.body = 0 := by
  unfold blockRequestCount
  split
  · rename_i electra
    simp [(honest.requests electra).1, (honest.requests electra).2.2]
  · split
    · rename_i gloas
      obtain ⟨deposits, -, consolidations, -⟩ :=
        ExecutionRequests.isEmpty_iff.mp (honest.noParentRequestsBeforePq gloas before)
      simp [deposits, consolidations]
    · rfl

/-- From Fulu to PQ, an honest block brings in no Gwei of deposits. -/
theorem HonestBlock.blockDepositAmount_eq_zero_of_fusaka
    (honest : HonestBlock config state key vrfSeed block) (fulu : .fusaka ≤ fork)
    (before : fork < .pq) :
    blockDepositAmount block.body = 0 := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) fulu
  unfold blockDepositAmount
  -- It carries no deposit of the deposit contract.
  have first : (if before : fork < .hegota then
      ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum else 0) = 0 := by
    split
    · rename_i heze
      simp [honest.deposits_eq_empty_of_fusaka fulu heze]
    · rfl
  rw [first, Nat.zero_add]
  -- It carries no deposit request, of its own payload or of the payload of its parent.
  split
  · rename_i gloas
    obtain ⟨deposits, -⟩ :=
      ExecutionRequests.isEmpty_iff.mp (honest.noParentRequestsBeforePq gloas before)
    simp [deposits]
  · rename_i gloas
    simp [(honest.requests ⟨electra, Nat.lt_of_not_le gloas⟩).1]

/-- From Fulu, an honest block applies no deposit of the deposit contract. -/
theorem HonestBlock.blockDepositCount_eq_zero_of_fusaka
    (honest : HonestBlock config state key vrfSeed block) (fulu : .fusaka ≤ fork) :
    blockDepositCount block.body = 0 := by
  unfold blockDepositCount
  split
  · rename_i before
    simp [honest.deposits_eq_empty_of_fusaka fulu (Nat.lt_trans before (by decide))]
  · rfl

/-- Before PQ, an honest block is within limits that bound its deposits.

It assumes that the limits bound the Gwei of its deposits and their count.

It assumes that the limit on the load is at least that count, or twice it from Electra.

Its slashings and its withdrawal requests meet any limit. -/
theorem HonestBlock.blockBounded_of_deposits
    (honest : HonestBlock config state key vrfSeed block) (before : fork < .pq)
    {limits : BlockLimits}
    (gwei : blockDepositAmount block.body ≤ limits.deposits)
    (joins : blockDepositCount block.body ≤ limits.joins)
    (load : (if .pectra ≤ fork then 2 else 1) * blockDepositCount block.body ≤ limits.load) :
    BlockBounded limits block.body := by
  refine ⟨gwei, joins, ?_, ?_, ?_⟩
  -- The load counts each deposit once, or twice from Electra, and the block runs no request.
  · unfold blockLoadBound
    rw [honest.blockRequestCount_eq_zero before, Nat.add_zero]
    exact load
  · rw [honest.blockSlashingCount_eq_zero]
    exact Nat.zero_le _
  · rw [honest.blockWithdrawalRequests_eq_nil before]
    exact Nat.zero_le _

/-- Before PQ, an honest block is within limits that leave room for the deposits of one block.

It assumes that the limits bound the Gwei of its deposits.

It assumes that they allow `MAX_DEPOSITS` deposits, and a load of twice that.

The load of the block is at most twice its deposits, and before Electra it is their count. -/
theorem HonestBlock.blockBounded (honest : HonestBlock config state key vrfSeed block)
    (before : fork < .pq) {limits : BlockLimits}
    (gwei : blockDepositAmount block.body ≤ limits.deposits)
    (joins : preset.MAX_DEPOSITS.toNat ≤ limits.joins)
    (load : 2 * preset.MAX_DEPOSITS.toNat ≤ limits.load) :
    BlockBounded limits block.body :=
  honest.blockBounded_of_deposits before gwei
    (Nat.le_trans (blockDepositCount_le block.body) joins)
    (Nat.le_trans
      (Nat.mul_le_mul (by split <;> decide) (blockDepositCount_le block.body)) load)

/-- From Fulu to PQ, an honest block is within any limits. -/
theorem HonestBlock.blockBounded_of_fusaka (honest : HonestBlock config state key vrfSeed block)
    (fulu : .fusaka ≤ fork) (before : fork < .pq) (limits : BlockLimits) :
    BlockBounded limits block.body :=
  honest.blockBounded_of_deposits before
    (by rw [honest.blockDepositAmount_eq_zero_of_fusaka fulu before]; exact Nat.zero_le _)
    (by rw [honest.blockDepositCount_eq_zero_of_fusaka fulu]; exact Nat.zero_le _)
    (by rw [honest.blockDepositCount_eq_zero_of_fusaka fulu]; exact Nat.zero_le _)

/-- From Fulu to PQ, an honest block spends nothing: no deposit comes in and no load rises. -/
theorem HonestBlock.blockSpend_eq_zero_of_fusaka
    (honest : HonestBlock config state key vrfSeed block) (fulu : .fusaka ≤ fork)
    (before : fork < .pq) : blockSpend block.body = 0 := by
  have load : blockLoadBound block.body = 0 := by
    unfold blockLoadBound
    rw [honest.blockRequestCount_eq_zero before, honest.blockDepositCount_eq_zero_of_fusaka fulu,
      Nat.mul_zero]
  unfold blockSpend
  rw [honest.blockDepositAmount_eq_zero_of_fusaka fulu before, load]
  rfl

end EthLib.Consensus
