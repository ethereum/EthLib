module

public import EthLib.Execution.Proofs.Evm.Call.Overflow
public import EthLib.Execution.Proofs.Evm.Call.BlockState
public import EthLib.Execution.Proofs.Transactions.FrameSupply

/-!
# Proofs: no frame transaction overflows a balance when the supply leaves room

Each step of the frames keeps or lowers the supply, so each call of a frame starts with room.

An approval of payment moves the escrow out of the balance of the payer.

At the end, the payer gets back part of the escrow and the coinbase gets the tip.

Those two credits together are at most the escrow.

So they bring the supply back to at most its value before the transaction.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- An approval keeps or lowers the supply.

An approval of payment needs no payer before it, so the escrow only grows. -/
theorem attemptApproval_supply_le {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    state'.supply ≤ state.supply := by
  have hsum := attemptApproval_escrow h
  -- The payer after the approval is the one before it, or a new one.
  have grows : escrowOf view.env.maxCost st ≤ escrowOf view.env.maxCost st' := by
    unfold attemptApproval at h
    simp only [Id.run] at h
    repeat' split at h
    all_goals simp only [pure, reduceCtorEq, ApprovalOutcome.approved.injEq] at h
    all_goals obtain ⟨-, -, rfl⟩ := h
    all_goals unfold escrowOf
    all_goals repeat' split
    all_goals simp_all
  omega

/-- The supply of the state is at most `bound`, and the state is in the block `parent`. -/
def SupplyAtMost (parent : BlockState) (bound : Nat) (state : TransactionState) : Prop :=
  state.supply ≤ bound ∧ state.blockState = parent

variable {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-- Each step of the frames keeps the supply at most a bound, and the block of the state. -/
theorem frameSteps_supplyAtMost (parent : BlockState) (bound : Nat) :
    FrameSteps fork blockEnv env gasPrice precompiles (SupplyAtMost parent bound) where
  read _ valid := valid
  storageRead _ _ valid := valid
  vouch _ _ _ valid := valid
  clearTransient valid := valid
  withReads valid _ := valid
  claim valid h := by
    -- A claim only reads.
    obtain ⟨hw, hp, -⟩ := proveClaim_sameWrites h
    rw [SupplyAtMost, TransactionState.supply_eq_of_getAccountOptional (hw.getAccountOptional hp)]
    exact ⟨valid.1, hp.trans valid.2⟩
  approve _ valid h := ⟨Nat.le_trans (attemptApproval_supply_le h) valid.1,
    (rel_of_approved (P := fun a b => b.blockState = a.blockState) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) TransactionState.blockState_incrementNonce
      TransactionState.blockState_setAccountBalance h).trans
      valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have hrel :=
      framePrepare_rel (R := fun a b => b.supply = a.supply ∧ b.blockState = a.blockState)
        (fun _ => ⟨rfl, rfl⟩) (fun hab hbc => ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩)
        (fun _ _ => ⟨rfl, rfl⟩) hprep
    exact ⟨Nat.le_trans (supply_processMessage_le hrun) (hrel.1 ▸ valid.1),
      (blockState_processMessage hrun).trans (hrel.2.trans valid.2)⟩
  writePending _ _ _ _ valid := by
    -- The write of the pending codes keeps the supply and the block.
    rw [SupplyAtMost, TransactionState.supply_writePendingCode,
      TransactionState.blockState_writePendingCode]
    exact valid
  setKeyWord _ _ _ valid h := by
    rw [SupplyAtMost, TransactionState.supply_setStorage h,
      TransactionState.blockState_setStorage h]
    exact valid
  setDelegate _ _ valid h := by
    -- A write of code keeps the supply and the block.
    rw [SupplyAtMost, TransactionState.supply_setCode h, TransactionState.blockState_setCode h]
    exact valid
  restore vrun vpoint _ := ⟨by
    rw [TransactionState.supply_restoreTxState (vrun.2.trans vpoint.2.symm)]
    exact vpoint.1, vrun.2⟩

/-- From Glamsterdam, a frame transaction never fails for a balance that would overflow.

The supply before it must leave room.

Each call of a frame starts with at most that supply.

The two credits at the end give back at most the escrow, which the payer paid before. -/
theorem processFrameTransaction_ne_balanceOverflow (hfork : .glamsterdam ≤ fork)
    {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : TransactionState} (room : SupplyRoom fork state.supply) (address : Address) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles ≠ .error (.aborted (.state (.balanceOverflow address))) := by
  intro h
  have steps := frameSteps_supplyAtMost (fork := fork) (blockEnv := blockEnv) (env := env)
    (gasPrice := fees.gasPrice) (precompiles := precompiles) state.blockState state.supply
  unfold processFrameTransaction at h
  rcases bind_eq_error h with h | ⟨run, hrun, h⟩
  -- A frame aborts only in a call that starts with room.
  · rcases steps.runFrames_error _ _ _ _ h (FrameSteps.loopHas_start ⟨Nat.le_refl _, rfl⟩) with
      ⟨index, frame, loop, s, vs, -, ⟨read, prepared, -⟩ | ⟨first, prepared, ran⟩⟩ |
      ⟨index, frame, loop, vs, hclaim⟩
    · exact prepareFirstFrame_ne_state (fun _ h => by cases h) read prepared
    · have hrel := framePrepare_rel (R := fun a b => b.supply = a.supply)
        (fun _ => rfl) (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) prepared
      exact processMessage_ne_balanceOverflow (room.mono (hrel ▸ vs.1)) address ran
    -- A claim aborts only for a missing code, or in a call that starts with room.
    · rcases proveClaim_error hclaim with ⟨se, hse, he⟩ | ⟨_, -, -, ran⟩
      · cases he
        cases TransactionState.error_getCode hse
      · have hs : (loop.state.recordAccountRead (env.tx.resolveTarget frame)).supply ≤
            state.supply := by
          rw [TransactionState.supply_recordAccountRead]
          exact vs.1
        exact processMessage_ne_balanceOverflow (room.mono hs) address ran
  -- After the frames, the supply plus the escrow is the supply before the transaction.
  have vrun := runFrames_escrow hfork _ _ _ run hrun
    (loopEscrow_start (cost := env.maxCost))
  split at h
  · rename_i payer hpayer
    have hesc : escrowOf env.maxCost run.st = env.maxCost := by simp [escrowOf, hpayer]
    rw [hesc] at vrun
    -- The refund and the tip together are at most the escrow.
    have hsplit : ∀ gasUsed, (frameDisbursement env.tx env.maxCost gasUsed baseFee
        blobBaseFee).payerRefund + (frameDisbursement env.tx env.maxCost gasUsed baseFee
          blobBaseFee).priorityFee ≤ env.maxCost := fun _ => by
      simp only [frameDisbursement]
      omega
    have hlt := room.lt
    rcases bind_eq_error h with h | ⟨paid, hpaid, h⟩
    · obtain ⟨e', he', hee⟩ := mapError_eq_error h
      cases hee
      generalize settleFrameGas _ _ _ _ _ = settlement at he'
      have hs := hsplit settlement.gasUsed
      generalize frameDisbursement env.tx env.maxCost settlement.gasUsed baseFee blobBaseFee =
        split at he' hs
      refine TransactionState.createEther_ne_balanceOverflow ?_ address he'
      have := Nat.mod_le split.payerRefund (2 ^ 256)
      rw [BitVec.toNat_ofNat]
      omega
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · obtain ⟨e', he', hee⟩ := mapError_eq_error h
      cases hee
      have hs1 := TransactionState.supply_createEther (mapError_ok_iff.mp hpaid)
      generalize settleFrameGas _ _ _ _ _ = settlement at he' hs1
      have hs := hsplit settlement.gasUsed
      generalize frameDisbursement env.tx env.maxCost settlement.gasUsed baseFee blobBaseFee =
        split at he' hs1 hs
      refine TransactionState.createEther_ne_balanceOverflow ?_ address he'
      have := Nat.mod_le split.payerRefund (2 ^ 256)
      have := Nat.mod_le split.priorityFee (2 ^ 256)
      rw [hs1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · cases h
  · cases h

end EthLib.Execution.Transactions
