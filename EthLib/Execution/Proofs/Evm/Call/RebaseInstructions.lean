module

public import EthLib.Execution.Proofs.Evm.Call.RebaseParts

/-!
# Proofs: each instruction that sends no message on a rebased frame

Each instruction that sends no message runs on the rebased frame as on the fresh frame.

Its result agrees with the result of the fresh frame, up to the meter of a halt.

SSTORE refills the state gas of a slot set from zero and cleared again in the same transaction.

It runs alike when the fresh spill covers that refill, or when the first meter has no spill.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ExceptRel Fork)

variable {fork : Fork} (first : StateGasMeter) (gas : Nat)

/-- A run of an instruction on the rebased frame agrees with its run on the fresh frame. -/
abbrev RunsRebased (run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))
    (e : Evm fork StateGasMeter) : Prop :=
  ExceptRel (RebasedFrame first gas) (run e) (run (e.rebaseTop first gas))

set_option hygiene false in
/-- Pick the instruction of an opcode from a table, for each opcode. -/
local macro "pick_tac " table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, reduceCtorEq] at hf
  all_goals (try split at hf) <;> cases hf))

/-- Each instruction of the stack, and KECCAK256, agrees on the rebased frame. -/
theorem stackOnly_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : stackOnlyStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac stackOnlyStep
  all_goals
    unfold RunsRebased
    try simp only [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN,
      swapN, dupnStep, swapnStep, exchangeStep]
    rebase_top_step

/-- Each instruction that moves or reads the program counter agrees on the rebased frame. -/
theorem controlFlow_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : controlFlowStep op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac controlFlowStep
  all_goals
    unfold RunsRebased
    try simp only [stopStep, jumpStep, jumpiStep, jumpdestStep]
    rebase_top_step

/-- Each instruction of memory and of the call data agrees on the rebased frame. -/
theorem memoryData_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : memoryDataStep op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac memoryDataStep
  all_goals
    unfold RunsRebased
    try simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, copyToMemory,
      returndatacopyStep]
    rebase_top_step

/-- RETURN and REVERT agree on the rebased frame. -/
theorem returnOp_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : returnOpStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac returnOpStep
  all_goals
    unfold RunsRebased
    try simp only [returnStep, revertStep, haltWithOutput]
    rebase_top_step

/-- Each instruction that reads the environment agrees on the rebased frame. -/
theorem environment_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : environmentStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac environmentStep
  all_goals
    unfold RunsRebased
    try simp only [blockhashStep, blobhashStep]
    rebase_top_step

/-- Each instruction that reads an account agrees on the rebased frame. -/
theorem account_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : accountStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac accountStep
  all_goals
    unfold RunsRebased
    try simp only [balanceStep, extcodehashStep, extcodesizeStep, extcodecopyStep]
    rebase_top_step

/-- TLOAD and TSTORE agree on the rebased frame. -/
theorem transient_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : transientStorageStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac transientStorageStep
  all_goals
    unfold RunsRebased
    try simp only [tloadStep, tstoreStep, vouchStep]
    rebase_top_step

/-- Each LOG instruction agrees on the rebased frame. -/
theorem log_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : logOpStep op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac logOpStep
  unfold RunsRebased
  try simp only [logStep]
  rebase_top_step

/-- SELFDESTRUCT agrees on the rebased frame. -/
theorem selfdestruct_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : selfdestructOpStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac selfdestructOpStep
  unfold RunsRebased
  simp only [selfdestructStep, finishSelfdestruct]
  rebase_top_step

/-- APPROVE agrees on the rebased frame. -/
theorem approve_rebased (e : Evm fork StateGasMeter) : RunsRebased first gas approveStep e := by
  unfold RunsRebased
  simp only [approveStep]
  rebase_top_step

/-- TXPARAM agrees on the rebased frame: the rebase keeps the reservoir. -/
theorem txparam_rebased (e : Evm fork StateGasMeter) : RunsRebased first gas txparamStep e := by
  unfold RunsRebased
  simp only [txparamStep]
  rebase_top_step

/-- FRAMEDATALOAD agrees on the rebased frame. -/
theorem framedataload_rebased (e : Evm fork StateGasMeter) :
    RunsRebased first gas framedataloadStep e := by
  unfold RunsRebased
  simp only [framedataloadStep]
  rebase_top_step

/-- A copy of frame data agrees on the rebased frame. -/
theorem frameCopy_rebased (base : Nat) (data : FrameView → Base.U256 → Option ByteArray)
    (e : Evm fork StateGasMeter) : RunsRebased first gas (frameCopy base data) e := by
  unfold RunsRebased
  simp only [frameCopy]
  rebase_top_step

/-- FRAMEPARAM agrees on the rebased frame. -/
theorem frameparam_rebased (e : Evm fork StateGasMeter) :
    RunsRebased first gas frameparamStep e := by
  unfold RunsRebased
  simp only [frameparamStep]
  rebase_top_step

/-- HASCLAIM agrees on the rebased frame. -/
theorem hasclaim_rebased (e : Evm fork StateGasMeter) : RunsRebased first gas hasclaimStep e := by
  unfold RunsRebased
  simp only [hasclaimStep]
  rebase_top_step

/-- Each instruction of a frame transaction agrees on the rebased frame. -/
theorem frame_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : frameStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac frameStep
  all_goals first
    | with_reducible exact approve_rebased first gas e
    | with_reducible exact txparam_rebased first gas e
    | with_reducible exact framedataload_rebased first gas e
    | with_reducible exact frameCopy_rebased first gas _ _ e
    | with_reducible exact frameparam_rebased first gas e
    | with_reducible exact hasclaim_rebased first gas e

/-- SETSELFDELEGATE agrees on the rebased frame. -/
theorem selfdelegate_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : setselfdelegateOpStep fork op = some f) (e : Evm fork StateGasMeter) :
    RunsRebased first gas f e := by
  pick_tac setselfdelegateOpStep
  unfold RunsRebased
  -- The parts are taken one at a time, since the whole unfolded step is slow to simplify.
  simp only [setselfdelegateStep, Evm.message_rebaseTop, popWord_rebaseTop]
  split
  · rfl
  cases popWord e with
  | error => rfl
  | ok p =>
    simp only [Base.map_ok, Base.ok_bind, chargeGas_rebaseTop]
    cases chargeGas p.2 _ with
    | error => rfl
    | ok e2 =>
      simp only [Base.map_ok, Base.ok_bind, Evm.state_rebaseTop, Evm.message_rebaseTop]
      refine ExceptRel.bind_same fun code _ => ?_
      split
      · rfl
      split
      · rfl
      simp only [chargeGas_rebaseTop]
      cases chargeGas e2 _ with
      | error => rfl
      | ok e3 =>
        simp only [Base.map_ok, Base.ok_bind, Base.pure_eq_ok, ExceptRel.ok_ok,
          Evm.state_rebaseTop]
        exact rebasedFrame_rebaseTop first gas { e3 with state := _, output := _, running := _ }

/-- The fresh spill covers the refill that SSTORE makes, or the first meter has no spill.

SSTORE refills the state gas of a slot when it writes zero there.

The slot is one of the current account, zero before the transaction and not zero now. -/
def RefillCovered (first : StateGasMeter) (evm : Evm fork StateGasMeter) : Prop :=
  first.spill = 0 ∨ ∀ key, evm.state.getStorageOriginal evm.message.currentTarget key = 0 →
    evm.state.getStorage evm.message.currentTarget key ≠ 0 →
      GasCosts.STORAGE_SET_STATE_GAS ≤ evm.gas.spill

/-- SSTORE refills only a slot that was zero before the transaction and is not zero now. -/
theorem sstoreCase_refills {original current new : Base.U256}
    (h : (sstoreCase fork original current new).refills = true) :
    original = 0 ∧ current ≠ 0 := by
  unfold sstoreCase at h
  split at h
  · simp only [decide_eq_true_eq] at h
    exact ⟨h.2.1, h.2.2.1⟩
  · cases h

/-- A pop keeps the meter, the state and the message. -/
theorem popWord_keeps {e : Evm fork StateGasMeter} {p : Base.U256 × Evm fork StateGasMeter}
    (h : popWord e = .ok p) : p.2.gas = e.gas ∧ p.2.state = e.state ∧ p.2.message = e.message := by
  unfold popWord at h
  cases hs : e.stack.pop with
  | error => simp [hs] at h; cases h
  | ok q =>
    simp only [hs, Base.ok_bind, Base.pure_eq_ok, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

/-- The credit of a refill of a slot is nothing or the whole amount. -/
private theorem refillSlot_credit (st : FrameTxState) (address : Base.Address)
    (key : Base.Bytes32) (index amount : Nat) :
    (st.refillSlot address key index amount).2 = 0 ∨
      (st.refillSlot address key index amount).2 = amount := by
  unfold FrameTxState.refillSlot
  split
  · exact .inl rfl
  · dsimp only
    split <;> split <;> simp

/-- A refill for a slot commutes with the rebase when it takes back only fresh spill. -/
theorem refillSlotStateGas_rebaseTop (e : Evm fork StateGasMeter) {address : Base.Address}
    {key : Base.Bytes32} {amount : Nat} (h : first.spill = 0 ∨ amount ≤ e.gas.spill) :
    refillSlotStateGas (e.rebaseTop first gas) address key amount =
      (refillSlotStateGas e address key amount).rebaseTop first gas := by
  unfold refillSlotStateGas
  simp only [Evm.message_rebaseTop, Evm.substate_rebaseTop]
  split
  · exact refillStateGas_rebaseTop first gas e h
  · rename_i view _
    have hc := refillSlot_credit e.substate.frame address key view.index amount
    rcases hr : e.substate.frame.refillSlot address key view.index amount with ⟨fr, credit⟩
    rw [hr] at hc
    simp only at hc
    by_cases h0 : credit = 0
    · simp only [h0, ↓reduceIte]
      cases e
      rfl
    · obtain rfl := hc.resolve_left h0
      simp only [h0, ↓reduceIte, refillStateGas_rebaseTop first gas e h, Evm.gas_rebaseTop]
      cases e
      rfl

/-- SSTORE agrees on the rebased frame when the fresh spill covers its refill. -/
theorem sstore_rebased (e : Evm fork StateGasMeter) (covered : RefillCovered first e) :
    RunsRebased first gas sstoreStep e := by
  unfold RunsRebased
  simp only [sstoreStep, chargeSlotStateGas]
  rebase_top_step
  -- Each branch is past the two pops, which keep the meter, the state and the message.
  all_goals
    obtain ⟨g1, s1, m1⟩ := popWord_keeps ‹popWord e = .ok _›
    obtain ⟨g2, s2, m2⟩ := popWord_keeps ‹popWord (Prod.snd _) = .ok _›
    rw [refillSlotStateGas_rebaseTop first gas _ ?side]
    case side =>
      rcases covered with h | h
      · exact .inl h
      · refine .inr ?_
        unfold sstoreStateRefill
        split
        · rename_i hr
          obtain ⟨ho, hc⟩ := sstoreCase_refills hr
          have hk := h _ (by rw [← m1, ← m2, ← s1, ← s2]; exact ho)
            (by rw [← m1, ← m2, ← s1, ← s2]; exact hc)
          simp only [recordStorageRead, accessStorageKey]
          split <;> simpa [g1, g2] using hk
        · exact Nat.zero_le _
    rebase_top_step

/-- SLOAD agrees on the rebased frame, and SSTORE does when the fresh spill covers its refill. -/
theorem storage_rebased {op : Op}
    {f : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : storageStep op = some f) (e : Evm fork StateGasMeter) (covered : RefillCovered first e) :
    RunsRebased first gas f e := by
  pick_tac storageStep
  · unfold RunsRebased
    simp only [sloadStep]
    rebase_top_step
  · exact sstore_rebased first gas e covered

/-- Each instruction that sends no message agrees on the rebased frame.

The fresh spill must cover the refill of SSTORE, or the first meter must have no spill. -/
theorem instruction_rebased {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hrun : instruction fork op = some run) (e : Evm fork StateGasMeter)
    (covered : RefillCovered first e) : RunsRebased first gas run e := by
  apply instruction_cases hrun <;> intro hf
  · exact stackOnly_rebased first gas hf e
  · exact controlFlow_rebased first gas hf e
  · exact memoryData_rebased first gas hf e
  · exact returnOp_rebased first gas hf e
  · exact environment_rebased first gas hf e
  · exact account_rebased first gas hf e
  · exact storage_rebased first gas hf e covered
  · exact transient_rebased first gas hf e
  · exact log_rebased first gas hf e
  · exact selfdestruct_rebased first gas hf e
  · exact frame_rebased first gas hf e
  · exact selfdelegate_rebased first gas hf e

end EthLib.Execution.Evm
