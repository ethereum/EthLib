module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.MeterRules
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.Validity

/-!
# Proofs: the gas counts of a transaction from Glamsterdam

From Glamsterdam, a transaction splits its gas into execution gas and a reservoir of state gas.

The block then counts the execution gas and the state gas of the transaction apart.

[EIP-8037][eip8037] defines the reservoir and the two counts.

[EIP-7825][eip7825] sets the cap of `2^24` that EIP-8037 keeps for execution gas.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The message of a transaction -/

/-- The meter `b` keeps the starting reservoir of `a`, and holds at most its execution gas.

That gas counts the gas left, the spill and the committed spill. -/
private def Spends (a b : StateGasMeter) : Prop :=
  b.grant = a.grant ∧ b.gasLeft + b.spill + b.committed ≤ a.gasLeft + a.spill + a.committed

/-- A meter that spends from another that spends is one that spends. -/
private theorem Spends.trans {a b c : StateGasMeter} (hab : Spends a b) (hbc : Spends b c) :
    Spends a c :=
  ⟨hbc.1.trans hab.1, Nat.le_trans hbc.2 hab.2⟩

/-- A charge of execution gas spends. -/
private theorem Spends.charge {meter after : StateGasMeter} {amount : Nat}
    (h : GasMeter.charge meter amount = .ok after) : Spends meter after := by
  simp only [GasMeter.charge, StateGasMeter.charge] at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, by dsimp only; omega⟩

/-- A charge of state gas spends. -/
private theorem Spends.chargeState {meter after : StateGasMeter} {amount : Nat}
    (h : GasMeter.chargeState meter amount = .ok after) : Spends meter after := by
  simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h
  split at h
  · cases h
    exact ⟨rfl, Nat.le_refl _⟩
  · split at h
    · cases h
      exact ⟨rfl, by dsimp only; omega⟩
    · cases h

/-- A commit spends. -/
private theorem Spends.commit (meter : StateGasMeter) : Spends meter (GasMeter.commit meter) :=
  ⟨rfl, by simp only [GasMeter.commit, StateGasMeter.commit]; omega⟩

/-- The starting reservoir of a message counts as state gas, and it leaves at most its gas. -/
private theorem processMessageCall_gas {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output) :
    (message.reservoir : Int) ≤ output.reservoir + output.stateGasUsed ∧
      (output.gasLeft + output.reservoir : Int) + output.stateGasUsed ≤
        message.gas + message.reservoir := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      simp only [CallOutput.ofHalt]
      omega
  rename_i first hfirst
  obtain ⟨hgrant0, hspent0⟩ := meter_prepareFirstFrame (Q := Spends) (fun _ => ⟨rfl, Nat.le_refl _⟩)
    Spends.trans Spends.charge Spends.chargeState Spends.commit hfirst
  have hgas := gas_prepareFirstFrame hfirst
  simp only [GasMeter.start, StateGasMeter.start] at hgrant0 hspent0
  have finish : ∀ (evm : Evm fork StateGasMeter) (refund : Nat) touched,
      evm.gas.grant = first.meter.grant → evm.gas.committed = first.meter.committed →
      GasMeter.gasHeld evm.gas ≤ first.message.gas →
      (message.reservoir : Int) ≤ (CallOutput.ofFrame evm refund touched).reservoir +
          (CallOutput.ofFrame evm refund touched).stateGasUsed ∧
        ((CallOutput.ofFrame evm refund touched).gasLeft +
            (CallOutput.ofFrame evm refund touched).reservoir : Int) +
          (CallOutput.ofFrame evm refund touched).stateGasUsed ≤
        message.gas + message.reservoir := by
    intro evm refund touched hg hc hheld
    rw [hgas] at hheld
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at hheld
    have hr : (CallOutput.ofFrame evm refund touched).reservoir = evm.gas.reservoir :=
      reservoir_ofFrame evm refund touched
    have hl : (CallOutput.ofFrame evm refund touched).gasLeft = evm.gas.gasLeft :=
      gasLeft_ofFrame evm refund touched
    have hs : (CallOutput.ofFrame evm refund touched).stateGasUsed =
        StateGasMeter.stateGasUsed evm.gas := stateGasUsed_ofFrame evm refund touched
    rw [hr, hl, hs]
    simp only [StateGasMeter.stateGasUsed]
    omega
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have hg := Evm.StateGasMeter.processCreateMessage_grant hrun
    have hc := Evm.StateGasMeter.processCreateMessage_committed hrun
    exact finish evm _ _ hg hc used
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have hg := Evm.StateGasMeter.processMessage_grant hrun
    have hc := Evm.StateGasMeter.processMessage_committed hrun
    exact finish evm _ _ hg hc used

/-- The reservoir that the message of a transaction starts with counts as state gas at its end.
-/
theorem processMessageCall_reservoir_le {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output) :
    -- The message keeps its starting reservoir, so that reservoir counts as state gas.
    (message.reservoir : Int) ≤ output.reservoir + output.stateGasUsed :=
  (processMessageCall_gas h).1

/-- The message of a transaction leaves at most the gas it is given.

What it leaves is the execution gas left, the reservoir left and the net state gas used.

What it is given is its execution gas and its reservoir. -/
theorem processMessageCall_spent_le {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output) :
    (output.gasLeft + output.reservoir : Int) + output.stateGasUsed ≤
      message.gas + message.reservoir :=
  (processMessageCall_gas h).2

/-! ## The counts of the block from Glamsterdam -/

/-- From Glamsterdam, a valid transaction adds at most its capped gas limit to the execution gas.

That cap is `2^24`, the cap of EIP-7825 that EIP-8037 keeps for execution gas. -/
theorem processTransaction_blockGas_execution_le_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (hGlam : .glamsterdam ≤ fork)
    (hValid : validateTransaction fork included.sender tx = .ok included.intrinsicGas)
    (h : processTransaction env block included tx = .ok out) :
    out.blockGas.execution ≤ executionCapacity fork tx := by
  obtain ⟨hIntrinsic, hMin, -, -, -, hAfter⟩ := validateTransaction_ok hValid
  obtain ⟨-, hMax⟩ := hAfter hGlam
  have hI := intrinsicGas_le_minimumGas fork included.sender tx
  have hFloor := calldataFloor_le_minimumGas (Nat.le_trans (by decide) hGlam) included.sender tx
  obtain ⟨_, _, message, output, -, -, hMessage, hOutput, -, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam (processTransaction_lt_hegota h) h
  have hsum := allocateGas_add fork tx included.intrinsicGas
  have hexec := allocateGas_execution_le hGlam tx included.intrinsicGas
  have hmg := gas_transactionMessage hMessage
  have hres := processMessageCall_reservoir_le hOutput
  dsimp only at hres
  rw [hBlock]
  simp only [executionCapacity, hGlam, Bool.false_eq_true, ↓reduceIte]
  rw [← hIntrinsic] at hI
  simp only [GasCosts.TX_MAX_GAS_LIMIT] at hMax hexec ⊢
  omega

/-- From Glamsterdam, a transaction that runs adds at most its gas limit to the state gas. -/
theorem processTransaction_blockGas_state_le_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (hGlam : .glamsterdam ≤ fork) (h : processTransaction env block included tx = .ok out) :
    out.blockGas.state ≤ tx.gas.toNat := by
  obtain ⟨_, _, message, output, -, -, hMessage, hOutput, -, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam (processTransaction_lt_hegota h) h
  have hsum := allocateGas_add fork tx included.intrinsicGas
  have hmg := gas_transactionMessage hMessage
  have hheld := processMessageCall_spent_le hOutput
  dsimp only at hheld
  rw [hmg] at hheld
  rw [hBlock]
  dsimp only
  omega

/-- From Glamsterdam, a transaction adds as state gas at most its gas used before its refund. -/
theorem processTransaction_stateGas_le_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (hGlam : .glamsterdam ≤ fork) (h : processTransaction env block included tx = .ok out) :
    let gas := allocateGas fork tx included.intrinsicGas
    -- The run named here is that of the transaction: its target, paid state, message and call.
    ∃ target bought message output,
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce tx =
        .ok target ∧
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      transactionMessage env ⟨included.sender, included.gasPrice, fun _ => tx.blobHashes, some⟩
          included.sender target gas.execution tx = .ok message ∧
      processMessageCall (Meter := StateGasMeter) env.chainId.toNat
          { message with reservoir := gas.reservoir } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- A net state gas below zero counts as 0, so the bound holds for it too.
      out.blockGas.state = output.stateGasUsed.toNat ∧
      -- The gas used before the refund is the gas limit minus the gas left and the reservoir left.
      --
      -- The execution gas of the block is that gas used minus the state gas.
      --
      -- So it never floors at zero.
      --
      -- Another theorem proves that the gas left and the reservoir left never exceed the gas limit.
      out.blockGas.state ≤ tx.gas.toNat - (output.gasLeft + output.reservoir) := by
  obtain ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, -, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam (processTransaction_lt_hegota h) h
  refine ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, ?_, ?_⟩
  · rw [hBlock]
  -- The run leaves at most what it is given, the gas limit less the intrinsic gas.
  have hsum := allocateGas_add fork tx included.intrinsicGas
  have hmg := gas_transactionMessage hMessage
  have hheld := processMessageCall_spent_le hOutput
  dsimp only at hheld
  rw [hmg] at hheld
  rw [hBlock]
  dsimp only
  omega

/-- From Glamsterdam, a transaction adds to each gas count at most five fourths of its gas used.

The gas used is counted after the refund, which is at most a fifth of the gas before it. -/
theorem processTransaction_blockGas_le_gasUsed_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (hGlam : .glamsterdam ≤ fork) (h : processTransaction env block included tx = .ok out) :
    4 * out.blockGas.execution ≤ 5 * out.gasUsed ∧
      4 * out.blockGas.state ≤ 5 * out.gasUsed := by
  obtain ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, hUsed,
      hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam (processTransaction_lt_hegota h) h
  obtain ⟨target', bought', message', output', hTarget', hBought', hMessage', hOutput', -,
      hState⟩ := processTransaction_stateGas_le_of_glamsterdam hGlam h
  -- Both runs are the run of the transaction.
  cases Except.ok.inj (hTarget.symm.trans hTarget')
  cases Except.ok.inj (hBought.symm.trans hBought')
  cases Except.ok.inj (hMessage.symm.trans hMessage')
  cases Except.ok.inj (hOutput.symm.trans hOutput')
  rw [hBlock] at hState ⊢
  rw [hUsed]
  dsimp only at hState ⊢
  omega

end EthLib.Execution.Transactions
