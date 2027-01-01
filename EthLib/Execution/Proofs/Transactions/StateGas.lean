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
[eip8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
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

/-- The first frame starts with the reservoir of its message.

Its gas left, spill and committed spill add up to at most the gas of that message. -/
theorem stateGasMeter_prepareFirstFrame
    -- Take the chain id and the message.
    {chainId : Nat} {message : Message fork}
    -- Take the states, the authorizations, the paid first writes and the first frame.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork StateGasMeter}
    -- The first frame of the message is `first`.
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    -- It starts with the reservoir of the message.
    first.meter.grant = message.reservoir ∧
      -- Its gas left, spill and committed spill take at most the gas of the message.
      first.meter.gasLeft + first.meter.spill + first.meter.committed ≤ message.gas :=
  meter_prepareFirstFrame (Q := Spends) (fun _ => ⟨rfl, Nat.le_refl _⟩)
    Spends.trans Spends.charge Spends.chargeState Spends.commit h

/-- The starting reservoir of a message counts as state gas, and it leaves at most its gas. -/
private theorem processMessageCall_gas {chainId : Nat} {message : Message fork}
    -- Take the states, the authorizations, the paid first writes and the output.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call gives `output`.
    (h : processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      .ok output) :
    -- The starting reservoir is at most the reservoir left plus the state gas used.
    (message.reservoir : Int) ≤ output.reservoir + output.stateGasUsed ∧
      -- The gas left, reservoir left and state gas used sum to at most the gas and reservoir sent.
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
  obtain ⟨hgrant0, hspent0⟩ := stateGasMeter_prepareFirstFrame hfirst
  have hgas := gas_prepareFirstFrame hfirst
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
    {overDelegations : Bool}
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The transaction is valid, with its intrinsic gas.
    (hValid : validateTransaction fork included.sender tx = .ok included.intrinsicGas)
    -- It runs to `out`, with precompiles over delegations or not.
    (h : processTransaction env block included tx some
      { precompilesOverDelegations := overDelegations } = .ok out) :
    -- It adds at most its capped gas limit to the execution gas.
    out.blockGas.execution ≤ executionCapacity fork tx := by
  obtain ⟨hIntrinsic, hMin, -, -, -, hAfter⟩ := validateTransaction_ok hValid
  obtain ⟨-, hMax⟩ := hAfter hGlam
  have hI := intrinsicGas_le_minimumGas fork included.sender tx
  have hFloor := calldataFloor_le_minimumGas (Nat.le_trans (by decide) hGlam) included.sender tx
  obtain ⟨_, _, message, output, -, -, hMessage, hOutput, -, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam h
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
    {overDelegations : Bool}
    (hGlam : .glamsterdam ≤ fork) (h : processTransaction env block included tx some
      { precompilesOverDelegations := overDelegations } = .ok out) :
    out.blockGas.state ≤ tx.gas.toNat := by
  obtain ⟨_, _, message, output, -, -, hMessage, hOutput, -, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam h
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
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- The gas past the intrinsic gas splits into the execution gas and the reservoir.
    let gas := allocateGas fork tx included.intrinsicGas
    -- The run of the transaction has a target, a state after buying gas, a message and an output.
    ∃ target bought message output,
      -- The message goes to `target`.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The transaction gives `message`, with the execution gas.
      transactionMessage env
          { origin := included.sender
            gasPrice := included.gasPrice
            blobVersionedHashes := fun _ => tx.blobHashes
            precompiles := some }
          included.sender target gas.execution tx = .ok message ∧
      -- The message call, with the reservoir, gives `output`.
      processMessageCall (Meter := StateGasMeter) env.chainId.toNat
          { message with reservoir := gas.reservoir } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- The block counts the net state gas of the run, with a value below zero counted as 0.
      out.blockGas.state = output.stateGasUsed.toNat ∧
      -- That state gas is at most the gas limit minus the gas left and the reservoir left.
      out.blockGas.state ≤ tx.gas.toNat - (output.gasLeft + output.reservoir) := by
  obtain ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, -, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam h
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
  -- So the execution gas of the block, the gas used less the state gas, never floors at zero.
  omega

/-- From Glamsterdam, a transaction adds at most five fourths of its gas used to each of two counts.

They are its execution gas and its state gas; the refund is at most a fifth of the gas before it. -/
theorem processTransaction_blockGas_le_gasUsed_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (hGlam : .glamsterdam ≤ fork) (h : processTransaction env block included tx = .ok out) :
    4 * out.blockGas.execution ≤ 5 * out.gasUsed ∧
      4 * out.blockGas.state ≤ 5 * out.gasUsed := by
  obtain ⟨_, _, message, output, -, -, hMessage, hOutput, hUsed, hBlock⟩ :=
    processTransaction_gasUsed_of_glamsterdam hGlam h
  have hsum := allocateGas_add fork tx included.intrinsicGas
  have hmg := gas_transactionMessage hMessage
  have hheld := processMessageCall_spent_le hOutput
  dsimp only at hheld
  rw [hmg] at hheld
  rw [hBlock, hUsed]
  dsimp only
  omega

end EthLib.Execution.Transactions
