module

public import EthLib.Execution.Proofs.Evm.Call.MessageReservoir
public import EthLib.Execution.Proofs.Evm.Call.RebaseTop
public import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: from Glamsterdam, the first frame runs as from a fresh meter

From Glamsterdam, the first frame of a transaction pays gas before its message runs.

The message runs as from a fresh meter, with the charges of the first meter put back on each end.

The fresh message may carry the reservoir of the fresh meter, since no step reads that of a message.

Sources: [EIP-8037][eip8037] for the reservoir model, and [EIP-2780][eip2780] for that gas.

[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#runtime-gas-costs
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork}

/-- The first meter of a message has an empty reservoir or an empty spill. -/
theorem repaid_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork StateGasMeter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.meter.Repaid :=
  meter_prepareFirstFrame (Q := fun a b : StateGasMeter => a.Repaid → b.Repaid) (fun _ => id)
    (fun hab hbc repaid => hbc (hab repaid))
    -- A charge of execution gas keeps the reservoir and the spill.
    (fun hc repaid => by
      obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hc
      exact repaid)
    (fun hc repaid => StateGasMeter.repaid_chargeState repaid hc) (fun _ _ => .inr rfl) h
    (.inr rfl)

/-- From Glamsterdam, the message of the first frame runs as from a fresh meter.

The state must have no fresh slot, and a call must run at its recipient.

The run from the first meter is then the fresh run, with each end rebased on the first meter.

The fresh message keeps the reservoir of the first message; the run starts from the fresh meter. -/
theorem prepareFirstFrame_rebase
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- Take the chain, the message, its states, the authorizations and the paid writes.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The state has no fresh slot, as a state with no storage write has.
    (hfresh : state.freshSlots = ∅)
    -- A call runs at its recipient, as the message of a transaction does.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- Take the first frame, whose meter is the first meter.
    {first : FirstFrame fork StateGasMeter}
    -- The first frame is prepared from the message.
    (hfirst : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    -- The fresh meter, with the gas left and the reservoir of the first meter.
    let fresh := StateGasMeter.start first.meter.gasLeft first.meter.reservoir
    -- The fresh message, with that gas left.
    let freshMessage := { first.message with gas := first.meter.gasLeft }
    -- Each end of the fresh run, rebased on the first meter.
    let rebased (ended : Evm fork StateGasMeter) : Evm fork StateGasMeter :=
      { ended.rebaseTop first.meter first.message.gas with
        gas := first.meter.rebaseEnd ended.error ended.gas }
    -- A call from the first meter is the fresh call, with each end rebased.
    (message.target.isSome →
      Subtype.val <$> processMessage fork first.message first.state first.substate first.meter
          first.held =
        rebased <$> Subtype.val <$> processMessage fork freshMessage first.state first.substate
          fresh (StateGasMeter.gasHeld_start_gasLeft first.meter)) ∧
    -- A creation from the first meter is the fresh creation, with each end rebased.
    (message.target = none →
      Subtype.val <$> processCreateMessage fork first.message first.state first.substate
          first.meter first.held =
        rebased <$> Subtype.val <$> processCreateMessage fork freshMessage first.state
          first.substate fresh (StateGasMeter.gasHeld_start_gasLeft first.meter)) := by
  intro fresh freshMessage rebased
  have repaid := repaid_prepareFirstFrame hfirst
  -- The first frame counts no fresh slot.
  obtain ⟨hslots, hcur, hcreate, hcall⟩ := prepareFirstFrame_slots hfirst
  have noSlots : nonceOrCodeFreshSlots first.state = ∅ := by
    rw [hfresh, Finset.subset_empty] at hslots
    simp [nonceOrCodeFreshSlots, nonceOrCodeSlots, hslots]
  refine ⟨fun hcalls => ?_, fun htarget => ?_⟩
  · -- A call runs the code of its recipient, the address it runs at.
    obtain ⟨target, htarget⟩ := Option.isSome_iff_exists.mp hcalls
    refine processMessage_rebase first.meter hfork repaid noSlots (fun hsz => ?_) first.held
    rw [hcur, ← recipient target htarget]
    exact hcall target htarget hsz
  · -- A creation runs at an address with no nonce or code.
    exact processCreateMessage_rebase first.meter hfork repaid noSlots (hcur ▸ hcreate htarget)
      first.held

/-- From Glamsterdam, the message of the first frame of any transaction runs as from a fresh meter.

The sender buys the gas on the state of the block, and the transaction gives the message.

The run from the first meter is then the fresh run, with each end rebased on the first meter.

The fresh message keeps the reservoir of the first message; the run starts from the fresh meter. -/
theorem buyGas_prepareFirstFrame_rebase
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- Take the environments, the block state, the sender, the target and the transaction.
    {env : BlockEnvironment fork} {txEnv : TransactionEnvironment fork} {block : State.BlockState}
    {sender target : Address} {tx : Transaction} {lifted : LiftedRules}
    -- Take a nonce, the chain id, and the gas and the reservoir of the message.
    {nonce chainId gas reservoir : Nat}
    -- Take the state after buying gas, the message, and what else the first frame starts with.
    {bought : State.TransactionState} {message : Message fork} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The message goes to `target`.
    (hTarget : messageTarget sender nonce tx = .ok target)
    -- The sender buys the gas on the state of the block, which gives the state `bought`.
    (hBought : buyGas env (.ofBlock block) sender tx lifted = .ok bought)
    -- The transaction gives `message`.
    (hMessage : transactionMessage env txEnv sender target gas tx = .ok message)
    -- Take the first frame, whose meter is the first meter.
    {first : FirstFrame fork StateGasMeter}
    -- The first frame of the message, with the reservoir and on the state `bought`, is prepared.
    (hfirst : prepareFirstFrame chainId { message with reservoir } bought substate auths paid =
      .ok first) :
    -- The fresh meter, with the gas left and the reservoir of the first meter.
    let fresh := StateGasMeter.start first.meter.gasLeft first.meter.reservoir
    -- The fresh message, with that gas left.
    let freshMessage := { first.message with gas := first.meter.gasLeft }
    -- Each end of the fresh run, rebased on the first meter.
    let rebased (ended : Evm fork StateGasMeter) : Evm fork StateGasMeter :=
      { ended.rebaseTop first.meter first.message.gas with
        gas := first.meter.rebaseEnd ended.error ended.gas }
    -- A call from the first meter is the fresh call, with each end rebased.
    (message.target.isSome →
      Subtype.val <$> processMessage fork first.message first.state first.substate first.meter
          first.held =
        rebased <$> Subtype.val <$> processMessage fork freshMessage first.state first.substate
          fresh (StateGasMeter.gasHeld_start_gasLeft first.meter)) ∧
    -- A creation from the first meter is the fresh creation, with each end rebased.
    (message.target = none →
      Subtype.val <$> processCreateMessage fork first.message first.state first.substate
          first.meter first.held =
        rebased <$> Subtype.val <$> processCreateMessage fork freshMessage first.state
          first.substate fresh (StateGasMeter.gasHeld_start_gasLeft first.meter)) := by
  -- The paid state has no fresh slot, since buying gas writes no word of the storage.
  have hfresh : bought.freshSlots = ∅ := by
    have hsub := freshSlots_buyGas hBought
    rwa [State.TransactionState.freshSlots_ofBlock, Finset.subset_empty] at hsub
  -- A call of a transaction runs at its recipient.
  exact prepareFirstFrame_rebase (message := { message with reservoir }) hfork hfresh
    (recipient_of_transactionMessage (message := message) hTarget hMessage) hfirst

/-- From Glamsterdam, the message of the first frame runs as a fresh message on its own.

The state must have no fresh slot, and a call must run at its recipient.

The fresh message has the gas left and the reservoir of the first meter, and starts its own meter.

The run from the first meter is then the fresh run, each end rebased with the first reservoir. -/
theorem prepareFirstFrame_rebase_meterReservoir
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- Take the chain, the message, its states, the authorizations and the paid writes.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The state has no fresh slot, as a state with no storage write has.
    (hfresh : state.freshSlots = ∅)
    -- A call runs at its recipient, as the message of a transaction does.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- Take the first frame, whose meter is the first meter.
    {first : FirstFrame fork StateGasMeter}
    -- The first frame is prepared from the message.
    (hfirst : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    -- The fresh message, with the gas left and the reservoir of the first meter.
    let freshMessage :=
      { first.message with gas := first.meter.gasLeft, reservoir := first.meter.reservoir }
    -- Each end of the fresh run, with the first reservoir and rebased on the first meter.
    let rebased (ended : Evm fork StateGasMeter) : Evm fork StateGasMeter :=
      { (ended.withMessageReservoir first.message.reservoir).rebaseTop first.meter
          first.message.gas with
        gas := first.meter.rebaseEnd ended.error ended.gas }
    -- A call from the first meter is the fresh call from its own meter, with each end rebased.
    (message.target.isSome →
      Subtype.val <$> processMessage fork first.message first.state first.substate first.meter
          first.held =
        rebased <$> Subtype.val <$> processMessage fork freshMessage first.state first.substate) ∧
    -- A creation from the first meter is the fresh creation from its own meter, likewise.
    (message.target = none →
      Subtype.val <$> processCreateMessage fork first.message first.state first.substate
          first.meter first.held =
        rebased <$> Subtype.val <$> processCreateMessage fork freshMessage first.state
          first.substate) := by
  intro freshMessage rebased
  obtain ⟨hcall, hcreate⟩ := prepareFirstFrame_rebase hfork hfresh recipient hfirst
  refine ⟨fun hcalls => (hcall hcalls).trans ?_, fun hcreates => (hcreate hcreates).trans ?_⟩
  · -- The fresh call with the first reservoir is the call of the fresh message, with it back.
    have hrun := processMessage_message_reservoir first.message.reservoir freshMessage
      first.state first.substate _ (StateGasMeter.gasHeld_start_gasLeft first.meter)
    change _ <$> Subtype.val <$> processMessage fork
      { freshMessage with reservoir := first.message.reservoir } first.state first.substate _
      (StateGasMeter.gasHeld_start_gasLeft first.meter) = _
    rw [hrun]
    simp only [Functor.map_map]
    rfl
  · -- The fresh creation with the first reservoir is the creation of the fresh message, likewise.
    have hrun := processCreateMessage_message_reservoir first.message.reservoir freshMessage
      first.state first.substate _ (StateGasMeter.gasHeld_start_gasLeft first.meter)
    change _ <$> Subtype.val <$> processCreateMessage fork
      { freshMessage with reservoir := first.message.reservoir } first.state first.substate _
      (StateGasMeter.gasHeld_start_gasLeft first.meter) = _
    rw [hrun]
    simp only [Functor.map_map]
    rfl

/-- From Glamsterdam, the first frame of any transaction runs as a fresh message on its own.

The sender buys the gas on the state of the block, and the transaction gives the message.

The fresh message has the gas left and the reservoir of the first meter, and starts its own meter.

The run from the first meter is then the fresh run, each end rebased with the first reservoir. -/
theorem buyGas_prepareFirstFrame_rebase_meterReservoir
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- Take the environments, the block state, the sender, the target and the transaction.
    {env : BlockEnvironment fork} {txEnv : TransactionEnvironment fork} {block : State.BlockState}
    {sender target : Address} {tx : Transaction} {lifted : LiftedRules}
    -- Take a nonce, the chain id, and the gas and the reservoir of the message.
    {nonce chainId gas reservoir : Nat}
    -- Take the state after buying gas, the message, and what else the first frame starts with.
    {bought : State.TransactionState} {message : Message fork} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The message goes to `target`.
    (hTarget : messageTarget sender nonce tx = .ok target)
    -- The sender buys the gas on the state of the block, which gives the state `bought`.
    (hBought : buyGas env (.ofBlock block) sender tx lifted = .ok bought)
    -- The transaction gives `message`.
    (hMessage : transactionMessage env txEnv sender target gas tx = .ok message)
    -- Take the first frame, whose meter is the first meter.
    {first : FirstFrame fork StateGasMeter}
    -- The first frame of the message, with the reservoir and on the state `bought`, is prepared.
    (hfirst : prepareFirstFrame chainId { message with reservoir } bought substate auths paid =
      .ok first) :
    -- The fresh message, with the gas left and the reservoir of the first meter.
    let freshMessage :=
      { first.message with gas := first.meter.gasLeft, reservoir := first.meter.reservoir }
    -- Each end of the fresh run, with the first reservoir and rebased on the first meter.
    let rebased (ended : Evm fork StateGasMeter) : Evm fork StateGasMeter :=
      { (ended.withMessageReservoir first.message.reservoir).rebaseTop first.meter
          first.message.gas with
        gas := first.meter.rebaseEnd ended.error ended.gas }
    -- A call from the first meter is the fresh call from its own meter, with each end rebased.
    (message.target.isSome →
      Subtype.val <$> processMessage fork first.message first.state first.substate first.meter
          first.held =
        rebased <$> Subtype.val <$> processMessage fork freshMessage first.state first.substate) ∧
    -- A creation from the first meter is the fresh creation from its own meter, likewise.
    (message.target = none →
      Subtype.val <$> processCreateMessage fork first.message first.state first.substate
          first.meter first.held =
        rebased <$> Subtype.val <$> processCreateMessage fork freshMessage first.state
          first.substate) := by
  -- The paid state has no fresh slot, since buying gas writes no word of the storage.
  have hfresh : bought.freshSlots = ∅ := by
    have hsub := freshSlots_buyGas hBought
    rwa [State.TransactionState.freshSlots_ofBlock, Finset.subset_empty] at hsub
  -- A call of a transaction runs at its recipient.
  exact prepareFirstFrame_rebase_meterReservoir (message := { message with reservoir }) hfork
    hfresh (recipient_of_transactionMessage (message := message) hTarget hMessage) hfirst

end EthLib.Execution.Transactions
