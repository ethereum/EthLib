module

public import EthLib.Execution.Proofs.Transactions.Deletion

/-!
# Proofs: the message of a transaction keeps its created accounts

An account that a transaction created stays created to its end, also across reverts.

So the message of a transaction ends with every account that its start state counts as created.

That holds at every fork.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Every write of a step keeps the created accounts of the frame. -/
theorem stepRules_createdLe :
    StepRules fork (fun a b : Evm fork Meter => CreatedLe a.state b.state) where
  trans hab hbc address mem := hbc address (hab address mem)
  static h := (DeletesCreated.of_staticStep h).1
  sstore _ _ _ _ h _ := fun _ mem => (State.TransactionState.createdAccounts_setStorage h) ▸ mem
  tstore _ _ _ := fun _ mem => mem
  vouch _ _ _ := fun _ mem => mem
  log _ hs _ _ _ := fun _ mem => hs ▸ mem
  selfdestruct _ _ h := fun _ mem => (createdAccounts_finishSelfdestruct h) ▸ mem
  incrementNonce _ _ _ h := fun _ mem =>
    (State.TransactionState.createdAccounts_modifyState h) ▸ mem
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ :=
      EthLib.Execution.Evm.selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact fun _ mem => mem
  incorporate h := by
    show CreatedLe _ _
    rw [state_incorporateChild]
    exact h

/-- Every call and creation that returns a frame keeps the created accounts of its start.

That holds whether or not the message ends with an error.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem createdLe_processMessage_induction [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : State.TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CreatedLe state ended.val.state) ∧
    (∀ (message : Message fork) (state : State.TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        CreatedLe state ended.val.state) :=
  stepRules_createdLe.processMessage_of_approve (fun h => (deletesCreated_approveStep h).1)
    (M := fun _ state _ _ ended => CreatedLe state ended.state)
    (fun {_ state _ _ _ _ ended} hentry hd address mem => by
      -- A rollback keeps the created accounts.
      rw [(createdAccounts_rollbackOnError state ended).1]
      exact hd address ((createdAccounts_entered hentry) ▸ mem))
    (fun hp hm hd address mem => by
      rw [(createdAccounts_depositCode hd).1]
      exact hm address (createdLe_prepareCreation hp address mem))
    (fun h => h) n

/-- The message of a transaction ends with the created accounts of its start state.

That holds whether or not the message ends with an error. -/
theorem createdLe_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    CreatedLe state output.state := by
  intro address mem
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      exact mem
  rename_i first hfirst
  -- The first frame keeps the created accounts, and so does its run.
  have start : address ∈ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame hfirst]
    exact mem
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [createdAccounts_ofFrame]
    exact (createdLe_processMessage_induction _).2 _ _ _ _ _ rfl _ hrun address start
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [createdAccounts_ofFrame]
    exact (createdLe_processMessage_induction _).1 _ _ _ _ _ rfl _ hrun address start

end EthLib.Execution.Transactions
