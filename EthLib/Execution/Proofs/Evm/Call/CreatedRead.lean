module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.Evm.Call.ToDelete

/-!
# Proofs: every account that a call or a creation created is among its reads

From Cancun, SELFDESTRUCT marks for deletion only an account that the transaction created.

[EIP-6780][e6780] sets that rule.

From Glamsterdam, the deletion at the end of a transaction reads the account to keep its balance.

[EIP-7928, Scope and Inclusion][bal] asks the block access list to name every accessed account.

So this deletion needs each created account among the recorded reads.

The end of a transaction is not covered here.

[e6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (BlockState TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Every account that the transaction created so far is among its account reads. -/
def CreatedRead (tx : TransactionState) : Prop :=
  ∀ address, address ∈ tx.createdAccounts → address ∈ tx.accountReads

/-- A transaction that starts on a block state has created no account yet. -/
theorem CreatedRead.ofBlock (block : BlockState) : CreatedRead (.ofBlock block) := by
  intro address h
  simp [TransactionState.ofBlock] at h

/-- A state with more reads and the same created accounts keeps the invariant. -/
private theorem CreatedRead.of_readsLe {tx tx' : TransactionState} (hr : tx.ReadsLe tx')
    (hc : tx'.createdAccounts = tx.createdAccounts) (h : CreatedRead tx) : CreatedRead tx' :=
  fun x hx => hr.accountReads x (h x (hc ▸ hx))

/-- A preparation of a creation whose address was read keeps the invariant. -/
private theorem CreatedRead.prepareCreation {tx tx' : TransactionState} {address : Address}
    (hp : prepareCreation fork tx address = .ok tx') (h : CreatedRead tx)
    (hread : address ∈ tx.accountReads) : CreatedRead tx' := by
  -- A creation marks its address as created.
  have hc : tx'.createdAccounts = tx.createdAccounts.insert address := by
    rcases prepareCreation_eq_ok hp with ⟨-, hp⟩ | ⟨-, rfl⟩
    · exact TransactionState.createdAccounts_modifyState hp
    · rfl
  have hr := readsLe_prepareCreation hp
  intro x hx
  rw [hc, Std.ExtTreeSet.mem_insert] at hx
  rcases hx with hx | hx
  · rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp hx]
    exact hr.accountReads _ hread
  · exact hr.accountReads x (h x hx)

/-- The second frame holds the reads of the first, and keeps the invariant if the first has it. -/
private def CreatedRel (a b : Evm fork Meter) : Prop :=
  a.state.ReadsLe b.state ∧ (CreatedRead a.state → CreatedRead b.state)

/-- Each write of a step keeps the reads and the invariant. -/
private theorem stepRules_createdRel : StepRules fork (CreatedRel (fork := fork) (Meter := Meter))
    where
  trans hab hbc := ⟨hab.1.trans hbc.1, fun h => hbc.2 (hab.2 h)⟩
  static h :=
    ⟨stepRules_readsLe.static h, CreatedRead.of_readsLe (stepRules_readsLe.static h) h.created⟩
  sstore evm key value state h hr :=
    ⟨stepRules_readsLe.sstore evm key value state h hr,
      CreatedRead.of_readsLe (stepRules_readsLe.sstore evm key value state h hr)
        (TransactionState.createdAccounts_setStorage h)⟩
  tstore evm key value :=
    ⟨stepRules_readsLe.tstore evm key value,
      CreatedRead.of_readsLe (stepRules_readsLe.tstore evm key value) rfl⟩
  vouch evm key value :=
    ⟨stepRules_readsLe.vouch evm key value,
      CreatedRead.of_readsLe (stepRules_readsLe.vouch evm key value) rfl⟩
  log _ hs _ _ _ := by
    unfold CreatedRel
    rw [hs]
    exact ⟨.refl _, id⟩
  selfdestruct beneficiary refund h :=
    ⟨stepRules_readsLe.selfdestruct beneficiary refund h,
      CreatedRead.of_readsLe (stepRules_readsLe.selfdestruct beneficiary refund h)
        (createdAccounts_finishSelfdestruct h)⟩
  incrementNonce evm state hn h :=
    ⟨stepRules_readsLe.incrementNonce evm state hn h,
      CreatedRead.of_readsLe (stepRules_readsLe.incrementNonce evm state hn h)
        (TransactionState.createdAccounts_modifyState h)⟩
  selfDelegate hf evm delegate code hc hd hz :=
    ⟨stepRules_readsLe.selfDelegate hf evm delegate code hc hd hz,
      CreatedRead.of_readsLe (stepRules_readsLe.selfDelegate hf evm delegate code hc hd hz)
        (selfDelegateState_fields _ _ _).2.2.2.1⟩
  incorporate h := by
    unfold CreatedRel
    rw [state_incorporateChild]
    exact h

/-- Calls keep the invariant, and creations keep it when their address was read at the start. -/
private theorem processMessage_createdRead [LawfulGasMeter Meter]
    -- The gas that the messages below carry.
    (n : Nat) :
    -- Take a call message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs and ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The end state holds every read of the start state.
        state.ReadsLe ended.val.state ∧
        -- If every created account is read at the start, every created account is read at the end.
        (CreatedRead state → CreatedRead ended.val.state)) ∧
    -- Take a creation message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation runs and ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The end state holds every read of the start state.
        state.ReadsLe ended.val.state ∧
        -- The same holds for the creation when its new address is also read at the start.
        (CreatedRead state →
          message.currentTarget ∈ state.accountReads → CreatedRead ended.val.state)) := by
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  have rules := stepRules_createdRel (fork := fork) (Meter := Meter)
  refine processMessage_rel_byKind (Inv := fun _ => True)
    (Mcall := fun _ state _ _ ended =>
      state.ReadsLe ended.state ∧ (CreatedRead state → CreatedRead ended.state))
    (Mcreate := fun message state _ _ ended => state.ReadsLe ended.state ∧
      (CreatedRead state → message.currentTarget ∈ state.accountReads → CreatedRead ended.state))
    rules.refl rules.trans
    (fun _ _ => trivial) (fun _ _ _ => rules.static (staticStep_exceptionalHalt _ _))
    ?_ (fun _ _ => rules.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => rules.static (staticStep_runPrecompile h)) ?_ ?_ n
  · intro evm result _ h
    have k := rules.step_of_approve (fun _ ha => ⟨readsLe_approveStep ha,
      CreatedRead.of_readsLe (readsLe_approveStep ha) (createdAccounts_approveStep ha)⟩) h
    cases result with
    | next after => exact k
    | child caller message resume =>
      refine ⟨k.1, fun child after hres p => k.2 child after hres ?_⟩
      -- The step that sends a creation first reads the new address.
      have hcur := step_eq_child_currentRead h
      revert p
      unfold ChildRelByKind ChildRel
      split
      · exact fun p => ⟨p.1, p.2⟩
      · exact fun p => ⟨p.1, fun hc => p.2 hc hcur⟩
  · intro message state entry substate entrySubstate meter ended hentry hrun
    have r := hrun trivial
    -- Reads never shrink, and a rollback keeps them too.
    refine ⟨((readsLe_entered hentry).trans r.1).trans (readsLe_rollbackOnError _ _),
      fun hc => ?_⟩
    -- The mark of a created account survives a rollback.
    exact CreatedRead.of_readsLe (readsLe_rollbackOnError _ _)
      (createdAccounts_rollbackOnError _ _).1
      (r.2 (CreatedRead.of_readsLe (readsLe_entered hentry) (createdAccounts_entered hentry) hc))
  · intro message state prepared substate meter evm after hp hm hd
    refine ⟨((readsLe_prepareCreation hp).trans hm.1).trans (readsLe_depositCode hd),
      fun hc hcur => ?_⟩
    exact CreatedRead.of_readsLe (readsLe_depositCode hd) (createdAccounts_depositCode hd).1
      (hm.2 (CreatedRead.prepareCreation hp hc hcur))

/-- A call that returns a frame keeps every created account among the reads. -/
theorem createdRead_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hinv : CreatedRead state)
    (h : processMessage fork message state substate meter held = .ok ended) :
    CreatedRead ended.val.state :=
  ((processMessage_createdRead message.gas).1 message state substate meter held rfl ended h).2 hinv

/-- A creation that returns a frame keeps every created account among the reads.

The state it is sent from must already have read the address it creates.

A frame reads that address before it sends a creation. -/
theorem createdRead_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hinv : CreatedRead state) (hcurrent : message.currentTarget ∈ state.accountReads)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    CreatedRead ended.val.state :=
  ((processMessage_createdRead message.gas).2 message state substate meter held rfl ended h).2 hinv
    hcurrent

end EthLib.Execution.Evm
