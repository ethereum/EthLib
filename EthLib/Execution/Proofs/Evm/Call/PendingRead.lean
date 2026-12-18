module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage

/-!
# Proofs: every pending code hash belongs to an account that was read

From Hegotá, SETSELFDELEGATE records a pending code hash for the account of its frame.

That account was read when its frame started.

So a message keeps every account with a pending code hash among the reads.

The instruction follows [EIP-7851][eip7851].

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.State

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Every address with a pending code hash is among the account reads. -/
def PendingRead (tx : TransactionState) : Prop :=
  ∀ address, address ∈ tx.pendingCode → address ∈ tx.accountReads

/-- More reads and the same pending code hashes keep the invariant. -/
theorem PendingRead.of_readsLe {tx tx' : TransactionState} (hr : tx.ReadsLe tx')
    (hp : tx'.pendingCode = tx.pendingCode) (h : PendingRead tx) : PendingRead tx' :=
  fun x hx => hr.accountReads x (h x (hp ▸ hx))

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the pending code hashes. -/
theorem pendingCode_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.pendingCode = evm.state.pendingCode := by
  obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
  show st.pendingCode = _
  unfold selfdestructTransfer at hst
  split at hst
  · obtain ⟨mid, h1, hst⟩ := bind_ok_iff.mp hst
    split at hst
    · exact (TransactionState.pendingCode_modifyState hst).trans
        (TransactionState.pendingCode_moveEther h1)
    · cases hst
      exact TransactionState.pendingCode_moveEther h1
  · obtain ⟨mid, h1, hst⟩ := bind_ok_iff.mp hst
    exact (TransactionState.pendingCode_modifyState hst).trans
      (TransactionState.pendingCode_modifyState h1)

/-- The state that a message enters has the pending code hashes of the state it is sent from. -/
theorem pendingCode_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    entry.pendingCode = state.pendingCode := by
  have start : (startState fork message state).pendingCode = state.pendingCode := by
    unfold startState
    split
    · unfold TransactionState.touchAccount
      split <;> rfl
    · rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact (TransactionState.pendingCode_moveEther moved).trans start

/-- The preparation of a creation keeps the pending code hashes. -/
theorem pendingCode_prepareCreation {tx tx' : TransactionState} {address : Address}
    (h : prepareCreation fork tx address = .ok tx') : tx'.pendingCode = tx.pendingCode := by
  unfold prepareCreation at h
  split at h
  · dsimp only at h
    exact (TransactionState.pendingCode_modifyState (mapError_ok_iff.mp h)).trans rfl
  · cases h
    rfl

/-- The second frame keeps the message and the reads.

When the first frame has read its own account, it also keeps the invariant. -/
def PendingRel (a b : Evm fork Meter) : Prop :=
  b.message = a.message ∧ a.state.ReadsLe b.state ∧
    (a.message.currentTarget ∈ a.state.accountReads → PendingRead a.state → PendingRead b.state)

omit [GasMeter Meter] in
/-- Adding reads, with the same message and pending code hashes, keeps the relation. -/
theorem PendingRel.of_state {a b : Evm fork Meter} (hm : b.message = a.message)
    (hr : a.state.ReadsLe b.state) (hp : b.state.pendingCode = a.state.pendingCode) :
    PendingRel a b :=
  ⟨hm, hr, fun _ => PendingRead.of_readsLe hr hp⟩

/-- Each write of a step keeps the relation. -/
theorem stepRules_pendingRel : StepRules fork (PendingRel (fork := fork) (Meter := Meter))
    where
  trans hab hbc := ⟨hbc.1.trans hab.1, hab.2.1.trans hbc.2.1, fun hc hp =>
    hbc.2.2 (by rw [hab.1]; exact hab.2.1.accountReads _ hc) (hab.2.2 hc hp)⟩
  static h := .of_state h.message (stepRules_readsLe.static h)
    ((congrArg TransactionState.pendingCode h.tracker.rest).trans rfl)
  sstore evm key value state h hr :=
    .of_state rfl (stepRules_readsLe.sstore evm key value state h hr)
      (TransactionState.pendingCode_setStorage h)
  tstore evm key value := .of_state rfl (stepRules_readsLe.tstore evm key value) rfl
  vouch evm key value := .of_state rfl (stepRules_readsLe.vouch evm key value) rfl
  log _ hs _ hm _ := .of_state hm (by rw [hs]; exact .refl _) (by rw [hs])
  selfdestruct beneficiary refund h := .of_state (message_finishSelfdestruct h)
    (stepRules_readsLe.selfdestruct beneficiary refund h) (pendingCode_finishSelfdestruct h)
  incrementNonce evm state hn h := .of_state rfl (stepRules_readsLe.incrementNonce evm state hn h)
    (TransactionState.pendingCode_modifyState h)
  -- The new pending indicator is that of the account of the frame, which it has read.
  selfDelegate hf evm delegate code hc hd hz := by
    refine ⟨rfl, stepRules_readsLe.selfDelegate hf evm delegate code hc hd hz, fun hc hp x hx => ?_⟩
    simp only [pendingCode_selfDelegateState] at hx
    have hr := (selfDelegateState_fields evm.state evm.message.currentTarget delegate).2.2.2.2.2.2.1
    dsimp only
    rw [hr]
    rcases Std.ExtTreeMap.mem_insert.mp hx with hx | hx
    · rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp hx]
      exact hc
    · exact hp x hx
  incorporate h := ⟨message_incorporateChild _ _, by rw [state_incorporateChild]; exact h.2.1,
    by rw [state_incorporateChild]; exact h.2.2⟩

/-- A successful APPROVE keeps the relation. -/
theorem pendingRel_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : PendingRel evm after :=
  .of_state (approveStep_eq_ok h).2.1 (readsLe_approveStep h)
    (rel_approveStep (P := fun a b => b.pendingCode = a.pendingCode) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab)
      (fun h => TransactionState.pendingCode_modifyState h)
      (fun h => TransactionState.pendingCode_modifyState h)
      TransactionState.pendingCode_setStorage h)

/-- What a message keeps: the reads, and the invariant when its account was read at the start. -/
abbrev PendingKept (message : Message fork) (state : TransactionState) (_ : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  state.ReadsLe ended.state ∧
    (message.currentTarget ∈ state.accountReads → PendingRead state → PendingRead ended.state)

/-- Every call and creation keeps the reads, and keeps the invariant when its account was read.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_pendingRead [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        PendingKept message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        PendingKept message state substate meter ended.val) := by
  have rules := stepRules_pendingRel (fork := fork) (Meter := Meter)
  refine processMessage_rel_byKind (Inv := fun _ => True) (Mcall := PendingKept)
    (Mcreate := PendingKept) rules.refl rules.trans
    (fun _ _ => trivial) (fun _ _ _ => rules.static (staticStep_exceptionalHalt _ _))
    ?_ (fun _ _ => rules.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => rules.static (staticStep_runPrecompile h)) ?_ ?_ n
  · intro evm result _ h
    rcases rules.toFrameStepRules.step_of_approveSince
      (C := fun caller _ child => PendingRel caller (incorporateChild fork caller child)) id
      (fun _ _ ha => pendingRel_approveStep ha) h with ⟨-, after, rfl, hsd⟩ | ⟨-, keeps⟩
    · exact rules.selfdestructStep hsd
    · cases result with
      | next after => exact keeps
      | child caller message resume =>
        refine ⟨keeps.1, fun child after hres p => keeps.2 child after hres ?_⟩
        -- The step that sends a message first reads the account of that message.
        have hcur := step_eq_child_currentRead h
        have p' : PendingKept message caller.state caller.substate.child
            (GasMeter.start message.gas message.reservoir) child := by
          revert p
          unfold ChildRelByKind ChildRel
          split <;> exact id
        exact ⟨message_incorporateChild _ _, by rw [state_incorporateChild]; exact p'.1,
          fun _ hp => by rw [state_incorporateChild]; exact p'.2 hcur hp⟩
  · intro message state entry substate entrySubstate meter ended hentry hrun
    have r := hrun trivial
    have hle : state.ReadsLe ended.state := (readsLe_entered hentry).trans r.2.1
    refine ⟨hle.trans (readsLe_rollbackOnError _ _), fun hc hp => ?_⟩
    unfold rollbackOnError
    split
    -- A rollback restores the pending code hashes of the state the message is sent from.
    · exact PendingRead.of_readsLe (tx := state) ⟨hle.accountReads, hle.storageReads⟩ rfl hp
    · exact r.2.2 ((readsLe_entered hentry).accountReads _ hc)
        (PendingRead.of_readsLe (readsLe_entered hentry) (pendingCode_entered hentry) hp)
  · intro message state prepared substate meter evm after hp hm hd
    have hle : state.ReadsLe evm.state := (readsLe_prepareCreation hp).trans hm.1
    refine ⟨hle.trans (readsLe_depositCode hd), fun hc hpr => ?_⟩
    have he : PendingRead evm.state := hm.2 ((readsLe_prepareCreation hp).accountReads _ hc)
      (PendingRead.of_readsLe (readsLe_prepareCreation hp) (pendingCode_prepareCreation hp) hpr)
    rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
    · rw [hs]
      exact PendingRead.of_readsLe (tx := state) ⟨hle.accountReads, hle.storageReads⟩ rfl hpr
    · rw [hs]
      exact he
    · exact PendingRead.of_readsLe (readsLe_setCode hs)
        (TransactionState.pendingCode_setCode hs) he
    -- The deposit of an indicator keeps the reads, and clears one pending code hash.
    · rw [hs]
      obtain ⟨-, -, -, -, -, -, hreads, -, hpc⟩ :=
        TransactionState.adoptCode_fields evm.state evm.message.currentTarget codeHash
      intro x hx
      have hx : x ∈ evm.state.pendingCode := hpc ▸ (Std.ExtTreeMap.mem_erase.mp hx).2
      show x ∈ (evm.state.adoptCode _ _).accountReads
      rw [hreads]
      exact he x hx

end EthLib.Execution.Evm
