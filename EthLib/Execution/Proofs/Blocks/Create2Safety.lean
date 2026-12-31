module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.StorageAt
import EthLib.Execution.Proofs.Evm.Call.BurnRun
import EthLib.Execution.Proofs.Evm.Call.Create
import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Execution.Proofs.Evm.Call.Fresh
import EthLib.Execution.Proofs.Evm.Call.Unmarked
import EthLib.Execution.Proofs.State.Agreement
import EthLib.Execution.Proofs.Transactions.Authorization
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: safety of ether at a counterfactual CREATE2 address

From Dencun on, ether at a planned CREATE2 address stays untouched until creation runs.
-/

@[expose] public section

namespace EthLib.Execution.Blocks


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (SameOutside)
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address} {n : Nat}

/-- The account holds in the second state at least the ether that it holds in the first. -/
private def Rich (address : Address) (tx tx' : TransactionState) : Prop :=
  (tx.getAccount address).balance.toNat ≤ (tx'.getAccount address).balance.toNat

private theorem Rich.refl (tx : TransactionState) : Rich address tx tx := Nat.le_refl _

private theorem Rich.trans {a b c : TransactionState} (one : Rich address a b)
    (two : Rich address b c) :
    Rich address a c := Nat.le_trans one two

private theorem Rich.of_same {l : List Address} {a b : TransactionState} (h : SameOutside l a b)
    (out : address ∉ l) : Rich address a b := by
  unfold Rich
  rw [h.getAccount_eq out]

private theorem rich_createEther {tx tx' : TransactionState} {target : Address} {amount : U256}
    (h : tx.createEther fork target amount = .ok tx') : Rich address tx tx' := by
  have := (TransactionState.getAccount_createEther h address).1
  unfold Rich
  omega

/-- A move of ether from another account takes nothing from this one. -/
private theorem rich_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') (ne : sender ≠ address) :
    Rich address tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, one, two⟩ := bind_ok_iff.mp h
  exact (Rich.of_same (TransactionState.sameOutside_modifyState one)
    (by simpa using Ne.symm ne)).trans (rich_createEther two)

private theorem rich_selfdestruct {tx tx' : TransactionState} {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (ne : originator ≠ address) : Rich address tx tx' := by
  have out : address ∉ [originator] := by simpa using Ne.symm ne
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, one, ⟨-, two⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, one, two⟩
  · exact (rich_moveEther one ne).trans
      (.of_same (TransactionState.sameOutside_setAccountBalance two) out)
  · exact rich_moveEther one ne
  · exact (rich_createEther one).trans
      (.of_same (TransactionState.sameOutside_setAccountBalance two) out)


/-- The account has no code, nonce 0 and at least `n` wei. -/
private def Bare (address : Address) (n : Nat) (tx : TransactionState) : Prop :=
  (tx.getAccount address).codeHash = EMPTY_CODE_HASH ∧ (tx.getAccount address).nonce = 0 ∧
    n ≤ (tx.getAccount address).balance.toNat

private theorem Bare.of_eq {a b : TransactionState} (h : Bare address n a)
    (same : b.getAccount address = a.getAccount address) : Bare address n b := by
  unfold Bare
  rw [same]
  exact h

private theorem Bare.of_same {l : List Address} {a b : TransactionState} (bare : Bare address n a)
    (h : SameOutside l a b) (out : address ∉ l) : Bare address n b :=
  bare.of_eq (h.getAccount_eq out)

private theorem Bare.credit {tx tx' : TransactionState} {other : Address} {amount : U256}
    (bare : Bare address n tx)
    (h : tx.modifyState fork other (Account.credit other amount) = .ok tx') :
    Bare address n tx' := by
  have more : Rich address tx tx' := rich_createEther h
  obtain ⟨account, ok, self, rest⟩ := TransactionState.modifyState_eq_ok h
  by_cases same : address = other
  · subst same
    have frame := Account.credit_frame ok
    refine ⟨?_, ?_, Nat.le_trans bare.2.2 more⟩ <;> rw [self, frame]
    · exact bare.1
    · exact bare.2.1
  · exact bare.of_eq (rest address same)

private theorem Bare.moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256}
    (bare : Bare address n tx) (h : tx.moveEther fork sender recipient amount = .ok tx')
    (ne : sender ≠ address) : Bare address n tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, one, two⟩ := bind_ok_iff.mp h
  exact (bare.of_same (TransactionState.sameOutside_modifyState one)
    (by simpa using Ne.symm ne)).credit two

private theorem Bare.selfdestruct {tx tx' : TransactionState} {originator beneficiary : Address}
    (bare : Bare address n tx)
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (ne : originator ≠ address) : Bare address n tx' := by
  have out : address ∉ [originator] := by simpa using Ne.symm ne
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, one, ⟨-, two⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, one, two⟩
  · exact (bare.moveEther one ne).of_same (TransactionState.sameOutside_setAccountBalance two) out
  · exact bare.moveEther one ne
  · exact (bare.credit one).of_same (TransactionState.sameOutside_setAccountBalance two) out

/-- A step of a frame at another account keeps the account bare. -/
private theorem stepRules_bare (address : Address) (n : Nat) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → Bare address n a.state → Bare address n b.state)) where
  trans one two := ⟨two.1.trans one.1, fun ne h =>
    two.2 (by rw [one.1]; exact ne) (one.2 ne h)⟩
  static h := ⟨h.message, fun _ bare => bare.of_same h.state List.not_mem_nil⟩
  sstore _ _ _ _ h := ⟨rfl, fun ne bare =>
    bare.of_same (TransactionState.sameOutside_setStorage h) (by simpa using Ne.symm ne)⟩
  tstore _ _ _ _ := ⟨rfl, fun _ bare => bare⟩
  log _ hs _ hm _ := ⟨hm, fun _ bare => by rw [hs]; exact bare⟩
  selfdestruct _ _ h := by
    refine ⟨message_finishSelfdestruct h, fun ne bare => ?_⟩
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact bare.selfdestruct run.stateOk ne
  incrementNonce _ _ _ h := ⟨rfl, fun ne bare =>
    bare.of_same (TransactionState.sameOutside_incrementNonce h) (by simpa using Ne.symm ne)⟩
  incorporate h := ⟨message_incorporateChild _ _, fun ne bare => by
    rw [state_incorporateChild]; exact h.2 ne bare⟩

private theorem Bare.entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} (bare : Bare address n state)
    (h : Entered fork message state substate entry entrySubstate)
    (caller : message.shouldTransferValue = true → message.caller ≠ address) :
    Bare address n entry := by
  have start : Bare address n (startState fork message state) := bare.of_eq (by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    by_cases ht : address = message.currentTarget
    · rw [ht, TransactionState.getAccount_touchAccount_self]
    · rw [TransactionState.getAccount_touchAccount ht])
  rcases h with ⟨-, rfl, -⟩ | ⟨⟨moves, -⟩, moved, -⟩
  · exact start
  · exact start.moveEther moved (caller moves)

/-- No frame that the run reaches asks for a creation at the address. -/
private def Quiet (address : Address) (start : BurnStart fork Meter) : Prop :=
  ∀ reached, RunReaches fork Meter start reached → ∀ caller message resume,
    step fork reached = .ok (.child caller message resume) → message.target = none →
      message.currentTarget ≠ address

/-- The start runs code only elsewhere, creates elsewhere and moves value from elsewhere. -/
private def Elsewhere (address : Address) : BurnStart fork Meter → Prop
  | .frame evm | .body evm => evm.code.size ≠ 0 → evm.message.currentTarget ≠ address
  | .call message _ _ _ => (message.code.size ≠ 0 → message.currentTarget ≠ address) ∧
      (message.shouldTransferValue = true → message.caller ≠ address)
  | .create message _ _ _ => message.currentTarget ≠ address ∧
      (message.shouldTransferValue = true → message.caller ≠ address)

/-- A run that never creates at a bare account leaves it bare, and does not mark it. -/
private theorem bare_prepareCreation {state prepared : TransactionState} {target : Address}
    (hp : prepareCreation fork state target = .ok prepared)
    (ne : address ≠ target) (bare : Bare address n state) :
    Bare address n prepared := by
  unfold prepareCreation at hp
  dsimp only at hp
  have base : Bare address n ((state.destroyStorage target).markAccountCreated target) := by
    refine bare.of_eq ?_
    simp [TransactionState.getAccount, TransactionState.getAccountOptional,
      TransactionState.markAccountCreated, TransactionState.destroyStorage]
  split at hp
  · exact base.of_same (TransactionState.sameOutside_incrementNonce (mapError_ok_iff.mp hp))
      (by simpa using ne)
  · cases hp
    exact base

private theorem run_bare {start : BurnStart fork Meter} {ended : Evm fork Meter} {log : BurnLog}
    (h : RunBurns fork Meter start ended log) (quiet : Quiet address start)
    (away : Elsewhere address start) 
    (bare : Bare address n start.state) :
    Bare address n ended.state ∧ (address ∉ start.substate.accountsToDelete →
      address ∉ ended.substate.accountsToDelete) := by
  let T := ((stepRules_bare (fork := fork) (Meter := Meter) address n).and
    (stepRules_unmarked address)).and stepRules_messageCode
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → Bare address n a.state →
      Bare address n b.state ∧
        (address ∉ a.substate.accountsToDelete → address ∉ b.substate.accountsToDelete) :=
    fun h bare => ⟨bare.of_same h.state List.not_mem_nil, fun hx => h.toDelete ▸ hx⟩
  induction h with
  | stopped | skipPrecompile => exact ⟨bare, id⟩
  | halt | failedResume => exact ofStatic (staticStep_exceptionalHalt _ _) bare
  | precompile _ _ hrun => exact ofStatic (staticStep_runPrecompile hrun) bare
  | @next evm after _ _ running hstep _ ih =>
    have quiet' : Quiet address (.frame after) := fun r hr => quiet r (.next running hstep hr)
    by_cases hsize : evm.code.size = 0
    · -- A frame without code, as that of a call to the account, stops at once.
      have h' := hstep
      unfold step stepWith at h'
      dsimp (config := { zeta := false }) only [id] at h'
      simp only [hsize, Nat.not_lt_zero, ↓reduceDIte, stopStep, Functor.map, Except.map,
        Except.ok.injEq, StepResult.next.injEq] at h'
      subst h'
      exact ih quiet' (fun hs => absurd hsize hs) bare
    · have hne := away hsize
      have k := T.step hstep
      have ht := ih quiet' (fun _ => by rw [k.1.1.1]; exact hne) (k.1.1.2 hne bare)
      exact ⟨ht.1, fun hx => ht.2 (k.1.2.2 hne hx)⟩
  | @child evm caller child after _ message _ _ _ running hstep run resumed _ ihRun ihTail =>
    have hne := away (code_size_ne_zero_of_step_child hstep)
    have kc := (T.step hstep).1
    have bareCaller := kc.1.1.2 hne bare
    have hfrom : message.shouldTransferValue = true → message.caller ≠ address := fun ht => by
      rw [step_eq_child_caller hstep ht]
      exact hne
    have childAway : Elsewhere address (BurnStart.child caller message) := by
      rcases ht : message.target with _ | target
      · rw [BurnStart.child_eq_create ht]
        exact ⟨quiet _ (.here _) _ _ _ hstep ht, hfrom⟩
      · rw [BurnStart.child_eq_call (by simp [ht])]
        refine ⟨fun hs heq => ?_, hfrom⟩
        rcases step_eq_child_staticCode hstep (by simp [ht]) with he | sc
        · exact hne (he ▸ heq)
        · exact sc hs (heq ▸ bare.1)
    have hrun := ihRun (fun r hr => quiet r (.childRun running hstep hr)) childAway
      (by rw [BurnStart.state_child]; exact bareCaller)
    have hsub : (BurnStart.child caller message).substate.accountsToDelete =
        caller.substate.accountsToDelete := by
      rcases ht : message.target with _ | target
      · rw [BurnStart.child_eq_create ht]
        rfl
      · rw [BurnStart.child_eq_call (by simp [ht])]
        rfl
    rw [hsub] at hrun
    have same := sameContext_of_step_eq_child hstep resumed
    have hm : after.message = evm.message :=
      same.message.trans ((message_incorporateChild _ _).trans kc.2.1)
    have htail := ihTail (fun r hr => quiet r (.childTail running hstep run resumed hr))
      (fun _ => by rw [hm]; exact hne)
      (by
        simp only [BurnStart.state]
        rw [same.state, state_incorporateChild]
        exact hrun.1)
    refine ⟨htail.1, fun hx => htail.2 ?_⟩
    simp only [BurnStart.substate]
    rw [same.substate]
    exact unmarked_incorporateChild (kc.1.2.2 hne hx) (hrun.2 (kc.1.2.2 hne hx))
  | bodyFrame selected _ ih =>
    exact ih (fun r hr => quiet r (.body selected hr)) away bare
  | @call message state entry substate entrySubstate meter ended log entered _ sameBlockState ih =>
    have hrun := ih (fun r hr => quiet r (.call entered hr)) away.1
      (bare.entered entered away.2)
    have hsub : entrySubstate.accountsToDelete = substate.accountsToDelete := by
      rcases entered with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    simp only [BurnStart.state, BurnStart.substate, startFrame] at hrun bare ⊢
    rw [hsub] at hrun
    rw [(createdAccounts_rollbackOnError state ended).2]
    refine ⟨?_, hrun.2⟩
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact bare.of_same (TransactionState.sameOutside_restoreTxState sameBlockState)
        List.not_mem_nil
    · exact hrun.1
  | @createRollback message state prepared substate meter evm after log preparation run deposit
      rolled sameBlockState ih =>
    have out : address ∉ [message.currentTarget] := by simpa using Ne.symm away.1
    have hrun := ih (fun r hr => quiet r (.create preparation hr)) ⟨fun _ => away.1, away.2⟩
      (bare_prepareCreation preparation (Ne.symm away.1) bare)
    simp only [BurnStart.state, BurnStart.substate] at hrun bare ⊢
    rw [rolled, (createdAccounts_depositCode deposit).2]
    exact ⟨bare.of_same (TransactionState.sameOutside_restoreTxState sameBlockState)
      List.not_mem_nil, hrun.2⟩
  | @createKeep message state prepared substate meter evm after log preparation run deposit
      kept ih =>
    have out : address ∉ [message.currentTarget] := by simpa using Ne.symm away.1
    have hrun := ih (fun r hr => quiet r (.create preparation hr)) ⟨fun _ => away.1, away.2⟩
      (bare_prepareCreation preparation (Ne.symm away.1) bare)
    have hat : address ∉ [evm.message.currentTarget] := by
      rw [run.message_eq]
      exact out
    simp only [BurnStart.state, BurnStart.substate] at hrun bare ⊢
    rw [(createdAccounts_depositCode deposit).2]
    refine ⟨?_, hrun.2⟩
    rcases kept with hk | hk
    · rw [hk]
      exact hrun.1
    · exact hrun.1.of_same (TransactionState.sameOutside_setCode hk) hat

/-- Authorizations that the account did not sign leave it as it is. -/
private theorem account_authorizations {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      (∀ auth ∈ auths, recoverAuthority auth ≠ some address) →
      done.state.getAccount address = start.state.getAccount address
  | [], _, _, h, _ => by
    cases h
    rfl
  | auth :: _, start, _, h, unsigned => by
    obtain ⟨next, one, rest⟩ := bind_ok_iff.mp h
    rw [account_authorizations rest fun a ha => unsigned a (List.mem_cons_of_mem _ ha)]
    rcases applyAuthorization_cases one with rfl | ⟨authority, -, signed, ⟨-, rfl⟩ |
      ⟨-, paid, state, refund, pay, delegated, rfl⟩⟩
    · rfl
    · exact TransactionState.getAccount_recordAccountRead _ _ _
    · have ne : address ≠ authority := fun same =>
        unsigned auth List.mem_cons_self (same ▸ signed)
      obtain ⟨paidState, -, -⟩ := state_payAuthorization pay
      rw [paidState] at delegated
      have other := (delegate_eq_ok delegated).2.2 address ne
      dsimp only
      unfold TransactionState.getAccount
      rw [other]
      exact TransactionState.getAccount_recordAccountRead start.state authority address

/-- What a frame asks for when its next step creates a contract at the address. -/
private def Asks (address : Address) (evm : Evm fork Meter) : Prop :=
  ∃ caller message resume, step fork evm = .ok (.child caller message resume) ∧
    message.target = none ∧ message.currentTarget = address

/-- A launch that sends a message sends it to the address that it computes. -/
private theorem launch_address {paid caller : Evm fork Meter} {value : U256} {code : ByteArray}
    {scheme : CreateScheme} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Launching the creation yields a child message.
    (launched : launchCreateUsing (fun result _ => result) paid value code scheme =
      .ok (.child caller message resume)) :
    -- The child target comes from CREATE2 with some salt, or from CREATE with the caller's nonce.
    (∃ salt, message.currentTarget =
      create2Address paid.message.currentTarget salt message.code) ∨
      -- Otherwise the target is the nonce-derived CREATE address.
      createAddress paid.message.currentTarget
        (paid.state.getAccount paid.message.currentTarget).nonce.toNat =
          .ok message.currentTarget := by
  unfold launchCreateUsing at launched
  dsimp only at launched
  split at launched
  · obtain ⟨_, _, hc⟩ := map_ok_iff.mp launched
    cases hc
  obtain ⟨place, hplace, launched⟩ := bind_ok_iff.mp launched
  have goal : (∃ salt, place = create2Address paid.message.currentTarget salt code) ∨
      createAddress paid.message.currentTarget
        (paid.state.getAccount paid.message.currentTarget).nonce.toNat = .ok place := by
    cases scheme with
    | create =>
      exact .inr (by
        simpa [CreateScheme.address, recordAccountRead,
          TransactionState.getAccount_recordAccountRead] using hplace)
    | create2 salt => exact .inl ⟨salt, (Except.ok.inj hplace).symm⟩
  clear hplace
  rcases keepReads_eq_ok launched with hr | ⟨_, hc⟩
  · obtain ⟨e1, -, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨e2, -, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := bind_ok_iff.mp hr
    split at hr
    · simp only [Except.ok.injEq, StepResult.child.injEq] at hr
      obtain ⟨-, rfl, -⟩ := hr
      exact goal
    · obtain ⟨_, -, hc⟩ := bind_ok_iff.mp hr
      cases hc
  · cases hc

/-- A creation goes to the address that its frame computes from the salt or from the nonce. -/
private theorem create_address {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (create : message.target = none) :
    (∃ salt, message.currentTarget =
      create2Address evm.message.currentTarget salt message.code) ∨
    createAddress evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat = .ok message.currentTarget := by
  rcases step_eq_ok_iff.mp h with ⟨-, hc⟩ | ⟨_, _, _, ⟨_, _, -, -, hc⟩ | ⟨_, -, hrun, h⟩⟩
  · cases hc
  · cases hc
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact absurd create (callStep_target_ne h)
  obtain ⟨run, launched⟩ := createStepUsing_run h
  have sc := run.sameContext
  rw [← sc.message, ← sc.state]
  exact launch_address launched

/-- A message call that the account does not sign, and that never creates it, keeps it bare. -/
private theorem messageCall_bare [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- A call targets the message's current target.
    (target : ∀ t, message.target = some t → message.currentTarget = t)
    -- Value transfer does not debit the address.
    (caller : message.shouldTransferValue = true → message.caller ≠ address)
    -- No EIP-7702 authorization in the call is signed by the address.
    (unsigned : ∀ auth ∈ auths, recoverAuthority auth ≠ some address)
    -- A top-level creation does not target the address.
    (away : message.target = none → message.currentTarget ≠ address)
    -- No frame of the call asks to create the address.
    (quiet : CallAll (Meter := Meter) (fun reached => ¬Asks address reached) chainId message state
      substate auths paid)
    -- The address is not marked for deletion before the call.
    (unmarked : address ∉ substate.accountsToDelete)
    -- The address starts bare with at least `n` wei.
    (bare : Bare address n state) :
    -- The address stays bare with at least `n` wei and remains unmarked.
    Bare address n output.state ∧ address ∉ output.accountsToDelete := by
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨bare, by simp [CallOutput.ofHalt]⟩
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨hstart, -, htarget, hcur⟩ := substate_prepareFirstFrame hfirst
  obtain ⟨⟨_, _, _, hmsg⟩, -, -⟩ := prepareFirstFrame_fields hfirst
  have hcaller : first.message.caller = message.caller := by rw [hmsg]
  have hmoves : first.message.shouldTransferValue = message.shouldTransferValue := by rw [hmsg]
  have same : first.state.getAccount address = state.getAccount address := by
    have reads := prepareFirstFrame_reads hfirst
    rcases target : message.target with _ | t <;> rw [target] at reads
    · exact reads.1.getAccount_eq List.not_mem_nil
    · obtain ⟨done, hdone, -, kept, -⟩ := reads
      rw [kept.getAccount_eq List.not_mem_nil]
      unfold applyAuthorizations at hdone
      exact account_authorizations hdone unsigned
  have bare1 : Bare address n first.state := bare.of_eq same
  have unmarked1 : address ∉ first.substate.accountsToDelete := hstart ▸ unmarked
  have from1 : first.message.shouldTransferValue = true → first.message.caller ≠ address := by
    rw [hcaller, hmoves]
    exact caller
  have quiet1 : Quiet address first.start := fun reached hr caller message resume hs ht heq =>
    quiet first hfirst reached hr ⟨caller, message, resume, hs, ht, heq⟩
  unfold FirstFrame.start at quiet1
  rw [htarget] at quiet1
  rcases hsome : message.target with _ | t
  · rw [hsome] at h quiet1
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    obtain ⟨kept, clean⟩ := run_bare burns quiet1 ⟨by rw [hcur]; exact away hsome, from1⟩ bare1
    rw [state_ofFrame]
    exact ⟨kept, fun mem => clean unmarked1 (accountsToDelete_ofFrame_subset _ _ _ address mem)⟩
  · rw [hsome] at h quiet1
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have empty : first.message.code.size ≠ 0 → first.message.currentTarget ≠ address := by
      intro hs heq
      have ht' : message.target = some address := by rw [hsome, ← target t hsome, ← hcur, heq]
      obtain ⟨run, hres⟩ := prepareFirstFrame_call_steps ht' hfirst
      subst hres
      have hsame : (run.read.recordAccountRead address).getAccount address =
          state.getAccount address := run.read_of
        (P := fun s => (s.recordAccountRead address).getAccount address = state.getAccount address)
        (account_authorizations run.doneOk unsigned) (account_authorizations run.doneOk unsigned)
      have hempty : run.code = .empty := by
        have read := run.codeOk
        rw [hsame, bare.1] at read
        simp [TransactionState.getCode] at read
        exact read.symm
      have hzero : run.result.message.code.size = 0 := run.result_of
        (fun _ => by show run.code.size = 0; rw [hempty]; rfl) fun _ _ named => by
          have named := (delegateOf_eq_some named).2
          rw [hempty, delegatedAddress_empty] at named
          cases named
      exact hs hzero
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    obtain ⟨kept, clean⟩ := run_bare burns quiet1 ⟨empty, from1⟩ bare1
    rw [state_ofFrame]
    exact ⟨kept, fun mem => clean unmarked1 (accountsToDelete_ofFrame_subset _ _ _ address mem)⟩

/-- The removal of the empty touched accounts keeps a bare account, which reads as empty. -/
private theorem bare_destroyTouched (tx : TransactionState) (touched : List Address)
    (h : Bare address n tx) :
    Bare address n (tx.destroyTouchedEmptyAccounts fork touched) := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact h
  · induction touched generalizing tx with
    | nil => exact h
    | cons other rest ih =>
      rw [List.foldl_cons]
      refine ih _ ?_
      split
      · rename_i hempty
        by_cases same : address = other
        · subst same
          refine h.of_eq ?_
          have old : tx.getAccount address = EMPTY_ACCOUNT := by
            unfold TransactionState.getAccount
            rw [(accountExistsAndIsEmpty_iff_eq_some tx address).mp hempty]
            rfl
          rw [old]
          simp [TransactionState.getAccount_destroyAccount]
        · exact h.of_eq (by simp [TransactionState.getAccount_destroyAccount, same])
      · exact h

/-- A run of a transaction that the account did not sign, and that never creates it. -/
private theorem run_bare_tx [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput}
    -- Running the transaction succeeds with `out`.
    (h : runTransaction Meter env block included tx = .ok out)
    -- The sender is not the address.
    (sender : included.sender ≠ address)
    -- No authorization in the transaction is signed by the address.
    (unsigned : ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address)
    -- A creation transaction does not target the address.
    (away : tx.to = none → createAddress included.sender
      ((TransactionState.ofBlock block).getAccount included.sender).nonce.toNat ≠ .ok address)
    -- No frame of the transaction asks to create the address.
    (quiet : TransactionAll Meter (fun reached => ¬Asks address reached) env block included tx out)
    -- The address starts bare with at least `n` wei.
    (bare : Bare address n (.ofBlock block)) :
    -- The address stays bare with at least `n` wei.
    Bare address n out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  have quiet1 := quiet run
  obtain ⟨htarget, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := run
  have bare1 : Bare address n bought :=
    bare.of_eq ((sameOutside_buyGas hbought).getAccount_eq (by simpa using Ne.symm sender))
  obtain ⟨bare2, unmarked⟩ := messageCall_bare (address := address) houtput
    (fun t ht => (recipient_of_transactionMessage htarget hmessage t ht).symm)
    (fun _ => by
      show message.caller ≠ address
      rw [caller_transactionMessage hmessage]
      exact sender)
    unsigned (fun hnone heq => by
      have none_to : tx.to = none := by
        have shape := hmessage
        unfold transactionMessage at shape
        rcases hto : tx.to with _ | place
        · rfl
        · rw [hto] at shape
          cases shape
          cases hnone
      have place : message.currentTarget = target := by
        have shape := hmessage
        unfold transactionMessage at shape
        rw [none_to] at shape
        cases shape
        rfl
      unfold messageTarget at htarget
      rw [none_to] at htarget
      exact away none_to ((mapError_ok_iff.mp htarget).trans
        (by rw [← place]; exact congrArg _ heq))) quiet1 (by simp) bare1
  obtain ⟨-, hn, hc, hb, -⟩ := settleGas_accounts hsettle address
  have bare3 : Bare address n settled :=
    ⟨hc.trans bare2.1, hn ▸ bare2.2.1, by have := bare2.2.2; omega⟩
  obtain ⟨deleted, same, final⟩ := deleteAccounts_eq_ok hdelete
  rw [final]
  exact bare_destroyTouched deleted _
    (bare3.of_eq (same.getAccount_eq (by simpa using unmarked)))

private theorem Bare.createEther {tx tx' : TransactionState} {target : Address} {amount : U256}
    (h : tx.createEther fork target amount = .ok tx') (bare : Bare address n tx) :
    Bare address n tx' := by
  obtain ⟨hb, hn, hc⟩ := TransactionState.getAccount_createEther h address
  exact ⟨hc.trans bare.1, hn ▸ bare.2.1, by have := bare.2.2; omega⟩

/-- No frame of a transaction, with the gas meter of its fork, creates the account. -/
private def TxQuiet (address : Address) (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam →
    TransactionAll Nat (fun reached => ¬Asks address reached) env block included tx out) ∧
  (.glamsterdam ≤ fork →
    TransactionAll StateGasMeter (fun reached => ¬Asks address reached) env block included tx out)

private theorem transaction_bare
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput}
    -- Processing the transaction succeeds with `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The sender is not the address.
    (sender : included.sender ≠ address)
    -- No authorization in the transaction is signed by the address.
    (unsigned : ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address)
    -- A creation transaction does not target the address.
    (away : tx.to = none → createAddress included.sender
      ((TransactionState.ofBlock block).getAccount included.sender).nonce.toNat ≠ .ok address)
    -- No frame of the transaction asks to create the address.
    (quiet : TxQuiet address env block included tx out)
    -- The address starts bare with at least `n` wei.
    (bare : Bare address n (.ofBlock block)) :
    -- The address stays bare with at least `n` wei.
    Bare address n out.state := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact run_bare_tx h sender unsigned away (quiet.2 late) bare
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact run_bare_tx h sender unsigned away (quiet.1 (Nat.lt_of_not_le late)) bare

open EthLib.Execution.Blocks

/-- No frame of a system call, with the gas meter of its fork, creates the account. -/
private def SysQuiet (address : Address) (env : BlockEnvironment fork) (block : BlockState)
    (target : Address) (data : ByteArray) : Prop :=
  (fork < .glamsterdam → CallAll (Meter := Nat) (fun reached => ¬Asks address reached)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅) ∧
  (.glamsterdam ≤ fork → CallAll (Meter := StateGasMeter) (fun reached => ¬Asks address reached)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅)

private theorem systemCall_bare {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call succeeds with `out`.
    (h : systemCall env block target data = .ok out)
    -- No frame of the system call asks to create the address.
    (quiet : SysQuiet address env block target data)
    -- The address starts bare with at least `n` wei.
    (bare : Bare address n (.ofBlock block)) :
    -- The address stays bare with at least `n` wei.
    Bare address n out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i late
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (messageCall_bare hcall (fun t ht => Option.some.inj ht)
      (fun no => absurd no (by simp [systemMessage])) (by simp)
      (fun no => absurd no (by simp [systemMessage])) (quiet.2 late)
      (by simp [systemSubstate, Substate.empty]) bare).1
  · rename_i late
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (messageCall_bare hcall (fun t ht => Option.some.inj ht)
      (fun no => absurd no (by simp [systemMessage])) (by simp)
      (fun no => absurd no (by simp [systemMessage])) (quiet.1 (Nat.lt_of_not_le late))
      (by simp [systemSubstate, Substate.empty]) bare).1

private theorem join_bare {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (bare : Bare address n tx) :
    Bare address n (.ofBlock body'.blockState) :=
  bare.of_eq (BodyState.getAccount_joinCall h address)

/-- A body in which nothing signs for the account or creates it, where the body runs it. -/
private structure BodyQuiet (address : Address) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop where
  unsigned : ∀ tx ∈ block.transactions, recoverSender fork tx ≠ .ok address ∧
    ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address
  roots : ∀ hDencun : .dencun ≤ fork, SysQuiet address env start BEACON_ROOTS_ADDRESS
    ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩
  history : ∀ (hDencun : .dencun ≤ fork) out mid,
    systemCall env start BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out →
    (BodyState.init start).joinCall out.postState = .ok mid → .pectra ≤ fork →
    SysQuiet address env mid.blockState HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩
  transactions : ∀ body before tx index included out,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    FoldVisits (fun before item => applyTransaction env item.2 before item.1)
      { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
                transactionResults := [] } block.transactions.zipIdx before (tx, index) →
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included →
    processTransaction env before.block included tx = .ok out →
    (tx.to = none → createAddress included.sender
      ((TransactionState.ofBlock before.block).getAccount included.sender).nonce.toNat ≠
        .ok address) ∧
    TxQuiet address env before.block included tx out
  requests : ∀ body txs state withdrawn before contract,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    applyTransactions env body block.transactions = .ok txs →
    (∀ hShapella : .shapella ≤ fork,
      withdrawalState fork txs.body.blockState (block.withdrawals hShapella) = .ok state) →
    (txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).joinCall state = .ok withdrawn →
    .pectra ≤ fork →
    FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
      (requestContracts fork) before contract →
    SysQuiet address env before.body.blockState contract.address .empty

private theorem body_bare (cancun : .dencun ≤ fork) 
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output)
    (quiet : BodyQuiet address env block start)
    (bare : Bare address n (.ofBlock start)) : Bare address n (.ofBlock output.block) := by
  let P : BlockState → Prop := fun b => Bare address n (.ofBlock b)
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) cancun
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) cancun
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  rw [daoTransfer_of_paris_le paris] at hState
  cases hState
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok hBody
  have h₁ : P body.blockState := by
    obtain ⟨one, hOne, hJoinOne⟩ := hFirst cancun
    have hmid : P mid.blockState :=
      join_bare hJoinOne (systemCall_bare hOne (quiet.roots cancun) bare)
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact join_bare hJoin (systemCall_bare hOut
        (quiet.history cancun one mid hOne hJoinOne hPectra) hmid)
    · rw [hNoSecond hPectra]
      exact hmid
  have h₂ : P txs.body.blockState := by
    have hTxs' := hTxs
    rw [applyTransactions_unfold] at hTxs'
    refine foldlM_ok_invariant_of_visits (fun b : BodyOutput fork => P b.body.blockState)
      (fun b item after visits hb hstep => ?_) h₁ hTxs'
    obtain ⟨tx, index⟩ := item
    have mem : tx ∈ block.transactions := by
      obtain ⟨pre, post, split, -⟩ := visits
      have : (tx, index) ∈ block.transactions.zipIdx := by rw [split]; simp
      exact List.fst_mem_of_mem_zipIdx this
    · obtain ⟨run, rfl⟩ := applyTransaction_steps hstep
      obtain ⟨checked, same⟩ := checkInclusion_steps run.includedOk
      have sender : run.included.sender ≠ address := fun heq =>
        (quiet.unsigned tx mem).1 (by rw [checked.senderOk, ← heq, same])
      obtain ⟨away, frames⟩ :=
        quiet.transactions body b tx index _ _ hBody visits run.includedOk run.outOk
      exact join_bare run.bodyOk
        (transaction_bare run.outOk sender (quiet.unsigned tx mem).2 away frames hb)
  obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
  have h₃ : P withdrawn.blockState :=
    join_bare hJoin (foldlM_ok_invariant (Bare address n)
      (fun _ _ _ hs step => hs.createEther step) h₂ hTx)
  have h₄ : P requested.blockState := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      refine foldlM_ok_invariant_of_visits (fun s : RequestsOutput => P s.body.blockState)
        (fun s contract s' visits hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin', -⟩ := readRequest_eq_ok hstep
      exact join_bare hJoin' (systemCall_bare (checkedSystemCall_ok hOut).2.1
        (quiet.requests body txs tx withdrawn s contract hBody hTxs (fun _ => hTx) hJoin hp
          visits) hs)
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact h₃
  obtain ⟨last, htx, hblock⟩ := runAsTransaction_eq_ok hRewards
  rw [hblock]
  rw [payRewards_of_paris_le paris] at htx
  cases htx
  exact h₄.of_eq (TransactionState.getAccount_ofBlock_incorporateTxIntoBlock _ _)

/-- The first block that is not quiet starts from a chain where the account is still bare. -/
private theorem chain_bare {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The chain run from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is at Dencun or later.
    (forks : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    -- The address starts bare with at least `n` wei.
    (bare : Bare address n (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    -- Either the address stays bare through the whole run,
    Bare address n (.ofBlock ⟨last.state, ∅, ∅, ∅, ∅⟩) ∨
      -- or a first block breaks quietness while the address is still bare.
      ∃ earlier fork block later mid hashes, blocks = earlier ++ ⟨fork, block⟩ :: later ∧
        ChainRunTo chain earlier mid ∧ Bare address n (.ofBlock ⟨mid.state, ∅, ∅, ∅, ∅⟩) ∧
        recentHashes mid.recent = .ok hashes ∧
        (∃ body, startSystemCalls
          (blockEnvironment mid.config hashes block.header)
          block.header.parentHash (.init ⟨mid.state, ∅, ∅, ∅, ∅⟩) = .ok body) ∧
        ¬BodyQuiet address (blockEnvironment mid.config hashes block.header)
          block ⟨mid.state, ∅, ∅, ∅, ∅⟩ := by
  induction run with
  | nil => exact .inl bare
  | @cons chain last fork block post rest checkSeal transition _ ih =>
    have cancun := forks _ List.mem_cons_self
    obtain ⟨-, -, hashes, output, _, known, hbody, -, -, rfl⟩ := stateTransition_eq_ok transition
    by_cases quiet : BodyQuiet address
        (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩
    · rcases ih (fun e he => forks e (List.mem_cons_of_mem _ he))
          ((body_bare cancun hbody quiet bare).of_eq
            (BlockState.getAccount_applyChanges output.block address)) with
        done | ⟨earlier, f, b, later, mid, known', split, reach, rest'⟩
      · exact .inl done
      · exact .inr ⟨⟨fork, block⟩ :: earlier, f, b, later, mid, known', by rw [split]; rfl,
          .cons checkSeal transition reach, rest'⟩
    · obtain ⟨state, body, _, _, _, hState, hBody, -⟩ := applyBody_eq_ok hbody
      rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) cancun)] at hState
      cases hState
      exact .inr ⟨[], fork, block, rest, chain, hashes, rfl, .nil _, bare, known, ⟨body, hBody⟩,
        quiet⟩

/-- A frame that asks for a creation at the planned address has the planned inputs, or others. -/
private theorem makes_of_asks {deployer : Address} {salt : U256} {initCode : ByteArray}
    -- The planned CREATE2 address matches `address`.
    (planned : create2Address deployer salt initCode = address)
    -- The frame asks to create `address`.
    {frame : Evm fork Meter} (asks : Asks address frame) :
    -- The creation step targets `address` via the planned inputs, a CREATE2 collision, or CREATE.
    ∃ caller message resume, step fork frame = .ok (.child caller message resume) ∧
      message.target = none ∧ message.currentTarget = address ∧
      ((frame.message.currentTarget = deployer ∧ message.code = initCode) ∨
        (∃ other, (frame.message.currentTarget, other, message.code) ≠
            (deployer, salt, initCode) ∧
          create2Address frame.message.currentTarget other message.code =
            create2Address deployer salt initCode) ∨
        createAddress frame.message.currentTarget
          (frame.state.getAccount frame.message.currentTarget).nonce.toNat =
            .ok (create2Address deployer salt initCode)) := by
  obtain ⟨caller, message, resume, hs, ht, heq⟩ := asks
  refine ⟨caller, message, resume, hs, ht, heq, ?_⟩
  rcases create_address hs ht with ⟨other, two⟩ | one
  · by_cases same : (frame.message.currentTarget, other, message.code) = (deployer, salt, initCode)
    · simp only [Prod.mk.injEq] at same
      exact .inl ⟨same.1, same.2.2⟩
    · exact .inr (.inl ⟨other, same, two.symm.trans (heq.trans planned.symm)⟩)
  · exact .inr (.inr (by rw [planned, ← heq]; exact one))

/-- At the start of a block, an account reads as the state of the chain holds it. -/
private theorem read_start (state : State) (address : Address) :
    (TransactionState.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩).getAccount address =
      (state.getAccountOptional address).getD EMPTY_ACCOUNT := by
  simp [TransactionState.getAccount, TransactionState.getAccountOptional, TransactionState.ofBlock]

/-- Ether sent to a planned CREATE2 address waits there until the address signs or is made. -/
theorem ChainRunTo.create2_untouched_or_created
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Some blocks take one chain to another.
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is at Dencun or later.
    (forks : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    {deployer address : Address} {salt : U256} {initCode : ByteArray}
    -- CREATE2 by `deployer`, with this salt and init code, gives `address`.
    (planned : create2Address deployer salt initCode = address)
    -- Before the blocks, the address holds no code.
    (noCode : ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
      EMPTY_CODE_HASH)
    -- Before the blocks, the address has nonce 0.
    (noNonce : ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce = 0) :
    -- A chain is untouched when the address has no code, nonce 0, and at least its starting ether.
    let untouched : BlockChain → Prop := fun now =>
      let account := (now.state.getAccountOptional address).getD EMPTY_ACCOUNT
      account.codeHash = EMPTY_CODE_HASH ∧ account.nonce = 0 ∧
        ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance.toNat ≤
          account.balance.toNat
    -- A frame makes the address when its next step sends a creation targeting it.
    let makes : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter], Evm fork Meter → Prop :=
      fun {fork _} _ frame => ∃ caller message resume,
        step fork frame = .ok (.child caller message resume) ∧
        message.target = none ∧ message.currentTarget = address ∧
        ((frame.message.currentTarget = deployer ∧ message.code = initCode) ∨
          (∃ other, (frame.message.currentTarget, other, message.code) ≠
              (deployer, salt, initCode) ∧
            create2Address frame.message.currentTarget other message.code =
              create2Address deployer salt initCode) ∨
          createAddress frame.message.currentTarget
            (frame.state.getAccount frame.message.currentTarget).nonce.toNat =
              .ok (create2Address deployer salt initCode))
    -- Either the address is untouched after all the blocks,
    untouched last ∨
    -- or there is a block before which it is untouched, and that block holds one of these events.
    ∃ earlier fork block later mid hashes,
      blocks = earlier ++ ⟨fork, block⟩ :: later ∧ ChainRunTo chain earlier mid ∧
      untouched mid ∧ recentHashes mid.recent = .ok hashes ∧
      let env := blockEnvironment mid.config hashes block.header
      let first : BlockState :=
        { preState := mid.state, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ }
      -- The address itself signed a transaction or an authorization of EIP-7702.
      (∃ tx ∈ block.transactions, recoverSender fork tx = .ok address ∨
        ∃ auth ∈ tx.authorizations, recoverAuthority auth = some address) ∨
      ∃ body, startSystemCalls env block.header.parentHash (.init first) =
          .ok body ∧
        -- A transaction creates the address with its nonce or has a frame that makes it.
        ((∃ before tx index included out,
          FoldVisits (fun before item => applyTransaction env item.2 before item.1)
            { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
                transactionResults := [] } block.transactions.zipIdx before (tx, index) ∧
          checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
          processTransaction env before.block included tx = .ok out ∧
          ((tx.to = none ∧ createAddress included.sender
              ((TransactionState.ofBlock before.block).getAccount included.sender).nonce.toNat =
                .ok address) ∨
            (fork < .glamsterdam ∧
              ¬TransactionAll Nat (fun frame => ¬makes frame) env before.block included tx out) ∨
            (.glamsterdam ≤ fork ∧ ¬TransactionAll StateGasMeter (fun frame => ¬makes frame)
              env before.block included tx out))) ∨
        -- Or a frame of a system call of the block makes the address.
        ∃ start target data,
          ((start = first ∧ target = BEACON_ROOTS_ADDRESS ∧
              ∃ hDencun : .dencun ≤ fork,
                data = ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩) ∨
            (∃ (hDencun : .dencun ≤ fork) (out : SystemCallOutput) (between : BodyState),
              systemCall env first BEACON_ROOTS_ADDRESS
                ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
              (BodyState.init first).joinCall out.postState = .ok between ∧
              start = between.blockState ∧ target = HISTORY_STORAGE_ADDRESS ∧
              data = ⟨block.header.parentHash.toArray⟩) ∨
            ∃ txs state withdrawn before contract,
              applyTransactions env body block.transactions = .ok txs ∧
              (∀ hShapella : .shapella ≤ fork, withdrawalState fork txs.body.blockState
                (block.withdrawals hShapella) = .ok state) ∧
              (txs.body.beginBlockAccessIndex
                (UInt32.ofNat (block.transactions.length + 1))).joinCall state = .ok withdrawn ∧
              FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
                (requestContracts fork) before contract ∧
              start = before.body.blockState ∧ target = contract.address ∧ data = .empty) ∧
          ((fork < .glamsterdam ∧ ¬CallAll (Meter := Nat) (fun frame => ¬makes frame)
              env.chainId.toNat (systemMessage env target data) (.ofBlock start)
              (systemSubstate env target) [] ∅) ∨
            (.glamsterdam ≤ fork ∧ ¬CallAll (Meter := StateGasMeter) (fun frame => ¬makes frame)
              env.chainId.toNat (systemMessage env target data) (.ofBlock start)
              (systemSubstate env target) [] ∅))) := by
  intro untouched makes
  have some_makes : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter] {frame : Evm fork Meter},
      ¬makes frame → ¬Asks address frame := fun none asks => none (makes_of_asks planned asks)
  have same : ∀ now : BlockChain, Bare address
      ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance.toNat
        (.ofBlock ⟨now.state, ∅, ∅, ∅, ∅⟩) → untouched now := fun now bare => by
    unfold Bare at bare
    rwa [read_start] at bare
  rcases chain_bare run forks (address := address)
    (n := ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance.toNat)
    (by unfold Bare; rw [read_start]; exact ⟨noCode, noNonce, Nat.le_refl _⟩) with
    done | ⟨earlier, fork, block, later, mid, hashes, split, reach, bare, known, ⟨body, hBody⟩,
      loud⟩
  · exact .inl (same _ done)
  refine .inr ⟨earlier, fork, block, later, mid, hashes, split, reach, same _ bare, known, ?_⟩
  intro env first
  apply Classical.byContradiction
  intro none
  have noSign := fun h => none (.inl h)
  have noTx := fun h => none (.inr ⟨body, hBody, .inl h⟩)
  have noSys := fun h => none (.inr ⟨body, hBody, .inr h⟩)
  have sys : ∀ start target data, _ → SysQuiet address env start target data :=
    fun start target data place =>
      ⟨fun early => Classical.byContradiction fun bad => noSys ⟨start, target, data, place,
          .inl ⟨early, fun all => bad fun one hf r hr => some_makes (all one hf r hr)⟩⟩,
        fun late => Classical.byContradiction fun bad => noSys ⟨start, target, data, place,
          .inr ⟨late, fun all => bad fun one hf r hr => some_makes (all one hf r hr)⟩⟩⟩
  refine loud ⟨fun tx mem => ⟨fun s => noSign ⟨tx, mem, .inl s⟩,
      fun auth ha s => noSign ⟨tx, mem, .inr ⟨auth, ha, s⟩⟩⟩,
    fun hDencun => sys _ _ _ (.inl ⟨rfl, rfl, hDencun, rfl⟩),
    fun hDencun out between hOut hJoin _ =>
      sys _ _ _ (.inr (.inl ⟨hDencun, out, between, hOut, hJoin, rfl, rfl, rfl⟩)),
    fun body' before tx index included out hBody' visits hIn hOut => ?_,
    fun body' txs state withdrawn before contract hBody' hTxs hState hJoin _ visits => ?_⟩
  · cases hBody.symm.trans hBody'
    refine ⟨fun plain made => noTx ⟨before, tx, index, included, out, visits, hIn, hOut,
      .inl ⟨plain, made⟩⟩, fun early => Classical.byContradiction fun bad => ?_,
      fun late => Classical.byContradiction fun bad => ?_⟩
    · exact noTx ⟨before, tx, index, included, out, visits, hIn, hOut, .inr (.inl ⟨early,
        fun all => bad fun run one hf r hr => some_makes (all run one hf r hr)⟩)⟩
    · exact noTx ⟨before, tx, index, included, out, visits, hIn, hOut, .inr (.inr ⟨late,
        fun all => bad fun run one hf r hr => some_makes (all run one hf r hr)⟩)⟩
  · cases hBody.symm.trans hBody'
    exact sys _ _ _ (.inr (.inr ⟨txs, state, withdrawn, before, contract, hTxs, hState, hJoin,
      visits, rfl, rfl, rfl⟩))


end EthLib.Execution.Blocks
