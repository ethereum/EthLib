module

public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Execution.Proofs.State.Agreement
import EthLib.Execution.Proofs.Evm.Call.Fresh
import EthLib.Execution.Proofs.Evm.Call.Unmarked
import EthLib.Execution.Proofs.Transactions.Authorization
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: consecutive account nonces along a chain

Along a chain run from Paris on, an account's transactions carry consecutive nonces.
-/

@[expose] public section

namespace EthLib.Execution.Blocks


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (SameOutside)
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address}

/-- The account has the same nonce in both states. -/
private def Even (address : Address) (tx tx' : TransactionState) : Prop :=
  (tx'.getAccount address).nonce = (tx.getAccount address).nonce

private theorem Even.trans {a b c : TransactionState} (one : Even address a b)
    (two : Even address b c) :
    Even address a c := Eq.trans two one

private theorem Even.of_eq {a b : TransactionState}
    (h : b.getAccount address = a.getAccount address) :
    Even address a b := by
  unfold Even
  rw [h]

private theorem Even.of_same {l : List Address} {a b : TransactionState} (h : SameOutside l a b)
    (out : address ∉ l) : Even address a b := .of_eq (h.getAccount_eq out)

private theorem even_modifyState {tx tx' : TransactionState} {other : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork other f = .ok tx')
    (hf : ∀ a b, f a = .ok b → b.nonce = a.nonce) : Even address tx tx' := by
  obtain ⟨account, ok, self, rest⟩ := TransactionState.modifyState_eq_ok h
  unfold Even
  by_cases same : address = other
  · subst same
    rw [self]
    exact hf _ _ ok
  · rw [rest address same]

private theorem even_credit {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.modifyState fork other (Account.credit other amount) = .ok tx') :
    Even address tx tx' :=
  even_modifyState h fun _ _ hc => by rw [Account.credit_frame hc]

private theorem even_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : Even address tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, one, two⟩ := bind_ok_iff.mp h
  exact (even_modifyState one fun _ _ hd => by rw [Account.debit_frame hd]).trans
    (even_credit two)

private theorem even_setBalance {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.setAccountBalance fork other amount = .ok tx') : Even address tx tx' :=
  even_modifyState h fun _ _ hs => by cases hs; rfl

private theorem even_selfdestruct {tx tx' : TransactionState} {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    Even address tx tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, one, ⟨-, two⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, one, two⟩
  · exact (even_moveEther one).trans (even_setBalance two)
  · exact even_moveEther one
  · exact (even_credit one).trans (even_setBalance two)

/-- A step of a frame at another account keeps the nonce of this one. -/
private theorem stepRules_even (address : Address) :
    StepRules fork (fun a b : Evm fork Meter =>
      (a.message.currentTarget ≠ address → b.message.currentTarget ≠ address) ∧
        (a.message.currentTarget ≠ address → Even address a.state b.state)) where
  trans one two := ⟨fun h => two.1 (one.1 h), fun h => (one.2 h).trans (two.2 (one.1 h))⟩
  static h := ⟨fun ne => h.message ▸ ne, fun _ => .of_same h.state List.not_mem_nil⟩
  sstore _ _ _ _ h := ⟨id, fun ne =>
    .of_same (TransactionState.sameOutside_setStorage h) (by simpa using Ne.symm ne)⟩
  tstore _ _ _ _ := ⟨id, fun _ => .of_eq rfl⟩
  log _ hs _ hm _ := ⟨fun ne => hm ▸ ne, fun _ => .of_eq (by rw [hs])⟩
  selfdestruct _ _ h := by
    refine ⟨fun ne => message_finishSelfdestruct h ▸ ne, fun _ => ?_⟩
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact even_selfdestruct run.stateOk
  incrementNonce _ _ _ h := ⟨id, fun ne =>
    .of_same (TransactionState.sameOutside_incrementNonce h) (by simpa using Ne.symm ne)⟩
  incorporate h := ⟨fun ne => by rw [message_incorporateChild]; exact ne,
    fun ne => by rw [state_incorporateChild]; exact h.2 ne⟩

private theorem even_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    Even address state entry := by
  have start : Even address state (startState fork message state) := .of_eq (by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    by_cases ht : address = message.currentTarget
    · rw [ht, TransactionState.getAccount_touchAccount_self]
    · rw [TransactionState.getAccount_touchAccount ht])
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (even_moveEther moved)

private theorem even_restore {tx snapshot : TransactionState}
    (h : tx.blockState = snapshot.blockState) :
    Even address snapshot (tx.restoreTxState snapshot) :=
  .of_same (TransactionState.sameOutside_restoreTxState h) List.not_mem_nil

/-- No message changes the nonce of an account that has one and holds no code. -/
private theorem message_even [LawfulGasMeter Meter] (address : Address) (n : Nat) :
    -- Both call and creation messages preserve the nonce of a codeless account with nonce >= 1.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        (message.currentTarget = address → message.code.size = 0) →
          PlainAccount address state → Even address state ended.val.state) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        (state.getAccount message.currentTarget).nonce ≠ EthLib.Execution.State.MAX_NONCE →
        message.currentTarget ≠ address →
          PlainAccount address state → Even address state ended.val.state) := by
  have C := (stepRules_createsFresh (fork := fork) (Meter := Meter)).and stepRules_messageCode
  have T := C.and (stepRules_even address)
  let R : Evm fork Meter → Evm fork Meter → Prop := fun a b =>
    (b.message = a.message ∧ b.code = a.code ∧ CreatesFresh (fun _ => False) a.state b.state) ∧
      ((a.message.currentTarget = address → a.code.size = 0) →
        PlainAccount address a.state → Even address a.state b.state)
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → R a b := fun h =>
    ⟨⟨(C.static h).2.1, (C.static h).2.2, (C.static h).1⟩,
      fun _ _ => .of_same h.state List.not_mem_nil⟩
  let Mcall : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      CreatesFresh (fun _ => False) state ended.state ∧ ended.message = message ∧
        ((message.currentTarget = address → message.code.size = 0) →
            PlainAccount address state → Even address state ended.state)
  let Mcreate0 : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      CreatesFresh (· = message.currentTarget) state ended.state ∧
        (message.currentTarget ≠ address →
            PlainAccount address state → Even address state ended.state)
  let Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate meter ended =>
      (state.getAccount message.currentTarget).nonce ≠ EthLib.Execution.State.MAX_NONCE →
        Mcreate0 message state substate meter ended
  have steps : ∀ {evm : Evm fork Meter} {result : StepResult fork Meter},
      True → step fork evm = .ok result →
        StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result := by
    intro evm result _ h
    by_cases hsize : evm.code.size = 0
    · have h' := h
      unfold step stepWith at h'
      dsimp (config := { zeta := false }) only [id] at h'
      simp only [hsize, Nat.not_lt_zero, ↓reduceDIte, stopStep, Functor.map, Except.map,
        Except.ok.injEq] at h'
      subst h'
      exact ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
    have r := T.step h
    have conv : ∀ {b : Evm fork Meter},
        (CreatesFresh (fun _ => False) evm.state b.state ∧
          b.message = evm.message ∧ b.code = evm.code) ∧
          ((evm.message.currentTarget ≠ address → b.message.currentTarget ≠ address) ∧
            (evm.message.currentTarget ≠ address → Even address evm.state b.state)) → R evm b :=
      fun t => ⟨⟨t.1.2.1, t.1.2.2, t.1.1⟩,
        fun hinv' _ => t.2.2 fun heq => hsize (hinv' heq)⟩
    cases result with
    | next after => exact conv r
    | child caller message resume =>
      have rc := conv r.1
      have hcf : CreatesFresh (fun _ => False) evm.state caller.state := r.1.1.1
      refine ⟨rc, fun child after hres hc0 => ?_⟩
      have hc : ChildRelByKind Mcall Mcreate0 caller message child := by
        unfold ChildRelByKind ChildRel at hc0 ⊢
        rcases ht : message.target with _ | target
        · simp only [ht] at hc0 ⊢
          exact hc0 (step_eq_child_create_nonce_ne h ht)
        · simp only [ht] at hc0 ⊢
          exact hc0
      obtain ⟨hf, hm, hcode⟩ := createsFresh_messageCode_resume h hres ⟨hcf, rc.1.1, rc.1.2.1⟩
        (hc.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1))
      refine ⟨⟨hm, hcode, hf⟩, fun hinv' plain => ?_⟩
      have hne : evm.message.currentTarget ≠ address := fun heq => hsize (hinv' heq)
      have pcaller : PlainAccount address caller.state :=
        PlainAccount.of_createsFresh hcf plain id
      rw [(sameContext_of_step_eq_child h hres).state, state_incorporateChild]
      refine (r.1.2.2 hne).trans ?_
      unfold ChildRelByKind ChildRel at hc
      rcases ht : message.target with _ | target
      · simp only [ht] at hc
        refine hc.2 (fun heq => ?_) pcaller
        have hd := TransactionState.nonce_eq_zero_of_accountDeployable
          (step_eq_child_deployable h ht)
        rw [heq] at hd
        have := plain.1
        rw [hd] at this
        exact absurd this (by decide)
      · simp only [ht] at hc
        refine hc.2.2 (fun heq => ?_) pcaller
        rcases step_eq_child_staticCode h (by simp [ht]) with he | sc
        · exact absurd (he ▸ heq) hne
        · apply Classical.byContradiction
          intro hsize
          exact sc hsize (heq ▸ plain.2.2)
  have both := processMessage_rel_byKind (fork := fork) (Meter := Meter) (R := R)
    (Inv := fun _ => True) (Mcall := Mcall) (Mcreate := Mcreate)
    (fun evm => ofStatic (.refl evm))
    (fun {a b c} hab hbc => ⟨⟨hbc.1.1.trans hab.1.1, hbc.1.2.1.trans hab.1.2.1,
        hab.1.2.2.trans hbc.1.2.2 fun _ h => h.elim⟩,
      fun hinv plain =>
        (hab.2 hinv plain).trans
          (hbc.2 (by rw [hab.1.1, hab.1.2.1]; exact hinv)
            (PlainAccount.of_createsFresh hab.1.2.2 plain id))⟩)
    (fun _ _ => trivial)
    (fun evm error _ => ofStatic (staticStep_exceptionalHalt evm error))
    steps
    (fun _ _ => ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => ofStatic (staticStep_runPrecompile h))
    (fun {message state entry substate entrySubstate meter ended} hentry hrun => by
      have hr := hrun trivial
      refine ⟨createsFresh_rollbackOnError hentry hr.1.2.2,
        (message_rollbackOnError state ended).trans hr.1.1, fun hinv plain => ?_⟩
      have total := (even_entered hentry).trans (hr.2 hinv
        (PlainAccount.of_createsFresh (createsFresh_entered hentry) plain id))
      have hblock := ((createsFresh_entered hentry).trans hr.1.2.2
        fun _ h => h.elim).blockState
      rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
      · exact even_restore hblock
      · exact total)
    (fun {message state _ _ _ evm _} hp hm hd guard => by
      refine ⟨createsFresh_depositCode guard hp hm.1 (congrArg (·.currentTarget) hm.2.1) hd,
        fun hne plain => ?_⟩
      have fr := createsFresh_prepareCreation guard hp
      have total := (Even.of_eq (fr.2 address (Ne.symm hne))).trans
        (hm.2.2 (fun heq => absurd heq hne)
          (PlainAccount.of_createsFresh fr.1 plain (Ne.symm hne)))
      have out : address ∉ [evm.message.currentTarget] := by
        rw [hm.2.1]
        simpa using Ne.symm hne
      rcases (depositCode_cases hd).2.2 with hs | hs | hs
      · rw [hs]
        exact even_restore (hm.1.blockState.trans fr.1.blockState)
      · rw [hs]
        exact total
      · exact total.trans (.of_same (TransactionState.sameOutside_setCode hs) out))
    n
  exact ⟨fun message state substate meter held hn ended h =>
      (both.1 message state substate meter held hn ended h).2.2,
    fun message state substate meter held hn ended h guard =>
      (both.2 message state substate meter held hn ended h guard).2⟩

/-- An account without code whose nonce is `n`, which is at least 1. -/
private def Safe (address : Address) (n : Nat) (tx : TransactionState) : Prop :=
  1 ≤ n ∧ (tx.getAccount address).codeHash = EMPTY_CODE_HASH ∧
    (tx.getAccount address).nonce.toNat = n

private theorem Safe.one_le {n : Nat} {tx : TransactionState} (h : Safe address n tx) :
    1 ≤ (tx.getAccount address).nonce := by
  rw [UInt64.le_iff_toNat_le, h.2.2]
  exact h.1

private theorem Safe.of_eq {n : Nat} {a b : TransactionState} (h : Safe address n a)
    (same : b.getAccount address = a.getAccount address) : Safe address n b := by
  unfold Safe
  rw [same]
  exact h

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

/-- A message call without an authorization of the account keeps its nonce. -/
private theorem messageCall_safe [LawfulGasMeter Meter] {chainId n : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- A call targets the message's current target.
    (target : ∀ t, message.target = some t → message.currentTarget = t)
    -- No EIP-7702 authorization in the call is signed by the account.
    (unsigned : ∀ auth ∈ auths, recoverAuthority auth ≠ some address)
    -- The account was not created in this transaction.
    (fresh : address ∉ state.createdAccounts)
    -- The account is not marked for deletion before the call.
    (unmarked : address ∉ substate.accountsToDelete)
    -- The account starts codeless with nonce `n` at least 1.
    (safe : Safe address n state) :
    -- The account keeps its nonce and stays codeless, and remains unmarked.
    Safe address n output.state ∧ address ∉ output.accountsToDelete := by
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨safe, by simp [CallOutput.ofHalt]⟩
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨hstart, -, -, hcur⟩ := substate_prepareFirstFrame hfirst
  have same : first.state.getAccount address = state.getAccount address := by
    have reads := prepareFirstFrame_reads hfirst
    rcases target : message.target with _ | t <;> rw [target] at reads
    · exact reads.1.getAccount_eq List.not_mem_nil
    · obtain ⟨done, hdone, -, kept, -⟩ := reads
      rw [kept.getAccount_eq List.not_mem_nil]
      unfold applyAuthorizations at hdone
      exact account_authorizations hdone unsigned
  have safe1 : Safe address n first.state := safe.of_eq same
  have plain : PlainAccount address first.state :=
    ⟨safe1.one_le, by rw [createdAccounts_prepareFirstFrame hfirst]; exact fresh, safe1.2.1⟩
  have unmarked1 : address ∉ first.substate.accountsToDelete := hstart ▸ unmarked
  rcases hsome : message.target with _ | t
  · have hnone := hsome
    rw [hsome] at h
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have ne : first.message.currentTarget ≠ address := by
      rw [hcur]
      intro heq
      obtain ⟨run, -⟩ := prepareFirstFrame_create_steps hnone hfirst
      have zero : (state.getAccount message.currentTarget).nonce = 0 := by
        simpa using TransactionState.nonce_eq_zero_of_accountDeployable run.deployable
      rw [heq] at zero
      have one := safe.one_le
      rw [zero] at one
      exact absurd one (by decide)
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
        EthLib.Execution.State.MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce hnone hfirst]
      decide
    have fr := PlainAccount.of_createsFresh (createsFresh_processCreateMessage guard hrun)
      plain ne.symm
    have even := (message_even address first.message.gas).2 _ _ _ _ _ rfl _ hrun guard ne
      plain
    rw [state_ofFrame]
    exact ⟨⟨safe.1, fr.2.2, (congrArg UInt64.toNat even).trans safe1.2.2⟩, fun mem =>
      unmarked_processCreateMessage guard hrun ne plain unmarked1
        (accountsToDelete_ofFrame_subset _ _ _ address mem)⟩
  · rw [hsome] at h
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have empty : first.message.currentTarget = address → first.message.code.size = 0 := by
      intro heq
      have ht' : message.target = some address := by rw [hsome, ← target t hsome, ← hcur, heq]
      obtain ⟨run, hres⟩ := prepareFirstFrame_call_steps ht' hfirst
      subst hres
      have hsame : (run.read.recordAccountRead address).getAccount address =
          state.getAccount address := run.read_of
        (P := fun s => (s.recordAccountRead address).getAccount address = state.getAccount address)
        (account_authorizations run.doneOk unsigned) (account_authorizations run.doneOk unsigned)
      have hempty : run.code = .empty := by
        have read := run.codeOk
        rw [hsame, safe.2.1] at read
        simp [TransactionState.getCode] at read
        exact read.symm
      refine run.result_of (fun _ => by show run.code.size = 0; rw [hempty]; rfl)
        fun _ _ named => ?_
      have named := (delegateOf_eq_some named).2
      rw [hempty, delegatedAddress_empty] at named
      cases named
    have fr := PlainAccount.of_createsFresh (createsFresh_processMessage hrun) plain id
    have even := (message_even address first.message.gas).1 _ _ _ _ _ rfl _ hrun empty plain
    rw [state_ofFrame]
    exact ⟨⟨safe.1, fr.2.2, (congrArg UInt64.toNat even).trans safe1.2.2⟩, fun mem =>
      unmarked_processMessage hrun empty plain unmarked1
        (accountsToDelete_ofFrame_subset _ _ _ address mem)⟩

/-- A transaction raises the nonce of its sender by one and keeps that of every other account. -/
private theorem run_safe [LawfulGasMeter Meter] {n : Nat}
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput}
    -- Running the transaction succeeds with `out`.
    (h : runTransaction Meter env block included tx = .ok out)
    -- The sender's nonce is below the maximum nonce.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      EthLib.Execution.State.MAX_NONCE)
    -- No authorization in the transaction is signed by the account.
    (unsigned : ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address)
    -- The account starts codeless with nonce `n` at least 1.
    (safe : Safe address n (.ofBlock block)) :
    -- The account's nonce increments by one if it sent the transaction, and stays `n` otherwise.
    Safe address (if included.sender = address then n + 1 else n) out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  obtain ⟨htarget, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := run
  have created : bought.createdAccounts = ∅ := by
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp hbought
    rw [TransactionState.createdAccounts_modifyState hfee,
      TransactionState.createdAccounts_modifyState hmid]
    rfl
  generalize next : (if included.sender = address then n + 1 else n) = k
  have safe1 : Safe address k bought := by
    by_cases sender : included.sender = address
    · rw [ite_eq_left sender] at next
      subst sender
      refine ⟨by omega, (buyGas_keeps guard hbought).1.trans safe.2.1, ?_⟩
      rw [(buyGas_sender rfl hbought).2.2, nonce_add_one_toNat guard, safe.2.2]
      exact next
    · rw [ite_eq_right sender] at next
      subst next
      exact safe.of_eq ((sameOutside_buyGas hbought).getAccount_eq (by simpa using Ne.symm sender))
  obtain ⟨safe2, unmarked⟩ := messageCall_safe (address := address) houtput
    (fun t ht => (recipient_of_transactionMessage htarget hmessage t ht).symm)
    unsigned (by simp [created]) (by simp) safe1
  obtain ⟨-, hn, hc, -, -⟩ := settleGas_accounts hsettle address
  have safe3 : Safe address k settled := ⟨safe2.1, hc.trans safe2.2.1, 
    (congrArg UInt64.toNat hn).trans safe2.2.2⟩
  exact safe3.of_eq (getAccount_deleteAccounts hdelete safe3.one_le unmarked)

private theorem transaction_safe {n : Nat}
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput}
    -- Processing the transaction succeeds with `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The sender's nonce is below the maximum nonce.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      EthLib.Execution.State.MAX_NONCE)
    -- No authorization in the transaction is signed by the account.
    (unsigned : ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address)
    -- The account starts codeless with nonce `n` at least 1.
    (safe : Safe address n (.ofBlock block)) :
    -- The account's nonce increments by one if it sent the transaction, and stays `n` otherwise.
    Safe address (if included.sender = address then n + 1 else n) out.state := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact run_safe h guard unsigned safe
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact run_safe h guard unsigned safe

open EthLib.Execution.Blocks

private theorem systemCall_safe {n : Nat} {env : BlockEnvironment fork}
    -- A system call leaves a codeless account's nonce unchanged.
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out) (safe : Safe address n (.ofBlock block)) :
    Safe address n out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (messageCall_safe hcall (fun t ht => Option.some.inj ht)
      (by simp)
      (by simp [TransactionState.ofBlock])
      (by simp [systemSubstate, Substate.empty]) safe).1

private theorem join_safe {n : Nat} {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (safe : Safe address n tx) :
    Safe address n (.ofBlock body'.blockState) :=
  safe.of_eq (BodyState.getAccount_joinCall h address)

private theorem safe_createEther {n : Nat} {tx tx' : TransactionState} {target : Address}
    {amount : U256}
    (h : tx.createEther fork target amount = .ok tx') (safe : Safe address n tx) :
    Safe address n tx' := by
  obtain ⟨-, hn, hc⟩ := TransactionState.getAccount_createEther h address
  exact ⟨safe.1, hc.trans safe.2.1, (congrArg UInt64.toNat hn).trans safe.2.2⟩

/-- The transactions of a list that the account signed, in their order. -/
private def Signed (address : Address) (fork : Fork) (txs : List Transaction) : List Transaction :=
  txs.filter fun tx => (recoverSender fork tx).toOption == some address

/-- The nonces of the transactions count up by one from `n`. -/
private def CountsFrom (n : Nat) (txs : List Transaction) : Prop :=
  txs.map (·.nonce.toNat) = List.range' n txs.length

private theorem CountsFrom.append {n : Nat} {one two : List Transaction} (h : CountsFrom n one)
    (h' : CountsFrom (n + one.length) two) : CountsFrom n (one ++ two) := by
  unfold CountsFrom at *
  rw [List.map_append, h, h', List.length_append, List.range'_append_1]

/-- The transactions of a body that the account signed count up from its nonce. -/
private theorem transactions_safe {env : BlockEnvironment fork} :
    -- Folding block transactions numbers the account's signed transactions consecutively.
    ∀ {items : List (Transaction × Nat)} {n : Nat} {start after : BodyOutput fork},
      items.foldlM (fun b (tx, index) => applyTransaction env index b tx) start = .ok after →
      (∀ item ∈ items, ∀ auth ∈ item.1.authorizations, recoverAuthority auth ≠ some address) →
      Safe address n (.ofBlock start.body.blockState) →
      CountsFrom n (Signed address fork (items.map Prod.fst)) ∧
        Safe address (n + (Signed address fork (items.map Prod.fst)).length)
          (.ofBlock after.body.blockState)
  | [], _, _, _, h, _, safe => by
    cases h
    exact ⟨rfl, safe⟩
  | (tx, index) :: rest, n, start, _, h, unsigned, safe => by
    rw [List.foldlM_cons] at h
    obtain ⟨mid, one, tail⟩ := bind_ok_iff.mp h
    obtain ⟨run, rfl⟩ := applyTransaction_steps one
    obtain ⟨checked, same⟩ := checkInclusion_steps run.includedOk
    have sender : run.included.sender = checked.sender := by rw [same]
    have next := join_safe run.bodyOk (transaction_safe run.outOk
      (checkInclusion_sender_nonce_ne run.includedOk)
      (unsigned _ List.mem_cons_self) safe)
    obtain ⟨counts, last⟩ := transactions_safe tail
      (fun item hi => unsigned item (List.mem_cons_of_mem _ hi)) next
    have number := checked.nonceOk
    by_cases mine : checked.sender = address
    · have pick : Signed address fork (((tx, index) :: rest).map Prod.fst) =
          tx :: Signed address fork (rest.map Prod.fst) := by
        simp [Signed, checked.senderOk, Except.toOption, mine]
      rw [ite_eq_left (sender.trans mine)] at counts last
      rw [pick]
      refine ⟨?_, by rw [List.length_cons]; rw [Nat.add_right_comm] at last; exact last⟩
      unfold CountsFrom at counts ⊢
      rw [List.map_cons, counts, List.length_cons, List.range'_succ, number, mine]
      exact congrArg (· :: _) safe.2.2
    · have pick : Signed address fork (((tx, index) :: rest).map Prod.fst) =
          Signed address fork (rest.map Prod.fst) := by
        simp [Signed, checked.senderOk, Except.toOption, mine]
      rw [ite_eq_right fun h => mine (sender.symm.trans h)] at counts last
      rw [pick]
      exact ⟨counts, last⟩

/-- A body raises the nonce of an account by the number of its transactions that it signed. -/
private theorem body_safe
    -- The block is at Paris or later.
    (paris : .paris ≤ fork) {n : Nat}
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    -- Applying the block body succeeds with `output`.
    (h : applyBody config env block start = .ok output)
    -- No authorization in the block is signed by the account.
    (unsigned : ∀ tx ∈ block.transactions,
      ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address)
    -- The account starts codeless with nonce `n` at least 1.
    (safe : Safe address n (.ofBlock start)) :
    -- The account's transactions in the block carry consecutive nonces from `n`.
    CountsFrom n (Signed address fork block.transactions) ∧
      -- The account ends codeless with nonce increased by their count.
      Safe address (n + (Signed address fork block.transactions).length)
        (.ofBlock output.block) := by
  let P : BlockState → Prop := fun b => Safe address n (.ofBlock b)
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok hBody
  have h₀ : P state := by
    rw [daoTransfer_of_paris_le paris] at hState
    cases hState
    exact safe
  have h₁ : P body.blockState := by
    have hmid : P mid.blockState := by
      by_cases hfork : .dencun ≤ fork
      · obtain ⟨out, hOut, hJoin⟩ := hFirst hfork
        exact join_safe hJoin (systemCall_safe hOut h₀)
      · rw [hNoFirst hfork]
        exact h₀
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact join_safe hJoin (systemCall_safe hOut hmid)
    · rw [hNoSecond hPectra]
      exact hmid
  rw [applyTransactions_unfold] at hTxs
  have named : block.transactions.zipIdx.map Prod.fst = block.transactions :=
    List.zipIdx_map_fst 0 _
  obtain ⟨counts, h₂⟩ := transactions_safe hTxs
    (fun item hi => unsigned item.1 (List.fst_mem_of_mem_zipIdx hi)) h₁
  rw [named] at counts h₂
  refine ⟨counts, ?_⟩
  let P : BlockState → Prop := fun b =>
    Safe address (n + (Signed address fork block.transactions).length) (.ofBlock b)
  have h₃ : P withdrawn.blockState := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
      exact join_safe hJoin (foldlM_ok_invariant (Safe address _)
        (fun _ _ _ hs step => safe_createEther step hs) h₂ hTx)
    · rw [hNotW hShapella]
      exact h₂
  have h₄ : P requested.blockState := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      refine foldlM_ok_invariant (fun s : RequestsOutput => P s.body.blockState)
        (fun s contract s' hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact join_safe hJoin (systemCall_safe (checkedSystemCall_ok hOut).2.1 hs)
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact h₃
  obtain ⟨tx, htx, hblock⟩ := runAsTransaction_eq_ok hRewards
  rw [hblock]
  rw [payRewards_of_paris_le paris] at htx
  cases htx
  exact h₄.of_eq (TransactionState.getAccount_ofBlock_incorporateTxIntoBlock _ _)


/-- The transactions signed by an account along a list of blocks, in chain order. -/
def signedTransactions (address : Address)
    (blocks : List ((fork : Fork) × Block fork Transaction)) : List Transaction :=
  blocks.flatMap fun entry =>
    entry.2.transactions.filter fun tx =>
      (recoverSender entry.1 tx).toOption == some address

private theorem chain_safe {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The chain run from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is at Paris or later.
    (forks : ∀ entry ∈ blocks, .paris ≤ entry.1)
    -- No authorization in any block is signed by the account.
    (unsigned : ∀ entry ∈ blocks, ∀ tx ∈ entry.2.transactions,
      ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address) {n : Nat}
    -- The account starts codeless with nonce `n` at least 1.
    (safe : Safe address n (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ })) :
    -- The account's transactions along the run carry consecutive nonces from `n`.
    CountsFrom n (signedTransactions address blocks) ∧
      -- The account ends codeless with nonce increased by their count.
      Safe address (n + (signedTransactions address blocks).length)
        (.ofBlock
          { preState := last.state, accountWrites := ∅, storageWrites := ∅,
            codeWrites := ∅, storageClears := ∅ }) := by
  induction run generalizing n with
  | nil => exact ⟨rfl, safe⟩
  | cons checkSeal transition _ ih =>
    have paris := forks _ List.mem_cons_self
    obtain ⟨-, -, hashes, output, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok transition
    obtain ⟨here, next⟩ := body_safe paris hbody (unsigned _ List.mem_cons_self) safe
    obtain ⟨later, final⟩ := ih (fun e he => forks e (List.mem_cons_of_mem _ he))
      (fun e he => unsigned e (List.mem_cons_of_mem _ he))
      (next.of_eq (BlockState.getAccount_applyChanges output.block address))
    unfold signedTransactions at later final ⊢
    rw [List.flatMap_cons]
    refine ⟨here.append later, ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact final

/-- The transactions of an account are numbered without a gap, and its nonce counts them all. -/

private theorem read_start (state : State) (address : Address) :
    (TransactionState.ofBlock
      { preState := state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }).getAccount address =
      (state.getAccountOptional address).getD EMPTY_ACCOUNT := by
  simp [TransactionState.getAccount, ← BlockState.getAccountOptional_applyChanges,
    BlockState.applyChanges_ofPreState]

/-- Along a chain run, transactions signed by an account have consecutive nonces. -/
theorem ChainRunTo.signedTransactions_nonces
    -- The chain run from the starting chain to the final chain.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is at Paris or later.
    (forks : ∀ entry ∈ blocks, .paris ≤ entry.1)
    {address : Address} {n : Nat}
    -- The starting nonce of the account is `n`.
    (nonce : ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce.toNat = n)
    -- The starting nonce is at least one.
    (used : 1 ≤ n)
    -- The account holds no code at the start of the run.
    (noCode : ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
      EMPTY_CODE_HASH)
    -- No block holds an EIP-7702 authorization signed by the account.
    (unsigned : ∀ entry ∈ blocks, ∀ tx ∈ entry.2.transactions,
      ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address) :
    -- The nonces of the account's transactions run consecutively from `n`.
    (signedTransactions address blocks).map (·.nonce.toNat) =
      List.range' n (signedTransactions address blocks).length := by
  have safe : Safe address n (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }) := by
    rw [Safe, read_start]
    exact ⟨used, noCode, nonce⟩
  exact (chain_safe run forks unsigned safe).1

/-- Along a chain run, the final nonce of an account increases by its transaction count. -/
theorem ChainRunTo.account_nonce_after_signedTransactions
    -- The chain run from the starting chain to the final chain.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is at Paris or later.
    (forks : ∀ entry ∈ blocks, .paris ≤ entry.1)
    {address : Address} {n : Nat}
    -- The starting nonce of the account is `n`.
    (nonce : ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce.toNat = n)
    -- The starting nonce is at least one.
    (used : 1 ≤ n)
    -- The account holds no code at the start of the run.
    (noCode : ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
      EMPTY_CODE_HASH)
    -- No block holds an EIP-7702 authorization signed by the account.
    (unsigned : ∀ entry ∈ blocks, ∀ tx ∈ entry.2.transactions,
      ∀ auth ∈ tx.authorizations, recoverAuthority auth ≠ some address) :
    -- The final nonce equals the starting nonce plus the number of signed transactions.
    ((last.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce.toNat =
      n + (signedTransactions address blocks).length := by
  have safe : Safe address n (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }) := by
    rw [Safe, read_start]
    exact ⟨used, noCode, nonce⟩
  have h := (chain_safe run forks unsigned safe).2.2.2
  rw [read_start] at h
  exact h

end EthLib.Execution.Blocks
