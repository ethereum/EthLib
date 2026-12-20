module

public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: a property that each step of the body of a block keeps

A body runs the DAO transfer, system calls, transactions, withdrawals, requests and rewards.

A property of the body that each of these steps keeps holds at the end of the body.

`BodyRules` states what a property of the body and a relation of transaction states must meet.

A theorem then lifts the property through the whole body.

If the body runs successfully and the property holds on the new body, it holds at the end.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (Included Transaction TransactionOutput checkInclusion
  processTransaction)

variable {fork : Fork}

/-- A property `P` of a body that each step of a body keeps, with a relation `R` of its steps.

`R` relates the transaction state that a step starts from to the one that it ends on.

It is reflexive and transitive. -/
structure BodyRules (fork : Fork) (P : BodyState → Prop)
    (R : TransactionState → TransactionState → Prop) : Prop where
  /-- A state is related to itself. -/
  refl : ∀ s, R s s
  /-- Two related steps in a row are related. -/
  trans : ∀ {a b c}, R a b → R b c → R a c
  /-- A move of ether between two accounts of a state is a step. -/
  move : ∀ {s t a b x}, s.moveEther fork a b x = .ok t → R s t
  /-- A creation of ether at an account of a state is a step. -/
  create : ∀ {s t a x}, s.createEther fork a x = .ok t → R s t
  /-- The body with no record, on the block state of a body with `P`, has `P`. -/
  reset : ∀ b, P b → P (.init b.blockState)
  /-- A body with `P`, at a new position of the access list, has `P`. -/
  index : ∀ b i, P b → P (b.beginBlockAccessIndex i)
  /-- The writes of a step, joined with no record, keep `P` of a body with `P`. -/
  incorporate : ∀ {b t}, P b → R (.ofBlock b.blockState) t →
    P { b with blockState := t.incorporateTxIntoBlock.blockState }
  /-- A step that joins the body, with its record, keeps `P` of a body with `P`. -/
  join : ∀ {b t b'}, P b → R (.ofBlock b.blockState) t → b.joinCall t = .ok b' → P b'
  /-- A system call on a block state that returns an output is a step on it.

  That holds also when the output records an EVM error. -/
  system : ∀ {env : BlockEnvironment fork} {s a d out},
    systemCall env s a d = .ok out → R (.ofBlock s) out.postState
  /-- A transaction that passes its inclusion check and runs on a block state is a step on it. -/
  transaction : ∀ {env : BlockEnvironment fork} {s : BlockState} {gas tx inc out},
    checkInclusion env.chainId env gas (.ofBlock s) tx = .ok inc →
    processTransaction env s inc tx = .ok out → R (.ofBlock s) out.state

variable {P : BodyState → Prop} {R : TransactionState → TransactionState → Prop}

/-- A creation of ether for each member of a list, in order, is a step. -/
private theorem BodyRules.foldCreate (rules : BodyRules fork P R) {α : Type} {f : α → Address}
    {g : α → U256} {xs : List α} {start t : TransactionState}
    (h : xs.foldlM (fun tx x => tx.createEther fork (f x) (g x)) start = .ok t) : R start t :=
  foldlM_ok_rel R rules.refl rules.trans (fun _ _ _ step => rules.create step) h

/-- The rewards of the beneficiary and the ommers, as one transaction, are a step. -/
private theorem BodyRules.rewards (rules : BodyRules fork P R) {t t' : TransactionState}
    {coinbase : Address} {number : Nat} {ommers : List (Address × Nat)}
    (h : payRewards fork t coinbase number ommers = .ok t') : R t t' := by
  unfold payRewards at h
  split at h
  · cases h
    exact rules.refl _
  · obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    exact rules.trans (rules.create hmid) (rules.foldCreate h)

/-- A step that runs as a transaction of its own, on the block state of a body, keeps the property.

The body must have the property, and `step` must relate its start state to its end state. -/
private theorem BodyRules.runStep (rules : BodyRules fork P R) {b : BodyState}
    {block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (hb : P b) (hstep : ∀ t, step (.ofBlock b.blockState) = .ok t → R (.ofBlock b.blockState) t)
    (h : runAsTransaction b.blockState step = .ok block') : P { b with blockState := block' } := by
  obtain ⟨t, ht, rfl⟩ := runAsTransaction_eq_ok h
  exact rules.incorporate hb (hstep t ht)

/-- A system call on the block state of a body that joins it keeps the property of the body.

The body must have the property. -/
theorem BodyRules.joinSystemCall (rules : BodyRules fork P R) {env : BlockEnvironment fork}
    {body body' : BodyState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (hb : P body) (hcall : systemCall env body.blockState target data = .ok out)
    (hjoin : body.joinCall out.postState = .ok body') : P body' :=
  rules.join hb (rules.system hcall) hjoin

/-- The withdrawals on a block state, as one transaction state, are a step on that block state. -/
theorem BodyRules.withdrawalState (rules : BodyRules fork P R) {block : BlockState}
    {withdrawals : List Withdrawal} {t : TransactionState}
    (h : withdrawalState fork block withdrawals = .ok t) : R (.ofBlock block) t :=
  rules.foldCreate h

/-- The DAO transfer keeps the property of a new body on its start block state.

The property must hold for the new body on the block state `start`. -/
theorem BodyRules.daoTransfer (rules : BodyRules fork P R) {config : ChainConfig} {number : Nat}
    {start state : BlockState} (hb : P (.init start))
    (h : daoTransfer config fork number start = .ok state) : P (.init state) := by
  unfold Blocks.daoTransfer at h
  split at h
  · exact rules.reset _ (rules.runStep hb (fun _ hdao => foldlM_ok_rel R rules.refl rules.trans
      (fun _ _ _ step => rules.move step) hdao) h)
  · cases h
    exact hb

/-- The system calls at the start of a block keep the property of a body that has it. -/
theorem BodyRules.startSystemCalls (rules : BodyRules fork P R) {env : BlockEnvironment fork}
    {parentHash : Hash32} {body body' : BodyState} (hb : P body)
    (h : startSystemCalls env parentHash body = .ok body') : P body' := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  have first : P mid := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact rules.joinSystemCall hb hout hjoin
    · rw [hNoFirst hd]
      exact hb
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact rules.joinSystemCall first hout hjoin
  · rw [hNoSecond hp]
    exact first

/-- A transaction that enters the body keeps the property of the body before it. -/
theorem BodyRules.applyTransaction (rules : BodyRules fork P R) {env : BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction} (hb : P before.body)
    (h : applyTransaction env index before tx = .ok after) : P after.body := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  exact rules.join (rules.index _ _ hb) (rules.transaction txRun.includedOk txRun.outOk)
    txRun.bodyOk

/-- The transactions of a block keep the property of the body that they start from. -/
theorem BodyRules.applyTransactions (rules : BodyRules fork P R) {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hb : P body) (h : applyTransactions env body transactions = .ok output) : P output.body :=
  (applyTransactions_steps (fun a b : BodyOutput fork => P a.body → P b.body) (fun _ => id)
    (fun hab hbc fit => hbc (hab fit)) (fun h fit => rules.applyTransaction fit h) h).1 hb

/-- The requests of a block keep the property of the body that they start from. -/
theorem BodyRules.blockRequests (rules : BodyRules fork P R) {depositContract : Address}
    {env : BlockEnvironment fork} {body : BodyState} {logs : List Log} {result : RequestsOutput}
    (hb : P body) (h : blockRequests depositContract env body logs = .ok result) :
    P result.body := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, read, -, hread, rfl⟩ := hPectra hp
    exact foldlM_ok_invariant (fun st : RequestsOutput => P st.body)
      (fun _ _ _ fit hstep => by
        obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
        exact rules.joinSystemCall fit (checkedSystemCall_ok hout).2.1 hjoin)
      (b' := read) hb hread
  · rw [hNoPectra hp]
    exact hb

/-- The body of a block keeps the property of the new body on its start block state.

Its steps are the DAO transfer, system calls, transactions, withdrawals, requests and rewards.

The property must hold for the new body on `start`. -/
theorem BodyRules.applyBody (rules : BodyRules fork P R) {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (hb : P (.init start))
    (h : applyBody config env block start = .ok output) : P output.body := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have txs := rules.applyTransactions
    (rules.startSystemCalls (rules.daoTransfer hb run.transferredOk) run.startedOk) run.txsOk
  have withdrawn : P run.withdrawn := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨_, htx, hj⟩ := run.withdrawnOk hShapella
      exact rules.join (rules.index _ _ txs) (rules.withdrawalState htx) hj
    · rw [run.withdrawnBefore hShapella]
      exact rules.index _ _ txs
  exact rules.runStep (rules.blockRequests (result := ⟨run.requested, _⟩) withdrawn
    run.requestedOk) (fun _ hp => rules.rewards hp) run.rewardedOk

end EthLib.Execution.Blocks
