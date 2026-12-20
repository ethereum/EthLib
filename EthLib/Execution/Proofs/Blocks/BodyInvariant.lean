module

public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: a property that each step of the body of a block keeps

Rules on a property of a body, and on a relation of the states before and after each step.

A property that meets them holds at the end of a successful body.

It must hold on the body with no record, on the block state before the body runs.

Each system call and each transaction must be a step of the relation, with no condition.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (Transaction checkInclusion processTransaction
  checkFrameInclusion processFrameTransaction baseFeeOf blobGasPriceOf)

variable {fork : Fork}

/-- Rules for a property `P` of a body and a relation `R` of its steps, so that the body keeps `P`.

`R` relates the transaction state that a step starts from to the one that it ends on.

`R` is reflexive and transitive. -/
structure BodyInvariant (fork : Fork) (P : BodyState → Prop)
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
  /-- A body with `P`, at a new position of the block access list, has `P`. -/
  index : ∀ b i, P b → P (b.beginBlockAccessIndex i)
  /-- The writes of a step, put in the block state with no record in the builder, keep `P`. -/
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
  /-- A frame transaction that passes its inclusion check and runs on a block state is a step on it.

  Its frames run from the state of the check, with any precompiles. -/
  frame : ∀ {env : BlockEnvironment fork} {s : BlockState} {gas tx inc out precompiles},
    checkFrameInclusion env.chainId env gas (.ofBlock s) tx = .ok inc →
    processFrameTransaction fork env inc.validation (inc.env tx) inc.fees (baseFeeOf env)
      (blobGasPriceOf env) inc.state precompiles = .ok out → R (.ofBlock s) out.state

variable {P : BodyState → Prop} {R : TransactionState → TransactionState → Prop}

/-- A creation of ether for each member of a list, in order, is a step. -/
private theorem BodyInvariant.foldlM_createEther_rel (inv : BodyInvariant fork P R) {α : Type}
    {f : α → Address} {g : α → U256} {xs : List α} {start t : TransactionState}
    (h : xs.foldlM (fun tx x => tx.createEther fork (f x) (g x)) start = .ok t) : R start t :=
  foldlM_ok_rel R inv.refl inv.trans (fun _ _ _ step => inv.create step) h

/-- The rewards of the beneficiary and the ommers, as one transaction, are a step. -/
private theorem BodyInvariant.payRewards_rel (inv : BodyInvariant fork P R)
    {t t' : TransactionState} {coinbase : Address} {number : Nat} {ommers : List (Address × Nat)}
    (h : payRewards fork t coinbase number ommers = .ok t') : R t t' := by
  unfold payRewards at h
  split at h
  · cases h
    exact inv.refl _
  · obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    exact inv.trans (inv.create hmid) (inv.foldlM_createEther_rel h)

/-- A step that runs as a transaction of its own, on the block state of a body, keeps the property.

The body must have the property, and `step` must relate its start state to its end state. -/
private theorem BodyInvariant.runStep (inv : BodyInvariant fork P R) {b : BodyState}
    {block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (hb : P b) (hstep : ∀ t, step (.ofBlock b.blockState) = .ok t → R (.ofBlock b.blockState) t)
    (h : runAsTransaction b.blockState step = .ok block') : P { b with blockState := block' } := by
  obtain ⟨t, ht, rfl⟩ := runAsTransaction_eq_ok h
  exact inv.incorporate hb (hstep t ht)

/-- A system call on the block state of a body that joins it keeps the property of the body.

The body must have the property. -/
theorem BodyInvariant.joinSystemCall (inv : BodyInvariant fork P R) {env : BlockEnvironment fork}
    {body body' : BodyState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (hb : P body) (hcall : systemCall env body.blockState target data = .ok out)
    (hjoin : body.joinCall out.postState = .ok body') : P body' :=
  inv.join hb (inv.system hcall) hjoin

/-- The withdrawals on a block state, as one transaction state, are a step on that block state. -/
theorem BodyInvariant.withdrawalState_rel (inv : BodyInvariant fork P R) {block : BlockState}
    {withdrawals : List Withdrawal} {t : TransactionState}
    (h : withdrawalState fork block withdrawals = .ok t) : R (.ofBlock block) t :=
  inv.foldlM_createEther_rel h

/-- The DAO transfer keeps the property of the body with no record on its block state.

The property must hold for the body with no record on the block state `start`. -/
theorem BodyInvariant.daoTransfer (inv : BodyInvariant fork P R) {config : ChainConfig}
    {number : Nat} {start state : BlockState} (hb : P (.init start))
    (h : daoTransfer config fork number start = .ok state) : P (.init state) := by
  unfold Blocks.daoTransfer at h
  split at h
  · exact inv.reset _ (inv.runStep hb (fun _ hdao => foldlM_ok_rel R inv.refl inv.trans
      (fun _ _ _ step => inv.move step) hdao) h)
  · cases h
    exact hb

/-- The system calls at the start of a block keep the property of a body that has it. -/
theorem BodyInvariant.startSystemCalls (inv : BodyInvariant fork P R) {env : BlockEnvironment fork}
    {parentHash : Hash32} {body body' : BodyState} (hb : P body)
    (h : startSystemCalls env parentHash body = .ok body') : P body' := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  have first : P mid := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact inv.joinSystemCall hb hout hjoin
    · rw [hNoFirst hd]
      exact hb
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact inv.joinSystemCall first hout hjoin
  · rw [hNoSecond hp]
    exact first

/-- A transaction that enters the body keeps the property of the body before it. -/
theorem BodyInvariant.applyTransaction (inv : BodyInvariant fork P R) {env : BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction} (hb : P before.body)
    (h : applyTransaction env index before tx = .ok after) : P after.body := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  exact inv.join (inv.index _ _ hb) (inv.transaction txRun.includedOk txRun.outOk)
    txRun.bodyOk

/-- A frame transaction that enters the body keeps the property of the body before it. -/
theorem BodyInvariant.applyFrameTransaction (inv : BodyInvariant fork P R)
    {env : BlockEnvironment fork} {index : Nat} {before after : BodyOutput fork}
    {tx : FrameTransactions.FrameTransaction} (hb : P before.body)
    (h : Blocks.applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    P after.body := by
  obtain ⟨_, _, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  exact inv.join (inv.index _ _ hb) (inv.frame hcheck hout) hjoin

/-- Each transaction of a body, frame transactions included, keeps the property of the body. -/
theorem BodyInvariant.applyBodyTransaction (inv : BodyInvariant fork P R)
    {env : BlockEnvironment fork} {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} (hb : P before.body)
    (h : Blocks.applyBodyTransaction env index before tx = .ok after) : P after.body := by
  rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨_, rfl, -, h⟩
  · exact inv.applyTransaction hb h
  · exact inv.applyFrameTransaction hb h

/-- The transactions of a block keep the property of the body that they start from. -/
theorem BodyInvariant.applyTransactions (inv : BodyInvariant fork P R) {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hb : P body) (h : applyTransactions env body transactions = .ok output) : P output.body :=
  (applyTransactions_steps (fun a b : BodyOutput fork => P a.body → P b.body) (fun _ => id)
    (fun hab hbc fit => hbc (hab fit)) (fun h fit => inv.applyBodyTransaction fit h) h).1 hb

/-- The requests of a block keep the property of the body that they start from. -/
theorem BodyInvariant.blockRequests (inv : BodyInvariant fork P R) {depositContract : Address}
    {env : BlockEnvironment fork} {body : BodyState} {logs : List Log} {result : RequestsOutput}
    (hb : P body) (h : blockRequests depositContract env body logs = .ok result) :
    P result.body := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, read, -, hread, rfl⟩ := hPectra hp
    exact foldlM_ok_invariant (fun st : RequestsOutput => P st.body)
      (fun _ _ _ fit hstep => by
        obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
        exact inv.joinSystemCall fit (checkedSystemCall_ok hout).2.1 hjoin)
      (b' := read) hb hread
  · rw [hNoPectra hp]
    exact hb

/-- The body of a block keeps the property of the body with no record on its start block state.

Its steps are the DAO transfer, system calls, transactions, withdrawals, requests and rewards.

The property must hold for the body with no record on `start`. -/
theorem BodyInvariant.applyBody (inv : BodyInvariant fork P R) {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (hb : P (.init start))
    (h : applyBody config env block start = .ok output) : P output.body := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have txs := inv.applyTransactions
    (inv.startSystemCalls (inv.daoTransfer hb run.transferredOk) run.startedOk) run.txsOk
  have withdrawn : P run.withdrawn := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨_, htx, hj⟩ := run.withdrawnOk hShapella
      exact inv.join (inv.index _ _ txs) (inv.withdrawalState_rel htx) hj
    · rw [run.withdrawnBefore hShapella]
      exact inv.index _ _ txs
  exact inv.runStep (inv.blockRequests (result := ⟨run.requested, _⟩) withdrawn
    run.requestedOk) (fun _ hp => inv.payRewards_rel hp) run.rewardedOk

end EthLib.Execution.Blocks
