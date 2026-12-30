module

public import EthLib.Execution.Proofs.Blocks.AccessListReplay
import EthLib.Execution.Proofs.Blocks.CodeRules
import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: replaying a mixed transaction batch after a new prefix

From Paris, run a batch of transactions on its own, then again after other transactions.

The batch may mix ordinary transactions and the frame transactions of EIP-8141.

The state after the prefix must agree with the start state of the batch on its access list.

The replay then fails at the first transaction whose gas reservation no longer fits the block.

Otherwise its gas counters, results and logs are those of the batch, after those of the prefix.

Sources: [EIP-7928, Scope and Inclusion][bal], [EIP-8037, Transaction validation][state-gas],
and [EIP-8141, Block-level gas accounting][frames].

[bal]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#scope-and-inclusion
[state-gas]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#transaction-validation
[frames]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Transactions EthLib.Execution.FrameTransactions

/-- The gas counters, results and logs of a block body run, without its state and receipts.

Each receipt holds the cumulative gas, which a prefix shifts. -/
structure BodyTotals where
  /-- Accumulated execution, state and blob gas counters. -/
  gas : BlockGas
  /-- Cumulative gas used for receipt accounting. -/
  cumulativeGasUsed : Nat
  /-- Per-transaction execution results in block order. -/
  transactionResults : List TransactionResult
  /-- Emitted logs in block order. -/
  logs : List Log

/-- The settled totals of a block body output. -/
def BodyOutput.totals {fork : Fork} (output : BodyOutput fork) : BodyTotals :=
  { gas := output.gas
    cumulativeGasUsed := output.cumulativeGasUsed
    transactionResults := output.transactionResults
    logs := output.logs }

/-- Check that a transaction reserves gas that fits the block, after the gas `used` before it.

A frame transaction first passes its static rules, which give its reservations; no fork check. -/
def checkBodyGasReservation {fork : Fork} (env : BlockEnvironment fork)
    (used : BlockGas) (tx : Transaction) : Except InclusionError Unit :=
  match tx with
  | .frame frameTx => do
    -- EIP-8141: the static rules give the intrinsic gas behind the two reservations.
    let validation ← (checkFrameTransaction fork env.chainId frameTx).mapError .transaction
    checkGasCapacity env used (frameReservations validation frameTx).1
      (frameReservations validation frameTx).2 (calculateTotalBlobGas tx)
  | _ => checkBlockGas env used tx

variable {fork : Fork} {env : BlockEnvironment fork} {bal : BlockAccessList}

/-- Joining a call that preserves code origin into a body state always succeeds. -/
private theorem joinCall_exists_ok (b : BodyState) (j : Nat) {t : TransactionState}
    (k : KeepsCodeOrigin fork (.ofBlock b.blockState) t) :
    ∃ d, (b.beginBlockAccessIndex (UInt32.ofNat (j + 1))).joinCall t = .ok d := by
  have finish {α β : Type} (x : Except StateError α) (f : α → β) :
      (∃ z, (x >>= fun y => pure (f y)) = .ok z) ↔ ∃ y, x = .ok y := by
    cases x <;> simp [bind, Except.bind, pure, Except.pure]
  simp only [BodyState.joinCall, AccessListBuilder.recordCall, finish,
    Std.ExtTreeMap.foldlM_eq_foldlM_toList]
  let P := fun c : AccessListBuilder => c.positionStartState = b.blockState
  refine foldlM_exists_ok_of_invariant P ?_ _ ?_
  · rintro c ⟨a, w⟩ hw pos
    have hw := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hw
    suffices ∃ d, c.recordAccountWrite t a w = .ok d from
      this.imp fun _ hd => ⟨hd, (AccessListBuilder.recordAccountWrite_position hd).2.trans pos⟩
    have h := (k.codeHash a).ofBlock
    rw [show t.getAccount a = w.getD EMPTY_ACCOUNT by
      simp [TransactionState.getAccount, TransactionState.getAccountOptional, hw], ← pos] at h
    unfold AccessListBuilder.recordAccountWrite
    dsimp only
    split
    · rename_i changed
      rcases h with he | hw | eq
      · simp [TransactionState.getCode, he, bind, Except.bind, pure, Except.pure]
      · simp only [TransactionState.getCode, Std.ExtTreeMap.getElem?_eq_some_getElem hw]
        split <;> exact ⟨_, rfl⟩
      · exact (changed eq.symm).elim
    · exact ⟨_, rfl⟩
  · rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList]
    refine List.foldlRecOn (motive := P) _ _ ?_ fun _ h _ _ => h
    exact List.foldlRecOn (motive := P) _ _ rfl fun _ h _ _ => h

/-- Joining agreeing calls into agreeing body states preserves block access list agreement. -/
private theorem agreesOnList_joinCall {a b c d : BodyState} {s t : TransactionState}
    (hs : a.joinCall s = .ok c) (ht : b.joinCall t = .ok d)
    (pre : BlockState.AgreesOnList bal a.blockState b.blockState)
    (h : TransactionState.AgreesOnList bal a.blockState s t)
    (k : KeepsCodeOrigin fork (.ofBlock b.blockState) t) :
    BlockState.AgreesOnList bal c.blockState d.blockState := by
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok hs
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok ht
  refine h.symm.incorporateTxIntoBlock.blockState.symm.mono (fun _ => Or.inr)
    (fun _ _ h => .inr (.inr h)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock, ← h.getAccount_eq (.inr hx)]
  exact ((k.codeHash x).ofBlock).imp_right fun h => h.imp_right fun eq =>
    ⟨x, hx, by rw [eq, (TransactionState.AgreesOn.ofBlock pre).getAccount_eq (.inr hx)]⟩

/-- Link between a standalone suffix output and the replayed output after a prefix `p`. -/
private structure PrefixLinked (bal : BlockAccessList) (p a b : BodyOutput fork) : Prop where
  /-- The two block states agree on the list. -/
  same : BlockState.AgreesOnList bal a.block b.block
  /-- The replayed gas counters are those of the prefix plus those of the standalone run. -/
  gas : b.gas = p.gas.add a.gas
  /-- The replayed cumulative gas is that of the prefix plus that of the standalone run. -/
  paid : b.cumulativeGasUsed = p.cumulativeGasUsed + a.cumulativeGasUsed
  /-- The replayed results follow those of the prefix. -/
  results : b.transactionResults = p.transactionResults ++ a.transactionResults
  /-- The replayed logs follow those of the prefix. -/
  logs : b.logs = p.logs ++ a.logs

/-- Inclusion checks for an ordinary transaction on an agreeing state reduce to block gas checks. -/
private theorem checkInclusion_of_agreesOnList {g g' : BlockGas} {a b : BlockState}
    {tx : Transaction} {inc : Included}
    (h : checkInclusion env.chainId env g (.ofBlock a) tx = .ok inc)
    (same : BlockState.AgreesOnList bal a b) (hs : bal.NamesAccount inc.sender) :
    checkInclusion env.chainId env g' (.ofBlock b) tx =
      (checkBlockGas env g' tx).map fun _ => inc := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  cases hx : checkBlockGas env g' tx with
  | error e =>
    by_cases hg : .glamsterdam ≤ fork
    · simp [checkInclusion, hg, run.chainOk, run.senderOk, run.intrinsicGasOk, hx,
        Except.mapError, Except.map, bind, Except.bind]
    · simp [checkInclusion, hg, run.validateTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hg),
        hx, Except.mapError, Except.map, bind, Except.bind]
  | ok u =>
    obtain ⟨h1, h2, h3⟩ := checkBlockGas_ok_iff.mp hx
    have fresh := TransactionState.AgreesOn.ofBlock same
    have eq := fresh.getAccount_eq (address := run.sender) (.inr hs)
    exact checkInclusion_eq_result { run with
      gasOk := h1, stateGasOk := h2, blobGasOk := h3
      nonceOk := eq ▸ run.nonceOk, balanceOk := eq ▸ run.balanceOk, eoaOk := eq ▸ run.eoaOk
      codeOk := by rw [eq, fresh.getCode_eq (.inr (.inr ⟨_, hs, rfl⟩))]; exact run.codeOk }

/-- Replaying one covered transaction either hits the predicted gas error or preserves the link. -/
private theorem replay_bodyTransaction (hParis : .paris ≤ fork) {i : Nat}
    {p a b c : BodyOutput fork} {tx : Transaction}
    -- The standalone step succeeded.
    (h : applyBodyTransaction env i a tx = .ok c)
    -- The replay output `b` is linked to `a` by the prefix output `p`.
    (lk : PrefixLinked bal p a b)
    -- The final block access list covers this call.
    (he : ∀ s, (a.body.beginBlockAccessIndex (UInt32.ofNat (i + 1))).joinCall s = .ok c.body →
      bal.Covers s) (j : Nat) :
    -- At index `j`, the gas reservation either reports the exact error or preserves the link.
    (∃ e, checkBodyGasReservation env b.gas tx = .error e ∧
      applyBodyTransaction env j b tx = .error (.invalidTransaction j e)) ∨
    checkBodyGasReservation env b.gas tx = .ok () ∧
      ∃ d, applyBodyTransaction env j b tx = .ok d ∧ PrefixLinked bal p c d := by
  have cov : CoversBlock a.block bal.NamesAccount (bal.NamesCode a.block) :=
    ⟨fun x hx => ⟨x, hx, rfl⟩⟩
  rcases applyBodyTransaction_cases h with ⟨hr, h⟩ | ⟨f, rfl, hf, h⟩
  · have eq : checkBodyGasReservation env b.gas tx = checkBlockGas env b.gas tx := by
      cases tx <;> first | rfl | cases hr
    rw [eq, applyBodyTransaction_of_not_frame _ _ _ _ hr]
    obtain ⟨run, rfl⟩ := applyTransaction_steps h
    have reads := (he _ run.bodyOk).readsIn
    have hi := checkInclusion_of_agreesOnList (g' := b.gas) run.includedOk lk.same
      (reads.account _ (sender_mem_processTransaction run.outOk))
    cases hx : checkBlockGas env b.gas tx <;> rw [hx] at hi
    · exact .inl ⟨_, rfl, applyTransaction_of_checkInclusion hi⟩
    obtain ⟨out, ho, eqo, same⟩ := processTransaction_agrees hParis cov lk.same run.outOk reads
    have k := keepsCodeOrigin_processTransaction ho
    obtain ⟨d, hd⟩ := joinCall_exists_ok b.body j k
    have hb : .byzantium ≤ fork := Nat.le_trans (by decide) hParis
    refine .inr ⟨rfl, ?_⟩
    simp only [applyTransaction_unfold, bind_ok_iff, mapError_ok_iff, hb, ↓reduceDIte,
      pure, Except.pure, Except.ok.injEq]
    refine ⟨_, ⟨_, hi, _, ho, _, hd, _, rfl, rfl⟩,
      agreesOnList_joinCall run.bodyOk hd lk.same same k, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [eqo]
      simp [lk.gas, lk.paid, lk.logs, lk.results, BlockGas.add, Nat.add_assoc]
  · obtain ⟨inc, out, hi, ho, hj, hgas, hpaid, -, hlogs, hres⟩ := applyFrameTransaction_eq_ok h
    have hv := (checkFrameInclusion_ok hi).1
    simp only [checkBodyGasReservation, hv, Except.mapError, bind, Except.bind,
      applyBodyTransaction_unfold]
    cases hx : checkGasCapacity env b.gas (frameReservations inc.validation f).1
        (frameReservations inc.validation f).2 (calculateTotalBlobGas (.frame f)) with
    | error e =>
      refine .inl ⟨e, rfl, ?_⟩
      simp only [applyFrameTransaction_unfold, checkFrameInclusion, hf, ↓reduceDIte, hv, hx,
        Except.mapError, bind, Except.bind]
    | ok u =>
      obtain ⟨s, hs, -, o, hop, eqo, same⟩ := frameTransaction_agrees cov lk.same hi ho
        (he _ hj).readsIn
      have hi' := checkFrameInclusion_of_checkGasCapacity hs hx
      have k := keepsCodeOrigin_frame hs hop
      obtain ⟨d, hd⟩ := joinCall_exists_ok b.body j k
      refine .inr ⟨rfl, ?_⟩
      simp only [applyFrameTransaction_unfold, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq]
      refine ⟨_, ⟨_, hi', _, hop, _, hd, rfl⟩,
        agreesOnList_joinCall hj hd lk.same same k, ?_, ?_, ?_, ?_⟩
      all_goals
        rw [eqo]
        simp [hgas, hpaid, hlogs, hres, lk.gas, lk.paid, lk.logs, lk.results, BlockGas.add,
          Nat.add_assoc]

/-- Replay a scanned transaction trace from any linked starting output. -/
private theorem replay_scanlM (hParis : .paris ≤ fork) (xs : List Transaction) {i : Nat}
    {a z : BodyOutput fork} {trace : List (BodyOutput fork)}
    -- The standalone trace pairs each transaction with its input and ends at `z`.
    (h : (xs.zipIdx i).scanlM (fun o t => applyBodyTransaction env t.2 o t.1) a =
      .ok (trace ++ [z])) :
    -- The final access list extends `a`, and every linked replay matches the reservation fold.
    a.body.accessListBuilder.Extends z.body.accessListBuilder ∧
      ∀ (j : Nat) (p b : BodyOutput fork), PrefixLinked z.body.accessListBuilder.build p a b →
        ((xs.zipIdx j).foldlM (fun o t => applyBodyTransaction env t.2 o t.1) b).map
          BodyOutput.totals =
          ((trace.zip (xs.zipIdx j)).foldlM (fun _ t =>
            (checkBodyGasReservation env (p.gas.add t.1.gas) t.2.1).mapError
              (.invalidTransaction t.2.2)) ()).map fun _ =>
            { gas := p.gas.add z.gas
              cumulativeGasUsed := p.cumulativeGasUsed + z.cumulativeGasUsed
              transactionResults := p.transactionResults ++ z.transactionResults
              logs := p.logs ++ z.logs } := by
  induction xs generalizing i a trace with
  | nil =>
    cases trace <;> simp [pure, Except.pure] at h
    subst a
    refine ⟨.refl _, fun j p b lk => ?_⟩
    simp [BodyOutput.totals, lk.gas, lk.paid, lk.results, lk.logs, Except.map, pure, Except.pure]
  | cons x xs ih =>
    cases trace with
    | nil =>
      cases xs <;> simp [List.zipIdx_cons, List.scanlM_cons, bind_ok_iff, pure, Except.pure] at h
    | cons o os =>
      simp only [List.zipIdx_cons, List.scanlM_cons, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq, List.cons_append, List.cons.injEq] at h
      obtain ⟨mid, hs, tail, ht, rfl, rfl⟩ := h
      obtain ⟨he, next⟩ := ih ht
      refine ⟨(applyBodyTransaction_extends hs).trans he, fun j p b lk => ?_⟩
      have step := replay_bodyTransaction hParis hs lk
        (fun _ hj => ((BodyState.joinCall_covers hj).2.mono he).build) j
      rw [List.zipIdx_cons, List.foldlM_cons, List.zip_cons_cons, List.foldlM_cons, ← lk.gas]
      rcases step with ⟨e, check, hb⟩ | ⟨check, d, hb, hl⟩ <;> rw [hb, check]
      · rfl
      · exact next _ _ _ hl

/-- Shifted gas reservations determine the first error or the settled totals after a new prefix. -/
theorem applyTransactions_append_totals
    -- The fork is Paris or later.
    (hParis : .paris ≤ fork) (env : BlockEnvironment fork)
    -- The body states before the batch run on its own and before the prefix.
    (batchStart prefixStart : BodyState)
    -- The batch and the prefix, each of ordinary and frame transactions.
    (batch prefixTxs : List Transaction)
    -- The outputs before each batch transaction, the last batch output and the prefix output.
    (trace : List (BodyOutput fork)) (batchOutput prefixOutput : BodyOutput fork)
    -- The batch runs on its own from `batchStart` with zero counters, through `trace`.
    (hBatch : batch.zipIdx.scanlM (fun output tx => applyBodyTransaction env tx.2 output tx.1)
      { body := batchStart, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
        transactionResults := [] } = .ok (trace ++ [batchOutput]))
    -- The prefix runs from `prefixStart` and gives `prefixOutput`.
    (hPrefix : applyTransactions env prefixStart prefixTxs = .ok prefixOutput)
    -- The state after the prefix agrees with the start of the batch on the list the batch builds.
    (hAgree : BlockState.AgreesOnList batchOutput.body.accessListBuilder.build
      batchStart.blockState prefixOutput.block) :
    -- The batch after the prefix fails at the first reservation that does not fit, shifted.
    (applyTransactions env prefixStart (prefixTxs ++ batch)).map BodyOutput.totals =
      ((trace.zip (batch.zipIdx prefixTxs.length)).foldlM (fun _ step =>
        (checkBodyGasReservation env (prefixOutput.gas.add step.1.gas) step.2.1).mapError
          (.invalidTransaction step.2.2)) ()).map fun _ =>
        -- Otherwise the totals are those of the prefix followed by those of the batch.
        { gas := prefixOutput.gas.add batchOutput.gas
          cumulativeGasUsed := prefixOutput.cumulativeGasUsed + batchOutput.cumulativeGasUsed
          transactionResults := prefixOutput.transactionResults ++ batchOutput.transactionResults
          logs := prefixOutput.logs ++ batchOutput.logs } := by
  rw [applyTransactions_unfold, List.zipIdx_append, Nat.zero_add, List.foldlM_append]
  rw [applyTransactions_unfold] at hPrefix
  rw [hPrefix]
  exact (replay_scanlM hParis batch hBatch).2 prefixTxs.length prefixOutput prefixOutput
    { same := hAgree, gas := rfl, paid := rfl, results := (List.append_nil _).symm
      logs := (List.append_nil _).symm }

end EthLib.Execution.Blocks
