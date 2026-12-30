module

public import EthLib.Execution.Proofs.Blocks.AccessListAgrees
import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: replaying a mixed transaction batch after a new prefix

EIP-7928 access list agreement and gas reservations predict mixed-batch replay after a prefix.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Transactions EthLib.Execution.FrameTransactions

/-- Settled gas counters, transaction results and logs produced by a block body run. -/
structure BodyTotals where
  /-- Accumulated execution, state and blob gas counters. -/
  gas : BlockGas
  /-- Cumulative gas used for receipt accounting. -/
  cumulativeGasUsed : Nat
  /-- Per-transaction execution results in block order. -/
  transactionResults : List TransactionResult
  /-- Emitted logs in block order. -/
  logs : List Log

/-- Project the settled totals from a block body output. -/
def BodyOutput.totals {fork : Fork} (o : BodyOutput fork) : BodyTotals :=
  { gas := o.gas
    cumulativeGasUsed := o.cumulativeGasUsed
    transactionResults := o.transactionResults
    logs := o.logs }

/-- Check block gas capacity for an ordinary or EIP-8141 frame transaction at the given counters. -/
def checkBodyGasReservation {fork : Fork} (env : BlockEnvironment fork)
    (g : BlockGas) (t : Transaction) : Except InclusionError Unit :=
  let r := checkBlockGas env g t
  Transaction.casesOn (motive := fun _ => Except InclusionError Unit) t
    (fun _ => r) (fun _ => r) (fun _ => r) (fun _ => r) (fun _ => r) fun f =>
    ((checkFrameTransaction fork env.chainId f).mapError InclusionError.transaction).bind fun v =>
      checkGasCapacity env g (frameReservations v f).1 (frameReservations v f).2
        (calculateTotalBlobGas t)

variable {fork : Fork} {env : BlockEnvironment fork} {bal : BlockAccessList}

/-- Coverage by a block access list implies every read account and storage key is listed. -/
private theorem readsIn_of_covers {tx : TransactionState} (h : bal.Covers tx) :
    ReadsIn bal.NamesAccount bal.NamesKey tx := by
  refine ⟨h.accountRead, fun a k hk => ?_⟩
  cases hm : tx.storageReads[a]? <;> simp [Std.ExtTreeMap.getD_eq_getD_getElem?, hm] at hk
  exact h.keyRead a _ k hm hk

/-- Lift code-hash origin tracking through message execution, settlement and deletion. -/
private theorem keepsCodeOrigin_finish (hp : .paris ≤ fork) {M : Type}
    [GasMeter M] [LawfulGasMeter M] {chain : Nat} {m : Message fork}
    {s t u : TransactionState} {sub : Substate} {o : CallOutput}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {sender : Address}
    {tx : Transaction} {gas refund used : Nat}
    -- The message call succeeds.
    (call : processMessageCall (Meter := M) chain m s sub auths paid = .ok o)
    -- Gas settlement succeeds.
    (pay : settleGas env o.state sender tx gas refund = .ok (t, used))
    -- Post-call account deletion succeeds.
    (del : deleteAccounts fork t o = .ok u) :
    -- Code hashes in the final state come from the initial state, new writes or empty code.
    KeepsCodeOrigin fork s u := by
  have msg : KeepsCodeOrigin fork s o.state := by
    rw [processMessageCall_unfold] at call
    rcases prep : prepareFirstFrame (Meter := M) chain m s sub auths paid with ⟨e, read⟩ | first
    · simp only [prep] at call
      split at call <;> cases call
      have r := readsLe_prepareFirstFrame_error prep
      exact .of_readsMore ⟨rfl, r.accountReads, r.storageReads⟩
    refine (keepsCodeOrigin_prepareFirstFrame prep).trans ?_
    cases target : m.target <;> simp only [prep, target] at call
    all_goals
      obtain ⟨⟨evm, _⟩, step, eq⟩ := bind_ok_iff.mp call
      cases eq
      rw [state_ofFrame]
      refine KeepsCodeOrigin.trans (b := evm.state) ?_ ?_
      · first | exact keepsCodeOrigin_processCreateMessage step
              | exact keepsCodeOrigin_processMessage step
      · split <;> first | exact .refl _ | exact keepsCodeOrigin_writePendingCode _
  obtain ⟨_, refund, tip, -⟩ := settleGas_eq_ok_iff.mp pay
  rw [payBeneficiary_of_paris hp] at tip
  have refunded := msg.trans
    (.modifyState_of_keeps (fun _ _ e => codeHash_credit e) (creditEther_eq_ok refund).2)
  refine deleteAccounts_invariant (KeepsCodeOrigin fork s) del (refunded.trans
    (.modifyState_of_keeps (fun _ _ e => codeHash_credit e) (creditEther_eq_ok tip).2)) ?_ ?_
  · intro t a _ _ k clear
    have wipe : KeepsCodeOrigin fork t (t.destroyStorage a) :=
      ⟨readsLe_destroyStorage _ _, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
        .of_sub fun _ _ h => h⟩
    exact (k.trans wipe).trans (.modifyState (fun _ e => by cases e; exact .inl rfl) clear)
  · intro t a _ k
    refine k.trans ⟨readsLe_destroyAccount _ _, rfl, fun _ h => h, fun x => ?_,
      .of_sub fun _ _ h => h⟩
    rw [TransactionState.getAccount_destroyAccount]
    split <;> first | exact .inl rfl | exact .inr (.inr (.inl rfl))

/-- A fresh transaction state has no pending code, so changed hashes are empty or written. -/
private theorem codeHash_origin {b : BlockState} {t : TransactionState}
    (k : KeepsCodeOrigin fork (.ofBlock b) t) (a : Address) :
    (t.getAccount a).codeHash = EMPTY_CODE_HASH ∨ (t.getAccount a).codeHash ∈ t.codeWrites ∨
      (t.getAccount a).codeHash = ((TransactionState.ofBlock b).getAccount a).codeHash := by
  simpa [HashFrom, TransactionState.ofBlock] using k.codeHash a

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
    have h := codeHash_origin k a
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
  exact (codeHash_origin k x).imp_right fun h => h.imp_right fun eq =>
    ⟨x, hx, by rw [eq, (TransactionState.AgreesOn.ofBlock pre).getAccount_eq (.inr hx)]⟩

/-- Link between a standalone suffix output and the replayed output after a prefix `p`. -/
private structure PrefixLinked (bal : BlockAccessList) (p a b : BodyOutput fork) : Prop where
  same : BlockState.AgreesOnList bal a.block b.block
  gas : b.gas = p.gas.add a.gas
  paid : b.cumulativeGasUsed = p.cumulativeGasUsed + a.cumulativeGasUsed
  results : b.transactionResults = p.transactionResults ++ a.transactionResults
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
private theorem replay_bodyTransaction (hp : .paris ≤ fork) {i : Nat} {p a b c : BodyOutput fork}
    -- The source step succeeded and the replay output is linked to `a` by prefix `p`.
    {tx : Transaction} (h : applyBodyTransaction env i a tx = .ok c)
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
    have reads := readsIn_of_covers (he _ run.bodyOk)
    have hi := checkInclusion_of_agreesOnList (g' := b.gas) run.includedOk lk.same
      (reads.account _ (sender_mem_processTransaction run.outOk))
    cases hx : checkBlockGas env b.gas tx <;> rw [hx] at hi
    · exact .inl ⟨_, rfl, applyTransaction_of_checkInclusion hi⟩
    obtain ⟨out, ho, eqo, same⟩ := processTransaction_agrees hp cov lk.same run.outOk reads
    have k : KeepsCodeOrigin fork (.ofBlock b.block) out.state := by
      rw [processTransaction_unfold] at ho
      split at ho <;>
        obtain ⟨_, _, _, _, _, -, buy, -, call, -, pay, del⟩ := runTransaction_eq_ok ho
      all_goals exact (keepsCodeOrigin_buyGas buy).trans (keepsCodeOrigin_finish hp call pay del)
    obtain ⟨d, hd⟩ := joinCall_exists_ok b.body j k
    have hb : .byzantium ≤ fork := Nat.le_trans (by decide) hp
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
    simp only [checkBodyGasReservation, hv, Except.mapError, Except.bind,
      applyBodyTransaction_unfold]
    cases hx : checkGasCapacity env b.gas (frameReservations inc.validation f).1
        (frameReservations inc.validation f).2 (calculateTotalBlobGas (.frame f)) with
    | error e =>
      refine .inl ⟨e, rfl, ?_⟩
      simp only [applyFrameTransaction_unfold, checkFrameInclusion, hf, ↓reduceDIte, hv, hx,
        Except.mapError, bind, Except.bind]
    | ok u =>
      obtain ⟨s, hs, -, o, hop, eqo, same⟩ := frameTransaction_agrees cov lk.same hi ho
        (readsIn_of_covers (he _ hj))
      have hi' := checkFrameInclusion_of_checkGasCapacity hs hx
      have r := checkFrameInclusion_readsMore hs
      have start : FrameKeeps fork b.block s :=
        ⟨.of_readsMore r, (WritesRead.ofBlock _).of_readsMore r, fun _ =>
          PendingRead.of_readsLe r.readsLe (checkFrameInclusion_pendingCode hs)
            (by simp [PendingRead, TransactionState.ofBlock])⟩
      have k : KeepsCodeOrigin fork (.ofBlock b.block) o.state := by
        refine ((frameSteps_frameKeeps b.block).processFrameTransaction ?_ hop start).1
        intro _ _ _ _ v hc
        unfold TransactionState.createEther at hc
        exact ⟨v.1.trans (.modifyState_of_keeps (fun _ _ e => codeHash_credit e) hc),
          v.2.1.modifyState hc, fun hf => PendingRead.of_readsLe (readsLe_modifyState hc)
            (TransactionState.pendingCode_modifyState hc) (v.2.2 hf)⟩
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
    (src dst : BodyState) (xs ys : List Transaction) (trace : List (BodyOutput fork))
    (z p : BodyOutput fork)
    -- The batch `xs` ran from `src` with zero initial counters, producing `trace` and final `z`.
    (hs : xs.zipIdx.scanlM (fun o t => applyBodyTransaction env t.2 o t.1)
      { body := src, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
        transactionResults := [] } = .ok (trace ++ [z]))
    -- The prefix `ys` succeeded from `dst`, ending at `p`.
    (hp : applyTransactions env dst ys = .ok p)
    -- The post-prefix state agrees with `src` on the final block access list of `xs`.
    (hc : BlockState.AgreesOnList z.body.accessListBuilder.build src.blockState p.block) :
    -- Appending `xs` to `ys` yields either the first shifted gas error or the combined totals.
    (applyTransactions env dst (ys ++ xs)).map BodyOutput.totals =
      ((trace.zip (xs.zipIdx ys.length)).foldlM (fun _ t =>
        (checkBodyGasReservation env (p.gas.add t.1.gas) t.2.1).mapError
          (.invalidTransaction t.2.2)) ()).map fun _ =>
        { gas := p.gas.add z.gas
          cumulativeGasUsed := p.cumulativeGasUsed + z.cumulativeGasUsed
          transactionResults := p.transactionResults ++ z.transactionResults
          logs := p.logs ++ z.logs } := by
  rw [applyTransactions_unfold, List.zipIdx_append, Nat.zero_add, List.foldlM_append]
  rw [applyTransactions_unfold] at hp
  rw [hp]
  exact (replay_scanlM hParis xs hs).2 ys.length p p
    ⟨hc, rfl, rfl, (List.append_nil _).symm, (List.append_nil _).symm⟩

end EthLib.Execution.Blocks
