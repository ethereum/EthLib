module

public import EthLib.Execution.Proofs.Blocks.AccessListAgrees

/-!
# Proofs: replay of frame transactions from a block access list

Agreement on an EIP-7928 block access list replays a batch of EIP-8141 frame transactions.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution EthLib.Execution.State
open EthLib.Execution.Evm EthLib.Execution.Transactions EthLib.Execution.FrameTransactions
open AccessListBuilder

variable {fork : Fork} {L : BlockAccessList} {p : State} {t u : TransactionState}

private theorem agrees_symm {a b : BlockState} (h : BlockState.AgreesOnList L a b) :
    BlockState.AgreesOnList L b a := by
  refine ⟨h.symm.account, h.symm.slot, fun k hk => h.symm.code k ?_⟩
  -- A named account has the same code hash on either side.
  obtain ⟨x, hx, rfl⟩ := hk
  exact ⟨x, hx, ((TransactionState.AgreesOn.ofBlock h).getAccount_eq (.inr hx) ▸ rfl)⟩

private theorem keeps_code_origin {env : BlockEnvironment fork} {gas : BlockGas} {b : BlockState}
    {x : FrameTransaction} {i : FrameIncluded fork} {o : FrameTxOutput}
    (hi : checkFrameInclusion env.chainId env gas (.ofBlock b) x = .ok i)
    (ho : processFrameTransaction fork env i.validation (i.env x) i.fees (baseFeeOf env)
      (blobGasPriceOf env) i.state = .ok o) : KeepsCodeOrigin fork (.ofBlock b) o.state := by
  have h : FrameKeeps fork b i.state := by
    rw [checkFrameInclusion_state hi]
    exact ⟨.of_readsMore (.recordAccountRead _ _),
      (WritesRead.ofBlock _).of_readsMore (.recordAccountRead _ _), fun _ _ h => by
        simp [TransactionState.recordAccountRead, TransactionState.ofBlock] at h⟩
  refine ((frameSteps_frameKeeps b).processFrameTransaction ?_ ho h).1
  -- Neither the refund nor the fee credit changes the code hash.
  intro a a' x n v hc
  unfold TransactionState.createEther at hc
  exact ⟨v.1.trans (.modifyState_of_keeps (fun _ _ e => codeHash_credit e) hc),
    v.2.1.modifyState hc, fun hf => PendingRead.of_readsLe (readsLe_modifyState hc)
      (TransactionState.pendingCode_modifyState hc) (v.2.2 hf)⟩

private theorem agrees_after_join {b : BlockState} (k : KeepsCodeOrigin fork (.ofBlock b) t)
    (h : TransactionState.AgreesOnList L b t u) :
    BlockState.AgreesOnList L t.incorporateTxIntoBlock.blockState
      u.incorporateTxIntoBlock.blockState := by
  refine ⟨fun a ha => ?_, fun a i hi => ?_, fun c hc => ?_⟩
  · rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock,
        TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock]
    exact h.getAccountOptional_eq (.inr ha)
  · change u.incorporateTxIntoBlock.getStorage a i = t.incorporateTxIntoBlock.getStorage a i
    rw [TransactionState.getStorage_incorporateTxIntoBlock,
      TransactionState.getStorage_incorporateTxIntoBlock]
    exact h.getStorage_eq (.inr (.inr hi))
  · obtain ⟨a, ha, rfl⟩ := hc
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    change u.incorporateTxIntoBlock.getCode _ = t.incorporateTxIntoBlock.getCode _
    rw [TransactionState.getCode_incorporateTxIntoBlock,
      TransactionState.getCode_incorporateTxIntoBlock]
    apply h.getCode_eq
    -- The new hash is empty, written or unchanged since a fresh tracker has no pending code.
    rcases k.codeHash a with he | hw | hb | ⟨_, _, hp⟩
    · exact .inl he
    · exact .inr (.inl hw)
    · exact .inr (.inr ⟨a, ha, hb.symm⟩)
    · simp [TransactionState.ofBlock] at hp

/-- Two builders differ only in their base state and agree on the list at position start. -/
private def BuilderAligned (L : BlockAccessList) (p : State) (b c : AccessListBuilder) : Prop :=
  c = { b with positionStartState.preState := p } ∧
  BlockState.AgreesOnList L b.positionStartState c.positionStartState

variable {b c b' : AccessListBuilder}

private theorem BuilderAligned.fold {α : Type} {xs : List α}
    {f : AccessListBuilder → α → AccessListBuilder} (h : BuilderAligned L p b c)
    (step : ∀ x ∈ xs, ∀ {a d}, BuilderAligned L p a d → BuilderAligned L p (f a x) (f d x)) :
    BuilderAligned L p (xs.foldl f b) (xs.foldl f c) := by
  induction xs generalizing b c with
  | nil => exact h
  | cons x xs ih =>
    exact ih (step x List.mem_cons_self h) (fun y hy => step y (List.mem_cons_of_mem _ hy))

private theorem BuilderAligned.foldM {α : Type} {xs : List α}
    {f g : AccessListBuilder → α → Except StateError AccessListBuilder}
    (h : BuilderAligned L p b c) (hr : xs.foldlM f b = .ok b')
    (step : ∀ x ∈ xs, ∀ {a d a'}, BuilderAligned L p a d → f a x = .ok a' →
      ∃ d', g d x = .ok d' ∧ BuilderAligned L p a' d') :
    ∃ c', xs.foldlM g c = .ok c' ∧ BuilderAligned L p b' c' := by
  induction xs generalizing b c with
  | nil => cases hr; exact ⟨_, rfl, h⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at hr ⊢
    obtain ⟨m, hm, ht⟩ := bind_ok_iff.mp hr
    obtain ⟨n, hn, h'⟩ := step x List.mem_cons_self h hm
    rw [hn]
    exact ih h' ht (fun y hy => step y (List.mem_cons_of_mem _ hy))

private theorem BuilderAligned.modify (h : BuilderAligned L p b c) (a : Address)
    (f : AccountRecord → AccountRecord) :
    BuilderAligned L p (b.modifyRecord a f) (c.modifyRecord a f) := by
  rcases h with ⟨rfl, h⟩
  exact ⟨rfl, h⟩

private theorem BuilderAligned.field {α : Type} (h : BuilderAligned L p b c) {a : Address}
    {d : Bool} {v : α}
    {f : AccountRecord → Std.ExtTreeMap BlockAccessIndex α}
    {g : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord} :
    BuilderAligned L p (b.setField a d v f g) (c.setField a d v f g) := by
  rcases h with ⟨rfl, h⟩
  unfold setField
  split <;> exact ⟨rfl, h⟩

private theorem BuilderAligned.account (h : BuilderAligned L p b c) {a : Address}
    {w : Option Account} (ha : L.NamesAccount a)
    (hc : u.getCode (w.getD EMPTY_ACCOUNT).codeHash =
      t.getCode (w.getD EMPTY_ACCOUNT).codeHash)
    (hr : b.recordAccountWrite t a w = .ok b') :
    ∃ c', c.recordAccountWrite u a w = .ok c' ∧ BuilderAligned L p b' c' := by
  have eq : (c.modifyRecord a id).positionStartAccount a =
      (b.modifyRecord a id).positionStartAccount a :=
    (TransactionState.AgreesOn.ofBlock h.2).getAccount_eq (.inr ha)
  unfold recordAccountWrite at hr ⊢
  dsimp only at hr ⊢
  rw [eq, hc]
  split at hr
  · rename_i changed
    obtain ⟨code, hcode, hr⟩ := bind_ok_iff.mp hr
    cases hr
    rw [ite_eq_left changed, hcode]
    exact ⟨_, rfl, (h.modify a id).field.field.field⟩
  · rename_i unchanged
    cases hr
    rw [ite_eq_right unchanged]
    exact ⟨_, rfl, (h.modify a id).field.field.field⟩

private theorem BuilderAligned.slot (h : BuilderAligned L p b c) {a : Address} {i : Bytes32}
    {v : U256} (hi : L.NamesKey a i) :
    BuilderAligned L p (b.recordStorageWrite a i v) (c.recordStorageWrite a i v) := by
  -- Both builders also agree when a write restores the old value and counts as a read.
  unfold recordStorageWrite positionStartStorage
  rw [h.2.slot a i hi]
  rcases h with ⟨rfl, h⟩
  split <;> exact ⟨rfl, h⟩

private theorem BuilderAligned.record (h : BuilderAligned L p b c)
    (ht : TransactionState.SameTracker t u) (cov : L.Covers t)
    (post : BlockState.AgreesOnList L t.incorporateTxIntoBlock.blockState
      u.incorporateTxIntoBlock.blockState) (hr : b.recordCall t = .ok b') :
    ∃ c', c.recordCall u = .ok c' ∧ BuilderAligned L p b' c' := by
  unfold recordCall at hr ⊢
  simp only [ht.accountWrites, ht.storageWrites, ht.accountReads, ht.storageReads,
    Std.ExtTreeSet.foldl_eq_foldl_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
    Std.ExtTreeMap.foldlM_eq_foldlM_toList] at hr ⊢
  obtain ⟨m, hm, hr⟩ := bind_ok_iff.mp hr
  cases hr
  have accounts := h.fold (xs := t.accountReads.toList) (f := fun e a => e.modifyRecord a id)
    (fun _ _ _ _ s => s.modify _ _)
  have slots := accounts.fold (xs := t.storageReads.toList)
    (f := fun e x => e.modifyRecord x.1 fun r =>
      { r with storageReads := r.storageReads.insertMany x.2.toList })
    (fun _ _ _ _ s => s.modify _ _)
  obtain ⟨n, hn, hs⟩ := slots.foldM (g := fun e x => e.recordAccountWrite u x.1 x.2) hm (by
    intro ⟨a, w⟩ hw b c d r he
    have hw' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hw
    have ha := cov.accountWritten a (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [hw']))
    apply r.account ha _ he
    -- A changed account needs a lookup under its final code hash, not its initial one.
    have code := post.code _ ⟨a, ha, rfl⟩
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock] at code
    change u.incorporateTxIntoBlock.getCode _ = t.incorporateTxIntoBlock.getCode _ at code
    rw [TransactionState.getCode_incorporateTxIntoBlock,
      TransactionState.getCode_incorporateTxIntoBlock] at code
    simpa [TransactionState.getAccount, TransactionState.getAccountOptional, hw'] using code)
  rw [hn]
  refine ⟨_, rfl, ?_⟩
  apply hs.fold
  intro ⟨a, slots⟩ hx _ _ h
  apply h.fold
  intro ⟨k, v⟩ hk _ _ h
  exact h.slot (cov.keyWritten a slots k (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
    (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hk]; rfl)))

private theorem reads_of_covers (h : L.Covers t) : ReadsIn L.NamesAccount L.NamesKey t := by
  refine ⟨h.accountRead, fun a i hi => ?_⟩
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at hi
  cases e : t.storageReads[a]? with
  | none => simp [e] at hi
  | some ks => exact h.keyRead a ks i e (by simpa [e] using hi)

private def rebase (p : State) (x : BodyOutput fork) :=
  { x with body.blockState.preState := p, body.accessListBuilder.positionStartState.preState := p }

private theorem eq_of_same_tracker (tr : TransactionState.SameTracker t u) :
    u = { t with blockState := u.blockState } := by
  cases t
  cases u
  cases tr
  simp_all only

private theorem replay_step {env : BlockEnvironment fork} {i : Nat} {x y : BodyOutput fork}
    {tx : FrameTransaction} {last : AccessListBuilder}
    (h : applyFrameTransaction (N := Except BlockError) env i x tx = .ok y)
    (he : y.body.accessListBuilder.Extends last)
    (ha : BlockState.AgreesOnList last.build x.block (rebase p x).block) :
    applyFrameTransaction (N := Except BlockError) env i (rebase p x) tx = .ok (rebase p y) ∧
    BlockState.AgreesOnList last.build y.block (rebase p y).block := by
  obtain ⟨inc, o, hi, ho, hj, hg, hc, hr, hl, ht⟩ := applyFrameTransaction_eq_ok h
  have cov := ((BodyState.joinCall_covers hj).2.mono he).build
  have cv : CoversBlock x.block last.build.NamesAccount (last.build.NamesCode x.block) :=
    ⟨fun a h => ⟨a, h, rfl⟩⟩
  obtain ⟨s, hi', _, o', ho', same, agr⟩ :=
    frameTransaction_agrees cv ha hi ho (reads_of_covers cov)
  have k := keeps_code_origin hi ho
  have k' := keeps_code_origin hi' ho'
  have post := agrees_after_join k agr
  have eq : o'.state = { o.state with blockState.preState := p } := by
    have rest := eq_of_same_tracker agr.tracker
    dsimp only
    rw [rest, k.blockState, k'.blockState]
    rfl
  obtain ⟨b, hb, hy⟩ := BodyState.joinCall_eq_ok hj
  have sj : ((rebase p x).body.beginBlockAccessIndex (UInt32.ofNat (i + 1))).joinCall o'.state =
      .ok (rebase p y).body := by
    -- The position starts with the current block, so its snapshot inherits agreement.
    have sim : BuilderAligned last.build p
        (x.body.beginBlockAccessIndex (UInt32.ofNat (i + 1))).accessListBuilder
        ((rebase p x).body.beginBlockAccessIndex (UInt32.ofNat (i + 1))).accessListBuilder :=
      ⟨rfl, ha⟩
    obtain ⟨d, hd, ed, _⟩ := sim.record agr.tracker cov post hb
    unfold BodyState.joinCall
    rw [hd, ed, eq]
    simp only [rebase, hy]
    rfl
  constructor
  · obtain ⟨s', rfl⟩ : ∃ s', o' = { o with state := s' } := ⟨_, same⟩
    rw [applyFrameTransaction_unfold, show (rebase p x).gas = x.gas from rfl, hi']
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
    dsimp only [FrameIncluded.env] at ho' ⊢
    rw [ho']
    dsimp only
    rw [sj]
    simp only [rebase, hr, ht, hl, hc, hg]
  · rw [eq] at post
    simp only [BodyOutput.block, rebase, hy]
    exact post

private theorem replay_fold {env : BlockEnvironment fork} (xs : List (FrameTransaction × Nat))
    {x z : BodyOutput fork}
    (h : xs.foldlM (fun a j => applyFrameTransaction (N := Except BlockError) env j.2 a j.1)
      x = .ok z)
    (ha : BlockState.AgreesOnList z.body.accessListBuilder.build x.block (rebase p x).block) :
    xs.foldlM (fun a j => applyFrameTransaction (N := Except BlockError) env j.2 a j.1)
      (rebase p x) = .ok (rebase p z) := by
  induction xs generalizing x with
  | nil => cases h; rfl
  | cons j xs ih =>
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
    -- Each later transaction extends the builder, so the final list covers this step.
    have he := foldlM_ok_rel (fun a d : BodyOutput fork =>
        a.body.accessListBuilder.Extends d.body.accessListBuilder)
      (fun _ => Extends.refl _) (fun h g => h.trans g)
      (fun _ (q : FrameTransaction × Nat) _ hq => applyBodyTransaction_extends
        (env := env) (index := q.2) (tx := .frame q.1) hq) h
    obtain ⟨hs, ha'⟩ := replay_step hm he ha
    rw [hs]
    exact ih h ha'

/-- A frame batch produces the same output on two base states that agree on its access list. -/
theorem applyTransactions_frame_iff_of_agreesOnList (env : BlockEnvironment fork)
    (xs : List FrameTransaction)
    -- Fix the incoming overlays, the proposed output and two base states.
    (b : BodyState) (z : BodyOutput fork) (s t : State)
    -- Match only the named accounts, their initial code and the named slots.
    (ha : BlockState.AgreesOnList z.body.accessListBuilder.build
      { b.blockState with preState := s } { b.blockState with preState := t }) :
    -- The first run produces the proposed output with its own base in both places.
    applyTransactions env { b with
        blockState.preState := s, accessListBuilder.positionStartState.preState := s }
      (xs.map Transaction.frame) = .ok { z with
        body.blockState.preState := s, body.accessListBuilder.positionStartState.preState := s } ↔
    -- The second produces the same output with only the two base references changed.
    applyTransactions env { b with
        blockState.preState := t, accessListBuilder.positionStartState.preState := t }
      (xs.map Transaction.frame) = .ok { z with
        body.blockState.preState := t,
        body.accessListBuilder.positionStartState.preState := t } := by
  simp only [applyTransactions_unfold, List.zipIdx_map, List.foldlM_map]
  exact ⟨fun h => replay_fold (env := env) (p := t) xs.zipIdx h ha,
    fun h => replay_fold (env := env) (p := s) xs.zipIdx h (agrees_symm ha)⟩

end EthLib.Execution.Blocks
