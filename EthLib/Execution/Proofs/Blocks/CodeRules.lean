module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.CodeRules
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.Noninterference
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: every code that a block changes meets the rules of its fork

A block writes code only through the messages of its transactions and of its system calls.

From Pectra, the authorizations of its transactions also write delegation indicators.

So each account whose code changes in a block gets the empty code, or a code that the block wrote.

Codes from the genesis or from an earlier block are out of scope, as they may break the rules.

Sources: [EIP-170][eip170], [EIP-3541][eip3541], [EIP-7702][eip7702], [EIP-7954][eip7954].

[eip170]: https://eips.ethereum.org/EIPS/eip-170#specification
[eip3541]: https://eips.ethereum.org/EIPS/eip-3541#specification
[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#specification
[eip7954]: https://eips.ethereum.org/EIPS/eip-7954#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Address ChainConfig Fork Hash32 U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT EMPTY_CODE_HASH State
  TransactionState)
open EthLib.Execution.Transactions (Transaction TxCodeRules)

variable {fork : Fork}

/-! ## A step of a transaction state -/

/-- The second state keeps the origin of the code hashes of the first, and the rules of its codes.

Each code that it writes meets the rules of the fork, or is a delegation indicator from Pectra. -/
private def Keeps (fork : Fork) (tx tx' : TransactionState) : Prop :=
  KeepsCodeOrigin fork tx tx' ∧ KeepsCodeRules (TxCodeRules fork) tx tx'

/-- A state keeps itself. -/
private theorem Keeps.refl (tx : TransactionState) : Keeps fork tx tx :=
  ⟨.refl tx, .refl tx⟩

/-- Two steps in a row keep the origin and the rules together. -/
private theorem Keeps.trans {a b c : TransactionState} (hab : Keeps fork a b)
    (hbc : Keeps fork b c) : Keeps fork a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- A change of one account that keeps its code hash keeps the origin and the rules. -/
private theorem keeps_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except State.StateError Account}
    (hf : ∀ account updated, f account = .ok updated → updated.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : Keeps fork tx tx' :=
  ⟨.modifyState_of_keeps hf h, .of_codeWrites (codeWrites_modifyState h)⟩

/-- A creation of ether keeps the origin and the rules. -/
private theorem keeps_createEther {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.createEther fork address amount = .ok tx') : Keeps fork tx tx' :=
  keeps_modifyState (fun _ _ hf => codeHash_credit hf) h

/-- A move of ether keeps the origin and the rules. -/
private theorem keeps_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    Keeps fork tx tx' :=
  ⟨.moveEther h, .of_codeWrites (codeWrites_moveEther h)⟩

/-- A deletion of an account keeps the origin of the code hashes.

The empty account has no code. -/
private theorem keepsCodeOrigin_destroyAccount (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx (tx.destroyAccount address) := by
  have hr : tx.ReadsLe (tx.destroyAccount address) :=
    ⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩
  refine ⟨hr, rfl, fun _ h => h, fun x => ?_, fun x _ hne hempty => ?_, .of_sub fun _ _ h => h,
    .of_sub fun _ _ h => h⟩
  · unfold HashFrom
    rw [TransactionState.getAccount_destroyAccount]
    split
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
  · rw [TransactionState.getAccount_destroyAccount] at hne hempty
    by_cases hx : x = address
    · simp only [hx, ↓reduceIte] at hempty
      exact absurd rfl hempty
    · simp only [hx, ↓reduceIte] at hne
      exact absurd rfl hne

/-- The write of the pending code hashes keeps the origin and the rules. -/
private theorem keeps_writePendingCode (tx : TransactionState) :
    Keeps fork tx (tx.writePendingCode fork) :=
  ⟨keepsCodeOrigin_writePendingCode tx,
    .of_codeWrites (TransactionState.writePendingCode_fields fork tx).2.2.1⟩

/-! ## The message and the transaction -/

/-- A message keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Transactions.Authorization}
    {paid : Std.ExtTreeSet Address} {output : Transactions.CallOutput}
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate auths
      paid = .ok output) :
    KeepsCodeOrigin fork state output.state := by
  rw [Transactions.processMessageCall_unfold] at h
  rcases hprep : Transactions.prepareFirstFrame (Meter := Meter) chainId message state substate
    auths paid with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      -- A halt before the first frame keeps the writes, with new reads.
      have hr := Transactions.readsLe_prepareFirstFrame_error hprep
      exact ⟨⟨hr.accountReads, hr.storageReads⟩, rfl, fun _ h => h,
        fun _ => .inr (.inr (.inl rfl)), .of_same fun _ => rfl, .of_sub fun _ _ h => h,
        .of_sub fun _ _ h => h⟩
  · rw [hprep] at h
    dsimp only at h
    have vfirst := Transactions.keepsCodeOrigin_prepareFirstFrame hprep
    -- A frame that succeeds then writes its pending code hashes.
    have hframe : ∀ {evm : Evm fork Meter} {r : Nat} {t : Std.ExtTreeSet Address},
        KeepsCodeOrigin fork evm.state (Transactions.CallOutput.ofFrame evm r t).state := by
      intro evm r t
      unfold Transactions.CallOutput.ofFrame
      dsimp only
      split
      · exact .refl _
      · exact keepsCodeOrigin_writePendingCode _
    split at h
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (vfirst.trans (keepsCodeOrigin_processCreateMessage hrun)).trans hframe
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (vfirst.trans (keepsCodeOrigin_processMessage hrun)).trans hframe

/-- A message keeps the origin of the code hashes and the rules of its codes.

Its authorizations need Pectra, unless there is none. -/
private theorem keeps_processMessageCall {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Transactions.Authorization} {paid : Std.ExtTreeSet Address}
    {output : Transactions.CallOutput} (hauth : auths = [] ∨ .pectra ≤ fork)
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate auths
      paid = .ok output) :
    Keeps fork state output.state :=
  ⟨keepsCodeOrigin_processMessageCall h, Transactions.keepsCodeRules_processMessageCall hauth h⟩

/-- Buying gas keeps the origin of the code hashes, since it raises a nonce and takes a fee. -/
private theorem keepsCodeOrigin_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : Transactions.LiftedRules}
    (h : Transactions.buyGas env state sender tx lifted = .ok state') :
    KeepsCodeOrigin fork state state' := by
  unfold Transactions.buyGas at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  refine (KeepsCodeOrigin.incrementNonce h1).trans ?_
  refine KeepsCodeOrigin.modifyState_of_keeps (fun account updated hupd => ?_) h2
  split at hupd
  · cases hupd
    rfl
  · cases hupd

/-- A credit of ether keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : Transactions.creditEther fork tx address amount = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  unfold Transactions.creditEther at h
  split at h
  · exact (keeps_createEther h).1
  · cases h

/-- Settling gas keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_settleGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} {lifted : Transactions.LiftedRules}
    (h : Transactions.settleGas env state sender tx gasLeft refundCounter lifted =
      .ok (state', used)) :
    KeepsCodeOrigin fork state state' := by
  unfold Transactions.settleGas at h
  obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨paid, h2, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine (keepsCodeOrigin_creditEther h1).trans ?_
  unfold Transactions.payBeneficiary at h2
  split at h2
  · cases h2
    split
    · exact keepsCodeOrigin_destroyAccount _ _
    · exact .refl _
  · exact keepsCodeOrigin_creditEther h2

/-- The deletions at the end of a transaction keep the origin of the code hashes.

From Glamsterdam, a deletion clears the code of an account and keeps its balance. -/
private theorem keepsCodeOrigin_deleteAccounts {state state' : TransactionState}
    {output : Transactions.CallOutput}
    (h : Transactions.deleteAccounts fork state output = .ok state') :
    KeepsCodeOrigin fork state state' := by
  have touched : ∀ (l : List Address) (tx : TransactionState),
      KeepsCodeOrigin fork tx (l.foldl (fun tx address =>
        if tx.accountExistsAndIsEmpty address then tx.destroyAccount address else tx) tx) := by
    intro l
    induction l with
    | nil => exact fun tx => .refl tx
    | cons address rest ih =>
      intro tx
      refine KeepsCodeOrigin.trans ?_ (ih _)
      dsimp only
      split
      · exact keepsCodeOrigin_destroyAccount _ _
      · exact .refl _
  have fold : ∀ (l : List Address) (init final : TransactionState),
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      KeepsCodeOrigin fork init final := by
    intro l
    induction l with
    | nil =>
      intro init final h
      cases h
      exact .refl _
    | cons address rest ih =>
      intro init final h
      obtain ⟨mid, hmid, h⟩ := Base.bind_ok_iff.mp h
      refine KeepsCodeOrigin.trans ?_ (ih mid final h)
      split at hmid
      · -- The wipe of the storage keeps every account, and the clear empties the code.
        have hwipe : KeepsCodeOrigin fork init (init.destroyStorage address) :=
          ⟨⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩,
            rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)), .of_same fun _ => rfl,
            .of_sub fun _ _ h => h, .of_sub fun _ _ h => h⟩
        exact hwipe.trans (.modifyState (fun _ hupd => by cases hupd; exact .inl rfl)
          (fun _ hupd _ _ hempty => by cases hupd; exact absurd rfl hempty) hmid)
      · cases hmid
        exact keepsCodeOrigin_destroyAccount _ _
  unfold Transactions.deleteAccounts Transactions.deleteMarkedAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hdeleted
  refine (fold _ _ _ hdeleted).trans ?_
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact .refl _
  · exact touched _ _

/-- The deletion of the marked accounts keeps the origin of the code hashes and the code rules.

From Glamsterdam, a deletion clears the code of an account and keeps its balance. -/
private theorem keeps_deleteMarkedAccounts {state state' : TransactionState}
    {marked : Std.ExtTreeSet Address}
    (h : Transactions.deleteMarkedAccounts fork state marked = .ok state') :
    Keeps fork state state' :=
  Transactions.deleteMarkedAccounts_rel (R := Keeps fork) Keeps.refl
    (fun hab hbc => hab.trans hbc)
    (fun {s _} address _ _ hmid => by
      -- The wipe of the storage keeps every account, and the clear empties the code.
      have hwipe : KeepsCodeOrigin fork s (s.destroyStorage address) :=
        ⟨⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩,
          rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)), .of_same fun _ => rfl,
          .of_sub fun _ _ h => h, .of_sub fun _ _ h => h⟩
      refine ⟨hwipe.trans (.modifyState (fun _ hupd => by cases hupd; exact .inl rfl)
        (fun _ hupd _ _ hempty => by cases hupd; exact absurd rfl hempty) hmid), ?_⟩
      dsimp only [TransactionState.clearAccountPreservingBalance] at hmid
      exact .of_codeWrites ((codeWrites_modifyState hmid).trans rfl))
    (fun _ _ _ _ => ⟨keepsCodeOrigin_destroyAccount _ _, .of_codeWrites rfl⟩) h

/-- A run of a transaction keeps the origin of the code hashes of its block. -/
private theorem keepsCodeOrigin_runTransaction {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {env : BlockEnvironment fork} {block : BlockState}
    {included : Transactions.Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : Transactions.LiftedRules}
    {output : Transactions.TransactionOutput}
    (h : Transactions.runTransaction Meter env block included tx precompiles lifted =
      .ok output) :
    KeepsCodeOrigin fork (TransactionState.ofBlock block) output.state := by
  rw [Transactions.runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨bought, hBought, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨out, hOutput, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hSettle, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨deleted, hDeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (keepsCodeOrigin_buyGas (Base.mapError_ok_iff.mp hBought)).trans
    ((keepsCodeOrigin_processMessageCall hOutput).trans
      ((keepsCodeOrigin_settleGas (Base.mapError_ok_iff.mp hSettle)).trans
        (keepsCodeOrigin_deleteAccounts (Base.mapError_ok_iff.mp hDeleted))))

/-- A transaction keeps the origin of the code hashes of its block and the rules of its codes.

The type of the transaction must exist at the fork. -/
private theorem keeps_processTransaction {env : BlockEnvironment fork} {block : BlockState}
    {included : Transactions.Included} {tx : Transaction}
    {output : Transactions.TransactionOutput} (hfork : tx.fork ≤ fork)
    (h : Transactions.processTransaction env block included tx = .ok output) :
    Keeps fork (TransactionState.ofBlock block) output.state := by
  refine ⟨?_, fun codeHash code hc =>
    .inr (Transactions.codeRules_processTransaction hfork h codeHash code hc)⟩
  rw [Transactions.processTransaction_unfold] at h
  split at h
  · exact keepsCodeOrigin_runTransaction h
  · exact keepsCodeOrigin_runTransaction h

/-- A system call keeps the origin of the code hashes of its block and the rules of its codes. -/
private theorem keeps_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {created : Std.ExtTreeSet Address} {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (h : systemCall env block created target data = .ok out) :
    Keeps fork (TransactionState.ofBlock block) out.state := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact keeps_processMessageCall (.inl rfl) hcall

/-! ## The block state -/

/-- What a block state keeps of the codes, from the state `pre` before the block.

Each code that it wrote meets the rules of the fork, or is a delegation indicator from Pectra.

Each account has no code, a written code, or the code hash that an account had in `pre`.

A hash of another account is adopted from Hegotá, and names code that does not start with 0xef. -/
private def Carried (pre : State) (fork : Fork) (block : BlockState) : Prop :=
  (∀ (codeHash : Hash32) (code : ByteArray), block.codeWrites[codeHash]? = some code →
    TxCodeRules fork code) ∧
    ∀ address, ((TransactionState.ofBlock block).getAccount address).codeHash = EMPTY_CODE_HASH ∨
      ((TransactionState.ofBlock block).getAccount address).codeHash ∈ block.codeWrites ∨
      ((TransactionState.ofBlock block).getAccount address).codeHash =
        ((pre.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∨
      -- From Hegotá, SETCODEFROM gives an account the code hash of another, by EIP-8298.
      .hegota ≤ fork ∧ (∃ source, ((TransactionState.ofBlock block).getAccount address).codeHash =
        ((pre.getAccountOptional source).getD EMPTY_ACCOUNT).codeHash) ∧
        ∀ code, (TransactionState.ofBlock block).getCode
          ((TransactionState.ofBlock block).getAccount address).codeHash = .ok code →
          code[0]? ≠ some 0xef

/-- The block state before any write carries the codes. -/
private theorem carried_start (pre : State) : Carried pre fork ⟨pre, ∅, ∅, ∅, ∅⟩ := by
  refine ⟨fun _ _ h => by simp at h, fun address => .inr (.inr (.inl ?_))⟩
  simp [TransactionState.getAccount, TransactionState.getAccountOptional,
    TransactionState.ofBlock]

/-- The block that a transaction joins reads each written code from the transaction first. -/
private theorem codeWrites_incorporateTxIntoBlock (tx : TransactionState) (codeHash : Hash32) :
    tx.incorporateTxIntoBlock.parent.codeWrites[codeHash]? =
      tx.codeWrites[codeHash]?.or tx.parent.codeWrites[codeHash]? := by
  simp only [TransactionState.incorporateTxIntoBlock, TransactionState.ofBlock]
  rw [State.getElem?_foldl_of_step (F := fun _ code _ => some code)]
  · cases tx.codeWrites[codeHash]? <;> rfl
  · intro acc k v k'
    by_cases hk : k = k' <;> simp_all [Std.ExtTreeMap.getElem?_insert]

/-- A transaction state that keeps the origin and the rules carries the codes once it joins. -/
private theorem Carried.incorporate {pre : State} {block : BlockState} {tx : TransactionState}
    (carried : Carried pre fork block) (keeps : Keeps fork (.ofBlock block) tx) :
    Carried pre fork tx.incorporateTxIntoBlock.parent := by
  have hparent : tx.parent = block := keeps.1.parent
  have hw : ∀ codeHash, tx.incorporateTxIntoBlock.parent.codeWrites[codeHash]? =
      tx.codeWrites[codeHash]?.or block.codeWrites[codeHash]? := fun codeHash => by
    rw [codeWrites_incorporateTxIntoBlock, hparent]
  -- A code written in the transaction or in the block is written in the block after.
  have mem : ∀ codeHash, codeHash ∈ tx.codeWrites ∨ codeHash ∈ block.codeWrites →
      codeHash ∈ tx.incorporateTxIntoBlock.parent.codeWrites := by
    intro codeHash hh
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, hw]
    rcases hh with hh | hh <;> rw [Std.ExtTreeMap.mem_iff_isSome_getElem?] at hh
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hh
      rw [hc]
      rfl
    · cases tx.codeWrites[codeHash]?
      · exact hh
      · rfl
  -- A code that the transaction left unwritten reads as before it, after it joins.
  have hread : ∀ codeHash, codeHash ∉ tx.incorporateTxIntoBlock.parent.codeWrites →
      (TransactionState.ofBlock tx.incorporateTxIntoBlock.parent).getCode codeHash =
        tx.getCode codeHash ∧
          tx.getCode codeHash = (TransactionState.ofBlock block).getCode codeHash :=
    fun codeHash hn => ⟨TransactionState.getCode_incorporateTxIntoBlock tx codeHash,
      getCode_eq_of_not_mem keeps.1.parent keeps.1.codeWrites (fun hm => hn (mem _ (.inl hm)))⟩
  refine ⟨fun codeHash code hc => ?_, fun address => ?_⟩
  · rw [hw] at hc
    cases htx : tx.codeWrites[codeHash]? with
    | some written =>
      rw [htx, Option.some_or] at hc
      cases hc
      rcases keeps.2 codeHash _ htx with hb | hr
      · simp [TransactionState.ofBlock] at hb
      · exact hr
    | none =>
      rw [htx] at hc
      exact carried.1 codeHash code hc
  · rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    -- A hash of the block before is carried from `pre`, for the account or for another.
    have before : ∀ other, ((TransactionState.ofBlock block).getAccount other).codeHash =
        EMPTY_CODE_HASH ∨
        ((TransactionState.ofBlock block).getAccount other).codeHash ∈
          tx.incorporateTxIntoBlock.parent.codeWrites ∨
        ∃ source, ((TransactionState.ofBlock block).getAccount other).codeHash =
          ((pre.getAccountOptional source).getD EMPTY_ACCOUNT).codeHash := fun other => by
      rcases carried.2 other with he | hb | hpre | ⟨-, hsource, -⟩
      · exact .inl he
      · exact .inr (.inl (mem _ (.inr hb)))
      · exact .inr (.inr ⟨other, hpre⟩)
      · exact .inr (.inr hsource)
    -- A hash that the block after wrote is written, so only unwritten hashes remain.
    by_cases hmem : (tx.getAccount address).codeHash ∈ tx.incorporateTxIntoBlock.parent.codeWrites
    · exact .inr (.inl hmem)
    obtain ⟨hjoin, hbefore⟩ := hread _ hmem
    rcases keeps.1.codeHash address with he | hw' | heq | ⟨hfork, source, -, heq⟩ |
      ⟨-, other, hother⟩
    · exact .inl he
    · exact .inr (.inl (mem _ (.inl hw')))
    · rcases carried.2 address with he | hb | hpre | ⟨hfork, hsource, hcode⟩
      · exact .inl (heq.trans he)
      · exact .inr (.inl (mem _ (.inr (heq ▸ hb))))
      · exact .inr (.inr (.inl (heq.trans hpre)))
      · refine .inr (.inr (.inr ⟨hfork, heq ▸ hsource, fun code hc => hcode code ?_⟩))
        rw [hjoin, hbefore, heq] at hc
        exact hc
    · by_cases hsame : (tx.getAccount address).codeHash =
          ((TransactionState.ofBlock block).getAccount address).codeHash
      -- A hash that stays is carried from the block before.
      · rcases carried.2 address with he | hb | hpre | ⟨-, hsource, hcode⟩
        · exact .inl (hsame.trans he)
        · exact .inr (.inl (mem _ (.inr (hsame ▸ hb))))
        · exact .inr (.inr (.inl (hsame.trans hpre)))
        · refine .inr (.inr (.inr ⟨hfork, hsame ▸ hsource, fun code hc => hcode code ?_⟩))
          rw [hjoin, hbefore, hsame] at hc
          exact hc
      by_cases hempty : (tx.getAccount address).codeHash = EMPTY_CODE_HASH
      · exact .inl hempty
      -- An adopted hash names code that does not start with 0xef.
      have hgood := keeps.1.adopted address (fun hm => hmem (mem _ (.inl hm))) hsame hempty
        (fun _ _ => by simp [TransactionState.ofBlock])
      rcases before source with he | hb | hsource
      · exact .inl (heq.trans he)
      · exact .inr (.inl (heq ▸ hb))
      · refine .inr (.inr (.inr ⟨hfork, heq ▸ hsource, fun code hc => hgood code ?_⟩))
        rw [hjoin] at hc
        exact hc
    -- The fresh state of a block has no pending code hash.
    · simp [TransactionState.ofBlock] at hother

/-- A call that keeps the origin and the rules carries the codes once it joins the body. -/
private theorem Carried.join {pre : State} {body body' : BodyState} {tx : TransactionState}
    (carried : Carried pre fork body.block) (keeps : Keeps fork (.ofBlock body.block) tx)
    (h : body.join tx = .ok body') : Carried pre fork body'.block := by
  obtain ⟨_, -, rfl⟩ := BodyState.join_eq_ok h
  exact carried.incorporate keeps

/-- A step that keeps the origin and the rules on a block state carries the codes. -/
private theorem Carried.onBlock {pre : State} {block block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (carried : Carried pre fork block)
    (keeps : ∀ tx, step (.ofBlock block) = .ok tx → Keeps fork (.ofBlock block) tx)
    (h : onBlock block step = .ok block') : Carried pre fork block' := by
  obtain ⟨tx, htx, rfl⟩ := onBlock_eq_ok h
  exact carried.incorporate (keeps tx htx)

/-- A system call that joins the body carries the codes. -/
private theorem Carried.systemCall {pre : State} {env : BlockEnvironment fork}
    {body body' : BodyState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (carried : Carried pre fork body.block)
    (hcall : systemCall env body.block body.created target data = .ok out)
    (hjoin : body.join out.state = .ok body') : Carried pre fork body'.block :=
  carried.join (keeps_systemCall hcall) hjoin

/-- A fold of creations of ether keeps the origin and the rules. -/
private theorem keeps_foldlM_createEther {α : Type} {f : α → Address} {g : α → U256}
    {xs : List α} {start tx : TransactionState}
    (h : xs.foldlM (fun tx x => tx.createEther fork (f x) (g x)) start = .ok tx) :
    Keeps fork start tx :=
  Base.foldlM_ok_rel (Keeps fork) Keeps.refl Keeps.trans
    (fun _ _ _ step => keeps_createEther step) h

/-- The DAO transfer carries the codes. -/
private theorem Carried.daoTransfer {pre : State} {config : ChainConfig} {number : Nat}
    {start state : BlockState} (carried : Carried pre fork start)
    (h : daoTransfer config fork number start = .ok state) : Carried pre fork state := by
  unfold Blocks.daoTransfer at h
  split at h
  · refine carried.onBlock (fun tx hdao => ?_) h
    exact Base.foldlM_ok_rel (Keeps fork) Keeps.refl Keeps.trans
      (fun _ _ _ step => keeps_moveEther step) hdao
  · cases h
    exact carried

/-- The system calls at the start of a block carry the codes. -/
private theorem Carried.startSystemCalls {pre : State} {env : BlockEnvironment fork}
    {parentHash : Hash32} {body0 body' : BodyState} (carried0 : Carried pre fork body0.block)
    (h : startSystemCalls env parentHash body0 = .ok body') : Carried pre fork body'.block := by
  obtain ⟨body, mid, hBump, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  -- The nonces of EIP-8253 change no code hash.
  have carried : Carried pre fork body.block := by
    rcases bumpBody_eq_ok hBump with rfl | ⟨tx, htx, hjoin⟩
    · exact carried0
    · exact carried0.join (bumpNonces_induction (P := Keeps fork (.ofBlock body0.block))
        (Keeps.refl _) (fun _ _ _ hp hm => hp.trans (keeps_modifyState
          (fun _ _ hf => by cases hf; rfl) hm)) htx) hjoin
  have first : Carried pre fork mid.block := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact carried.systemCall hout hjoin
    · rw [hNoFirst hd]
      exact carried
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact first.systemCall hout hjoin
  · rw [hNoSecond hp]
    exact first

/-- A transaction that enters the body carries the codes. -/
private theorem Carried.applyTransaction {pre : State} {env : BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction}
    (carried : Carried pre fork before.block)
    (h : applyTransaction env index before tx = .ok after) : Carried pre fork after.block := by
  obtain ⟨included, out, hincluded, hout, -, -, hjoin⟩ := applyTransaction_eq_ok h
  exact Carried.join (body := before.body.beginIndex (index + 1)) carried
    (keeps_processTransaction (Transactions.checkInclusion_fork_le hincluded) hout) hjoin

/-- Take a change that adds reads and keeps the block, the written codes and the written accounts.

It keeps the origin and the rules. -/
private theorem keeps_of_reads {tx tx' : TransactionState} (hr : tx.ReadsLe tx')
    (hp : tx'.parent = tx.parent) (hw : tx'.codeWrites = tx.codeWrites)
    (ha : tx'.accountWrites = tx.accountWrites) (hpc : tx'.pendingCode = tx.pendingCode) :
    Keeps fork tx tx' := by
  have hacc : ∀ x, tx'.getAccount x = tx.getAccount x := fun x => by
    simp only [TransactionState.getAccount, TransactionState.getAccountOptional, ha, hp]
  refine ⟨⟨hr, hp, fun _ h => hw ▸ h, fun x => .inr (.inr (.inl (by rw [hacc]))),
    .of_same fun x => by rw [hacc], .of_sub fun _ _ h => hpc ▸ h, .of_sub fun _ _ h => hpc ▸ h⟩,
    .of_codeWrites hw⟩

/-- Each step of a frame transaction keeps the origin of the code hashes of its block.

It also keeps the rules of its codes. -/
private theorem frameSteps_keeps (block : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    Transactions.FrameSteps fork blockEnv env gasPrice precompiles
      (Keeps fork (TransactionState.ofBlock block)) where
  read _ valid := valid.trans
    ⟨.of_readsMore (TransactionState.ReadsMore.recordAccountRead _ _), .of_codeWrites rfl⟩
  clearTransient valid :=
    valid.trans (keeps_of_reads ⟨fun _ h => h, fun _ _ h => h⟩ rfl rfl rfl rfl)
  withReads valid hprep := valid.trans (keeps_of_reads (by
    have hr := Transactions.readsLe_prepareFirstFrame_error hprep
    exact ⟨hr.accountReads, hr.storageReads⟩) rfl rfl rfl rfl)
  claim valid h := by
    -- A claim only reads.
    obtain ⟨hw, -, -⟩ := Transactions.proveClaim_sameWrites h
    exact valid.trans ⟨.of_readsMore (Transactions.proveClaim_readsMore h),
      .of_codeWrites hw.codeWrites⟩
  approve _ valid h := valid.trans (rel_of_approved (P := Keeps fork) Keeps.refl Keeps.trans
    (fun h => ⟨.incrementNonce h, .of_codeWrites (codeWrites_modifyState h)⟩)
    (fun h => ⟨.setAccountBalance h, .of_codeWrites (codeWrites_modifyState h)⟩)
    (fun h => ⟨.setStorage h, .of_codeWrites (codeWrites_setStorage h)⟩) h)
  call valid hprep hrun := by
    -- The first frame only records reads.
    have kfirst : Keeps fork _ _ := Transactions.framePrepare_rel (R := Keeps fork) Keeps.refl
      Keeps.trans (fun _ _ =>
        ⟨.of_readsMore (TransactionState.ReadsMore.recordAccountRead _ _), .of_codeWrites rfl⟩)
      hprep
    exact (valid.trans kfirst).trans ⟨keepsCodeOrigin_processMessage hrun,
      (keepsCodeRules_processMessage hrun).mono fun _ => .inl⟩
  writePending _ _ _ _ valid := valid.trans (keeps_writePendingCode _)
  restore vrun vpoint hr := vpoint.trans
    ⟨.restoreTxState hr (vrun.1.parent.trans vpoint.1.parent.symm), .of_codeWrites rfl⟩

/-- A frame transaction that enters the body carries the codes. -/
private theorem Carried.applyFrameTransaction {pre : State} {env : BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    (carried : Carried pre fork before.block)
    (h : Blocks.applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    Carried pre fork after.block := by
  obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  -- The checks only add reads.
  have hrm := Transactions.checkFrameInclusion_readsMore hcheck
  have kin : Keeps fork (TransactionState.ofBlock before.block) included.state :=
    ⟨.of_readsMore hrm, .of_codeWrites (by rw [hrm.rest]; rfl)⟩
  exact Carried.join (body := before.body.beginIndex (index + 1)) carried
    ((frameSteps_keeps before.block).processFrameTransaction
      (fun valid h => valid.trans (keeps_createEther h))
      (fun valid h => valid.trans (keeps_deleteMarkedAccounts h)) hout kin) hjoin

/-- The transactions of a block carry the codes. -/
private theorem Carried.applyTransactions {pre : State} {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (carried : Carried pre fork body.block)
    (h : applyTransactions env body transactions = .ok output) :
    Carried pre fork output.block :=
  applyTransactions_invariant (fun b : BodyOutput fork => Carried pre fork b.block)
    (fun _ fit h => by
      rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨_, rfl, -, h⟩
      · exact fit.applyTransaction h
      · exact fit.applyFrameTransaction h) carried h

/-- The requests of a block carry the codes. -/
private theorem Carried.blockRequests {pre : State} {depositContract : Address}
    {env : BlockEnvironment fork} {body : BodyState} {logs : List Log}
    {result : BodyState × List ByteArray} (carried : Carried pre fork body.block)
    (h : blockRequests depositContract env body logs = .ok result) :
    Carried pre fork result.1.block := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, read, -, hread, rfl⟩ := hPectra hp
    exact Base.foldlM_ok_invariant
      (fun st : BodyState × List ByteArray => Carried pre fork st.1.block)
      (fun _ _ _ fit hstep => by
        obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
        exact fit.systemCall (checkedSystemCall_ok hout).2.1 hjoin)
      (b' := read) carried hread
  · rw [hNoPectra hp]
    exact carried

/-- The rewards keep the origin and the rules. -/
private theorem keeps_payRewards {tx tx' : TransactionState} {coinbase : Address}
    {number : Nat} {ommers : List (Address × Nat)}
    (h : payRewards fork tx coinbase number ommers = .ok tx') : Keeps fork tx tx' := by
  unfold payRewards at h
  split at h
  · cases h
    exact .refl _
  · obtain ⟨mid, hmid, h⟩ := Base.bind_ok_iff.mp h
    exact (keeps_createEther hmid).trans (keeps_foldlM_createEther h)

/-- The body of a block carries the codes.

Its other steps change balances, nonces and accounts, and write no code. -/
private theorem Carried.applyBody {pre : State} {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork}
    (carried : Carried pre fork start)
    (h : applyBody config env block start = .ok output) : Carried pre fork output.block := by
  obtain ⟨_, body, txs, withdrawn, requested, hdao, hsys, htxs, hWithdrawn, hStays, hreq, hrew,
    -⟩ := applyBody_eq_ok h
  have afterTxs : Carried pre fork txs.block :=
    ((carried.daoTransfer hdao).startSystemCalls (body0 := .init _) hsys).applyTransactions
      htxs
  have afterWithdrawn : Carried pre fork withdrawn.block := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨_, htx, hj⟩ := hWithdrawn hShapella
      exact Carried.join (body := txs.body.beginIndex _) afterTxs
        (keeps_foldlM_createEther htx) hj
    · rw [hStays hShapella]
      exact afterTxs
  exact (afterWithdrawn.blockRequests (result := (requested, _)) hreq).onBlock
    (fun _ hp => keeps_payRewards hp) hrew

/-! ## The block -/

/-- Each code that a block changes meets the rules of its fork.

From Pectra, it may also be a delegation indicator.

From Hegotá, SETCODEFROM may give an account the code hash of an account before the block.

That hash is not that of the empty code, and its code does not start with 0xef, by EIP-8298.

An account changes its code when it is new, or when its code hash differs from the one before. -/
theorem stateTransition_codeRules {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction}
    {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post) {address : Address} {account : Account}
    (hpost : post.getAccountOptional address = some account)
    (changed : ∀ before, chain.state.getAccountOptional address = some before →
      before.codeHash ≠ account.codeHash)
    {code : ByteArray} (hcode : post.getCode account.codeHash = .ok code) :
    TxCodeRules fork code ∨
      .hegota ≤ fork ∧ account.codeHash ≠ EMPTY_CODE_HASH ∧ code[0]? ≠ some 0xef ∧
        ∃ source before, chain.state.getAccountOptional source = some before ∧
          before.codeHash = account.codeHash := by
  obtain ⟨-, -, _, output, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  have carried := (carried_start chain.state).applyBody hbody
  rw [State.BlockState.getAccountOptional_applyChanges] at hpost
  rw [State.BlockState.getCode_applyChanges] at hcode
  have hacc : (TransactionState.ofBlock output.block).getAccount address = account := by
    simp [TransactionState.getAccount, hpost]
  -- The empty code meets the rules: it has no byte.
  have empty : account.codeHash = EMPTY_CODE_HASH → TxCodeRules fork code := by
    intro he
    simp only [TransactionState.getCode, he, ↓reduceIte, Except.ok.injEq] at hcode
    subst hcode
    exact .inl ⟨fun _ _ => by simp, fun _ => by simp⟩
  -- A code that the block wrote meets the rules, and is read first.
  have written : account.codeHash ∈ output.block.codeWrites → TxCodeRules fork code := by
    intro hw
    by_cases he : account.codeHash = EMPTY_CODE_HASH
    · exact empty he
    obtain ⟨written, hwritten⟩ := Option.isSome_iff_exists.mp
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hw)
    simp only [TransactionState.getCode, he, ↓reduceIte, TransactionState.ofBlock,
      Std.ExtTreeMap.getElem?_empty, hwritten, Except.ok.injEq] at hcode
    subst hcode
    exact carried.1 _ _ hwritten
  rcases carried.2 address with he | hw | hpre | ⟨hfork, ⟨source, hsource⟩, hgood⟩ <;>
    rw [hacc] at *
  · exact .inl (empty he)
  · exact .inl (written hw)
  · -- The code hash before the block is excluded, so the account is new with no code.
    cases hbefore : chain.state.getAccountOptional address with
    | none =>
      rw [hbefore] at hpre
      exact .inl (empty hpre)
    | some before =>
      rw [hbefore] at hpre
      exact absurd hpre.symm (changed before hbefore)
  · by_cases he : account.codeHash = EMPTY_CODE_HASH
    · exact .inl (empty he)
    -- An adopted hash is that of an account before the block, so that account exists.
    cases hbefore : chain.state.getAccountOptional source with
    | none =>
      rw [hbefore] at hsource
      exact absurd hsource he
    | some before =>
      rw [hbefore] at hsource
      exact .inr ⟨hfork, he, hgood code hcode, source, before, hbefore, hsource.symm⟩

end EthLib.Execution.Blocks
