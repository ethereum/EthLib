module

public import EthLib.Execution.Proofs.Evm.Call.CreatesPlain
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCodeFreshSlots
public import EthLib.Execution.Proofs.Evm.Call.StorageAway

/-!
# Proofs: the refund counter of a message pays back the slots that it clears

A message that succeeds gains at least the refund of each slot that it leaves cleared.

From Hegotá, the count leaves out the slots of a sender of a frame transaction that no write fills.

So a message that starts with no cleared slot ends with a counter of at least zero.

Source: [EIP-2200][eip2200], the refunds of net gas metering.

[eip2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (MAX_NONCE TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The refund of a write -/

-- From Istanbul, a write that fills a cleared slot again takes back the refund of the clear.
--
-- So the refund counter of one frame can be negative.
--
-- EIP-3529 and EIP-8038 change the value of that refund, not the rule.

/-- The refund of a write that puts back the original word is never negative.

The price of a write that leaves a slot as it is stays below the price to set or reset a slot. -/
theorem sstoreReadCost_le (fork : Fork) :
    sstoreReadCost fork ≤ STORAGE_SET ∧ sstoreReadCost fork ≤ sstoreResetCost fork := by
  cases fork <;> decide

/-- The refund of a write covers the change in the refund of the slots that it clears.

It gains the refund of a clear when it clears a slot whose word before the transaction was not 0.

It loses it at most when it fills such a slot again. -/
theorem clear_le_sstoreRefund (original current new : U256) :
    (storageClearRefund fork : Int) *
        ((if original ≠ 0 ∧ current ≠ 0 ∧ new = 0 then 1 else 0) -
          (if original ≠ 0 ∧ current = 0 ∧ new ≠ 0 then 1 else 0)) ≤
      sstoreRefund fork original current new := by
  obtain ⟨hset, hreset⟩ := sstoreReadCost_le fork
  have hclear : (0 : Int) ≤ storageClearRefund fork := Int.natCast_nonneg _
  rw [sstoreRefund_eq]
  by_cases ho : original = 0 <;> by_cases hc : current = 0 <;> by_cases hn : new = 0 <;>
    by_cases hcn : current = new <;> by_cases hon : original = new <;>
    simp only [ho, hc, hn, hcn, hon, ne_eq, not_true_eq_false, not_false_eq_true, and_true,
      and_false, ↓reduceIte] at * <;>
    split_ifs <;> omega

/-! ## The refund that a frame holds beyond its cleared slots -/

/-- The refund of each slot that the state leaves cleared, at an account with a nonce or code. -/
def clearedRefund (fork : Fork) (state : TransactionState) : Int :=
  storageClearRefund fork * (nonceOrCodeClearedSlots state).card

/-- The refund counter of a frame beyond the refund of the slots that its state leaves cleared. -/
def clearedSurplus (evm : Evm fork Meter) : Int :=
  evm.substate.refundCounter - clearedRefund fork evm.state

/-- The second frame holds at least the surplus of the first over all its cleared slots.

That is asked only of a first frame whose account has a nonce or code.

The second frame then keeps a nonce or code at its account. -/
def RefundKept (a b : Evm fork Meter) : Prop :=
  HasNonceOrCode a.state a.message.currentTarget →
    HasNonceOrCode b.state b.message.currentTarget ∧ clearedSurplus a ≤ clearedSurplus b

omit [GasMeter Meter] in
/-- A step that keeps each nonce or code keeps the refund, when its surplus does not drop. -/
theorem RefundKept.of_keepsPlain {a b : Evm fork Meter} (hk : KeepsPlain a b)
    (hs : HasNonceOrCode a.state a.message.currentTarget → clearedSurplus a ≤ clearedSurplus b) :
    RefundKept a b :=
  fun hc => ⟨by rw [hk.1.2.1]; exact hk.1.1.1.2 _ hc, hs hc⟩

omit [GasMeter Meter] in
/-- A step that keeps each nonce or code, the refund counter and the cleared slots keeps the refund.
-/
theorem RefundKept.of_eq {a b : Evm fork Meter} (hk : KeepsPlain a b)
    (hr : b.substate.refundCounter = a.substate.refundCounter)
    (hs : nonceOrCodeClearedSlots b.state = nonceOrCodeClearedSlots a.state) : RefundKept a b :=
  .of_keepsPlain hk fun _ => by
    unfold clearedSurplus clearedRefund
    rw [hr, hs]

/-- The record of an indicator counts the same cleared slots. -/
private theorem nonceOrCodeClearedSlots_selfDelegateState (state : TransactionState)
    (authority delegate : Address) :
    nonceOrCodeClearedSlots (selfDelegateState state authority delegate) =
      nonceOrCodeClearedSlots state :=
  nonceOrCodeSlots_congr slotsOf_clearedSlots
    (fun _ => HasNonceOrCode.congr (getAccount_selfDelegateState _ _ _ _)) fun _ _ _ => by
    obtain ⟨_, e⟩ := selfDelegateState_eq state authority delegate
    rw [e]
    exact ⟨rfl, rfl⟩

/-- The rules of a frame keep the refund. -/
theorem frameStepRules_refundKept :
    FrameStepRules fork (RefundKept (fork := fork) (Meter := Meter)) where
  trans hab hbc hc :=
    have ⟨hb, h1⟩ := hab hc
    have ⟨hc', h2⟩ := hbc hb
    ⟨hc', h1.trans h2⟩
  static h := .of_eq (stepRules_keepsPlain.static h) h.refund
    (nonceOrCodeSlots_of_readsMore slotsOf_clearedSlots h.tracker)
  sstore evm key value state h hr :=
    .of_keepsPlain (stepRules_keepsPlain.sstore evm key value state h hr)
    fun hc => by
      -- The cleared slots change at the written slot only, as the refund of the write covers.
      have hcard := card_nonceOrCodeSlots_setStorage slotsOf_clearedSlots hc h
      have hcl := TransactionState.card_clearedSlots_setStorage h
      have hge := clear_le_sstoreRefund (fork := fork)
        (evm.state.getStorageOriginal evm.message.currentTarget key)
        (evm.state.getStorage evm.message.currentTarget key) value
      unfold clearedSurplus clearedRefund nonceOrCodeClearedSlots
      dsimp only [advance]
      generalize (if evm.state.getStorageOriginal evm.message.currentTarget key ≠ 0 ∧
        evm.state.getStorage evm.message.currentTarget key ≠ 0 ∧ value = 0 then (1 : Int)
          else 0) = i at hcl hge
      generalize (if evm.state.getStorageOriginal evm.message.currentTarget key ≠ 0 ∧
        evm.state.getStorage evm.message.currentTarget key = 0 ∧ value ≠ 0 then (1 : Int)
          else 0) = j at hcl hge
      have hdiff : ((nonceOrCodeSlots TransactionState.clearedSlots state).card : Int) -
          (nonceOrCodeSlots TransactionState.clearedSlots evm.state).card = i - j := by omega
      rw [← hdiff, Int.mul_sub] at hge
      omega
  tstore evm key value := .of_eq (stepRules_keepsPlain.tstore evm key value) rfl
    (nonceOrCodeSlots_setTransientStorage slotsOf_clearedSlots evm.state
      evm.message.currentTarget key value)
  vouch evm key value := .of_eq (stepRules_keepsPlain.vouch evm key value) rfl
    (nonceOrCodeSlots_setVouchStorage slotsOf_clearedSlots evm.state
      evm.message.currentTarget key value)
  log log hs hsub hm hc := .of_eq (stepRules_keepsPlain.log log hs hsub hm hc)
    (by rw [hsub]) (by rw [hs])
  incrementNonce evm state hn h :=
    .of_keepsPlain (stepRules_keepsPlain.incrementNonce evm state hn h) fun hc => by
      unfold clearedSurplus clearedRefund nonceOrCodeClearedSlots
      rw [nonceOrCodeSlots_incrementNonce slotsOf_clearedSlots hc hn h]
  selfDelegate hf evm delegate code hc hd hz :=
    -- A pending indicator changes no account, slot or refund.
    .of_eq (stepRules_keepsPlain.selfDelegate hf evm delegate code hc hd hz) rfl
      (nonceOrCodeClearedSlots_selfDelegateState _ _ _)

/-- The end of a successful SELFDESTRUCT keeps the refund: it adds a refund and clears no slot. -/
theorem refundKept_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    RefundKept evm after := by
  refine .of_keepsPlain (stepRules_keepsPlain.selfdestruct beneficiary refund h) fun _ => ?_
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  unfold clearedSurplus clearedRefund nonceOrCodeClearedSlots
  rw [nonceOrCodeSlots_selfdestructTransfer slotsOf_clearedSlots run.stateOk]
  dsimp only
  omega

/-! ## The cleared slots that no write fills again -/

open Classical in
/-- The cleared slots at the sender of a frame transaction that no write can fill again.

They count from Hegotá, while the sender is a plain account.

No frame runs code at a plain account, so no write of storage reaches these slots. -/
noncomputable def stuckSlots (fork : Fork) (txEnv : TransactionEnvironment fork)
    (state : TransactionState) : Finset (Address × Bytes32) :=
  -- An approval with payment raises the nonce of the sender, by EIP-8141.
  --
  -- Before it, the sender may have nonce 0, no code, and slots not zero before the transaction.
  --
  -- A move of no value to that empty account deletes it with its storage, by EIP-161.
  --
  -- Those slots are then cleared with no refund, and the approval starts to count them.
  --
  -- The sender is plain after it, and code runs only at an account with code or created.
  --
  -- A plain account stays plain and keeps its storage, so the slots stay cleared to the end.
  match txEnv.frame with
  | some view =>
    if .hegota ≤ fork ∧ PlainAccount view.env.tx.sender state then
      (nonceOrCodeClearedSlots state).filter (·.1 = view.env.tx.sender)
    else ∅
  | none => ∅

/-- The refund of the cleared slots that a write can still fill. -/
noncomputable def fillableRefund (fork : Fork) (txEnv : TransactionEnvironment fork)
    (state : TransactionState) : Int :=
  clearedRefund fork state -
    (storageClearRefund fork) * (stuckSlots fork txEnv state).card

/-- A message of no frame transaction has no stuck slot. -/
theorem stuckSlots_of_none {txEnv : TransactionEnvironment fork} (plain : txEnv.frame = none)
    (state : TransactionState) : stuckSlots fork txEnv state = ∅ := by
  unfold stuckSlots
  rw [plain]

/-- Before Hegotá, no slot is stuck. -/
theorem stuckSlots_of_lt_hegota (hfork : fork < .hegota) (txEnv : TransactionEnvironment fork)
    (state : TransactionState) : stuckSlots fork txEnv state = ∅ := by
  unfold stuckSlots
  split
  · exact ite_eq_right_of_eq_false _ _
      (eq_false fun (h : _ ∧ _) => absurd h.1 (Nat.not_le.mpr hfork))
  · rfl

/-- The stuck slots are cleared slots. -/
theorem stuckSlots_subset (txEnv : TransactionEnvironment fork) (state : TransactionState) :
    stuckSlots fork txEnv state ⊆ nonceOrCodeClearedSlots state := by
  unfold stuckSlots
  split
  · split
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _
  · exact Finset.empty_subset _

/-- The refund of the cleared slots that a write can still fill is never negative. -/
theorem fillableRefund_nonneg (txEnv : TransactionEnvironment fork) (state : TransactionState) :
    0 ≤ fillableRefund fork txEnv state := by
  have hcard := Finset.card_le_card (stuckSlots_subset txEnv state)
  unfold fillableRefund clearedRefund
  rw [← Int.mul_sub]
  exact Int.mul_nonneg (Int.natCast_nonneg _) (by omega)

/-- Before Hegotá, a write can fill every cleared slot again. -/
theorem fillableRefund_of_lt_hegota (hfork : fork < .hegota) (txEnv : TransactionEnvironment fork)
    (state : TransactionState) : fillableRefund fork txEnv state = clearedRefund fork state := by
  unfold fillableRefund
  rw [stuckSlots_of_lt_hegota hfork]
  simp

/-- A state with no cleared slot holds no refund that a write can fill. -/
theorem fillableRefund_eq_zero {txEnv : TransactionEnvironment fork} {state : TransactionState}
    (h : nonceOrCodeClearedSlots state = ∅) : fillableRefund fork txEnv state = 0 := by
  have hs := stuckSlots_subset txEnv state
  rw [h, Finset.subset_empty] at hs
  unfold fillableRefund clearedRefund
  rw [h, hs]
  simp

/-- An account that is plain is not the account of a frame that runs code. -/
theorem PlainAccount.ne_of_codeOrCreated {address target : Address} {tx : TransactionState}
    (plain : PlainAccount address tx) (h : CodeOrCreated tx target) : target ≠ address := by
  rintro rfl
  rcases h with h | h
  · exact h plain.2.2
  · exact plain.2.1 h

/-- A plain account keeps its storage across a change that creates only fresh accounts.

The change must keep that storage, or wipe it only from an empty account. -/
theorem PlainAccount.keeps {allowed : Address → Prop} {address : Address}
    {tx tx' : TransactionState} (plain : PlainAccount address tx)
    (hf : CreatesFresh allowed tx tx') (hallowed : ¬allowed address)
    (hk : TransactionState.KeptOrWipedEmpty address tx tx') :
    PlainAccount address tx' ∧ tx'.getStorage address = tx.getStorage address := by
  refine ⟨plain.of_createsFresh hf hallowed, ?_⟩
  rcases hk.1 with hs | ⟨-, he⟩
  · exact hs
  · -- An empty account has nonce 0, and a plain one does not.
    have one := plain.1
    rw [he.1] at one
    exact absurd one (by decide)

/-- A later state keeps the stuck slots, when it keeps the sender plain with the same storage. -/
theorem stuckSlots_subset_of {txEnv : TransactionEnvironment fork} {tx tx' : TransactionState}
    (h : ∀ view, txEnv.frame = some view → .hegota ≤ fork →
      PlainAccount view.env.tx.sender tx → PlainAccount view.env.tx.sender tx' ∧
        tx'.getStorage view.env.tx.sender = tx.getStorage view.env.tx.sender ∧
        tx'.blockState = tx.blockState) :
    stuckSlots fork txEnv tx ⊆ stuckSlots fork txEnv tx' := by
  unfold stuckSlots
  split
  · rename_i view hv
    by_cases hc : .hegota ≤ fork ∧ PlainAccount view.env.tx.sender tx
    · obtain ⟨plain', hs, hparent⟩ := h view hv hc.1 hc.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, plain'⟩)]
      intro ⟨address, key⟩ hmem
      rw [Finset.mem_filter] at hmem ⊢
      obtain ⟨hmem, heq⟩ := hmem
      dsimp only at heq
      subst heq
      refine ⟨?_, rfl⟩
      unfold nonceOrCodeClearedSlots at hmem ⊢
      rw [mem_nonceOrCodeSlots slotsOf_clearedSlots] at hmem ⊢
      obtain ⟨-, horig, hzero⟩ := hmem
      -- The account is not created in either state, so its words before the transaction agree.
      have horig' : tx'.getStorageOriginal view.env.tx.sender key =
          tx.getStorageOriginal view.env.tx.sender key := by
        simp only [TransactionState.getStorageOriginal, hc.2.2.1, plain'.2.1, ite_false,
          hparent]
      refine ⟨.inl plain'.1, ?_⟩
      rw [horig', hs]
      exact ⟨horig, hzero⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact Finset.empty_subset _
  · exact Finset.empty_subset _

/-- A change that creates only fresh accounts keeps the stuck slots.

It must keep the storage of a plain sender, or wipe it only from an empty account. -/
theorem stuckSlots_subset_of_createsFresh {txEnv : TransactionEnvironment fork}
    {allowed : Address → Prop} {tx tx' : TransactionState} (hf : CreatesFresh allowed tx tx')
    (h : ∀ view, txEnv.frame = some view → .hegota ≤ fork →
      PlainAccount view.env.tx.sender tx → ¬allowed view.env.tx.sender ∧
        TransactionState.KeptOrWipedEmpty view.env.tx.sender tx tx') :
    stuckSlots fork txEnv tx ⊆ stuckSlots fork txEnv tx' :=
  stuckSlots_subset_of fun view hv hfork plain =>
    have ⟨hallowed, hk⟩ := h view hv hfork plain
    have ⟨plain', hs⟩ := plain.keeps hf hallowed hk
    ⟨plain', hs, hf.blockState⟩

/-- A state holds no more fillable refund than another, under two conditions.

Each of its cleared slots is cleared in the other state, or stuck.

It keeps each stuck slot of the other state. -/
theorem fillableRefund_le {txEnv : TransactionEnvironment fork} {tx tx' : TransactionState}
    (hc : nonceOrCodeClearedSlots tx' ⊆ nonceOrCodeClearedSlots tx ∪ stuckSlots fork txEnv tx')
    (hs : stuckSlots fork txEnv tx ⊆ stuckSlots fork txEnv tx') :
    fillableRefund fork txEnv tx' ≤ fillableRefund fork txEnv tx := by
  -- The fillable slots of the second state are fillable in the first.
  have hsub : nonceOrCodeClearedSlots tx' \ stuckSlots fork txEnv tx' ⊆
      nonceOrCodeClearedSlots tx \ stuckSlots fork txEnv tx := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨(Finset.mem_union.mp (hc hx.1)).resolve_right hx.2, fun h => hx.2 (hs h)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (stuckSlots_subset _ _),
    Finset.card_sdiff_of_subset (stuckSlots_subset _ _)] at hcard
  have h1 := Finset.card_le_card (stuckSlots_subset txEnv tx)
  have h2 := Finset.card_le_card (stuckSlots_subset txEnv tx')
  unfold fillableRefund clearedRefund
  rw [← Int.mul_sub, ← Int.mul_sub]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

/-- A rollback to a snapshot of the same block keeps the stuck slots of the snapshot.

Each account created since the snapshot must have had no nonce or code there. -/
theorem stuckSlots_restoreTxState {txEnv : TransactionEnvironment fork}
    {tx snapshot : TransactionState} (hparent : tx.blockState = snapshot.blockState)
    (hnew : ∀ address, address ∈ tx.createdAccounts → address ∉ snapshot.createdAccounts →
      ¬HasNonceOrCode snapshot address) :
    stuckSlots fork txEnv snapshot ⊆ stuckSlots fork txEnv (tx.restoreTxState snapshot) :=
  stuckSlots_subset_of fun view _ _ plain => by
    -- The rollback gives back the account and the storage of the snapshot.
    have hacc : (tx.restoreTxState snapshot).getAccount view.env.tx.sender =
        snapshot.getAccount view.env.tx.sender := by
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_restoreTxState hparent]
    -- A plain account has a nonce, so no creation since the snapshot is at it.
    have hcreated : view.env.tx.sender ∉ tx.createdAccounts := fun hx =>
      hnew _ hx plain.2.1 (.inl plain.1)
    refine ⟨⟨hacc ▸ plain.1, hcreated, hacc ▸ plain.2.2⟩,
      funext fun key => TransactionState.getStorage_restoreTxState hparent _ key, hparent⟩

/-! ## APPROVE -/

/-- The rise of a nonce counts no new cleared slot at another account. -/
theorem mem_nonceOrCodeClearedSlots_of_incrementNonce {tx tx' : TransactionState}
    {address other : Address} {key : Bytes32} (h : tx.incrementNonce fork address = .ok tx')
    (ho : other ≠ address) (hmem : (other, key) ∈ nonceOrCodeClearedSlots tx') :
    (other, key) ∈ nonceOrCodeClearedSlots tx := by
  unfold nonceOrCodeClearedSlots at hmem ⊢
  rw [mem_nonceOrCodeSlots slotsOf_clearedSlots] at hmem ⊢
  obtain ⟨hc, horig, hzero⟩ := hmem
  rw [TransactionState.getStorageOriginal_modifyState h] at horig
  -- The other account and its words stay as they were.
  have hacc : tx'.getAccount other = tx.getAccount other := by
    simp only [TransactionState.getAccount,
      (TransactionState.getAccount_incrementNonce h).2 other ho]
  rw [HasNonceOrCode.congr hacc] at hc
  rw [TransactionState.getStorage_modifyState h] at hzero
  simp only [ho, false_and, ↓reduceIte] at hzero
  exact ⟨hc, horig, hzero⟩

/-- APPROVE counts no new cleared slot, other than a stuck slot of the sender.

The fork is Hegotá or later: before it, APPROVE is no instruction and no slot is stuck. -/
theorem nonceOrCodeClearedSlots_approveStep_subset (hfork : .hegota ≤ fork)
    {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    nonceOrCodeClearedSlots after.state ⊆
      nonceOrCodeClearedSlots evm.state ∪ stuckSlots fork evm.message.txEnv after.state := by
  rcases (approveStep_writes_view h).2 with ⟨hs, -⟩ | ⟨view, -, pool, scope, pool', hv, -, -, happ⟩
  · rw [hs]
    exact Finset.subset_union_left
  rcases attemptApproval_approved happ with hs | ⟨mid, target, value, hc, hb, -, below⟩
  · rw [hs]
    exact Finset.subset_union_left
  -- The new balance keeps every nonce and code, so it counts the same slots.
  have hbal : nonceOrCodeClearedSlots after.state = nonceOrCodeClearedSlots mid :=
    nonceOrCodeSlots_modifyState slotsOf_clearedSlots hb fun _ hf => by
      cases hf
      exact ⟨rfl, rfl⟩
  -- The nonce of the sender rises.
  by_cases hnc : HasNonceOrCode evm.state view.env.tx.sender
  · rw [hbal, show nonceOrCodeClearedSlots mid = nonceOrCodeClearedSlots evm.state from
      nonceOrCodeSlots_incrementNonce slotsOf_clearedSlots hnc (UInt64.ne_of_lt below) hc]
    exact Finset.subset_union_left
  intro ⟨other, key⟩ hmem
  rw [Finset.mem_union]
  by_cases ho : other = view.env.tx.sender
  · -- A cleared slot of the sender is stuck: the sender is plain now.
    right
    have hmem' := hmem
    unfold nonceOrCodeClearedSlots at hmem'
    rw [mem_nonceOrCodeSlots slotsOf_clearedSlots] at hmem'
    obtain ⟨hnc', horig, -⟩ := hmem'
    rw [ho] at hnc' horig
    have hcreated : view.env.tx.sender ∉ after.state.createdAccounts := fun hx =>
      horig (by simp [TransactionState.getStorageOriginal, hx])
    have hcode : (after.state.getAccount view.env.tx.sender).codeHash =
        State.EMPTY_CODE_HASH :=
      (createsFresh_approveStep h).code _ hcreated (not_hasNonceOrCode_iff.mp hnc).2
    have plain : PlainAccount view.env.tx.sender after.state :=
      ⟨hnc'.resolve_right fun h => h hcode, hcreated, hcode⟩
    unfold stuckSlots
    rw [hv]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hfork, plain⟩), Finset.mem_filter]
    exact ⟨hmem, ho⟩
  · left
    rw [hbal] at hmem
    exact mem_nonceOrCodeClearedSlots_of_incrementNonce hc ho hmem

/-- APPROVE leaves no more refund that a write can fill.

The frame must run at an account that holds code or was created. -/
theorem fillableRefund_approveStep (hfork : .hegota ≤ fork) {evm after : Evm fork Meter}
    (home : CodeOrCreated evm.state evm.message.currentTarget)
    (h : approveStep evm = .ok after) :
    fillableRefund fork evm.message.txEnv after.state ≤
      fillableRefund fork evm.message.txEnv evm.state := by
  refine fillableRefund_le (nonceOrCodeClearedSlots_approveStep_subset hfork h)
    (stuckSlots_subset_of_createsFresh (createsFresh_approveStep h)
      fun _ _ _ plain => ⟨id, ?_⟩)
  -- The frame does not run at the plain sender.
  exact keptOrWipedEmpty_approveStep h (plain.ne_of_codeOrCreated home)

/-! ## The surplus of a frame -/

/-- The refund counter of a frame beyond the refund of the cleared slots that a write can fill. -/
noncomputable def refundSurplus (evm : Evm fork Meter) : Int :=
  evm.substate.refundCounter - fillableRefund fork evm.message.txEnv evm.state

omit [GasMeter Meter] in
/-- A frame holds at least the surplus of another, when it keeps the message and the stuck slots.

It must hold at least the surplus of the other over all its cleared slots. -/
theorem refundSurplus_le {a b : Evm fork Meter} (hm : b.message = a.message)
    (hk : clearedSurplus a ≤ clearedSurplus b)
    (hs : stuckSlots fork a.message.txEnv a.state ⊆ stuckSlots fork a.message.txEnv b.state) :
    refundSurplus a ≤ refundSurplus b := by
  have hcard := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Finset.card_le_card hs))
    (Int.natCast_nonneg (storageClearRefund fork))
  unfold refundSurplus fillableRefund
  unfold clearedSurplus at hk
  rw [hm]
  omega

/-! ## Messages -/

/-- A message from `state` and `substate` that ends with the frame `ended` pays for its clears.

The clears counted are those that a write can fill, in the transaction `txEnv`.

When it succeeds, its counter rose by at least their refund.

When it fails, its state has the cleared slots of `state`, and keeps each stuck slot of it. -/
def RefundEnds (txEnv : TransactionEnvironment fork) (state : TransactionState)
    (substate : Substate) (ended : Evm fork Meter) : Prop :=
  (ended.error = none →
    fillableRefund fork txEnv ended.state - fillableRefund fork txEnv state ≤
      ended.substate.refundCounter - substate.refundCounter) ∧
  (ended.error ≠ none → nonceOrCodeClearedSlots ended.state = nonceOrCodeClearedSlots state ∧
    stuckSlots fork txEnv state ⊆ stuckSlots fork txEnv ended.state)

/-- A caller that takes in a message keeps its surplus, when the message pays for its clears. -/
theorem refundSurplus_incorporateChild {caller child : Evm fork Meter}
    (hr : RefundEnds caller.message.txEnv caller.state caller.substate.child child) :
    refundSurplus caller ≤ refundSurplus (incorporateChild fork caller child) := by
  unfold refundSurplus
  rw [message_incorporateChild, state_incorporateChild]
  unfold incorporateChild
  split
  · -- A child that succeeds adds its counter, which started at zero.
    rename_i hok
    have := hr.1 (Option.isNone_iff_eq_none.mp hok)
    dsimp only [Substate.child, Substate.empty] at this ⊢
    omega
  · -- A child that fails adds no refund, and leaves no more fillable refund.
    rename_i hfail
    obtain ⟨hslots, hstuck⟩ := hr.2 fun he => hfail (Option.isNone_iff_eq_none.mpr he)
    have := fillableRefund_le ((Finset.subset_of_eq hslots).trans Finset.subset_union_left) hstuck
    dsimp only
    omega

/-- The parts of a call that the caller takes in.

It keeps each nonce or code, the block, its message and the created accounts.

From Hegotá, it creates only fresh accounts, and it pays for its clears. -/
abbrev ChildCallRefund (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  KeepsNonceOrCodeCall message state substate meter ended ∧ CreatesPlain state ended.state ∧
    (.hegota ≤ fork → CreatesFresh (fun _ => False) state ended.state) ∧
    RefundEnds message.txEnv state substate ended

/-- The parts of a creation that the caller takes in.

It keeps each nonce or code, the block and the created accounts.

From Hegotá, it creates only fresh accounts and its own address, and it pays for its clears. -/
abbrev ChildCreateRefund (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  (KeepsNonceOrCodeCreate message state substate meter ended ∧
      CreatesPlain state ended.state) ∧
    (.hegota ≤ fork → CreatesFresh (· = message.currentTarget) state ended.state) ∧
    RefundEnds message.txEnv state substate ended

/-- What a call ends with, when its code runs only at an account with a nonce or code.

From Hegotá, its code must also run only at an account that holds code or was created. -/
def CallRefund (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  (message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget) →
    (.hegota ≤ fork → message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
      ChildCallRefund message state substate meter ended

/-- What a creation ends with, at an address with no nonce or code. -/
def CreateRefund (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  ¬HasNonceOrCode state message.currentTarget → ChildCreateRefund message state substate meter ended

/-- A related frame keeps each nonce or code, and holds at least the surplus of the earlier one. -/
abbrev RefundFrame (a b : Evm fork Meter) : Prop :=
  KeepsPlain a b ∧
    -- From Hegotá, it creates only fresh accounts.
    --
    -- That is asked when the earlier frame runs code only at an account with code or created.
    (.hegota ≤ fork → CodeAtCodeOrCreated a → CreatesFresh (fun _ => False) a.state b.state) ∧
    -- The surplus is asked when the earlier frame runs code only at a nonce or code.
    --
    -- From Hegotá, that frame must also run code only at an account with code or created.
    (CodeAtNonceOrCode a → (.hegota ≤ fork → CodeAtCodeOrCreated a) →
      refundSurplus a ≤ refundSurplus b)

omit [GasMeter Meter] in
/-- A frame related to one that runs code only where code is or was created does so too. -/
theorem CodeAtCodeOrCreated.of_refundFrame (hfork : .hegota ≤ fork) {a b : Evm fork Meter}
    (ha : CodeAtCodeOrCreated a) (hab : RefundFrame a b) : CodeAtCodeOrCreated b := fun hs => by
  rw [hab.1.1.2.1]
  exact (ha (hab.1.1.2.2 ▸ hs)).of_createsFresh (hab.2.1 hfork ha) id

/-- Every frame is related to itself. -/
theorem refundFrame_refl (evm : Evm fork Meter) : RefundFrame evm evm :=
  ⟨stepRules_keepsPlain.refl evm, fun _ _ => .refl _ _, fun _ _ => le_rfl⟩

/-- The frame relation is transitive. -/
theorem refundFrame_trans {a b c : Evm fork Meter} (hab : RefundFrame a b)
    (hbc : RefundFrame b c) : RefundFrame a c :=
  ⟨stepRules_keepsPlain.trans hab.1 hbc.1,
    fun hf ha => (hab.2.1 hf ha).trans (hbc.2.1 hf (ha.of_refundFrame hf hab)) fun _ h => h.elim,
    fun hn ho => (hab.2.2 hn ho).trans
      (hbc.2.2 (hn.keeps hab.1) fun hf => (ho hf).of_refundFrame hf hab)⟩

/-- A static step is related to its frame. -/
theorem refundFrame_of_staticStep {a b : Evm fork Meter} (h : StaticStep a b) : RefundFrame a b :=
  ⟨stepRules_keepsPlain.static h, fun _ _ => createsFresh_of_staticStep h, fun _ _ =>
    refundSurplus_le h.message (by
      unfold clearedSurplus clearedRefund nonceOrCodeClearedSlots
      rw [h.refund, nonceOrCodeSlots_of_readsMore slotsOf_clearedSlots h.tracker])
      (stuckSlots_subset_of_createsFresh (createsFresh_of_staticStep h) fun _ _ _ _ =>
        ⟨id, .of_sameOutside h.state List.not_mem_nil⟩)⟩

/-- How one frame of a run relates to an earlier frame, from where it runs code.

The earlier frame must run at an account with a nonce or code.

From Hegotá, that account must also hold code or be created.

The later frame then does so too, with the message, and holds at least the surplus. -/
private abbrev FrameRefund (a b : Evm fork Meter) : Prop :=
  HasNonceOrCode a.state a.message.currentTarget →
    (.hegota ≤ fork → CodeOrCreated a.state a.message.currentTarget) →
      b.message = a.message ∧ HasNonceOrCode b.state b.message.currentTarget ∧
        (.hegota ≤ fork → CodeOrCreated b.state b.message.currentTarget ∧
          CreatesFresh (fun _ => False) a.state b.state) ∧
        refundSurplus a ≤ refundSurplus b

omit [GasMeter Meter] in
/-- A write that keeps the refund over all cleared slots keeps the relation.

It must keep the message, create only fresh accounts, and keep the storage of other accounts. -/
private theorem frameRefund_of {a b : Evm fork Meter} (hk : RefundKept a b)
    (hm : b.message = a.message)
    (hf : CodeOrCreated a.state a.message.currentTarget →
      CreatesFresh (fun _ => False) a.state b.state)
    (hw : ∀ address, a.message.currentTarget ≠ address →
      TransactionState.KeptOrWipedEmpty address a.state b.state) :
    FrameRefund a b := fun hc home => by
  obtain ⟨hc', hsurplus⟩ := hk hc
  refine ⟨hm, hc', fun hfork => ⟨?_, hf (home hfork)⟩, refundSurplus_le hm hsurplus ?_⟩
  · rw [hm]
    exact (home hfork).of_createsFresh (hf (home hfork)) id
  · -- A plain sender is not the account of the frame, so the write keeps its storage.
    refine stuckSlots_subset_of fun view _ hfork plain => ?_
    have hf' := hf (home hfork)
    have ⟨plain', hs⟩ := plain.keeps hf' id (hw _ (plain.ne_of_codeOrCreated (home hfork)))
    exact ⟨plain', hs, hf'.blockState⟩

/-- The rules of a frame keep the relation from where it runs code. -/
private theorem frameStepRules_frameRefund :
    FrameStepRules fork (FrameRefund (fork := fork) (Meter := Meter)) :=
  have C := stepRules_createsFresh (fork := fork) (Meter := Meter)
  have K := frameStepRules_refundKept (fork := fork) (Meter := Meter)
  { trans := fun hab hbc hc home =>
      have ⟨m1, c1, f1, s1⟩ := hab hc home
      have ⟨m2, c2, f2, s2⟩ := hbc c1 fun hf => (f1 hf).1
      ⟨m2.trans m1, c2, fun hf => ⟨(f2 hf).1, (f1 hf).2.trans (f2 hf).2 fun _ h => h.elim⟩,
        s1.trans s2⟩
    static := fun h => frameRefund_of (K.static h) (C.static h).1 (C.static h).2
      fun address => ((stepRules_keptOrWipedEmpty address).static h).2
    sstore := fun evm key value state h hr =>
      frameRefund_of (K.sstore evm key value state h hr) (C.sstore evm key value state h hr).1
        (C.sstore evm key value state h hr).2
        fun address => ((stepRules_keptOrWipedEmpty address).sstore evm key value state h hr).2
    tstore := fun evm key value =>
      frameRefund_of (K.tstore evm key value) (C.tstore evm key value).1
        (C.tstore evm key value).2
        fun other => ((stepRules_keptOrWipedEmpty other).tstore evm key value).2
    vouch := fun evm key value =>
      frameRefund_of (K.vouch evm key value) (C.vouch evm key value).1
        (C.vouch evm key value).2
        fun other => ((stepRules_keptOrWipedEmpty other).vouch evm key value).2
    log := fun log hs hsub hm hc =>
      frameRefund_of (K.log log hs hsub hm hc) (C.log log hs hsub hm hc).1
        (C.log log hs hsub hm hc).2
        fun address => ((stepRules_keptOrWipedEmpty address).log log hs hsub hm hc).2
    incrementNonce := fun evm state hn h =>
      frameRefund_of (K.incrementNonce evm state hn h) (C.incrementNonce evm state hn h).1
        (C.incrementNonce evm state hn h).2
        fun address => ((stepRules_keptOrWipedEmpty address).incrementNonce evm state hn h).2
    selfDelegate := fun hf evm delegate code hc hd hz =>
      frameRefund_of (K.selfDelegate hf evm delegate code hc hd hz)
        (C.selfDelegate hf evm delegate code hc hd hz).1
        (C.selfDelegate hf evm delegate code hc hd hz).2
        fun address =>
          ((stepRules_keptOrWipedEmpty address).selfDelegate hf evm delegate code hc hd hz).2 }

/-- The end of a successful SELFDESTRUCT keeps the relation. -/
private theorem frameRefund_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    FrameRefund evm after :=
  frameRefund_of (refundKept_finishSelfdestruct h)
    (stepRules_createsFresh.selfdestruct beneficiary refund h).1
    (stepRules_createsFresh.selfdestruct beneficiary refund h).2
    fun address => ((stepRules_keptOrWipedEmpty address).selfdestruct beneficiary refund h).2

/-- APPROVE keeps the relation: it changes no refund counter, and adds no fillable refund. -/
private theorem frameRefund_approveStep (hfork : .hegota ≤ fork) {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : FrameRefund evm after := fun hc home => by
  have hf := createsFresh_approveStep h
  have hm := (approveStep_eq_ok h).2.1
  refine ⟨hm, by rw [hm]; exact (keepsPlain_approveStep h).1.1.1.2 _ hc,
    fun _ => ⟨by rw [hm]; exact (home hfork).of_createsFresh hf id, hf⟩, ?_⟩
  have hfill := fillableRefund_approveStep hfork (home hfork) h
  unfold refundSurplus
  rw [hm, (approveStep_writes h).1]
  dsimp only
  omega

/-- Each step of a running frame keeps the frame relation.

The frame must run code only at an account with a nonce or code.

From Hegotá, it must run code only at an account that holds code or was created.

Each message it sends must end as a call or a creation does. -/
theorem refundFrame_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (hinv : CodeAtNonceOrCode evm) (home : .hegota ≤ fork → CodeAtCodeOrCreated evm)
    (h : step fork evm = .ok result) :
    StepResult.Keeps RefundFrame (ChildRelByKind CallRefund CreateRefund) evm result := by
  have hs := stepRules_keepsPlain.step_of_approve (fun _ ha => keepsPlain_approveStep ha) h
  by_cases hcode : evm.code.size = 0
  · -- A frame with no code stops at once.
    have hstop : result = .next (advance { evm with running := false }) := by
      unfold Evm.step Evm.stepWith at h
      dsimp (config := { zeta := false }) only [id] at h
      split at h
      · omega
      · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
        exact h.symm
    subst hstop
    exact ⟨hs, fun _ _ => .refl _ _, fun _ _ => le_rfl⟩
  have hc := hinv hcode
  have ho : .hegota ≤ fork → CodeOrCreated evm.state evm.message.currentTarget :=
    fun hf => home hf hcode
  have conv : ∀ {b : Evm fork Meter}, KeepsPlain evm b → FrameRefund evm b → RefundFrame evm b :=
    fun hk hr => ⟨hk, fun hf _ => ((hr hc ho).2.2.1 hf).2, fun _ _ => (hr hc ho).2.2.2⟩
  -- The rules give the relation to every step but the frame that resumes after a message.
  rcases frameStepRules_frameRefund.step_of_approveSince (C := fun _ _ _ => False)
      (fun h => h.elim) (fun hf _ ha => frameRefund_approveStep hf ha) h with
    ⟨-, after, rfl, hsd⟩ | ⟨-, hr⟩
  · exact conv hs (frameStepRules_frameRefund.selfdestructStep
      (fun _ _ h => frameRefund_finishSelfdestruct h) hsd)
  cases result with
  | next after => exact conv hs hr
  | child caller message resume =>
    have rc := hr.1 hc ho
    refine ⟨conv hs.1 hr.1, fun child after resumed hchild => ?_⟩
    have hcf : .hegota ≤ fork → CreatesFresh (fun _ => False) evm.state caller.state :=
      fun hf => (rc.2.2.1 hf).2
    -- The message meets the hypotheses that its kind asks for.
    have hparts : ChildRelByKind ChildCallRefund ChildCreateRefund caller message child := by
      refine childRelByKind_of_step hinv h hs.1.1.1.1 ?_
      unfold ChildRelByKind ChildRel at hchild ⊢
      rcases ht : message.target with _ | target
      · simp only [ht] at hchild ⊢
        exact hchild
      · simp only [ht] at hchild ⊢
        exact fun hn => hchild hn fun hf =>
          codeOrCreated_of_step_child (home hf) h (hcf hf) (by simp [ht])
    have hkeeps : ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller message child :=
      hparts.mono (fun _ _ _ _ _ hm => hm.1) fun _ _ _ _ _ hm => hm.1.1
    have hplain : CreatesPlain caller.state child.state := by
      have := hparts.mono (Mcall' := fun _ state _ _ ended => CreatesPlain state ended.state)
        (Mcreate' := fun _ state _ _ ended => CreatesPlain state ended.state)
        (fun _ _ _ _ _ hm => hm.2.1) fun _ _ _ _ _ hm => hm.1.2
      rwa [childRelByKind_self] at this
    have hrefund : RefundEnds message.txEnv caller.state caller.substate.child child := by
      have := hparts.mono
        (Mcall' := fun message state substate _ ended =>
          RefundEnds message.txEnv state substate ended)
        (Mcreate' := fun message state substate _ ended =>
          RefundEnds message.txEnv state substate ended)
        (fun _ _ _ _ _ hm => hm.2.2.2) fun _ _ _ _ _ hm => hm.2.2
      rwa [childRelByKind_self] at this
    have same := sameContext_of_step_eq_child h resumed
    refine ⟨⟨(keepsNonceOrCodeFrame_step h).2 child after resumed hkeeps,
        createsPlain_resume h resumed hs.1 hplain⟩, fun hf _ => ?_, fun _ _ => ?_⟩
    · -- The frame that resumes creates only fresh accounts, as the message does.
      have hfresh := hparts.mono
        (Mcall' := fun _ state _ _ ended => CreatesFresh (fun _ => False) state ended.state)
        (Mcreate' := fun message state _ _ ended =>
          CreatesFresh (· = message.currentTarget) state ended.state)
        (fun _ _ _ _ _ hm => hm.2.2.1 hf) fun _ _ _ _ _ hm => hm.2.1 hf
      exact (createsFresh_messageCode_resume h resumed ⟨hcf hf, rc.1, hs.1.1.2.2⟩ hfresh).1
    · -- The message has the transaction of the caller, and pays for its clears.
      have henv : message.txEnv = caller.message.txEnv := by
        rw [(env_of_step_eq_child h).2, rc.1]
      rw [henv] at hrefund
      have hafter : refundSurplus after = refundSurplus (incorporateChild fork caller child) := by
        unfold refundSurplus
        rw [same.message, same.state, same.substate]
      rw [hafter]
      exact rc.2.2.2.trans (refundSurplus_incorporateChild hrefund)

/-- The state that a message enters has the cleared slots of the state it is sent from.

Its substate has the refund counter of the substate it is sent from. -/
theorem refund_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    nonceOrCodeClearedSlots entry = nonceOrCodeClearedSlots state ∧
      entrySubstate.refundCounter = substate.refundCounter := by
  have hstart : nonceOrCodeClearedSlots (startState fork message state) =
      nonceOrCodeClearedSlots state := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact nonceOrCodeSlots_touchAccount slotsOf_clearedSlots _ _
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, hm, rfl⟩
  · exact ⟨hstart, rfl⟩
  · exact ⟨(nonceOrCodeSlots_moveEther slotsOf_clearedSlots hm).trans hstart, rfl⟩

/-- The state that a message enters holds no more fillable refund than the state it is sent from.

It keeps the cleared slots, and a plain sender stays plain with its storage. -/
theorem fillableRefund_entered_le {txEnv : TransactionEnvironment fork} {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    fillableRefund fork txEnv entry ≤ fillableRefund fork txEnv state := by
  refine fillableRefund_le (by rw [(refund_entered h).1]; exact Finset.subset_union_left)
    (stuckSlots_subset_of_createsFresh (createsFresh_entered h) fun _ _ _ plain =>
      ⟨id, keptOrWipedEmpty_entered h fun _ _ _ => ?_⟩)
  -- A plain sender has a nonce, so a move of value from it leaves it with one.
  have one := plain.1
  intro h0
  rw [h0] at one
  exact absurd one (by decide)

/-- The start of a creation at an address with no nonce or code adds no fillable refund. -/
theorem fillableRefund_prepareCreation_le {txEnv : TransactionEnvironment fork}
    {state prepared : TransactionState} {address : Address}
    (hnc : ¬HasNonceOrCode state address)
    (hp : prepareCreation fork state address = .ok prepared) :
    fillableRefund fork txEnv prepared ≤ fillableRefund fork txEnv state := by
  refine fillableRefund_le
    ((Finset.subset_of_eq (nonceOrCodeSlots_prepareCreation slotsOf_clearedSlots
      (fun h => h.1 rfl) hnc hp)).trans Finset.subset_union_left)
    (stuckSlots_subset_of_createsFresh (createsFresh_prepareCreation
      (by rw [(not_hasNonceOrCode_iff.mp hnc).1]; decide) hp).1
      fun _ _ _ plain => ?_)
  -- A plain sender has a nonce, so it is not the address of the creation.
  have hne : _ ≠ address := fun heq => hnc (heq ▸ .inl plain.1)
  exact ⟨hne, .of_sameOutside (sameOutside_prepareCreation hp) (by simpa using hne)⟩

/-- A call ends as it should, once its frame ends related to its start frame. -/
theorem callRefund_rollbackOnError {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : Meter}
    {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : CodeAtNonceOrCode (startFrame message entry entrySubstate meter) →
      (.hegota ≤ fork → CodeAtCodeOrCreated (startFrame message entry entrySubstate meter)) →
      RefundFrame (startFrame message entry entrySubstate meter) ended) :
    CallRefund message state substate meter (rollbackOnError state ended) := by
  intro hcode home
  have kentry := keepsNonceOrCode_entered hentry
  have hinv : CodeAtNonceOrCode (startFrame message entry entrySubstate meter) :=
    fun hs => kentry.2 _ (hcode hs)
  have hhome : .hegota ≤ fork →
      CodeAtCodeOrCreated (startFrame message entry entrySubstate meter) :=
    fun hf hs => (home hf hs).of_createsFresh (createsFresh_entered hentry) id
  obtain ⟨⟨hframe, hc⟩, hfresh, hsurplus⟩ := hrun hinv hhome
  -- The call keeps each nonce or code and the block, as every call does.
  have kcall := keepsNonceOrCodeCall_rollbackOnError (meter := meter) hentry hframe
  have cplain : CreatesPlain state ended.state :=
    CreatesPlain.trans kentry (createsPlain_of_eq (createdAccounts_entered hentry)) hc
  have hpar : ended.state.blockState = state.blockState :=
    hframe.1.2.trans (blockState_entered hentry)
  have hsub := (refund_entered hentry).2
  have hfill := fillableRefund_entered_le (txEnv := message.txEnv) hentry
  refine ⟨kcall, cplain.of_created (createdAccounts_rollbackOnError state ended).1,
    fun hf => createsFresh_rollbackOnError hentry (hfresh hf (hhome hf)), ?_, ?_⟩
  · -- A frame that succeeds keeps its state, and its surplus did not drop.
    intro herr
    have hne : ended.error = none := by
      unfold rollbackOnError at herr
      split at herr <;> exact herr
    have hE : rollbackOnError state ended = ended := by
      unfold rollbackOnError
      simp [hne]
    rw [hE]
    have := hsurplus hinv hhome
    unfold refundSurplus at this
    rw [hframe.2.1] at this
    dsimp only [startFrame] at this
    omega
  · -- A frame that fails puts back the state, which keeps the slots and the plain sender.
    intro herr
    have herr' : ended.error ≠ none := by
      intro he
      apply herr
      unfold rollbackOnError
      simp [he]
    unfold rollbackOnError
    simp only [Option.isSome_iff_ne_none.mpr herr', ↓reduceIte]
    exact ⟨nonceOrCodeSlots_restoreTxState slotsOf_clearedSlots hpar cplain.1 cplain.2,
      stuckSlots_restoreTxState hpar cplain.2⟩

/-- From Spurious Dragon, a creation ends as it should, once its init code ends as a call does. -/
theorem createRefund_depositCode (hfork : .spuriousDragon ≤ fork)
    {message : Message fork} {state prepared : TransactionState} {substate : Substate}
    {meter : Meter} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : CallRefund message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    CreateRefund message state substate meter after := by
  intro hnc
  -- An address with no nonce or code has nonce 0, so it is below the greatest nonce.
  have guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE := by
    rw [(not_hasNonceOrCode_iff.mp hnc).1]
    decide
  -- The start of the creation gives the address a nonce, and records it as created.
  have hnonce := nonce_prepareCreation hfork guard hp
  have hcreated := mem_createdAccounts_prepareCreation hp
  obtain ⟨kcall, hc, hfresh, hends⟩ := hm (fun _ => .inl hnonce) (fun _ _ => .inr hcreated)
  have kcreate := keepsNonceOrCodeCreate_depositCode hfork guard hp kcall hd
  have hfresh' : .hegota ≤ fork →
      CreatesFresh (· = message.currentTarget) state after.state := fun hf =>
    createsFresh_depositCode guard hp (hfresh hf) (congrArg (·.currentTarget) kcall.2) hd
  obtain ⟨⟨hk, hpar⟩, hmsg⟩ := kcall
  have kprep := keepsNonceOrCode_prepareCreation guard hp
  have cevm : CreatesPlain state evm.state :=
    CreatesPlain.trans kprep (createsPlain_prepareCreation hnc hp) hc
  have pevm : evm.state.blockState = state.blockState := hpar.trans (blockState_prepareCreation hp)
  have hprep := fillableRefund_prepareCreation_le (txEnv := message.txEnv) hnc hp
  rcases depositCode_cases_error hd with ⟨hs, herr⟩ | ⟨hevm, herr, hsub, hs⟩
  · -- A failed creation puts back the state.
    refine ⟨⟨kcreate, ?_⟩, hfresh', fun he => absurd he herr, fun _ => ?_⟩
    · rw [hs]
      exact cevm.of_created rfl
    · rw [hs]
      exact ⟨nonceOrCodeSlots_restoreTxState slotsOf_clearedSlots pevm cevm.1 cevm.2,
        stuckSlots_restoreTxState pevm cevm.2⟩
  · have hrefund := hends.1 hevm
    -- The code goes to the address, which keeps its nonce and is not a plain sender.
    have hnonce_evm : 1 ≤ (evm.state.getAccount evm.message.currentTarget).nonce := by
      rw [hmsg]
      exact Nat.le_trans hnonce (hk.1 message.currentTarget)
    -- A written code keeps the counted slots, the created accounts, and every other account.
    have hwrite : after.state = evm.state ∨
        (nonceOrCodeClearedSlots after.state = nonceOrCodeClearedSlots evm.state ∧
          after.state.createdAccounts = evm.state.createdAccounts ∧
          TransactionState.SameOutside [evm.message.currentTarget] evm.state after.state) := by
      rcases hs with hs | hs | ⟨codeHash, -, hs⟩
      · exact .inl hs
      · exact .inr ⟨nonceOrCodeSlots_setCode slotsOf_clearedSlots hnonce_evm hs,
          TransactionState.createdAccounts_setCode hs, TransactionState.sameOutside_setCode hs⟩
      -- So does an indicator, at an account with a nonce.
      · rw [hs]
        exact .inr ⟨nonceOrCodeSlots_adoptCode_of slotsOf_clearedSlots (.inl hnonce_evm)
            (.inr hnonce_evm),
          TransactionState.createdAccounts_adoptCode _ _ _,
          TransactionState.sameOutside_adoptCode _ _ _⟩
    have hafter : fillableRefund fork message.txEnv after.state ≤
        fillableRefund fork message.txEnv evm.state := by
      rcases hwrite with hs | ⟨hslots, hcr, hso⟩
      · rw [hs]
      · have hcreated_evm : evm.message.currentTarget ∈ evm.state.createdAccounts := by
          rw [hmsg]
          exact hc.1 _ hcreated
        refine fillableRefund_le
          ((Finset.subset_of_eq hslots).trans Finset.subset_union_left)
          (stuckSlots_subset_of fun view _ _ plain => ?_)
        have hne : view.env.tx.sender ∉ [evm.message.currentTarget] := by
          simpa using fun (heq : view.env.tx.sender = evm.message.currentTarget) =>
            plain.2.1 (heq ▸ hcreated_evm)
        have hacc : after.state.getAccount view.env.tx.sender =
            evm.state.getAccount view.env.tx.sender := by
          unfold TransactionState.getAccount
          rw [(hso _ hne).1]
        refine ⟨⟨hacc ▸ plain.1, ?_, hacc ▸ plain.2.2⟩, funext (hso _ hne).2.1,
          kcreate.2.trans pevm.symm⟩
        rw [hcr]
        exact plain.2.1
    refine ⟨⟨kcreate, ?_⟩, hfresh', fun _ => ?_, fun he => absurd herr he⟩
    · rcases hwrite with hs | ⟨-, hcr, -⟩
      · rw [hs]
        exact cevm
      · exact cevm.of_created hcr
    · rw [hsub]
      omega

/-- By induction on gas, every call and creation ends as it should, from Spurious Dragon. -/
private theorem refund_induction [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- When its code runs only at an account with a nonce or code, the call ends as it should.
        CallRefund message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- At an address with no nonce or code, the creation ends as it should.
        CreateRefund message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind
    (F := fun a b => CodeAtNonceOrCode a → (.hegota ≤ fork → CodeAtCodeOrCreated a) →
      RefundFrame a b)
    (Mcall := CallRefund) (Mcreate := CreateRefund)
    (fun runs _ _ h hinv home =>
      rel_runFrame
        (Inv := fun e => CodeAtNonceOrCode e ∧ (.hegota ≤ fork → CodeAtCodeOrCreated e))
        refundFrame_refl refundFrame_trans
        (fun ha hab => ⟨ha.1.keeps hab.1, fun hf => (ha.2 hf).of_refundFrame hf hab⟩)
        (fun evm error _ => refundFrame_of_staticStep (staticStep_exceptionalHalt evm error))
        (fun hinv _ h => refundFrame_step hinv.1 hinv.2 h)
        (fun caller message lt ended _ hran => runs caller message lt ended hran) ⟨hinv, home⟩ h)
    (fun _ _ _ _ _ _ => refundFrame_of_staticStep (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun _ _ _ hrp _ _ => refundFrame_of_staticStep (staticStep_runPrecompile hrp))
    (fun _ _ _ _ _ => refundFrame_of_staticStep (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun evm _ _ _ _ => refundFrame_of_staticStep (staticStep_exceptionalHalt evm _))
    (fun hentry hrun => callRefund_rollbackOnError hentry hrun)
    (fun hp hm hd => createRefund_depositCode hfork hp hm hd) n

/-- From Spurious Dragon, a call that succeeds gains at least the refund of the slots it clears. -/
theorem processMessage_clearedRefund_le [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The message, and the state, substate and meter that it starts from.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message, and `ended` is the frame that ends the call.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- When the message has code, its current account has a nonce or code.
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    (home : .hegota ≤ fork → message.code.size ≠ 0 → CodeOrCreated state message.currentTarget)
    -- The call ends with the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- The frame ends with no error.
    (hok : ended.val.error = none) :
    -- The refund of cleared slots at accounts with a nonce or code grows no more than the counter.
    fillableRefund fork message.txEnv ended.val.state - fillableRefund fork message.txEnv state ≤
      ended.val.substate.refundCounter - substate.refundCounter :=
  ((refund_induction hfork message.gas).1 message state substate meter held rfl ended h hcode
    home).2.2.2.1 hok

/-- From Spurious Dragon, a creation that succeeds gains at least the refund of the slots it clears.
-/
theorem processCreateMessage_clearedRefund_le [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The message, and the state it starts from.
    {message : Message fork} {state : TransactionState}
    -- The substate, a meter that holds at most the gas of the message, and the ended frame.
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The address of the creation has no nonce or code.
    (hcode : ¬HasNonceOrCode state message.currentTarget)
    -- The creation ends with the frame `ended`.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The frame ends with no error.
    (hok : ended.val.error = none) :
    -- The refund of cleared slots at accounts with a nonce or code grows no more than the counter.
    fillableRefund fork message.txEnv ended.val.state - fillableRefund fork message.txEnv state ≤
      ended.val.substate.refundCounter - substate.refundCounter :=
  ((refund_induction hfork message.gas).2 message state substate meter held rfl ended h
    hcode).2.2.1 hok

/-! ## Before Istanbul -/

/-- Before Istanbul, a write gives back a refund of at least zero. -/
theorem sstoreRefund_nonneg (hfork : fork < .istanbul) (original current new : U256) :
    0 ≤ sstoreRefund fork original current new := by
  have hpre : ¬fork ≥ .istanbul := Nat.not_le.mpr hfork
  rw [sstoreRefund_eq]
  simp only [hpre, ↓reduceIte]
  split_ifs <;> omega

/-- The second frame holds at least the refund counter of the first. -/
abbrev CounterLe (a b : Evm fork Meter) : Prop :=
  a.substate.refundCounter ≤ b.substate.refundCounter

/-- A message from `substate` that succeeds ends with at least the counter of `substate`. -/
abbrev CounterEnds (_ : Message fork) (_ : TransactionState) (substate : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  ended.error = none → substate.refundCounter ≤ ended.substate.refundCounter

omit [GasMeter Meter] in
/-- Before Istanbul, the rules of a frame never lower the refund counter. -/
private theorem frameStepRules_counterLe (hfork : fork < .istanbul) :
    FrameStepRules fork (CounterLe (fork := fork) (Meter := Meter)) where
  trans hab hbc := Int.le_trans hab hbc
  static h := Int.le_of_eq h.refund.symm
  sstore _ _ _ _ _ _ := Int.le_add_of_nonneg_right (sstoreRefund_nonneg hfork _ _ _)
  tstore _ _ _ := Int.le_refl _
  vouch _ _ _ := Int.le_refl _
  log _ _ hsub _ _ := by rw [CounterLe, hsub]
  incrementNonce _ _ _ _ := Int.le_refl _
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]

/-- Before Istanbul, a step never lowers the counter, when no message that it sends does. -/
theorem counterLe_step (hfork : fork < .istanbul) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    StepResult.Keeps CounterLe (ChildRel CounterEnds) evm result := by
  have T := frameStepRules_counterLe (Meter := Meter) hfork
  -- A child starts from a counter of zero, and a caller adds its counter only when it succeeds.
  have inc : ∀ {caller : Evm fork Meter} {message : Message fork} {child : Evm fork Meter},
      ChildRel CounterEnds caller message child →
        CounterLe caller (incorporateChild fork caller child) := by
    intro caller message child hc
    unfold incorporateChild
    split
    · rename_i hok
      have := hc (Option.isNone_iff_eq_none.mp hok)
      dsimp only [Substate.child, Substate.empty] at this
      show caller.substate.refundCounter ≤
        caller.substate.refundCounter + child.substate.refundCounter
      omega
    · exact Int.le_refl _
  -- APPROVE changes only the records of the frame transaction in the substate.
  rcases T.step_of_approve inc
      (fun _ ha => Int.le_of_eq (by rw [(approveStep_writes ha).1])) h with
    ⟨-, after, rfl, hsd⟩ | ⟨-, keeps⟩
  · refine T.selfdestructStep (fun _ refund h => ?_) hsd
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    exact Int.le_add_of_nonneg_right (Int.natCast_nonneg refund)
  · exact keeps

/-- A call keeps its counter, once its frame ends with at least the counter of its start frame. -/
theorem counterEnds_rollbackOnError {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : Meter}
    {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : CounterLe (startFrame message entry entrySubstate meter) ended) :
    CounterEnds message state substate meter (rollbackOnError state ended) := by
  -- A rollback keeps the substate, whose counter started at that of the caller's substate.
  intro _
  rw [(createdAccounts_rollbackOnError _ _).2]
  obtain ⟨-, hsub⟩ := refund_entered hentry
  dsimp only [CounterLe, startFrame] at hrun
  omega

/-- A creation keeps its counter, once its init code keeps the counter. -/
theorem counterEnds_depositCode {message : Message fork} {state prepared : TransactionState}
    {substate : Substate} {meter : Meter} {evm after : Evm fork Meter}
    (hm : CounterEnds message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    CounterEnds message state substate meter after := by
  -- A creation that succeeds had an init code that succeeded, and keeps its substate.
  intro herr
  rcases depositCode_cases_error hd with ⟨-, hfail⟩ | ⟨hevm, -, hsub, -⟩
  · exact absurd herr hfail
  · rw [hsub]
    exact hm hevm

/-- Before Istanbul, a message that succeeds ends with at least the counter it starts from. -/
private theorem counter_induction [LawfulGasMeter Meter]
    -- The fork is before Istanbul.
    (hfork : fork < .istanbul)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- If its frame ends with no error, the refund counter ends at least where it starts.
        CounterEnds message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- If its frame ends with no error, the refund counter ends at least where it starts.
        CounterEnds message state substate meter ended.val) :=
  have T := frameStepRules_counterLe (Meter := Meter) hfork
  processMessage_rel (Inv := fun _ => True) T.refl T.trans (fun _ _ => trivial)
    (fun evm error _ => T.static (staticStep_exceptionalHalt evm error))
    (fun _ h => counterLe_step hfork h) (fun _ _ => T.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => T.static (staticStep_runPrecompile h))
    (fun hentry hrun => counterEnds_rollbackOnError hentry (hrun trivial))
    (fun _ hm hd => counterEnds_depositCode hm hd) n

/-- Before Istanbul, a call that succeeds ends with at least the refund counter it starts from. -/
theorem processMessage_refundCounter_le_of_lt_istanbul [LawfulGasMeter Meter]
    (hfork : fork < .istanbul) {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (hok : ended.val.error = none) :
    substate.refundCounter ≤ ended.val.substate.refundCounter :=
  (counter_induction hfork message.gas).1 message state substate meter held rfl ended h hok

/-- Before Istanbul, a creation that succeeds ends with at least the refund counter it starts from.
-/
theorem processCreateMessage_refundCounter_le_of_lt_istanbul [LawfulGasMeter Meter]
    (hfork : fork < .istanbul) {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (hok : ended.val.error = none) :
    substate.refundCounter ≤ ended.val.substate.refundCounter :=
  (counter_induction hfork message.gas).2 message state substate meter held rfl ended h hok

/-! ## A message that starts with no cleared slot -/

/-- With no cleared slot, no slot is stuck, and no refund is fillable. -/
private theorem fillableRefund_of_nonceOrCodeClearedSlots_eq_empty
    (txEnv : TransactionEnvironment fork) {state : TransactionState}
    (hclear : nonceOrCodeClearedSlots state = ∅) : fillableRefund fork txEnv state = 0 := by
  have stuck : stuckSlots fork txEnv state = ∅ :=
    Finset.subset_empty.mp (hclear ▸ stuckSlots_subset txEnv state)
  simp [fillableRefund, clearedRefund, hclear, stuck]

/-- A successful call ends with at least its starting refund counter, from no cleared slot.

Only slots at accounts with a nonce or code count. -/
theorem processMessage_refundCounter_le_of_nonceOrCodeClearedSlots_eq_empty
    [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message, and `ended` is the frame that ends the call.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- When the message has code, its current account has a nonce or code.
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    -- From Hegotá, when the message has code, its current account holds code or was created.
    (home : .hegota ≤ fork → message.code.size ≠ 0 → CodeOrCreated state message.currentTarget)
    -- No slot of an account with a nonce or code is cleared.
    --
    -- A cleared slot holds 0 now and held a word other than 0 before the transaction.
    (hclear : nonceOrCodeClearedSlots state = ∅)
    -- The call ends with the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- The frame ends with no error.
    (hok : ended.val.error = none) :
    -- The counter of `ended` is at least the counter that the message starts from.
    substate.refundCounter ≤ ended.val.substate.refundCounter := by
  by_cases hfork : fork < .istanbul
  · -- Before Istanbul, no write lowers the counter.
    exact processMessage_refundCounter_le_of_lt_istanbul hfork h hok
  -- From Istanbul, the counter grows at least by the refund of the slots it leaves cleared.
  have := processMessage_clearedRefund_le (Nat.le_trans (by decide) (Nat.not_lt.mp hfork))
    hcode home h hok
  have hstart := fillableRefund_of_nonceOrCodeClearedSlots_eq_empty message.txEnv hclear
  have hend := fillableRefund_nonneg message.txEnv ended.val.state
  omega

/-- A successful creation ends with at least its starting refund counter, from no cleared slot.

Only slots at accounts with a nonce or code count. -/
theorem processCreateMessage_refundCounter_le_of_nonceOrCodeClearedSlots_eq_empty
    [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message, and `ended` is the frame that ends it.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The address of the creation has no nonce or code.
    (hcode : ¬HasNonceOrCode state message.currentTarget)
    -- No slot of an account with a nonce or code is cleared.
    --
    -- A cleared slot holds 0 now and held a word other than 0 before the transaction.
    (hclear : nonceOrCodeClearedSlots state = ∅)
    -- The creation ends with the frame `ended`.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The frame ends with no error.
    (hok : ended.val.error = none) :
    -- The counter of `ended` is at least the counter that the message starts from.
    substate.refundCounter ≤ ended.val.substate.refundCounter := by
  by_cases hfork : fork < .istanbul
  · -- Before Istanbul, no write lowers the counter.
    exact processCreateMessage_refundCounter_le_of_lt_istanbul hfork h hok
  -- From Istanbul, the counter grows at least by the refund of the slots it leaves cleared.
  have := processCreateMessage_clearedRefund_le (Nat.le_trans (by decide) (Nat.not_lt.mp hfork))
    hcode h hok
  have hstart := fillableRefund_of_nonceOrCodeClearedSlots_eq_empty message.txEnv hclear
  have hend := fillableRefund_nonneg message.txEnv ended.val.state
  omega

end EthLib.Execution.Evm
