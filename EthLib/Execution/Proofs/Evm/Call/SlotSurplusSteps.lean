module

public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusParts

/-!
# Proofs: each instruction that gives the next frame pays for the slots it counts

From Glamsterdam, an instruction that gives the next frame changes the counted slots only by
SSTORE or APPROVE.

The counted slots are the fresh slots of the accounts with a nonce or code.

Source: [EIP-8037][eip8037], the state gas of a new slot and its refill.

Source: [EIP-8250][eip8250], the keyed nonces that APPROVE writes and their state gas.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#specification
[eip8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-consumption
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 toAddressMasked)
open GasCosts

variable {fork : Fork}

/-- A frame that keeps the error and the surplus of a running frame pays from it. -/
private theorem paysSlots_of_surplusKept {evm after : Evm fork StateGasMeter}
    (running : evm.running = true) (h : SurplusKept evm after) : PaysSlots evm after :=
  PaysSlots.of_le running h.1 h.2

/-- A charge of execution gas keeps the net state gas. -/
private theorem stateGasUsed_chargeGas {evm after : Evm fork StateGasMeter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : after.gas.stateGasUsed = evm.gas.stateGasUsed := by
  obtain ⟨gas, hgas, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact StateGasMeter.stateGasUsed_charge hgas

/-- A charge of state gas raises the net state gas by its amount. -/
private theorem stateGasUsed_chargeStateGas {evm after : Evm fork StateGasMeter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) :
    after.gas.stateGasUsed = evm.gas.stateGasUsed + amount := by
  obtain ⟨gas, hgas, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact StateGasMeter.stateGasUsed_chargeState hgas

/-- The surplus does not drop when the net state gas rises at least as much as the count.

The net state gas rises by a charge less at most a refill.

The count changes by that charge less that refill, in units of the state gas of a new slot. -/
private theorem slotSurplus_le_of_net {a b : Evm fork StateGasMeter} {refill charge : Nat}
    (hgas : a.gas.stateGasUsed - refill + charge ≤ b.gas.stateGasUsed)
    (hnet : (charge : Int) - refill = STORAGE_SET_STATE_GAS *
      (((nonceOrCodeFreshSlots b.state).card : Int) - (nonceOrCodeFreshSlots a.state).card)) :
    slotSurplus a ≤ slotSurplus b := by
  unfold slotSurplus
  rw [Int.mul_sub] at hnet
  omega

/-- The refill of a slot keeps the error, and lowers the net state gas by at most its amount.

In a frame transaction, a refill owned by an earlier frame leaves the meter as it is. -/
private theorem refillSlotStateGas_used {evm after : Evm fork StateGasMeter}
    {address : Base.Address} {key : Base.Bytes32} {amount : Nat}
    (h : refillSlotStateGas evm address key amount = after) :
    after.error = evm.error ∧ evm.gas.stateGasUsed - amount ≤ after.gas.stateGasUsed := by
  subst h
  have hr : (refillStateGas evm amount).gas.stateGasUsed = evm.gas.stateGasUsed - amount :=
    StateGasMeter.stateGasUsed_refill _ _
  unfold refillSlotStateGas
  split
  · exact ⟨rfl, hr.ge⟩
  · dsimp only
    split
    · exact ⟨rfl, Int.sub_le_self _ (Int.natCast_nonneg _)⟩
    · split
      · exact ⟨rfl, hr.ge⟩
      · exact ⟨rfl, Int.sub_le_self _ (Int.natCast_nonneg _)⟩

/-- From Glamsterdam, SSTORE pays for its slots.

The frame must run, and its current account must have a nonce or code.

In a frame transaction, a refill owned by an earlier frame leaves this meter as it is.

The count still drops with the word, so the surplus only grows. -/
private theorem paysSlots_sstoreStep (hfork : .glamsterdam ≤ fork)
    {evm after : Evm fork StateGasMeter} (running : evm.running = true)
    (hcode : HasNonceOrCode evm.state evm.message.currentTarget)
    (h : sstoreStep evm = .ok after) : PaysSlots evm after := by
  unfold sstoreStep at h
  split at h
  · cases h
  obtain ⟨⟨k, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨n, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  -- The pops, the access and the read keep the surplus, the message and every account.
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have pre := (((surplusKept_popWord h1).trans (surplusKept_popWord h2)).trans
    (surplusKept_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k))).trans
    (surplusKept_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes k))
  -- The access to the slot changes only the substate.
  obtain ⟨keys, hk⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes k)
  rw [hk] at h pre
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e5, h5, h6⟩ := Base.bind_ok_iff.mp h
    -- The charge of the slot is a charge of state gas, and may record its owner.
    obtain ⟨mid, owner, hc5, he5⟩ := chargeSlotStateGas_eq_ok h5
    subst he5
    split at h6
    · cases h6
    obtain ⟨st, hst, h7⟩ := Base.bind_ok_iff.mp h6
    cases h7
    -- The refill lowers the net state gas by at most its amount.
    generalize hR : refillSlotStateGas (Meter := StateGasMeter) _ _ _ _ = R at h4
    have sR := congrArg Evm.state hR
    simp only [state_refillSlotStateGas] at sR
    obtain ⟨err4, g4⟩ := refillSlotStateGas_used hR
    -- The charge of execution gas keeps it, and the state gas raises it.
    have g5 := stateGasUsed_chargeStateGas hc5
    rw [stateGasUsed_chargeGas h4] at g5
    have s5 := (chargeStateGas_sameContext hc5).state.trans (chargeGas_sameContext h4).state
    rw [← sR] at s5
    rw [s5] at hst
    have err5 := ((surplusKept_chargeStateGas hc5).1.trans (surplusKept_chargeGas h4).1).trans err4
    -- SSTORE writes the storage of the current account, which has a nonce or code.
    have hcode' : HasNonceOrCode
        (e2.state.recordStorageRead e2.message.currentTarget (U256.toBeBytes k))
        e2.message.currentTarget := by
      rw [c2.message, c2.state]
      exact hcode
    -- Its state gas net of its refill pays for the slots that it adds.
    have hnet := sstoreStateGas_sub_sstoreStateRefill_of_hasNonceOrCode hfork hcode'
      (Base.mapError_ok_iff.mp hst)
    refine PaysSlots.of_le running (err5.trans pre.1) (pre.2.trans ?_)
    refine slotSurplus_le_of_net ?_ hnet
    exact (Int.add_le_add_right g4 _).trans_eq g5.symm
  -- An exceptional halt rolls the meter back.
  · exact paysSlots_exceptionalHalt _ _ _

/-- SELFDESTRUCT from a running frame pays for its slots.

It moves a balance, which keeps the counted slots, and may pay state gas. -/
private theorem paysSlots_selfdestructStep {evm after : Evm fork StateGasMeter}
    (running : evm.running = true) (h : selfdestructStep fork evm = .ok after) :
    PaysSlots evm after := by
  unfold selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access and the read keep the surplus.
  have pre := ((surplusKept_popWord h1).trans
    (surplusKept_accessAddress e1 (toAddressMasked w))).trans
      (surplusKept_recordAccountRead _ (toAddressMasked w))
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    -- The frame may pay state gas for a new account.
    have paid := (pre.trans (surplusKept_chargeGas h2)).trans (surplusKept_chargeStateGas h3)
    obtain ⟨-, st, hst, rfl⟩ := finishSelfdestruct_eq_ok h
    -- The move of the balance keeps the counted slots, and the frame stops.
    have hslots := nonceOrCodeFreshSlots_selfdestructTransfer hst
    refine PaysSlots.of_le running paid.1 (paid.2.trans (le_of_eq ?_))
    simp only [slotSurplus, hslots]
  · exact paysSlots_exceptionalHalt _ _ _

/-- SETCODEFROM from a running frame pays for its slots.

Its current account must have a nonce or code.

The adopted code hash is that of a valid source, so it is not empty, and the account keeps code. -/
private theorem paysSlots_setcodefromStep {evm after : Evm fork StateGasMeter}
    (running : evm.running = true) (hcode : HasNonceOrCode evm.state evm.message.currentTarget)
    (h : setcodefromStep fork evm = .ok after) : PaysSlots evm after := by
  unfold setcodefromStep at h
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access, the charge and the read keep the surplus, the message and the state.
  have pre := (((surplusKept_popWord h1).trans
    (surplusKept_accessAddress e1 (toAddressMasked w))).trans (surplusKept_chargeGas h2)).trans
      (surplusKept_recordAccountRead _ (toAddressMasked w))
  have c2 : e2.state = evm.state ∧ e2.message = evm.message := by
    obtain ⟨_, hg⟩ := accessAddress_snd e1 (toAddressMasked w)
    rw [(chargeGas_sameContext h2).state, (chargeGas_sameContext h2).message, hg]
    exact ⟨(popWord_sameContext h1).state, (popWord_sameContext h1).message⟩
  have kept : ∀ e : Evm fork StateGasMeter, SurplusKept e (advance e) := fun _ => ⟨rfl, le_rfl⟩
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨valid, hvalid, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact paysSlots_of_surplusKept running ((pre.trans (surplusKept_pushWord h3)).trans (kept _))
    rename_i hv
    have hvt : valid = true := by simpa using hv
    subst hvt
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    have c4 := chargeGas_sameContext h4
    have p4 := (pre.trans (surplusKept_chargeGas h4)).trans
      (surplusKept_recordAccountRead _ e4.message.currentTarget)
    split at h
    · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
      cases h8
      obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
      cases h
      have c7 := chargeGas_sameContext h7
      have p7 := p4.trans (surplusKept_chargeGas h7)
      -- The current account has a nonce or code, and the adopted code hash is not empty.
      have hcode' : HasNonceOrCode e7.state e4.message.currentTarget := by
        rw [c7.state]
        simp only [recordAccountRead, c4.state, c4.message, c2.1, c2.2]
        exact hcode
      have hne := (validSource_eq_true hvalid).1
      rw [← c4.state] at hne
      refine paysSlots_of_surplusKept running
        ((?_ : SurplusKept evm { e7 with state := st }).trans
          ((surplusKept_pushWord h6).trans (kept _)))
      refine ⟨p7.1, p7.2.trans (le_of_eq ?_)⟩
      simp only [slotSurplus,
        nonceOrCodeFreshSlots_adoptCode hcode' hne (Base.mapError_ok_iff.mp hst)]
    · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
      cases h8
      obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact paysSlots_of_surplusKept running ((p4.trans (surplusKept_pushWord h6)).trans (kept _))
  · exact paysSlots_exceptionalHalt _ _ _

/-! ## APPROVE -/

/-- In a frame transaction with no nonce keys, the sender has a nonce or code, or no storage.

APPROVE may raise the nonce of that sender, and its slots then start to count. -/
def SenderStorageReady (txEnv : TransactionEnvironment fork) (state : State.TransactionState) :
    Prop :=
  -- Without it, take a sender with nonce 0, no code and a balance of 1 wei.
  --
  -- Let one of its slots hold 0 before the transaction and 1 now.
  --
  -- A payment approval counts that slot and charges no state gas, so the surplus drops.
  --
  -- No fresh slot at the sender is not enough, since a run can make one.
  --
  -- A creation at the address of the sender that reverts leaves the address created.
  --
  -- Its words before the transaction then read as 0, while its storage comes back.
  ∀ view, txEnv.frame = some view → view.env.tx.nonceKeys = [] →
    HasNonceOrCode state view.env.tx.sender ∨ ∀ key, state.getStorage view.env.tx.sender key = 0

/-- An approval keeps the state and the pool, or pays its nonce state gas from the pool.

It then consumes the nonce domain and lowers one balance. -/
private theorem attemptApproval_pool {state state' : State.TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    (state' = state ∧ pool' = pool) ∨ ∃ mid target value,
      nonceStateGas state view.env.tx ≤ pool ∧ pool' = pool - nonceStateGas state view.env.tx ∧
        FrameTransactions.consumeNonceSet fork state view.env.tx = .ok mid ∧
        mid.setAccountBalance fork target value = .ok state' := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (left; simp only [pure, ApprovalOutcome.approved.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩)
    | (right; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, rfl, -⟩ := h
       exact ⟨_, _, _, by omega, rfl, by assumption, by assumption⟩)

/-- A write of storage adds at most one counted slot, and none over a nonzero word. -/
private theorem card_setStorage_le {tx tx' : State.TransactionState} {address : Base.Address}
    {key : Base.Bytes32} {value : U256}
    (h : tx.setStorage address key value = .ok tx') :
    (nonceOrCodeFreshSlots tx').card ≤ (nonceOrCodeFreshSlots tx).card +
      (if tx.getStorage address key = 0 then 1 else 0) := by
  -- The write keeps every account and every word before the transaction.
  have hacc : ∀ other, HasNonceOrCode tx' other ↔ HasNonceOrCode tx other := fun other =>
    HasNonceOrCode.congr (by simp only [State.TransactionState.getAccount,
      State.TransactionState.getAccountOptional_setStorage h])
  have horig := State.TransactionState.getStorageOriginal_setStorage h
  -- A slot counted after the write was counted before, or is the written slot over a zero word.
  have hmem : ∀ a k, (a, k) ∈ nonceOrCodeFreshSlots tx' →
      (a, k) ∈ nonceOrCodeFreshSlots tx ∨
        ((a, k) = (address, key) ∧ tx.getStorage address key = 0) := by
    intro a k hm
    rw [mem_nonceOrCodeFreshSlots, hacc, horig] at hm
    rw [mem_nonceOrCodeFreshSlots]
    by_cases he : a = address ∧ k = key
    · obtain ⟨rfl, rfl⟩ := he
      by_cases hz : tx.getStorage a k = 0
      · exact .inr ⟨rfl, hz⟩
      · exact .inl ⟨hm.1, hm.2.1, hz⟩
    · rw [State.TransactionState.getStorage_setStorage_of_ne h (by tauto)] at hm
      exact .inl hm
  split
  · refine (Finset.card_le_card fun s hs => ?_).trans (Finset.card_insert_le (address, key) _)
    rcases hmem s.1 s.2 hs with h1 | h1
    · exact Finset.mem_insert_of_mem h1
    · exact Finset.mem_insert.mpr (.inl h1.1)
  · rename_i hne
    refine (Finset.card_le_card fun s hs => ?_).trans (Nat.le_add_right _ _)
    rcases hmem s.1 s.2 hs with h1 | h1
    · exact h1
    · exact absurd h1.2 hne

/-- The writes of the keyed nonces add at most one counted slot per key still unused. -/
private theorem card_foldlM_setStorage_le {sender : Base.Address} {value : U256}
    (hv : value ≠ 0) :
    ∀ (keys : List U256) (s s' : State.TransactionState),
      keys.foldlM (fun s key => s.setStorage FrameTransactions.NONCE_MANAGER
        (FrameTransactions.nonceSlot sender key) value) s = .ok s' →
      (nonceOrCodeFreshSlots s').card ≤ (nonceOrCodeFreshSlots s).card +
        (keys.filter fun key => FrameTransactions.currentNonceSeq s sender key = 0).length
  | [], s, s', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | key :: keys, s, s', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨s1, hs, h⟩ := Base.bind_ok_iff.mp h
    have ih := card_foldlM_setStorage_le hv keys s1 s' h
    have h1 := card_setStorage_le hs
    -- A key unused after the write was unused before, since the written word is not zero.
    have hle : (keys.filter fun k => FrameTransactions.currentNonceSeq s1 sender k = 0).length ≤
        (keys.filter fun k => FrameTransactions.currentNonceSeq s sender k = 0).length := by
      simp only [← List.countP_eq_length_filter]
      refine List.countP_mono_left fun k _ hk => ?_
      simp only [decide_eq_true_eq] at hk ⊢
      unfold FrameTransactions.currentNonceSeq at hk ⊢
      by_cases he : FrameTransactions.nonceSlot sender k = FrameTransactions.nonceSlot sender key
      · rw [he, State.TransactionState.getStorage_setStorage_self hs] at hk
        exact absurd (BitVec.eq_of_toNat_eq (by simpa using hk)) hv
      · rwa [State.TransactionState.getStorage_setStorage_of_ne hs (.inr he)] at hk
    have hz : (s.getStorage FrameTransactions.NONCE_MANAGER
        (FrameTransactions.nonceSlot sender key) = 0) ↔
        FrameTransactions.currentNonceSeq s sender key = 0 := by
      simp only [FrameTransactions.currentNonceSeq]
      exact ⟨fun h0 => by rw [h0]; rfl, fun h0 => BitVec.eq_of_toNat_eq (by simpa using h0)⟩
    rw [List.filter_cons]
    split at h1 <;> split <;> simp_all <;> omega

/-- The rise of the nonce of an account with a nonce or code, or with no storage, keeps the count.
-/
private theorem nonceOrCodeFreshSlots_incrementNonce_of_ready {tx tx' : State.TransactionState}
    {address : Base.Address}
    (hready : HasNonceOrCode tx address ∨ ∀ key, tx.getStorage address key = 0)
    (h : tx.incrementNonce fork address = .ok tx') :
    nonceOrCodeFreshSlots tx' = nonceOrCodeFreshSlots tx := by
  rcases hready with hc | hz
  · exact nonceOrCodeFreshSlots_incrementNonce hc h
  obtain ⟨-, hother⟩ := State.TransactionState.getAccount_incrementNonce h
  have horig := State.TransactionState.getStorageOriginal_modifyState h
  ext ⟨a, k⟩
  rw [mem_nonceOrCodeFreshSlots, mem_nonceOrCodeFreshSlots, horig,
    State.TransactionState.getStorage_modifyState h]
  by_cases ha : a = address
  · -- The account holds no storage, before the rise and after it.
    subst ha
    simp only [hz, ite_self, ne_eq, not_true_eq_false, and_false]
  · simp only [ha, false_and, ↓reduceIte,
      HasNonceOrCode.congr (by simp only [State.TransactionState.getAccount, hother a ha] :
        tx'.getAccount a = tx.getAccount a)]

/-- An approval adds no more counted slots than its nonce state gas pays for.

With no nonce keys, the sender must have a nonce or code, or no storage. -/
private theorem card_approved_le {state state' : State.TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (hready : view.env.tx.nonceKeys = [] →
      HasNonceOrCode state view.env.tx.sender ∨ ∀ key, state.getStorage view.env.tx.sender key = 0)
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    pool' ≤ pool ∧ STORAGE_SET_STATE_GAS * (((nonceOrCodeFreshSlots state').card : Int) -
      (nonceOrCodeFreshSlots state).card) ≤ ((pool - pool' : Nat) : Int) := by
  rcases attemptApproval_pool h with ⟨rfl, rfl⟩ | ⟨mid, target, value, hle, rfl, hc, hb⟩
  · simp
  refine ⟨Nat.sub_le _ _, ?_⟩
  -- The new balance keeps every nonce and every code.
  rw [nonceOrCodeFreshSlots_modifyState hb fun _ hf => by cases hf; exact ⟨rfl, rfl⟩,
    Nat.sub_sub_self hle]
  unfold FrameTransactions.consumeNonceSet at hc
  unfold nonceStateGas
  split at hc
  · -- With no keys, the rise of the nonce keeps the count.
    rename_i hk
    rw [nonceOrCodeFreshSlots_incrementNonce_of_ready (hready (List.isEmpty_iff.mp hk)) hc]
    simp
  · -- With keys, each key used for the first time adds at most one slot, and pays for it.
    rename_i hk
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    have hcard := card_foldlM_setStorage_le (sender := view.env.tx.sender) ?_ _ _ _ hc
    · unfold FrameTransactions.countFirstUses
      push_cast
      rw [Int.mul_sub]
      have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard)
        (Int.natCast_nonneg STORAGE_SET_STATE_GAS)
      push_cast at this
      rw [Int.mul_add] at this
      omega
    · -- The consumed sequence is at most 2^64, so its word is not zero.
      intro h0
      have hlt := view.env.tx.nonceSeq.toNat_lt
      by_cases hm : view.env.tx.nonceSeq.toNat = FrameTransactions.MAX_NONCE_SEQ
      · simp only [hm, ↓reduceIte] at h0
        have := congrArg BitVec.toNat h0
        simp [FrameTransactions.MAX_NONCE_SEQ] at this
      · simp only [hm, ↓reduceIte] at h0
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at this
        simp at this
        omega

/-- APPROVE from a running frame pays for its slots.

In a frame transaction with no nonce keys, the sender must have a nonce or code, or no storage.

Its state gas pays for each keyed-nonce slot that it writes for the first time. -/
private theorem paysSlots_approveStep {evm after : Evm fork StateGasMeter}
    (running : evm.running = true) (hready : SenderStorageReady evm.message.txEnv evm.state)
    (h : approveStep evm = .ok after) : PaysSlots evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  -- The pops and the charge of memory keep the surplus, the message and the state.
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  have pre := (((surplusKept_popWord h1).trans (surplusKept_popWord h2)).trans
    (surplusKept_popWord h3)).trans (surplusKept_chargeGasAndMemory h4)
  obtain ⟨view, hv, h⟩ := Base.bind_ok_iff.mp h
  have hview : evm.message.txEnv.frame = some view := c.message ▸ available_eq_ok hv
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- A refused approval reverts, so the frame fails.
  have failed : FailedFrame { e4 with running := false, error := some .revert } :=
    ⟨rfl, by simp, .inl rfl⟩
  split at h
  · cases h
  split at h
  · cases h
    exact .inl failed
  split at h
  · cases h
    exact .inl failed
  split at h
  · cases h
    exact .inl failed
  · cases h
  · cases h
  · rename_i state' pool' st happ
    obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
    cases h
    -- The approval charges the state gas that it drew from the pool.
    have g5 := stateGasUsed_chargeStateGas h5
    have s5 := (chargeStateGas_sameContext h5).state
    have err5 := (surplusKept_chargeStateGas h5).1
    rw [c.state] at happ
    obtain ⟨-, hcard⟩ := card_approved_le (hready view hview) happ
    refine PaysSlots.of_le running (err5.trans pre.1) (pre.2.trans ?_)
    have hs : (nonceOrCodeFreshSlots e4.state) = nonceOrCodeFreshSlots evm.state := by
      rw [c.state]
    unfold slotSurplus
    change _ ≤ e5.gas.stateGasUsed - _
    rw [g5, s5]
    simp only at hs ⊢
    rw [hs]
    rw [Int.mul_sub] at hcard
    omega

/-- APPROVE keeps the state, or writes it by an approval for the frame transaction that runs. -/
theorem approveStep_state {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) :
    after.state = evm.state ∨ ∃ view pool scope pool' st,
      evm.message.txEnv.frame = some view ∧
        attemptApproval fork evm.state view pool evm.substate.frame scope =
          .approved after.state pool' st := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  obtain ⟨view, hv, h⟩ := Base.bind_ok_iff.mp h
  have hview : evm.message.txEnv.frame = some view := c.message ▸ available_eq_ok hv
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    exact .inl c.state
  split at h
  · cases h
    exact .inl c.state
  split at h
  · cases h
    exact .inl c.state
  · cases h
  · cases h
  · rename_i happ
    obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    have s5 := (chargeStateGas_sameContext h5).state
    cases h
    rw [c.state, c.substate] at happ
    exact .inr ⟨view, _, _, _, _, hview, by rw [s5]; exact happ⟩

/-- Each instruction of a frame transaction but APPROVE keeps the surplus. -/
private theorem surplusKept_frameStep {op : Op}
    {step : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hf : frameStep fork op = some step) (hop : op ≠ .approve)
    {evm after : Evm fork StateGasMeter} (h : step evm = .ok after) : SurplusKept evm after := by
  unfold frameStep at hf
  split at hf
  · cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case approve => exact absurd rfl hop
    case txparam =>
      obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (((surplusKept_popWord h1).trans (surplusKept_chargeGas h2)).trans
        (surplusKept_pushWord h3) :)
    all_goals first
      | (obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
         cases h
         exact ((((surplusKept_popWord h1).trans (surplusKept_popWord h2)).trans
           (surplusKept_chargeGas h3)).trans (surplusKept_pushWord h4) :))
      | (obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨⟨_, _⟩, h4, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
         obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
         cases h
         exact ((((surplusKept_popWord h1).trans (surplusKept_popWord h2)).trans
           (surplusKept_popWord h3)).trans ((surplusKept_popWord h4).trans
           (surplusKept_chargeGasAndMemory h5)) :))
  · cases hf

/-- From Glamsterdam, each instruction that gives the next frame pays for its slots.

The frame must run, and its current account must have a nonce or code.

In a frame transaction with no nonce keys, the sender must have a nonce or code, or no storage. -/
theorem paysSlots_instruction (hfork : .glamsterdam ≤ fork) {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (running : evm.running = true)
    (hready : SenderStorageReady evm.message.txEnv evm.state)
    (hcode : HasNonceOrCode evm.state evm.message.currentTarget)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : PaysSlots evm after := by
  unfold instruction at hrun
  -- Every instruction but SSTORE, SELFDESTRUCT, SETCODEFROM and APPROVE charges only execution gas,
  -- or halts.
  --
  -- It keeps the state up to its reads, its transient storage and its logs.
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_stackOnlyStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_controlFlowStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_memoryDataStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  -- RETURN keeps the surplus, and REVERT stops the frame with an error, so the frame fails.
  · exact (surplusKept_returnOpStep hf h).elim (paysSlots_of_surplusKept running) .inl
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_environmentStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_accountStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case sload => exact paysSlots_of_surplusKept running (surplusKept_sloadStep h)
    case sstore => exact paysSlots_sstoreStep hfork running hcode h
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_transientStorageStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact paysSlots_of_surplusKept running (surplusKept_logOpStep hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact paysSlots_selfdestructStep running h
  rcases orElse_eq_some hrun with hf | hf
  rotate_left
  · cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact paysSlots_setcodefromStep running hcode h
  -- APPROVE pays for the keyed-nonce slots that it writes.
  by_cases hop : op = .approve
  · subst hop
    unfold frameStep at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact paysSlots_approveStep running hready h
    · cases hf
  · exact paysSlots_of_surplusKept running (surplusKept_frameStep hf hop h)

end EthLib.Execution.Evm
