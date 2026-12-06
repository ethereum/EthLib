module

public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusParts

/-!
# Proofs: each instruction that gives the next frame pays for the slots it counts

From Glamsterdam, take an instruction that gives the next frame.

Only SSTORE and APPROVE change the counted slots.

The counted slots are the fresh slots of the accounts with a nonce or code.

Source: [EIP-8037][eip8037], the state gas of a new slot and its refill.

Source: [EIP-8250][eip8250], the keyed nonces that APPROVE writes and their state gas.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#specification
[eip8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-consumption
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (Account EMPTY_ACCOUNT EMPTY_CODE_HASH StateError TransactionState)
open GasCosts

variable {fork : Fork}

/-! ## The writes that keep the sender -/

/-- A change of an account keeps `other` when, at `other`, it lowers no nonce and keeps the code.

The change deletes an account only when it is empty, and `other` keeps a nonce. -/
theorem keepsStuck_modifyState {tx tx' : TransactionState} {address other : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx')
    (hf : other = address → ∀ account, f (tx.getAccount address) = .ok account →
      (tx.getAccount address).nonce ≤ account.nonce ∧
        account.codeHash = (tx.getAccount address).codeHash) :
    KeepsStuck other tx tx' := by
  intro hn hc
  obtain ⟨account, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  have hacc : 1 ≤ (tx'.getAccount other).nonce ∧
      (tx'.getAccount other).codeHash = EMPTY_CODE_HASH := by
    by_cases ho : other = address
    · subst ho
      obtain ⟨h1, h2⟩ := hf rfl account hfa
      rw [hself]
      exact ⟨Nat.le_trans hn h1, h2.trans hc⟩
    · rw [hother other ho]
      exact ⟨hn, hc⟩
  refine ⟨hacc.1, hacc.2, fun key => ?_, fun key => by
    rw [TransactionState.getStorageOriginal_modifyState h]⟩
  rw [TransactionState.getStorage_modifyState h]
  -- A deleted account reads as the empty account, which has nonce 0.
  have hkept : ¬(other = address ∧ tx'.getAccountOptional address = none) := by
    rintro ⟨rfl, hnone⟩
    have hempty : tx'.getAccount other = EMPTY_ACCOUNT := by
      simp only [TransactionState.getAccount, hnone, Option.getD_none]
    have := hacc.1
    rw [hempty] at this
    exact absurd this (by decide)
  simp only [hkept, ↓reduceIte]

/-- The rise of a nonce keeps every account. -/
theorem keepsStuck_incrementNonce {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') (other : Address) : KeepsStuck other tx tx' :=
  keepsStuck_modifyState h fun _ _ hf => by
    cases hf
    exact ⟨Nat.le_succ _, rfl⟩

/-- A new balance keeps every account. -/
theorem keepsStuck_setAccountBalance {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.setAccountBalance fork address amount = .ok tx') (other : Address) :
    KeepsStuck other tx tx' :=
  keepsStuck_modifyState h fun _ _ hf => by
    cases hf
    exact ⟨Nat.le_refl _, rfl⟩

/-- A move of ether keeps every account. -/
theorem keepsStuck_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') (other : Address) :
    KeepsStuck other tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (keepsStuck_modifyState h1 fun _ _ hf => by
    rw [Account.debit_frame hf]
    exact ⟨Nat.le_refl _, rfl⟩).trans (keepsStuck_modifyState h2 fun _ _ hf => by
    rw [Account.credit_frame hf]
    exact ⟨Nat.le_refl _, rfl⟩)

/-- The move of the balance of a destroyed account keeps every account. -/
theorem keepsStuck_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') (other : Address) :
    KeepsStuck other tx tx' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (keepsStuck_moveEther h1 other).trans (keepsStuck_setAccountBalance h other)
    · cases h
      exact keepsStuck_moveEther h1 other
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (keepsStuck_modifyState h1 fun _ _ hf => by
      rw [Account.credit_frame hf]
      exact ⟨Nat.le_refl _, rfl⟩).trans (keepsStuck_setAccountBalance h other)

/-- A write of storage keeps every other account. -/
theorem keepsStuck_setStorage {tx tx' : TransactionState} {address other : Address}
    {key : Bytes32} {value : U256} (h : tx.setStorage address key value = .ok tx')
    (hne : other ≠ address) : KeepsStuck other tx tx' := by
  have hso := (TransactionState.sameOutside_setStorage h) other (by simpa using hne)
  refine .of_eq ?_ ?_ hso.2.1 fun key => by rw [TransactionState.getStorageOriginal_setStorage h]
  · unfold TransactionState.getAccount
    rw [hso.1]
  · unfold TransactionState.getAccount
    rw [hso.1]

/-- An adoption of code keeps every other account. -/
theorem keepsStuck_adoptCode {tx tx' : TransactionState} {address other : Address}
    {codeHash : Base.Hash32} (h : tx.adoptCode fork address codeHash = .ok tx')
    (hne : other ≠ address) : KeepsStuck other tx tx' := by
  obtain ⟨mid, hmid, rfl⟩ := TransactionState.adoptCode_eq_ok h
  exact (keepsStuck_modifyState hmid fun ho => absurd ho hne : KeepsStuck other tx mid)

/-- A step in a frame at another address keeps the stuck slots, when it keeps the sender.

The frames have the same message. -/
theorem stuckFreshSlots_subset_of_keeps {Meter : Type} [GasMeter Meter] {a b : Evm fork Meter}
    (h : ∀ view, a.message.txEnv.frame = some view → a.message.currentTarget ≠ view.env.tx.sender →
      KeepsStuck view.env.tx.sender a.state b.state) :
    stuckFreshSlots fork a.message.txEnv a.message.currentTarget a.state ⊆
      stuckFreshSlots fork a.message.txEnv a.message.currentTarget b.state :=
  stuckFreshSlots_subset_of fun view hv _ _ hne => ⟨hne, h view hv hne⟩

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

The count changes by that charge less that refill, in units of the state gas of a new slot.

The later frame keeps the message and each stuck slot. -/
private theorem slotSurplus_le_of_net {a b : Evm fork StateGasMeter} {refill charge : Nat}
    (hm : b.message = a.message)
    (hs : stuckFreshSlots fork a.message.txEnv a.message.currentTarget a.state ⊆
      stuckFreshSlots fork a.message.txEnv a.message.currentTarget b.state)
    (hgas : a.gas.stateGasUsed - refill + charge ≤ b.gas.stateGasUsed)
    (hnet : (charge : Int) - refill = STORAGE_SET_STATE_GAS *
      (((nonceOrCodeFreshSlots b.state).card : Int) - (nonceOrCodeFreshSlots a.state).card)) :
    slotSurplus a ≤ slotSurplus b :=
  slotSurplus_le_of hm (by rw [Int.mul_sub] at hnet; omega) hs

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
    refine slotSurplus_le_of_net ?_ ?_ ?_ hnet
    · have m5 := (chargeStateGas_sameContext hc5).message.trans (chargeGas_sameContext h4).message
      rw [← hR] at m5
      simp only [message_refillSlotStateGas] at m5
      exact m5
    · -- SSTORE writes the account of the frame, so it keeps the sender of another frame.
      exact stuckFreshSlots_subset_of_keeps fun _ _ hne =>
        keepsStuck_setStorage (Base.mapError_ok_iff.mp hst) (Ne.symm hne)
    · exact (Int.add_le_add_right g4 _).trans_eq g5.symm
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
    refine PaysSlots.of_le running paid.1 (paid.2.trans (slotSurplus_le_of rfl ?_
      (stuckFreshSlots_subset_of_keeps fun _ _ _ => keepsStuck_selfdestructTransfer hst _)))
    dsimp only
    rw [hslots]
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
      have hst' := Base.mapError_ok_iff.mp hst
      refine ⟨p7.1, p7.2.trans (slotSurplus_le_of rfl ?_
        (stuckFreshSlots_subset_of_keeps fun _ _ hne' => keepsStuck_adoptCode hst' ?_))⟩
      · dsimp only
        rw [nonceOrCodeFreshSlots_adoptCode hcode' hne hst']
      · intro heq
        apply hne'
        rw [c7.message, heq]
        rfl
    · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
      cases h8
      obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact paysSlots_of_surplusKept running ((p4.trans (surplusKept_pushWord h6)).trans (kept _))
  · exact paysSlots_exceptionalHalt _ _ _

/-! ## APPROVE -/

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

/-- A frame transaction with nonce keys has no stuck slot. -/
private theorem stuckFreshSlots_of_keys {txEnv : TransactionEnvironment fork} {view : FrameView}
    (hv : txEnv.frame = some view) (hk : view.env.tx.nonceKeys ≠ []) (here : Address)
    (state : TransactionState) : stuckFreshSlots fork txEnv here state = ∅ := by
  unfold stuckFreshSlots
  rw [hv]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hk h.2.1)

/-- The rise of the nonce of an account with neither a nonce nor code adds only stuck slots.

That holds from Hegotá, with no nonce keys, for a frame at another address. -/
private theorem nonceOrCodeFreshSlots_subset_of_incrementNonce (hfork : .hegota ≤ fork)
    {txEnv : TransactionEnvironment fork} {view : FrameView} {here : Address}
    {state mid state' : TransactionState} (hv : txEnv.frame = some view)
    (hkeys : view.env.tx.nonceKeys = []) (hne : here ≠ view.env.tx.sender)
    (hnc : ¬HasNonceOrCode state view.env.tx.sender)
    (hc : state.incrementNonce fork view.env.tx.sender = .ok mid)
    (hfresh : nonceOrCodeFreshSlots state' = nonceOrCodeFreshSlots mid)
    (hkeep : KeepsStuck view.env.tx.sender mid state') :
    nonceOrCodeFreshSlots state' ⊆
      nonceOrCodeFreshSlots state ∪ stuckFreshSlots fork txEnv here state' := by
  obtain ⟨hself, hother⟩ := TransactionState.getAccount_incrementNonce hc
  obtain ⟨hn0, hcode⟩ := not_hasNonceOrCode_iff.mp hnc
  -- The sender gets nonce 1 and keeps no code.
  obtain ⟨hn', hcode', -, -⟩ := hkeep (by rw [hself]; exact Nat.le_add_left _ _)
    (by rw [hself]; exact hcode)
  intro ⟨address, key⟩ hmem
  rw [Finset.mem_union]
  by_cases ho : address = view.env.tx.sender
  · -- A fresh slot of the sender is stuck now.
    right
    unfold stuckFreshSlots
    rw [hv]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hfork, hkeys, hne, hn', hcode'⟩), Finset.mem_filter]
    exact ⟨hmem, ho⟩
  · -- Any other account keeps its nonce, its code and its words.
    left
    rw [hfresh, mem_nonceOrCodeFreshSlots] at hmem
    rw [mem_nonceOrCodeFreshSlots]
    have hacc : mid.getAccount address = state.getAccount address := by
      unfold TransactionState.getAccount
      rw [hother address ho]
    rw [HasNonceOrCode.congr hacc, TransactionState.getStorageOriginal_modifyState hc,
      TransactionState.getStorage_modifyState hc] at hmem
    simp only [ho, false_and, ↓reduceIte] at hmem
    exact hmem

/-- An approval adds no more counted slots than its nonce state gas pays for.

That holds from Hegotá, for a frame at an account with a nonce or code. -/
private theorem card_approved_le (hfork : .hegota ≤ fork) {txEnv : TransactionEnvironment fork}
    {here : Address} {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat} (hv : txEnv.frame = some view)
    (hhere : HasNonceOrCode state here)
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    pool' ≤ pool ∧ STORAGE_SET_STATE_GAS *
      ((((nonceOrCodeFreshSlots state').card : Int) -
          (stuckFreshSlots fork txEnv here state').card) -
        (((nonceOrCodeFreshSlots state).card : Int) -
          (stuckFreshSlots fork txEnv here state).card)) ≤ ((pool - pool' : Nat) : Int) := by
  rcases attemptApproval_pool h with ⟨rfl, rfl, -⟩ | ⟨mid, target, value, hle, rfl, hc, hb, -, -⟩
  · simp
  refine ⟨Nat.sub_le _ _, ?_⟩
  -- The new balance keeps every nonce and every code.
  have hbal : nonceOrCodeFreshSlots state' = nonceOrCodeFreshSlots mid :=
    nonceOrCodeFreshSlots_modifyState hb fun _ hf => by cases hf; exact ⟨rfl, rfl⟩
  rw [Nat.sub_sub_self hle]
  unfold FrameTransactions.consumeNonceSet at hc
  unfold nonceStateGas
  split at hc
  · -- With no keys, the rise of the nonce adds no counted slot.
    rename_i hk
    have hkeys : view.env.tx.nonceKeys = [] := List.isEmpty_iff.mp hk
    have hkeep : KeepsStuck view.env.tx.sender mid state' := keepsStuck_setAccountBalance hb _
    suffices hle : ((nonceOrCodeFreshSlots state').card : Int) -
        (stuckFreshSlots fork txEnv here state').card ≤
        ((nonceOrCodeFreshSlots state).card : Int) - (stuckFreshSlots fork txEnv here state).card by
      have := Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg STORAGE_SET_STATE_GAS)
      rw [Int.mul_sub STORAGE_SET_STATE_GAS]
      exact Int.le_trans (by omega) (Int.natCast_nonneg _)
    by_cases hnc : HasNonceOrCode state view.env.tx.sender
    · -- A sender with a nonce or code counts the same slots, and keeps its stuck slots.
      have hfresh := hbal.trans (nonceOrCodeFreshSlots_incrementNonce hnc hc)
      have hstuck :
          stuckFreshSlots fork txEnv here state ⊆ stuckFreshSlots fork txEnv here state' :=
        stuckFreshSlots_subset_of fun _ hv' _ _ hne => by
          rw [hv] at hv'
          cases hv'
          exact ⟨hne, (keepsStuck_incrementNonce hc _).trans hkeep⟩
      have := Finset.card_le_card hstuck
      rw [hfresh]
      omega
    · -- A sender with neither had no stuck slot, and each slot it adds is stuck.
      have hne : here ≠ view.env.tx.sender := fun heq => hnc (heq ▸ hhere)
      have hzero : stuckFreshSlots fork txEnv here state = ∅ := by
        unfold stuckFreshSlots
        rw [hv]
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h' =>
          absurd h'.2.2.2.1 (by rw [(not_hasNonceOrCode_iff.mp hnc).1]; decide))
      have hsub :=
        nonceOrCodeFreshSlots_subset_of_incrementNonce hfork hv hkeys hne hnc hc hbal hkeep
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hzero, Finset.card_empty]
      omega
  · -- With keys, no slot is stuck, and each key used for the first time pays for its slot.
    rename_i hk
    have hk' : view.env.tx.nonceKeys ≠ [] := fun he => hk (by rw [he]; rfl)
    rw [stuckFreshSlots_of_keys hv hk', stuckFreshSlots_of_keys hv hk', Finset.card_empty,
      Int.natCast_zero, Int.sub_zero, Int.sub_zero, hbal]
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

/-- From Hegotá, APPROVE from a running frame pays for its slots.

The frame runs at an account with a nonce or code.

Its state gas pays for each keyed-nonce slot that it writes for the first time.

With no nonce keys, a slot that it starts to count at the sender is stuck. -/
private theorem paysSlots_approveStep (hfork : .hegota ≤ fork) {evm after : Evm fork StateGasMeter}
    (running : evm.running = true) (hcode : HasNonceOrCode evm.state evm.message.currentTarget)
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
    have m5 := (chargeStateGas_sameContext h5).message
    rw [c.state] at happ
    obtain ⟨-, hcard⟩ := card_approved_le hfork hview hcode happ
    refine PaysSlots.of_le running (err5.trans pre.1) (pre.2.trans ?_)
    unfold slotSurplus
    rw [g5, s5, m5]
    simp only
    rw [c.state, c.message]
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

/-- From Glamsterdam, each instruction that gives the next frame pays for its slots.

The frame must run, and its current account must have a nonce or code.

The surplus leaves out the stuck slots, which APPROVE may add at the sender. -/
theorem paysSlots_instruction (hfork : .glamsterdam ≤ fork) {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (running : evm.running = true)
    (hcode : HasNonceOrCode evm.state evm.message.currentTarget)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : PaysSlots evm after := by
  unfold instruction at hrun
  -- Take an instruction other than SSTORE, SELFDESTRUCT, SETCODEFROM and APPROVE.
  --
  -- It charges only execution gas, or halts.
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
      exact paysSlots_approveStep (by assumption) running hcode h
    · cases hf
  · exact paysSlots_of_surplusKept running
      (surplusKept_chargeRules.frameStep_keeps_of_ne_approve hf hop h)

end EthLib.Execution.Evm
