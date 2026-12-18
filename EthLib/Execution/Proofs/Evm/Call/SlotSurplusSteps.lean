module

public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusParts

/-!
# Proofs: each instruction that gives the next frame pays for the slots it counts

From Glamsterdam, take an instruction that gives the next frame.

Only SSTORE and APPROVE change the counted slots.

The counted slots are the fresh slots of the accounts with a nonce or code.

Source: [EIP-8037][eip8037], the state gas of a new slot and its refill.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#specification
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
theorem keepsStuck_adoptCode (tx : TransactionState) {address other : Address}
    {codeHash : Base.Hash32} (hne : other ≠ address) :
    KeepsStuck other tx (tx.adoptCode address codeHash) := by
  have hso := TransactionState.sameOutside_adoptCode tx address codeHash other (by simpa using hne)
  refine .of_eq ?_ ?_ hso.2.1 fun key => ?_
  · unfold TransactionState.getAccount
    rw [hso.1]
  · unfold TransactionState.getAccount
    rw [hso.1]
  · -- The original word reads only the created accounts and the parent, which it keeps.
    obtain ⟨hp, -, -, hc, -⟩ := TransactionState.adoptCode_fields tx address codeHash
    unfold TransactionState.getStorageOriginal
    rw [hp, hc]

/-- A step in a frame at another address keeps the stuck slots, when it keeps the sender.

The frames have the same message. -/
theorem stuckFreshSlots_subset_of_keeps {Meter : Type} [GasMeter Meter] {a b : Evm fork Meter}
    (h : ∀ view, a.message.txEnv.frame = some view → a.message.currentTarget ≠ view.env.tx.sender →
      KeepsStuck view.env.tx.sender a.state b.state) :
    stuckFreshSlots fork a.message.txEnv a.message.currentTarget a.state ⊆
      stuckFreshSlots fork a.message.txEnv a.message.currentTarget b.state :=
  stuckFreshSlots_subset_of fun view hv _ hne => ⟨hne, h view hv hne⟩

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
  obtain ⟨-, k, _, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  -- The pops, the access and the read keep the surplus, the message and every account.
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have pre := (((surplusKept_popWord h1).trans (surplusKept_popWord h2)).trans
    (surplusKept_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k))).trans
    (surplusKept_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes k))
  -- The access to the slot changes only the substate.
  obtain ⟨keys, hk⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes k)
  dsimp only at h
  rw [hk] at h pre
  rcases h with ⟨e4, e5, st, h4, h5, -, hst, rfl⟩ | ⟨e, -, rfl⟩
  · -- The charge of the slot is a charge of state gas, and may record its owner.
    obtain ⟨mid, owner, hc5, he5⟩ := chargeSlotStateGas_eq_ok h5
    subst he5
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
  by_cases hframe : evm.message.txEnv.frame.isSome = true
  · -- In a frame transaction, SELFDESTRUCT reverts with no output.
    simp only [hframe, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .inl ⟨rfl, by simp [revertWithoutOutput], .inl rfl⟩
  simp only [hframe, Bool.false_eq_true, ↓reduceIte] at h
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
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    -- The move of the balance keeps the counted slots, and the frame stops.
    have hslots := nonceOrCodeFreshSlots_selfdestructTransfer run.stateOk
    refine PaysSlots.of_le running paid.1 (paid.2.trans (slotSurplus_le_of rfl ?_
      (stuckFreshSlots_subset_of_keeps fun _ _ _ =>
        keepsStuck_selfdestructTransfer run.stateOk _)))
    dsimp only
    rw [hslots]
  · exact paysSlots_exceptionalHalt _ _ _

/-- The record of an indicator keeps every account, slot and word, so it keeps the surplus. -/
private theorem surplusKept_selfDelegate (evm : Evm fork StateGasMeter) (delegate : Address) :
    SurplusKept evm
      { evm with state := selfDelegateState evm.state evm.message.currentTarget delegate } := by
  have hacc := getAccount_selfDelegateState evm.state evm.message.currentTarget delegate
  have hwords : ∀ address key, (selfDelegateState evm.state evm.message.currentTarget
        delegate).getStorage address key = evm.state.getStorage address key ∧
      (selfDelegateState evm.state evm.message.currentTarget delegate).getStorageOriginal
        address key = evm.state.getStorageOriginal address key := by
    intro address key
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact ⟨rfl, rfl⟩
  have hfresh : nonceOrCodeFreshSlots (selfDelegateState evm.state evm.message.currentTarget
      delegate) = nonceOrCodeFreshSlots evm.state :=
    nonceOrCodeFreshSlots_congr (fun address => HasNonceOrCode.congr (hacc address))
      fun address _ key => hwords address key
  refine ⟨rfl, slotSurplus_le_of rfl (le_of_eq (by rw [hfresh])) ?_⟩
  refine stuckFreshSlots_subset_of_keeps fun view _ _ => ?_
  intro hn hc
  exact ⟨by rw [hacc]; exact hn, by rw [hacc]; exact hc, fun key => (hwords _ key).1,
    fun key => (hwords _ key).2⟩

/-- SETSELFDELEGATE from a running frame pays for its slots.

It only records an indicator, which changes no account and no slot. -/
private theorem paysSlots_setselfdelegateStep {evm after : Evm fork StateGasMeter}
    (running : evm.running = true) (h : setselfdelegateStep fork evm = .ok after) :
    PaysSlots evm after := by
  obtain ⟨-, word, popped, charged, code, paid, h1, h2, -, -, -, h3, rfl⟩ :=
    setselfdelegateStep_eq_ok h
  have pre := ((surplusKept_popWord h1).trans (surplusKept_chargeGas h2)).trans
    (surplusKept_chargeGas h3)
  -- The end of the frame keeps the error, the gas, the state and the message.
  exact paysSlots_of_surplusKept running ((pre.trans (surplusKept_selfDelegate _ _)).trans
    ⟨rfl, le_rfl⟩)

/-! ## APPROVE -/

/-- The rise of the nonce of an account with neither a nonce nor code adds only stuck slots.

That holds from Hegotá, for a frame at another address. -/
private theorem nonceOrCodeFreshSlots_subset_of_incrementNonce (hfork : .hegota ≤ fork)
    {txEnv : TransactionEnvironment fork} {view : FrameView} {here : Address}
    {state mid state' : TransactionState} (hv : txEnv.frame = some view)
    (hne : here ≠ view.env.tx.sender)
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
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hfork, hne, hn', hcode'⟩), Finset.mem_filter]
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
  -- The rise of the nonce adds no counted slot.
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
      stuckFreshSlots_subset_of fun _ hv' _ hne => by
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
        absurd h'.2.2.1 (by rw [(not_hasNonceOrCode_iff.mp hnc).1]; decide))
    have hsub := nonceOrCodeFreshSlots_subset_of_incrementNonce hfork hv hne hnc hc hbal hkeep
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hzero, Finset.card_empty]
    omega

/-- From Hegotá, APPROVE from a running frame pays for its slots.

The frame runs at an account with a nonce or code.

A slot that it starts to count at the sender is stuck. -/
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
  -- Take an instruction other than SSTORE, SELFDESTRUCT, SETSELFDELEGATE and APPROVE.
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
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact paysSlots_setselfdelegateStep running h
  -- APPROVE counts only stuck slots at the sender.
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
