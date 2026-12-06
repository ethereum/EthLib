module

public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusParts

/-!
# Proofs: each instruction that gives the next frame pays for the slots it counts

From Glamsterdam, an instruction that gives the next frame changes the counted slots only by SSTORE.

The counted slots are the fresh slots of the accounts with a nonce or code.

Source: [EIP-8037][eip8037], the state gas of a new slot and its refill.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#specification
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

/-- Two frames have the same surplus when the net state gas and the count change alike.

The net state gas changes by a charge less a refill.

The count changes by that amount, in units of the state gas of a new slot. -/
private theorem slotSurplus_eq_of_net {a b : Evm fork StateGasMeter} {refill charge : Nat}
    (hgas : b.gas.stateGasUsed = a.gas.stateGasUsed - refill + charge)
    (hnet : (charge : Int) - refill = STORAGE_SET_STATE_GAS *
      (((nonceOrCodeFreshSlots b.state).card : Int) - (nonceOrCodeFreshSlots a.state).card)) :
    slotSurplus a = slotSurplus b := by
  unfold slotSurplus
  rw [hgas]
  rw [Int.mul_sub] at hnet
  omega

/-- Outside a frame transaction, the refill of a slot is a refill of state gas. -/
private theorem refillSlotStateGas_of_plain {evm : Evm fork StateGasMeter}
    (plain : evm.message.txEnv.frame = none) (address : Base.Address) (key : Base.Bytes32)
    (amount : Nat) : refillSlotStateGas evm address key amount = refillStateGas evm amount := by
  unfold refillSlotStateGas
  rw [plain]

/-- Outside a frame transaction, the charge of a slot is a charge of state gas. -/
private theorem chargeSlotStateGas_of_plain {evm : Evm fork StateGasMeter}
    (plain : evm.message.txEnv.frame = none) (address : Base.Address) (key : Base.Bytes32)
    (amount : Nat) : chargeSlotStateGas evm address key amount = chargeStateGas evm amount := by
  unfold chargeSlotStateGas
  cases hc : chargeStateGas evm amount with
  | error e => rfl
  | ok mid =>
    have hm : mid.message.txEnv.frame = none := by
      rw [(chargeStateGas_sameContext hc).message]
      exact plain
    simp only [bind, Except.bind, hm]
    rfl

/-- From Glamsterdam, SSTORE pays for its slots.

The frame must run, and its current account must have a nonce or code.

The transaction must not be a frame transaction, where a refill may go to an earlier frame. -/
private theorem paysSlots_sstoreStep (hfork : .glamsterdam ≤ fork)
    {evm after : Evm fork StateGasMeter} (running : evm.running = true)
    (plain : evm.message.txEnv.frame = none)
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
    obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
    have p2 : e2.message.txEnv.frame = none := by
      rw [c2.message]
      exact plain
    rw [refillSlotStateGas_of_plain ?p] at h4
    case p => exact p2
    have p4 : e4.message.txEnv.frame = none := by
      rw [(chargeGas_sameContext h4).message]
      exact p2
    rw [chargeSlotStateGas_of_plain p4] at h5
    split at h
    · cases h
    obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
    cases h
    -- The refill lowers the net state gas, the charge keeps it, and the state gas raises it.
    have g4 := stateGasUsed_chargeGas h4
    have g5 := stateGasUsed_chargeStateGas h5
    have s5 := (chargeStateGas_sameContext h5).state.trans (chargeGas_sameContext h4).state
    rw [s5] at hst
    have err5 := (surplusKept_chargeStateGas h5).1.trans (surplusKept_chargeGas h4).1
    -- SSTORE writes the storage of the current account, which has a nonce or code.
    have hcode' : HasNonceOrCode
        (e2.state.recordStorageRead e2.message.currentTarget (U256.toBeBytes k))
        e2.message.currentTarget := by
      rw [c2.message, c2.state]
      exact hcode
    -- Its state gas net of its refill pays for the slots that it adds.
    have hnet := sstoreStateGas_sub_sstoreStateRefill_of_hasNonceOrCode hfork hcode'
      (Base.mapError_ok_iff.mp hst)
    refine PaysSlots.of_le running (err5.trans pre.1) (pre.2.trans (le_of_eq ?_))
    rw [g4] at g5
    exact slotSurplus_eq_of_net
      (g5.trans (congrArg (· + _) (StateGasMeter.stateGasUsed_refill _ _))) hnet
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

APPROVE writes the state in a frame transaction, by EIP-8141, so the transaction is not one. -/
theorem paysSlots_instruction (hfork : .glamsterdam ≤ fork) {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (running : evm.running = true)
    (plain : evm.message.txEnv.frame = none)
    (hcode : HasNonceOrCode evm.state evm.message.currentTarget)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : PaysSlots evm after := by
  unfold instruction at hrun
  -- Every instruction other than SSTORE and SELFDESTRUCT charges only execution gas, or halts.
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
    case sstore => exact paysSlots_sstoreStep hfork running plain hcode h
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
  -- APPROVE runs only in a frame transaction.
  by_cases hop : op = .approve
  · subst hop
    unfold frameStep at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      obtain ⟨-, -, -, -, view, hv⟩ := approveStep_eq_ok h
      rw [plain] at hv
      cases hv
    · cases hf
  · exact paysSlots_of_surplusKept running (surplusKept_frameStep hf hop h)

end EthLib.Execution.Evm
