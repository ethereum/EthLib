module

public import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage
public import EthLib.Execution.Proofs.Evm.Call.StateGasRestore
public import EthLib.Execution.Proofs.Evm.Instructions.StorageStateGas

/-!
# Proofs: the state gas that a run uses, step by step

Under the meter of [EIP-8037][eip8037], the state gas used less that of the fresh slots is a ledger.

From Glamsterdam, SSTORE keeps the ledger.

Each other instruction that is no call, creation or SELFDESTRUCT keeps the state gas and the slots.

A call that makes no new account adds the state gas that its child used to that of its caller.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-- The state gas that a frame has used, less the state gas of a new slot per fresh slot. -/
def slotLedger (evm : Evm fork StateGasMeter) : Int :=
  -- A fresh slot holds a nonzero word that was zero before the transaction, over all accounts.
  evm.gas.stateGasUsed - STORAGE_SET_STATE_GAS * evm.state.freshSlots.card

/-- The frame `b` keeps the error, the state gas used and the fresh slots of the frame `a`. -/
def UsedKept (a b : Evm fork StateGasMeter) : Prop :=
  b.error = a.error ∧ b.gas.stateGasUsed = a.gas.stateGasUsed ∧
    b.state.freshSlots = a.state.freshSlots

/-- The frame `b` ends with no error only after a frame `a` with none, and keeps its ledger. -/
def LedgerKept (a b : Evm fork StateGasMeter) : Prop :=
  b.error = none → a.error = none ∧ slotLedger b = slotLedger a

/-! ## The relations -/

/-- A frame keeps its own ledger. -/
theorem LedgerKept.refl (evm : Evm fork StateGasMeter) : LedgerKept evm evm :=
  fun ok => ⟨ok, rfl⟩

/-- Two steps that keep the ledger keep it together. -/
theorem LedgerKept.trans {a b c : Evm fork StateGasMeter} (hab : LedgerKept a b)
    (hbc : LedgerKept b c) : LedgerKept a c := fun ok =>
  -- The middle frame has no error, so the first has none.
  let ⟨okb, hb⟩ := hbc ok
  let ⟨oka, ha⟩ := hab okb
  ⟨oka, hb.trans ha⟩

/-- A frame that keeps the state gas used and the fresh slots keeps the ledger. -/
theorem UsedKept.ledgerKept {a b : Evm fork StateGasMeter} (h : UsedKept a b) :
    LedgerKept a b := fun ok =>
  ⟨h.1 ▸ ok, by simp only [slotLedger, h.2.1, h.2.2]⟩

/-- An exceptional halt keeps the ledger of every frame: it ends with an error. -/
theorem ledgerKept_exceptionalHalt (a evm : Evm fork StateGasMeter) (e : EvmError) :
    LedgerKept a (exceptionalHalt evm e) := fun ok => by
  simp [exceptionalHalt] at ok

/-- A state with more reads has the same fresh slots. -/
theorem freshSlots_of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    tx'.freshSlots = tx.freshSlots := by
  -- The reads are the only fields that change.
  rw [h.rest]
  rfl

/-- Each part of an instruction that charges only execution gas keeps the state gas and slots. -/
theorem usedKept_chargeRules : ChargeRules (fork := fork) UsedKept where
  trans hab hbc := ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩
  static h gas error _ := ⟨error, by rw [gas], freshSlots_of_readsMore h.tracker⟩
  charge h := by
    -- A charge of execution gas lowers only the gas left.
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp h
    exact ⟨rfl, rfl, rfl⟩
  chargeMemory h := by
    -- So does the charge for memory, and the growth of memory leaves the state alone.
    obtain ⟨_, hm, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm
    exact ⟨rfl, rfl, rfl⟩
  -- Transient storage holds no slot.
  tstore _ _ _ _ := ⟨rfl, rfl, rfl⟩
  log _ _ := ⟨rfl, rfl, rfl⟩

/-! ## The instructions -/

/-- An instruction that is no SSTORE or SELFDESTRUCT keeps the state gas used and the slots.

It must end with no error, and calls and creations are no such instructions. -/
theorem usedKept_instruction {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (sstore : op ≠ .sstore)
    (selfdestruct : op ≠ .selfdestruct) (hrun : instruction fork op = some run)
    (h : run evm = .ok after) (ok : after.error = none) : UsedKept evm after := by
  have rules := usedKept_chargeRules (fork := fork)
  apply instruction_cases hrun <;> intro hf
  -- These instructions charge only execution gas, write transient storage, or append a log.
  · exact rules.stackOnlyStep_keeps hf h
  · exact rules.controlFlowStep_keeps hf h
  · exact rules.memoryDataStep_keeps hf h
  -- REVERT ends with an error.
  · rcases rules.returnOpStep_keeps hf h with r | ⟨mid, -, -, rfl⟩
    · exact r
    · simp at ok
  · exact rules.environmentStep_keeps hf h
  · exact rules.accountStep_keeps hf h
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case sload => exact rules.sloadStep_keeps h
    case sstore => exact absurd rfl sstore
  · exact rules.transientStorageStep_keeps hf h
  · exact rules.logOpStep_keeps hf h
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd rfl selfdestruct

/-- SSTORE that ends with no error pops a key and a word, and writes the word at the key.

The write is to a state with more reads than the first frame. -/
private theorem sstoreStep_write {evm after : Evm fork StateGasMeter}
    -- SSTORE runs and ends with no error.
    (h : sstoreStep evm = .ok after) (ok : after.error = none) :
    -- It pops the key and then the word.
    ∃ word new e1 e2 tx, popWord evm = .ok (word, e1) ∧ popWord e1 = .ok (new, e2) ∧
      -- The write is to a state with more reads.
      evm.state.ReadsMore tx ∧
      -- The write at the key, in the current account, gives the state of the last frame.
      tx.setStorage evm.message.currentTarget (U256.toBeBytes word) new = .ok after.state ∧
      after.error = evm.error ∧
      -- The words of the slot before the transaction and now give the charge and the refill.
      after.gas.stateGasUsed = evm.gas.stateGasUsed +
        sstoreStateGas fork (tx.getStorageOriginal evm.message.currentTarget (U256.toBeBytes word))
          (tx.getStorage evm.message.currentTarget (U256.toBeBytes word)) new -
        sstoreStateRefill fork
          (tx.getStorageOriginal evm.message.currentTarget (U256.toBeBytes word))
          (tx.getStorage evm.message.currentTarget (U256.toBeBytes word)) new := by
  obtain ⟨-, word, e1, new, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have rules := usedKept_chargeRules (fork := fork)
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  -- The pops, the access to the slot and the record of its read keep the state gas used.
  have pre := rules.trans (rules.trans (rules.popWord_keeps h1) (rules.popWord_keeps h2))
    (rules.trans (rules.accessStorageKey_keeps e2 e2.message.currentTarget (U256.toBeBytes word))
      (rules.recordStorageRead_keeps _ e2.message.currentTarget (U256.toBeBytes word)))
  obtain ⟨keys, hk⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes word)
  dsimp only at h
  rw [hk] at h pre
  rcases h with ⟨e4, e5, st, h4, h5, -, hst, rfl⟩ | ⟨e, -, rfl⟩
  · -- The refill lowers the state gas used, the charge keeps it, and the state gas raises it.
    have g4 := (rules.chargeGas_keeps h4).2.1
    have err4 := (rules.chargeGas_keeps h4).1
    have s4 := (chargeGas_sameContext h4).state
    obtain ⟨gas5, hg5, h5⟩ := Base.bind_ok_iff.mp h5
    cases h5
    have g5 := StateGasMeter.stateGasUsed_chargeState hg5
    refine ⟨word, new, e1, e2, e2.state.recordStorageRead e2.message.currentTarget
      (U256.toBeBytes word), h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [← c2.state]
      exact .recordStorageRead _ _ _
    · have hw := Base.mapError_ok_iff.mp hst
      rw [s4] at hw
      rw [← c2.message]
      exact hw
    · exact err4.trans pre.1
    · rw [← c2.message]
      simp only [advance] at g5 ⊢
      rw [g5, g4]
      have hr := StateGasMeter.stateGasUsed_refill e2.gas
        (sstoreStateRefill fork (e2.state.getStorageOriginal e2.message.currentTarget
          (U256.toBeBytes word)) (e2.state.getStorage e2.message.currentTarget
            (U256.toBeBytes word)) new)
      have hp := pre.2.1
      simp only [recordStorageRead] at hp
      simp only [refillStateGas, recordStorageRead, GasMeter.refill] at hr ⊢
      have hm := TransactionState.ReadsMore.recordStorageRead e2.state e2.message.currentTarget
        (U256.toBeBytes word)
      rw [hr, hp, hm.getStorage, hm.getStorageOriginal]
      omega
  · simp [exceptionalHalt] at ok

/-- SSTORE that ends with no error changes the state gas used by its charge less its refill.

The words of the slot are those of the first frame, at the key that SSTORE pops. -/
theorem stateGasUsed_sstoreStep {evm after : Evm fork StateGasMeter}
    -- SSTORE runs and ends with no error.
    (h : sstoreStep evm = .ok after) (ok : after.error = none) :
    -- It pops the key and then the word.
    ∃ word new e1 e2, popWord evm = .ok (word, e1) ∧ popWord e1 = .ok (new, e2) ∧
      -- The key and the account of the write.
      let key := U256.toBeBytes word
      let address := evm.message.currentTarget
      -- The words of the slot before the transaction and in the first frame.
      let original := evm.state.getStorageOriginal address key
      let current := evm.state.getStorage address key
      after.gas.stateGasUsed = evm.gas.stateGasUsed +
        sstoreStateGas fork original current new - sstoreStateRefill fork original current new := by
  obtain ⟨word, new, e1, e2, tx, h1, h2, more, -, -, hused⟩ := sstoreStep_write h ok
  refine ⟨word, new, e1, e2, h1, h2, ?_⟩
  -- The words read in the state with more reads are those of the first frame.
  simp only
  rw [hused, more.getStorage, more.getStorageOriginal]

/-- From Glamsterdam, SSTORE keeps the ledger. -/
theorem ledgerKept_sstoreStep (hfork : .glamsterdam ≤ fork) {evm after : Evm fork StateGasMeter}
    (h : sstoreStep evm = .ok after) : LedgerKept evm after := by
  intro ok
  obtain ⟨_, _, _, _, tx, -, -, more, hw, herr, hused⟩ := sstoreStep_write h ok
  refine ⟨herr ▸ ok, ?_⟩
  -- The charge less the refill pays for the fresh slots that the write adds.
  have hnet := sstoreStateGas_sub_sstoreStateRefill hfork hw
  have hfresh := freshSlots_of_readsMore more
  simp only [slotLedger, hused, ← hfresh]
  rw [Int.mul_sub] at hnet
  omega

/-- From Glamsterdam, each instruction that is no SELFDESTRUCT keeps the ledger.

Calls and creations are no such instructions. -/
theorem ledgerKept_instruction (hfork : .glamsterdam ≤ fork) {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    {evm after : Evm fork StateGasMeter} (selfdestruct : op ≠ .selfdestruct)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : LedgerKept evm after := by
  by_cases hs : op = .sstore
  · -- The instruction of SSTORE is its step.
    subst hs
    have : instruction (Meter := StateGasMeter) fork Op.sstore = some sstoreStep := rfl
    rw [this, Option.some.injEq] at hrun
    subst hrun
    exact ledgerKept_sstoreStep hfork h
  · exact fun ok => (usedKept_instruction hs selfdestruct hrun h ok).ledgerKept ok

/-! ## The calls -/

/-- What a step gives under the ledger: a frame that keeps it, or a child that adds its state gas.

The caller of the child has the state of the frame, with more reads.

A resume adds the state gas of a child that starts with the reservoir of the message.

The child must also have committed no state gas.

The resumed frame keeps the error of the frame, and has the state of the child. -/
def ResultLedger (evm : Evm fork StateGasMeter) : StepResult fork StateGasMeter → Prop
  | .next after => LedgerKept evm after
  | .child caller message resume => evm.state.ReadsMore caller.state ∧
      ∀ child after, resume child = .ok after → child.gas.grant = message.reservoir →
        child.gas.committed = 0 →
        after.error = evm.error ∧ after.state = child.state ∧
          after.gas.stateGasUsed = evm.gas.stateGasUsed + child.gas.stateGasUsed

/-- A payment of a call with no state gas for a new account keeps the state gas used. -/
private theorem usedKept_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas subCall : Nat} {evm after : Evm fork StateGasMeter}
    (h : payCall kind call memoryCost extraGas 0 evm = .ok (subCall, after)) :
    UsedKept evm after := by
  have rules := usedKept_chargeRules (fork := fork)
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, -⟩ | ⟨-, h1, -⟩
  · -- A charge of no state gas keeps the state gas used.
    have k2 : UsedKept e1 e2 := by
      obtain ⟨gas, hg, h2⟩ := Base.bind_ok_iff.mp h2
      cases h2
      exact ⟨rfl, by simpa using StateGasMeter.stateGasUsed_chargeState hg, rfl⟩
    exact rules.trans (rules.chargeGas_keeps h1) (rules.trans k2 (rules.chargeGas_keeps h3))
  · exact rules.chargeGas_keeps h1

/-- The calling frame of a call uses its reservoir as state gas, which its message takes. -/
private theorem stateGasUsed_callerFrame (evm : Evm fork StateGasMeter) (expandBy : Nat) :
    (callerFrame evm expandBy).gas.stateGasUsed = evm.gas.stateGasUsed + evm.gas.reservoir := by
  simp only [callerFrame, recordAccountRead, GasMeter.drain, StateGasMeter.drain,
    StateGasMeter.stateGasUsed]
  omega

/-- The end of a call with no state gas for a new account keeps the ledger, given its child.

The frame it ends from keeps the state gas used of `start`, and has its state with more reads. -/
private theorem resultLedger_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall expandBy : Nat} {start evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (kept : UsedKept start evm)
    (more : start.state.ReadsMore evm.state)
    (h : finishCall kind call callee subCall 0 expandBy evm = .ok result) :
    ResultLedger start result := by
  have moreCaller : start.state.ReadsMore (callerFrame evm expandBy).state :=
    more.trans (staticStep_recordAccountRead _ _).tracker
  rcases finishCall_eq_ok h with ⟨-, ⟨after, rfl, -, hs⟩ | ⟨-, -, rfl⟩⟩
  · -- The frame gets back the reservoir, which it no longer uses as state gas.
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    refine UsedKept.ledgerKept ⟨kept.1, ?_, freshSlots_of_readsMore moreCaller⟩
    have := kept.2.1
    simp only [advance, refillStateGas, callerFrame, recordAccountRead, GasMeter.refill,
      GasMeter.credit, GasMeter.drain, GasMeter.reservoir, StateGasMeter.cancel,
      StateGasMeter.start, StateGasMeter.refill, StateGasMeter.drain, StateGasMeter.stateGasUsed,
      Nat.zero_min] at this ⊢
    omega
  · refine ⟨moreCaller, fun child after hres hgrant hcommitted => ?_⟩
    obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp hres
    cases h
    -- The caller takes back the child: its meter absorbs that of the child, and its state.
    have hgas : (incorporateChild fork (callerFrame evm expandBy) child).gas =
        StateGasMeter.absorb (callerFrame evm expandBy).gas child.gas child.error.isNone := by
      rw [incorporateChild_eq]
      rfl
    have herr : (incorporateChild fork (callerFrame evm expandBy) child).error = evm.error := by
      rw [incorporateChild_eq]
      rfl
    have hused := StateGasMeter.stateGasUsed_absorb_sub (callerFrame evm expandBy).gas child.gas
      child.error.isNone
    rw [hgrant, hcommitted, stateGasUsed_callerFrame, ← hgas] at hused
    have hres : GasMeter.reservoir evm.gas = evm.gas.reservoir := rfl
    simp only [callMessage, hres] at hused
    -- A failed child refills no state gas, as the call makes no new account.
    split at h1 <;>
      have c1 := pushWord_sameContext h1 <;>
      have k1 := (usedKept_chargeRules (fork := fork)).pushWord_keeps h1 <;>
      (try simp only [refillStateGas, GasMeter.refill, StateGasMeter.refill, Nat.zero_min]
        at c1 k1) <;>
      refine ⟨k1.1.trans (herr.trans kept.1), c1.state.trans (state_incorporateChild _ _), ?_⟩ <;>
      simp only [advance] <;> rw [k1.2.1] <;> have used := kept.2.1 <;>
      simp only [StateGasMeter.stateGasUsed] at hused used ⊢ <;> omega

/-- A call that makes no new account adds the state gas that its child used to its caller.

A static frame never makes one, since a CALL there with value fails. -/
theorem resultLedger_callStep {kind : CallKind} {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter}
    -- From a frame that is not static, the call pays no state gas for a new account.
    (hnew : ∀ call e1, popCallOperands kind evm = .ok (call, e1) → evm.message.isStatic = false →
      callNewAccountStateGas fork kind evm.state call = 0)
    -- The call gives the result `result`.
    (h : callStep kind evm = .ok result) :
    -- A frame that goes on keeps the ledger, and a resume adds the state gas of the child.
    ResultLedger evm result := by
  have rules := usedKept_chargeRules (fork := fork)
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  rename_i hnot
  obtain ⟨c1, -⟩ := staticStep_popCallOperands h1
  -- The pops, the access and the record of the read of the address keep the state gas used.
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  have hp : UsedKept evm e1 := by
    rw [popCallOperands_eq_ok h1]
    exact ⟨rfl, rfl, rfl⟩
  have k3 := rules.trans hp
    (rules.trans (rules.accessAddress_keeps e1 call.address)
      (rules.recordAccountRead_keeps _ call.address))
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 := s3.trans (staticStep_accessDelegation h4)
    have k4 : UsedKept evm e4 := rules.trans k3 (by
      rcases accessDelegation_steps h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact rules.refl _
      · exact rules.trans (rules.accessAddress_keeps _ _) (rules.recordAccountRead_keeps _ _))
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      -- The call makes no new account: CALL from a static frame sends no value here.
      have hnew : callNewAccountStateGas fork kind e4.state call = 0 := by
        cases hs : evm.message.isStatic
        · -- The steps before keep every account, so whether the target is alive.
          have alive : e4.state.isAccountAlive call.address =
              evm.state.isAccountAlive call.address := by
            simp only [TransactionState.isAccountAlive, (s4.state call.address (by simp)).1]
          have := hnew call e1 h1 hs
          unfold callNewAccountStateGas at this ⊢
          rw [alive]
          exact this
        · unfold callNewAccountStateGas
          split
          · rename_i hc
            obtain ⟨hfork, hk, hv, -⟩ := hc
            exact absurd ⟨hfork, hk, by rw [popCallOperands_eq_ok h1]; exact hs, hv⟩ hnot
          · rfl
      rw [hnew] at h5 h
      exact resultLedger_finishCall (rules.trans k4 (usedKept_payCall h5))
        (s4.trans (staticStep_payCall h5)).tracker h
    · exact ledgerKept_exceptionalHalt _ _ _
  · exact ledgerKept_exceptionalHalt _ _ _

end EthLib.Execution.Evm
