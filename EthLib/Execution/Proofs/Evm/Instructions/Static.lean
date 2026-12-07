module

public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
public import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.Evm.Instructions.LogData
public import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
public import EthLib.Execution.Proofs.Evm.Instructions.Return
public import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
public import EthLib.Execution.Evm.Instructions.SetCodeFrom
public import EthLib.Execution.Proofs.Evm.Instructions.StackOnly
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage
public import EthLib.Execution.Proofs.Evm.Interpreter
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: the instructions in a frame that must not change the state

A step of such a frame leaves its state as it was, up to the records of its reads.

The instructions that write fail in such a frame: SSTORE, TSTORE, LOG and SELFDESTRUCT.

The calls and the creations are not here.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State.TransactionState (SameOutside)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step leaves the state as it was, up to the records of its reads. -/
def StateKept (before after : Evm fork Meter) : Prop :=
  -- The account, the storage and the transient storage of every address read as before.
  SameOutside [] before.state after.state

omit [GasMeter Meter] in
/-- A frame keeps its own state. -/
theorem StateKept.refl (evm : Evm fork Meter) : StateKept evm evm :=
  State.TransactionState.SameOutside.refl _ _

omit [GasMeter Meter] in
/-- Two steps that each keep the state keep it together. -/
theorem StateKept.trans {a b c : Evm fork Meter} (hab : StateKept a b) (hbc : StateKept b c) :
    StateKept a c :=
  fun address hmem => by
    obtain ⟨x, y, z⟩ := hab address hmem
    obtain ⟨x', y', z'⟩ := hbc address hmem
    exact ⟨x'.trans x, fun key => (y' key).trans (y key), fun key => (z' key).trans (z key)⟩

omit [GasMeter Meter] in
/-- A move of the program counter keeps the state. -/
theorem StateKept.advance {a b : Evm fork Meter} (h : StateKept a b) (n : Nat := 1) :
    StateKept a (Evm.advance b n) := h

end EthLib.Execution.Evm

namespace EthLib.Execution.State.TransactionState

open EthLib.Base (Address Bytes32 Hash32)

/-- The state `after` is the state `before` with possibly more reads recorded.

Every field but the reads stays, and every read of `before` stays. -/
structure ReadsMore (before after : TransactionState) : Prop where
  /-- Apart from the reads, the state stays. -/
  rest : after = before.withReadsOf after
  /-- Every account that `before` read is read in `after`. -/
  accountReads : ∀ address, address ∈ before.accountReads → address ∈ after.accountReads
  /-- Every storage key that `before` read is read in `after`, at the same address. -/
  storageReads : ∀ address key, key ∈ before.storageReads.getD address ∅ →
    key ∈ after.storageReads.getD address ∅

namespace ReadsMore

/-- A state has every read of itself. -/
theorem refl (tx : TransactionState) : tx.ReadsMore tx :=
  ⟨by cases tx; rfl, fun _ h => h, fun _ _ h => h⟩

/-- Two steps that each only add reads only add reads together. -/
theorem trans {a b c : TransactionState} (hab : a.ReadsMore b) (hbc : b.ReadsMore c) :
    a.ReadsMore c := by
  refine ⟨?_, fun x h => hbc.accountReads x (hab.accountReads x h),
    fun x k h => hbc.storageReads x k (hab.storageReads x k h)⟩
  rw [hbc.rest, hab.rest]
  rfl

/-- A record of the read of an account only adds a read. -/
theorem recordAccountRead (tx : TransactionState) (address : Address) :
    tx.ReadsMore (tx.recordAccountRead address) :=
  ⟨rfl, fun _ h => (mem_accountReads_recordAccountRead tx address _).mpr (.inr h),
    fun _ _ h => h⟩

/-- A record of the read of a storage key only adds a read. -/
theorem recordStorageRead (tx : TransactionState) (address : Address) (key : Bytes32) :
    tx.ReadsMore (tx.recordStorageRead address key) :=
  ⟨rfl, fun _ h => h,
    fun _ _ h => (mem_storageReads_recordStorageRead tx address _ key _).mpr (.inr h)⟩

variable {before after : TransactionState}

/-- Adding reads keeps every word of the storage. -/
theorem getStorage (h : before.ReadsMore after) : after.getStorage = before.getStorage := by
  rw [h.rest]
  rfl

/-- Adding reads keeps every word of the storage before the transaction. -/
theorem getStorageOriginal (h : before.ReadsMore after) :
    after.getStorageOriginal = before.getStorageOriginal := by
  rw [h.rest]
  rfl

/-- Adding reads keeps the state up to the records of its reads. -/
theorem sameOutside (h : before.ReadsMore after) : SameOutside [] before after := by
  rw [h.rest]
  exact sameOutside_withReadsOf before after

/-- Adding reads keeps the block. -/
theorem parent (h : before.ReadsMore after) : after.parent = before.parent := by
  rw [h.rest]; rfl

/-- Adding reads keeps the created accounts. -/
theorem createdAccounts (h : before.ReadsMore after) :
    after.createdAccounts = before.createdAccounts := by
  rw [h.rest]; rfl

/-- Adding reads keeps the wiped addresses. -/
theorem storageClears (h : before.ReadsMore after) :
    after.storageClears = before.storageClears := by
  rw [h.rest]; rfl

/-- Adding reads keeps every account. -/
theorem getAccountOptional (h : before.ReadsMore after) :
    after.getAccountOptional = before.getAccountOptional := by
  rw [h.rest]; rfl

/-- Adding reads keeps every account, read as the empty account where there is none. -/
theorem getAccount (h : before.ReadsMore after) : after.getAccount = before.getAccount := by
  rw [h.rest]; rfl

/-- Adding reads keeps the code at every code hash. -/
theorem getCode (h : before.ReadsMore after) (codeHash : Hash32) :
    after.getCode codeHash = before.getCode codeHash := by
  rw [h.rest]; rfl

end ReadsMore

end EthLib.Execution.State.TransactionState

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State.TransactionState (SameOutside)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The second substate holds every access of the first: each address and each storage key. -/
structure Substate.AccessesLe (substate substate' : Substate) : Prop where
  /-- Every address that the first substate accessed is accessed in the second. -/
  addresses : ∀ address, address ∈ substate.accessedAddresses →
    address ∈ substate'.accessedAddresses
  /-- Every storage key that the first accessed is accessed in the second, at the same address. -/
  storageKeys : ∀ address key, key ∈ substate.accessedStorageKeys.getD address ∅ →
    key ∈ substate'.accessedStorageKeys.getD address ∅

/-- Every substate holds its own accesses. -/
theorem Substate.AccessesLe.refl (substate : Substate) : substate.AccessesLe substate :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- Holding the accesses is transitive. -/
theorem Substate.AccessesLe.trans {a b c : Substate} (hab : a.AccessesLe b) (hbc : b.AccessesLe c) :
    a.AccessesLe c :=
  ⟨fun x h => hbc.addresses x (hab.addresses x h),
    fun x k h => hbc.storageKeys x k (hab.storageKeys x k h)⟩

omit [GasMeter Meter] in
/-- An access to an address keeps every access. -/
theorem accessesLe_accessAddress (evm : Evm fork Meter) (address : Address) :
    evm.substate.AccessesLe (accessAddress evm address).2.substate := by
  unfold accessAddress
  split
  · exact ⟨fun _ h => Std.ExtTreeSet.mem_insert.mpr (.inr h), fun _ _ h => h⟩
  · exact .refl _

omit [GasMeter Meter] in
/-- An access to a storage key keeps every access. -/
theorem accessesLe_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    evm.substate.AccessesLe (accessStorageKey evm address key).2.substate := by
  unfold accessStorageKey
  split
  · refine ⟨fun _ h => h, fun x k h => ?_⟩
    by_cases hx : address = x
    · subst hx
      simp only [Std.ExtTreeMap.getD_insert_self]
      exact Std.ExtTreeSet.mem_insert.mpr (.inr h)
    · simpa [Std.ExtTreeMap.getD_insert, hx] using h
  · exact .refl _

/-- A step of a static frame keeps its state, up to the records of its reads.

It keeps its message, its code and both lists of logs of its substate.

It only adds to the accesses of its substate. -/
structure StaticStep (before after : Evm fork Meter) : Prop where
  -- The step only adds reads: every field but the reads stays, and no read is lost.
  tracker : before.state.ReadsMore after.state
  message : after.message = before.message
  code : after.code = before.code
  -- The step also keeps the touched accounts and the accounts to delete of its substate.
  touched : after.substate.touchedAccounts = before.substate.touchedAccounts
  toDelete : after.substate.accountsToDelete = before.substate.accountsToDelete
  /-- The step keeps the logs. -/
  logs : after.substate.logs = before.substate.logs
  /-- The step keeps the logs that a simulation reports. -/
  simulatedLogs : after.substate.simulatedLogs = before.substate.simulatedLogs
  /-- The step keeps every accessed address and storage key, and may add more. -/
  accesses : before.substate.AccessesLe after.substate
  /-- The step keeps the refund counter. -/
  refund : after.substate.refundCounter = before.substate.refundCounter
  /-- The step keeps the payer of the approval context. -/
  payer : after.substate.frame.payer = before.substate.frame.payer

omit [GasMeter Meter] in
/-- A static step keeps the state, up to the records of its reads. -/
theorem StaticStep.state {a b : Evm fork Meter} (h : StaticStep a b) : StateKept a b :=
  h.tracker.sameOutside

omit [GasMeter Meter] in
/-- A static step keeps the block of its state. -/
theorem StaticStep.parent {a b : Evm fork Meter} (h : StaticStep a b) :
    b.state.parent = a.state.parent :=
  h.tracker.parent

omit [GasMeter Meter] in
/-- A static step keeps the created accounts of its state. -/
theorem StaticStep.created {a b : Evm fork Meter} (h : StaticStep a b) :
    b.state.createdAccounts = a.state.createdAccounts :=
  h.tracker.createdAccounts

omit [GasMeter Meter] in
/-- A frame keeps its state and message. -/
theorem StaticStep.refl (evm : Evm fork Meter) : StaticStep evm evm :=
  ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩

omit [GasMeter Meter] in
/-- Two steps that each keep the state and the message keep them together. -/
theorem StaticStep.trans {a b c : Evm fork Meter} (hab : StaticStep a b) (hbc : StaticStep b c) :
    StaticStep a c :=
  ⟨hab.tracker.trans hbc.tracker, hbc.message.trans hab.message, hbc.code.trans hab.code,
    hbc.touched.trans hab.touched, hbc.toDelete.trans hab.toDelete,
    hbc.logs.trans hab.logs, hbc.simulatedLogs.trans hab.simulatedLogs,
    hab.accesses.trans hbc.accesses, hbc.refund.trans hab.refund,
    hbc.payer.trans hab.payer⟩

omit [GasMeter Meter] in
/-- A step that keeps the message, the state and the substate is a static step. -/
theorem StaticStep.of_sameContext {a b : Evm fork Meter} (h : SameContext a b) : StaticStep a b :=
  ⟨by rw [h.state]; exact .refl _, h.message, h.code, by rw [h.substate], by rw [h.substate],
    by rw [h.substate], by rw [h.substate], by rw [h.substate]; exact .refl _, by rw [h.substate],
    by rw [h.substate]⟩

omit [GasMeter Meter] in
/-- A change of the memory is a static step. -/
theorem StaticStep.withMemory (evm : Evm fork Meter) (memory : ByteArray) :
    StaticStep evm { evm with memory } := ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩

omit [GasMeter Meter] in
/-- A move of the program counter is a static step. -/
theorem StaticStep.advance {a b : Evm fork Meter} (h : StaticStep a b) (n : Nat := 1) :
    StaticStep a (Evm.advance b n) :=
  ⟨h.tracker, h.message, h.code, h.touched, h.toDelete, h.logs, h.simulatedLogs, h.accesses,
    h.refund, h.payer⟩

omit [GasMeter Meter] in
/-- A record of the read of an account is a static step. -/
theorem staticStep_recordAccountRead (evm : Evm fork Meter) (address : Address) :
    StaticStep evm (recordAccountRead evm address) :=
  ⟨.recordAccountRead evm.state address, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩

omit [GasMeter Meter] in
/-- A record of the read of a storage key is a static step. -/
theorem staticStep_recordStorageRead (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    StaticStep evm (recordStorageRead evm address key) :=
  ⟨.recordStorageRead evm.state address key, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl,
    rfl⟩

/-- A refill of state gas for a slot keeps the payer of the approval context. -/
theorem payer_refillSlotStateGas (evm : Evm fork Meter) (address : Address) (key : Bytes32)
    (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.frame.payer =
      evm.substate.frame.payer := by
  unfold refillSlotStateGas
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

/-- A refill of state gas for a slot is a static step: it changes the meter and the records. -/
theorem staticStep_refillSlotStateGas (evm : Evm fork Meter) (address : Address) (key : Bytes32)
    (amount : Nat) : StaticStep evm (refillSlotStateGas evm address key amount) := by
  have hp := payer_refillSlotStateGas evm address key amount
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h] at hp ⊢
  exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ h => h, fun _ _ h => h⟩, rfl, hp⟩

/-- A charge of state gas for a slot is a static step: it changes the meter and the records. -/
theorem staticStep_chargeSlotStateGas {evm after : Evm fork Meter} {address : Address}
    {key : Bytes32} {amount : Nat} (h : chargeSlotStateGas evm address key amount = .ok after) :
    StaticStep evm after := by
  have hp : after.substate.frame.payer = evm.substate.frame.payer := by
    obtain ⟨mid, hc, h⟩ := Base.bind_ok_iff.mp h
    have hs := (chargeStateGas_sameContext hc).substate
    split at h
    · split at h <;> cases h <;> rw [hs]; rfl
    · cases h; rw [hs]
  obtain ⟨_, _, hc, rfl⟩ := chargeSlotStateGas_eq_ok h
  have c := chargeStateGas_sameContext hc
  have hs := c.substate
  refine ⟨?_, c.message, c.code, (congrArg Substate.touchedAccounts hs :),
    (congrArg Substate.accountsToDelete hs :), (congrArg Substate.logs hs :),
    (congrArg Substate.simulatedLogs hs :),
    ⟨fun _ h => by rw [← hs] at h; exact h, fun _ _ h => by rw [← hs] at h; exact h⟩,
    (congrArg Substate.refundCounter hs :), hp⟩
  show evm.state.ReadsMore _
  rw [show (_ : Evm fork Meter).state = _ from c.state]
  exact .refl _

omit [GasMeter Meter] in
/-- An access to an address is a static step. -/
theorem staticStep_accessAddress (evm : Evm fork Meter) (address : Address) :
    StaticStep evm (accessAddress evm address).2 := by
  obtain ⟨_, h⟩ := accessAddress_snd evm address
  exact ⟨by rw [h]; exact .refl _, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h],
    by rw [h], accessesLe_accessAddress evm address, by rw [h], by rw [h]⟩

omit [GasMeter Meter] in
/-- An access to a storage key is a static step. -/
theorem staticStep_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    StaticStep evm (accessStorageKey evm address key).2 := by
  obtain ⟨_, h⟩ := accessStorageKey_snd evm address key
  exact ⟨by rw [h]; exact .refl _, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h],
    by rw [h], accessesLe_accessStorageKey evm address key, by rw [h], by rw [h]⟩

omit [GasMeter Meter] in
/-- A source of SETCODEFROM is valid in a frame exactly when it is valid with more reads.

The two frames count the same accounts as created before the message. -/
theorem validSource_of_readsMore {a b : Evm fork Meter} (h : a.state.ReadsMore b.state)
    (earlier : b.message.txEnv.createdEarlier = a.message.txEnv.createdEarlier)
    (source : Address) : validSource b source = validSource a source := by
  unfold validSource
  simp only [h.getAccountOptional, h.getCode, h.createdAccounts, earlier]

omit [GasMeter Meter] in
/-- A valid source of SETCODEFROM exists, holds code, and is not created in the state. -/
theorem validSource_eq_true {evm : Evm fork Meter} {source : Address}
    (h : validSource evm source = .ok true) :
    (evm.state.getAccount source).codeHash ≠ State.EMPTY_CODE_HASH ∧
      source ∉ evm.state.createdAccounts ∧
      ∃ code, evm.state.getCode (evm.state.getAccount source).codeHash = .ok code ∧
        code[0]? ≠ some 0xef := by
  unfold validSource at h
  unfold State.TransactionState.getAccount
  split at h
  · cases h
  · rename_i account hacc
    simp only [hacc, Option.getD_some]
    split at h
    · cases h
    · rename_i hne
      cases hc : evm.state.getCode account.codeHash with
      | error e => simp [hc, bind, Except.bind, Except.mapError] at h
      | ok code =>
        simp only [hc, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq,
          Bool.and_eq_true, decide_eq_true_eq, ne_eq] at h
        exact ⟨hne, h.1.2, code, rfl, h.1.1⟩

omit [GasMeter Meter] in
/-- A valid source of SETCODEFROM is not among the accounts that its environment counts as created.

From Hegotá, a system call counts there the accounts that earlier calls at its position created. -/
theorem not_mem_createdEarlier_of_validSource {evm : Evm fork Meter} {source : Address}
    (h : validSource evm source = .ok true) : source ∉ evm.message.txEnv.createdEarlier := by
  unfold validSource at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i account _ _
      cases hc : evm.state.getCode account.codeHash with
      | error e => simp [hc, bind, Except.bind, Except.mapError] at h
      | ok code =>
        simp only [hc, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq,
          Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2

/-- An exceptional halt is a static step. -/
theorem staticStep_exceptionalHalt (evm : Evm fork Meter) (e : EvmError) :
    StaticStep evm (exceptionalHalt evm e) :=
  ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩

/-- BALANCE is a static step. -/
theorem staticStep_balanceStep {evm after : Evm fork Meter} (h : balanceStep evm = .ok after) :
    StaticStep evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((StaticStep.of_sameContext (popWord_sameContext h1)).trans
    (staticStep_accessAddress e1 _)).trans
    (StaticStep.of_sameContext (chargeGas_sameContext h3))).trans
    (staticStep_recordAccountRead _ _)).trans
    (StaticStep.of_sameContext (pushWord_sameContext h4)) |>.advance

/-- EXTCODESIZE is a static step. -/
theorem staticStep_extcodesizeStep {evm after : Evm fork Meter}
    (h : extcodesizeStep evm = .ok after) : StaticStep evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((StaticStep.of_sameContext (popWord_sameContext h1)).trans
    (staticStep_accessAddress e1 _)).trans
    (StaticStep.of_sameContext (chargeGas_sameContext h3))).trans
    (staticStep_recordAccountRead _ _)).trans
    (StaticStep.of_sameContext (pushWord_sameContext h5)) |>.advance

/-- EXTCODEHASH is a static step. -/
theorem staticStep_extcodehashStep {evm after : Evm fork Meter}
    (h : extcodehashStep evm = .ok after) : StaticStep evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((StaticStep.of_sameContext (popWord_sameContext h1)).trans
    (staticStep_accessAddress e1 _)).trans
    (StaticStep.of_sameContext (chargeGas_sameContext h3))).trans
    (staticStep_recordAccountRead _ _)).trans
    (StaticStep.of_sameContext (pushWord_sameContext h4)) |>.advance

/-- EXTCODECOPY is a static step. -/
theorem staticStep_extcodecopyStep {evm after : Evm fork Meter}
    (h : extcodecopyStep evm = .ok after) : StaticStep evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨st, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨off, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨sz, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (((((((StaticStep.of_sameContext (popWord_sameContext h1)).trans
    (StaticStep.of_sameContext (popWord_sameContext h2))).trans
    (StaticStep.of_sameContext (popWord_sameContext h3))).trans
    (StaticStep.of_sameContext (popWord_sameContext h4))).trans
    (staticStep_accessAddress e4 _)).trans
    (StaticStep.of_sameContext (chargeGasAndMemory_sameContext h6))).trans
    (staticStep_recordAccountRead _ _)).trans (StaticStep.withMemory _ _) |>.advance

/-- Each instruction that reads another account is a static step. -/
theorem staticStep_accountStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : StaticStep evm after := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  case balance => subst hstep; exact staticStep_balanceStep h
  case extcodesize => subst hstep; exact staticStep_extcodesizeStep h
  case extcodecopy => subst hstep; exact staticStep_extcodecopyStep h
  case selfbalance =>
    split at hstep
    · cases hstep
      exact (staticStep_recordAccountRead _ _).trans
        (StaticStep.of_sameContext (readFrame_sameContext h))
    · cases hstep
  case extcodehash =>
    split at hstep
    · cases hstep; exact staticStep_extcodehashStep h
    · cases hstep

/-- SLOAD is a static step. -/
theorem staticStep_sloadStep {evm after : Evm fork Meter} (h : sloadStep evm = .ok after) :
    StaticStep evm after := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((StaticStep.of_sameContext (popWord_sameContext h1)).trans
    (staticStep_accessStorageKey e1 _ _)).trans
    (StaticStep.of_sameContext (chargeGas_sameContext h3))).trans
    (staticStep_recordStorageRead _ _ _)).trans
    (StaticStep.of_sameContext (pushWord_sameContext h4)) |>.advance

/-- SSTORE in a static frame is a static step.

Before Glamsterdam it halts the frame with its reads.

From Glamsterdam it fails before any read. -/
theorem staticStep_sstoreStep_of_isStatic {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : sstoreStep evm = .ok after) :
    StaticStep evm after := by
  unfold sstoreStep at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨⟨k, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨n, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  have c2 := (StaticStep.of_sameContext (popWord_sameContext h1)).trans
    (StaticStep.of_sameContext (popWord_sameContext h2))
  have m2 : e2.message = evm.message :=
    (popWord_sameContext h2).message.trans (popWord_sameContext h1).message
  simp only [] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨keys, hacc⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes k)
      obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
      have m5 : e5.message = evm.message := by
        obtain ⟨_, _, hc, rfl⟩ := chargeSlotStateGas_eq_ok h5
        rw [(chargeStateGas_sameContext hc).message, (chargeGas_sameContext h4).message,
          message_refillSlotStateGas, hacc]
        exact m2
      simp [m5, static, throw, throwThe, MonadExceptOf.throw] at h
    · exact ((c2.trans (staticStep_accessStorageKey e2 _ _)).trans
        (staticStep_recordStorageRead _ _ _)).trans
        (staticStep_exceptionalHalt _ _)

/-- Each instruction that uses storage is a static step in a static frame. -/
theorem staticStep_storageStep_of_isStatic {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some step) {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : step evm = .ok after) : StaticStep evm after := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep
  case sload => subst hstep; exact staticStep_sloadStep h
  case sstore => subst hstep; exact staticStep_sstoreStep_of_isStatic static h

/-- A successful step of SELFDESTRUCT reads its beneficiary at the top of the stack.

It then reaches a frame whose state is that of the step's start with the beneficiary read.

That frame keeps the error of the start.

From that frame, it either ends SELFDESTRUCT with some refund, or halts with an error. -/
theorem selfdestructStep_eq_ok {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) :
    ∃ word rest paid, evm.stack.val = word :: rest ∧ StaticStep evm paid ∧
      paid.state = evm.state.recordAccountRead (toAddressMasked word) ∧
      paid.error = evm.error ∧
      ((∃ refund, finishSelfdestruct fork (toAddressMasked word) refund paid = .ok after) ∨
        ∃ error, after = exceptionalHalt paid error) := by
  unfold Evm.selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  let e2 := (accessAddress e1 (toAddressMasked w)).2
  have ha := staticStep_accessAddress e1 (toAddressMasked w)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  have c : StaticStep evm (recordAccountRead e2 (toAddressMasked w)) :=
    ((StaticStep.of_sameContext (popWord_sameContext h1)).trans ha).trans
      (staticStep_recordAccountRead _ _)
  have stack := (popWord_eq_ok h1).1
  -- Popping the word and warming the address keep the state and the error.
  have s2 : e2.state = evm.state ∧ e2.error = evm.error := by
    obtain ⟨_, ha⟩ := accessAddress_snd e1 (toAddressMasked w)
    dsimp only [e2]
    rw [ha]
    obtain ⟨⟨_, _⟩, -, h1⟩ := Base.bind_ok_iff.mp h1
    cases h1
    exact ⟨rfl, rfl⟩
  have read : (recordAccountRead e2 (toAddressMasked w)).state =
      evm.state.recordAccountRead (toAddressMasked w) := by
    rw [← s2.1]
    rfl
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    have err : e4.error = e2.error := by
      obtain ⟨_, -, h3⟩ := Base.bind_ok_iff.mp h3
      obtain ⟨_, -, h4⟩ := Base.bind_ok_iff.mp h4
      cases h3
      cases h4
      rfl
    have c4 := (chargeGas_sameContext h3).trans (chargeStateGas_sameContext h4)
    exact ⟨w, _, e4, stack, c.trans (.of_sameContext c4), c4.state.trans read,
      err.trans s2.2, .inl ⟨_, h⟩⟩
  · exact ⟨w, _, _, stack, c, read, s2.2, .inr ⟨e, rfl⟩⟩

/-- SELFDESTRUCT in a static frame is a static step.

Before Glamsterdam it halts the frame with its reads.

From Glamsterdam it fails before any read. -/
theorem staticStep_selfdestructStep_of_isStatic {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : selfdestructStep fork evm = .ok after) :
    StaticStep evm after := by
  obtain ⟨word, rest, paid, stack, hpaid, -, -, ⟨refund, finished⟩ | halted⟩ :=
    selfdestructStep_eq_ok h
  · have dynamic := (finishSelfdestruct_eq_ok finished).1
    simp [hpaid.message, static] at dynamic
  · obtain ⟨error, rfl⟩ := halted
    exact hpaid.trans (staticStep_exceptionalHalt _ _)

/-- Each instruction of transient storage is a static step in a static frame. -/
theorem staticStep_transientStorageStep_of_isStatic {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : transientStorageStep fork op = some step) {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : step evm = .ok after) : StaticStep evm after := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep
  case tload => exact StaticStep.of_sameContext (tloadStep_sameContext h)
  case tstore => exact absurd h (tstoreStep_ne_ok_of_isStatic static)

/-- RETURN and REVERT are static steps. -/
theorem staticStep_returnOpStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : returnOpStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : StaticStep evm after := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  case «return» => subst hstep; exact StaticStep.of_sameContext (returnStep_sameContext h)
  case revert =>
    split at hstep
    · cases hstep; exact StaticStep.of_sameContext (revertStep_sameContext h)
    · cases hstep

/-- APPROVE is a static step in a frame that may not approve payment. -/
theorem staticStep_approveStep_of_noPayment {evm after : Evm fork Meter}
    (hp : NoPayment evm.message.txEnv) (h : approveStep evm = .ok after) :
    StaticStep evm after := by
  obtain ⟨hst, hpay, hsub⟩ := approveStep_of_noPayment hp h
  obtain ⟨-, hm, hc, -⟩ := approveStep_eq_ok h
  refine ⟨by rw [hst]; exact .refl _, hm, hc, ?_, ?_, ?_, ?_, ?_, ?_, hpay⟩ <;> rw [hsub]
  exact ⟨fun _ h => h, fun _ _ h => h⟩

/-- From Hegotá, APPROVE is a static step when the fork is before Hegotá or there is no payment.

The first case cannot hold, so the step needs a frame that may not approve payment.

That is the form a rule takes when APPROVE is an instruction only from Hegotá. -/
theorem staticStep_approveStep_of_hegota {evm after : Evm fork Meter} (hfork : .hegota ≤ fork)
    (hp : fork < .hegota ∨ NoPayment evm.message.txEnv) (h : approveStep evm = .ok after) :
    StaticStep evm after :=
  hp.elim (fun early => absurd hfork (Nat.not_le.mpr early))
    (staticStep_approveStep_of_noPayment · h)

/-- The instruction of SELFDESTRUCT is a static step in a static frame. -/
theorem staticStep_selfdestructOpStep_of_isStatic {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some step) {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : step evm = .ok after) : StaticStep evm after := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact staticStep_selfdestructStep_of_isStatic static h

/-- The instructions of LOG are static steps in a static frame, as none completes. -/
theorem staticStep_logOpStep_of_isStatic {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : logOpStep op = some step) {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : step evm = .ok after) : StaticStep evm after := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact absurd h (logStep_ne_ok_of_isStatic static)

/-- Each instruction that gives the next frame is a static step in a static frame.

The fork must be before Hegotá, or the frame of the transaction must not approve payment.

A VERIFY frame is static, and its APPROVE with payment writes the state, by EIP-8141.

It consumes the nonce of the sender and debits the payer.

An approval without payment writes neither, and APPROVE is no instruction before Hegotá.

So this hypothesis is the narrowest. -/
theorem staticStep_instruction_of_isStatic {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (static : evm.message.isStatic = true)
    (hp : fork < .hegota ∨ NoPayment evm.message.txEnv) (h : run evm = .ok after) :
    StaticStep evm after := by
  -- The instructions that give the next frame fall in twelve groups, tried in turn.
  unfold instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact StaticStep.of_sameContext (stackOnlyStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact StaticStep.of_sameContext (controlFlowStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact StaticStep.of_sameContext (memoryDataStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact staticStep_returnOpStep hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact StaticStep.of_sameContext (environmentStep_sameContext hf h)
  rcases orElse_eq_some hrun with hf | hrun
  · exact staticStep_accountStep hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact staticStep_storageStep_of_isStatic hf static h
  rcases orElse_eq_some hrun with hf | hrun
  · exact staticStep_transientStorageStep_of_isStatic hf static h
  rcases orElse_eq_some hrun with hf | hrun
  · exact staticStep_logOpStep_of_isStatic hf static h
  rcases orElse_eq_some hrun with hf | hrun
  · exact staticStep_selfdestructOpStep_of_isStatic hf static h
  rcases orElse_eq_some hrun with hf | hf
  · by_cases hop : op = .approve
    · -- APPROVE without payment keeps the state.
      subst hop
      simp only [frameStep] at hf
      split at hf
      · rename_i hfork
        cases hf
        exact staticStep_approveStep_of_hegota hfork hp h
      · cases hf
    · exact StaticStep.of_sameContext (frameStep_sameContext hf hop h)
  · -- SETCODEFROM fails in a static frame.
    cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    unfold setcodefromStep at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true static)] at h
    cases h

end EthLib.Execution.Evm
