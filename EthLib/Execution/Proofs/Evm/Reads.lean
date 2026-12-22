module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
public import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.Evm.Instructions.LogData
public import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
public import EthLib.Execution.Proofs.Evm.Instructions.Return
public import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
public import EthLib.Execution.Proofs.Evm.Instructions.Static
public import EthLib.Execution.Proofs.Evm.Instructions.StackOnly
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage
public import EthLib.Execution.Proofs.Evm.Step
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: the reads of an instruction

This file proves which accounts and storage slots each instruction of the dispatch records as read.

For SSTORE and SELFDESTRUCT, the account reads and the storage reads are stated exactly.

A step that fails before its read gives no frame, so it adds no read.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Before Glamsterdam, the gas check passes. -/
theorem checkGas_of_lt_glamsterdam (h : fork < .glamsterdam) (evm : Evm fork Meter)
    (amount : Nat) : checkGas evm amount = .ok () := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp [checkGas, hpre, pure, Except.pure]

/-- From Glamsterdam, the gas check passes exactly when the frame has the amount left.

An instruction checks the gas it knows this way before it reads the state. -/
theorem checkGas_eq_ok_iff (h : fork ≥ .glamsterdam) {evm : Evm fork Meter} {amount : Nat} :
    checkGas evm amount = .ok () ↔ amount ≤ GasMeter.gasLeft evm.gas := by
  unfold checkGas
  by_cases hlt : GasMeter.gasLeft evm.gas < amount
  · simp [h, hlt, throw, throwThe, MonadExceptOf.throw]
  · simp [h, hlt, pure, Except.pure]
    omega

/-- An exceptional halt keeps the state of the frame, with its reads. -/
theorem state_exceptionalHalt (evm : Evm fork Meter) (e : EvmError) :
    (exceptionalHalt evm e).state = evm.state := rfl

/-- BALANCE reads the account at its address. -/
theorem mem_accountReads_balanceStep {evm after : Evm fork Meter} {word : U256}
    {rest : List U256} (hs : evm.stack.val = word :: rest) (h : balanceStep evm = .ok after) :
    Base.toAddressMasked word ∈ after.state.accountReads := by
  rw [balanceStep_cons hs] at h
  dsimp only [Except.map] at h
  split at h
  · cases h
  · cases h
    exact (State.TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)

/-- BALANCE adds the account at its address to the account reads.

It keeps every other read. -/
theorem reads_balanceStep {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hs : evm.stack.val = word :: rest) (h : balanceStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads.insert (Base.toAddressMasked word) ∧
      after.state.storageReads = evm.state.storageReads := by
  rw [balanceStep_cons hs] at h
  dsimp only [Except.map] at h
  split at h
  · cases h
  · cases h
    rw [state_accessAddress]
    exact ⟨rfl, rfl⟩

/-- EXTCODESIZE adds the account at its address to the account reads.

It keeps every other read. -/
theorem reads_extcodesizeStep {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hs : evm.stack.val = word :: rest) (h : extcodesizeStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads.insert (Base.toAddressMasked word) ∧
      after.state.storageReads = evm.state.storageReads := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨rfl, -⟩ := popWord_of_stack hs h1
  have s2 := (state_accessAddress e1 (Base.toAddressMasked word)).trans
    (popWord_sameContext h1).state
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rw [(pushWord_sameContext h4).advance.state, ← ((chargeGas_sameContext h3).state.trans s2)]
  exact ⟨rfl, rfl⟩

/-- EXTCODECOPY adds the account at its address to the account reads.

It keeps every other read. -/
theorem reads_extcodecopyStep {evm after : Evm fork Meter} {word start offset size : U256}
    {rest : List U256} (hs : evm.stack.val = word :: start :: offset :: size :: rest)
    (h : extcodecopyStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads.insert (Base.toAddressMasked word) ∧
      after.state.storageReads = evm.state.storageReads := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨rfl, -⟩ := popWord_of_stack hs h1
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  have s5 := (state_accessAddress e4 (Base.toAddressMasked word)).trans
    ((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
      (popWord_sameContext h3)).trans (popWord_sameContext h4)).state
  obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rw [← ((chargeGasAndMemory_sameContext h6).state.trans s5)]
  exact ⟨rfl, rfl⟩

/-- EXTCODEHASH adds the account at its address to the account reads.

It keeps every other read. -/
theorem reads_extcodehashStep {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hs : evm.stack.val = word :: rest) (h : extcodehashStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads.insert (Base.toAddressMasked word) ∧
      after.state.storageReads = evm.state.storageReads := by
  rw [extcodehashStep_cons hs] at h
  dsimp only [Except.map] at h
  split at h
  · cases h
  · cases h
    rw [state_accessAddress]
    exact ⟨rfl, rfl⟩

/-- SELFBALANCE adds the current account to the account reads.

It keeps every other read.

It has no step of its own: it reads the frame once the read is recorded. -/
theorem reads_selfbalanceStep {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} (hstep : accountStep fork .selfbalance = some run)
    (h : run evm = .ok after) :
    after.state.accountReads = evm.state.accountReads.insert evm.message.currentTarget ∧
      after.state.storageReads = evm.state.storageReads := by
  simp only [accountStep] at hstep
  split at hstep
  · simp only [Option.some.injEq] at hstep
    subst hstep
    rw [(readFrame_sameContext h).state]
    exact ⟨rfl, rfl⟩
  · cases hstep

/-- SLOAD adds its slot to the storage reads of the current account.

It keeps every other read. -/
theorem reads_sloadStep {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hs : evm.stack.val = word :: rest) (h : sloadStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads ∧
      after.state.storageReads = evm.state.storageReads.insert evm.message.currentTarget
        ((evm.state.storageReads.getD evm.message.currentTarget ∅).insert
          (U256.toBeBytes word)) := by
  rw [sloadStep_cons hs] at h
  dsimp only [Except.map] at h
  split at h
  · cases h
  · cases h
    rw [state_accessStorageKey]
    exact ⟨rfl, rfl⟩

/-- SSTORE adds its slot to the storage reads of the current account, even when it then halts. -/
theorem reads_sstoreStep {evm after : Evm fork Meter} {key new : U256} {rest : List U256}
    -- The stack holds the key on top, then the new value.
    (hs : evm.stack.val = key :: new :: rest)
    -- The SSTORE step gives the frame `after`.
    (h : sstoreStep evm = .ok after) :
    -- The read of the slot is recorded even on a halt, as EIP-7928 asks.
    after.state.storageReads = evm.state.storageReads.insert evm.message.currentTarget
        ((evm.state.storageReads.getD evm.message.currentTarget ∅).insert
          (U256.toBeBytes key)) ∧
      -- When it halts after reading, it keeps the account reads.
      ((after.state.accountReads = evm.state.accountReads ∧
          -- In that case the frame holds an error.
          ∃ e, after.error = some e) ∨
        -- When it completes, its write adds the current account to the account reads.
        (after.state.accountReads = evm.state.accountReads.insert evm.message.currentTarget ∧
          -- In that case the frame keeps its error.
          after.error = evm.error)) := by
  obtain ⟨-, w1, e1, w2, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  obtain ⟨rfl, r1, -⟩ := popWord_of_stack hs h1
  obtain ⟨rfl, -⟩ := popWord_of_stack r1 h2
  have err1 : e1.error = evm.error := by
    obtain ⟨⟨_, _⟩, -, h1'⟩ := Base.bind_ok_iff.mp h1
    cases h1'
    rfl
  have err2 : e2.error = e1.error := by
    obtain ⟨⟨_, _⟩, -, h2'⟩ := Base.bind_ok_iff.mp h2
    cases h2'
    rfl
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  let e3 := (accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes key)).2
  have s3 : e3.state = evm.state ∧ e3.error = evm.error := by
    have herr : e3.error = e2.error := by
      obtain ⟨_, hk⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes key)
      show (accessStorageKey e2 _ _).2.error = _
      rw [hk]
    exact ⟨(state_accessStorageKey e2 _ _).trans c2.state, herr.trans (err2.trans err1)⟩
  rcases h with ⟨e4, e5, state, h4, h5, -, hset, rfl⟩ | ⟨e, -, rfl⟩
  · -- From Hegotá, the charge of state gas also records the slot that paid it.
    obtain ⟨e5', _, h5', rfl⟩ := chargeSlotStateGas_eq_ok h5
    have err4 : e4.error = e3.error := by
      obtain ⟨_, -, h4'⟩ := Base.bind_ok_iff.mp h4
      cases h4'
      exact error_refillSlotStateGas _ _ _ _
    have err5 : e5'.error = e4.error := by
      obtain ⟨_, -, h5''⟩ := Base.bind_ok_iff.mp h5'
      cases h5''
      rfl
    have c5 := (chargeGas_sameContext h4).trans (chargeStateGas_sameContext h5')
    dsimp only at hset
    have hset' : e5'.state.setStorage e2.message.currentTarget (U256.toBeBytes key) new =
        .ok state := by
      revert hset
      cases e5'.state.setStorage e2.message.currentTarget (U256.toBeBytes key) new <;>
        simp [Except.mapError]
    obtain ⟨ha, hst⟩ := State.TransactionState.reads_setStorage hset'
    refine ⟨?_, .inr ⟨?_, err5.trans (err4.trans s3.2)⟩⟩
    · show state.storageReads = _
      rw [hst, c5.state, state_refillSlotStateGas]
      show (recordStorageRead e3 _ _).state.storageReads = _
      simp [recordStorageRead, State.TransactionState.recordStorageRead, s3.1, c2.message]
    · show state.accountReads = _
      rw [ha, c5.state, state_refillSlotStateGas]
      show (recordStorageRead e3 _ _).state.accountReads.insert _ = _
      simp [recordStorageRead, State.TransactionState.recordStorageRead, s3.1, c2.message]
  · refine ⟨?_, .inl ⟨?_, e, rfl⟩⟩
    · show (recordStorageRead e3 _ _).state.storageReads = _
      simp [recordStorageRead, State.TransactionState.recordStorageRead, s3.1, c2.message]
    · show (recordStorageRead e3 _ _).state.accountReads = _
      simp [recordStorageRead, State.TransactionState.recordStorageRead, s3.1]

/-- SSTORE reads its slot, whether it then completes or halts.

The slot is the top word of the stack, in the storage of the current account. -/
theorem mem_storageReads_sstoreStep {evm after : Evm fork Meter} {key new : U256}
    {rest : List U256} (hs : evm.stack.val = key :: new :: rest)
    (h : sstoreStep evm = .ok after) :
    U256.toBeBytes key ∈ after.state.storageReads.getD evm.message.currentTarget ∅ := by
  rw [(reads_sstoreStep hs h).1, Std.ExtTreeMap.getD_insert_self]
  exact Std.ExtTreeSet.mem_insert_self

omit [GasMeter Meter] in
/-- Completing SELFDESTRUCT records its account reads, and from Paris some storage reads. -/
theorem reads_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    -- The frames `evm` and `after` are the frames before and after.
    {evm after : Evm fork Meter}
    -- Completing SELFDESTRUCT gives the frame `after`.
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    -- The current account and the beneficiary join the account reads.
    after.state.accountReads =
        (evm.state.accountReads.insert evm.message.currentTarget).insert beneficiary ∧
      -- The storage reads of each address follow the cases below.
      ∀ address, after.state.storageReads[address]? =
        -- The first case needs Paris or later, and one of two accounts.
        if fork ≥ .paris ∧
            -- One is the current account with no nonce and no code, which the transfer empties.
            ((address = evm.message.currentTarget ∧
                { evm.state.getAccount evm.message.currentTarget with balance := 0 } =
                  State.EMPTY_ACCOUNT) ∨
              -- The other is the beneficiary, when the step leaves it empty.
              (address = beneficiary ∧
                after.state.getAccount beneficiary = State.EMPTY_ACCOUNT)) then
          -- In that case, the keys written at that address join its storage reads.
          (evm.state.destroyStorage address).storageReads[address]?
        -- Otherwise, and for every address before Paris, the address keeps its storage reads.
        else evm.state.storageReads[address]? := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact reads_selfdestructTransfer run.stateOk

omit [GasMeter Meter] in
/-- Completing SELFDESTRUCT adds the current account and the beneficiary to the account reads. -/
theorem accountReads_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.accountReads =
      (evm.state.accountReads.insert evm.message.currentTarget).insert beneficiary :=
  (reads_finishSelfdestruct h).1

/-- SELFDESTRUCT adds its beneficiary to the account reads, even when it then halts. -/
theorem reads_selfdestructStep {evm after : Evm fork Meter} {word : U256}
    -- The list `rest` is the rest of the stack.
    {rest : List U256}
    -- Exclude a frame environment before Hegotá, which gives an immediate revert.
    (plain : ¬ (fork < .hegota ∧ evm.message.txEnv.frame.isSome = true))
    -- The stack holds the word of the beneficiary on top.
    (hs : evm.stack.val = word :: rest)
    -- The SELFDESTRUCT step gives the frame `after`.
    (h : selfdestructStep fork evm = .ok after) :
    -- When it halts after reading the beneficiary, the beneficiary joins the account reads.
    (after.state.accountReads = evm.state.accountReads.insert (Base.toAddressMasked word) ∧
        -- In that case it keeps every storage read.
        after.state.storageReads = evm.state.storageReads ∧
        -- In that case the frame holds an error.
        ∃ e, after.error = some e) ∨
      -- When it completes, the current account and the beneficiary join the account reads.
      (after.state.accountReads =
          (evm.state.accountReads.insert evm.message.currentTarget).insert
            (Base.toAddressMasked word) ∧
        -- In that case the storage reads of each address follow the cases below.
        (∀ address, after.state.storageReads[address]? =
          -- From Paris, the first case needs an account that the step empties, even for a moment.
          if fork ≥ .paris ∧
              -- One is the current account with no nonce and no code, which the transfer empties.
              ((address = evm.message.currentTarget ∧
                  { evm.state.getAccount evm.message.currentTarget with balance := 0 } =
                    State.EMPTY_ACCOUNT) ∨
                -- The other is the beneficiary, when the step leaves it empty.
                (address = Base.toAddressMasked word ∧
                  after.state.getAccount (Base.toAddressMasked word) = State.EMPTY_ACCOUNT)) then
            -- In that case, the keys written at that address join its storage reads.
            (evm.state.destroyStorage address).storageReads[address]?
          -- Otherwise, and for every address before Paris, the address keeps its storage reads.
          else evm.state.storageReads[address]?) ∧
        -- In that case the frame keeps its error.
        after.error = evm.error) := by
  obtain ⟨framed, -⟩ | ⟨w, _, paid, hw, hpaid, hstate, herr, hrest⟩ := selfdestructStep_eq_ok h
  · exact False.elim (plain framed)
  obtain rfl : w = word := (List.cons.inj (hw.symm.trans hs)).1
  rcases hrest with ⟨refund, finished⟩ | ⟨e, rfl⟩
  · right
    obtain ⟨ha, hst⟩ := reads_finishSelfdestruct finished
    rw [hpaid.message, hstate] at ha hst
    refine ⟨?_, hst, (error_finishSelfdestruct finished).trans herr⟩
    rw [ha]
    ext a
    simp [State.TransactionState.recordAccountRead, Std.ExtTreeSet.mem_insert, or_left_comm]
  · left
    rw [state_exceptionalHalt, hstate]
    exact ⟨rfl, rfl, e, rfl⟩

/-- SELFDESTRUCT adds its beneficiary to the account reads, even when it then halts. -/
theorem accountReads_selfdestructStep {evm after : Evm fork Meter} {word : U256}
    -- The list `rest` is the rest of the stack.
    {rest : List U256}
    -- Exclude a frame environment before Hegotá, which gives an immediate revert.
    (plain : ¬ (fork < .hegota ∧ evm.message.txEnv.frame.isSome = true))
    -- The stack holds the word of the beneficiary on top.
    (hs : evm.stack.val = word :: rest)
    -- The SELFDESTRUCT step gives the frame `after`.
    (h : selfdestructStep fork evm = .ok after) :
    -- When it halts after reading the beneficiary, the beneficiary joins the account reads.
    (after.state.accountReads = evm.state.accountReads.insert (Base.toAddressMasked word) ∧
        -- In that case the frame holds an error.
        ∃ e, after.error = some e) ∨
      -- Or the current account and the beneficiary join the account reads, as on completion.
      after.state.accountReads =
        (evm.state.accountReads.insert evm.message.currentTarget).insert
          (Base.toAddressMasked word) := by
  rcases reads_selfdestructStep plain hs h with ⟨ha, -, he⟩ | ⟨ha, -⟩
  · exact .inl ⟨ha, he⟩
  · exact .inr ha

/-- Every other instruction of the dispatch keeps the account and storage reads.

The dispatch leaves out the calls and the creations, which read accounts too.

Of its own instructions, the nine that read an account or a storage slot are left out.

So is APPROVE, which reads the accounts it writes, by EIP-8141. -/
theorem reads_instruction {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} (hrun : instruction fork op = some run)
    (ordinary : op ∉ [.balance, .selfbalance, .extcodesize, .extcodecopy, .extcodehash,
      .sload, .sstore, .selfdestruct, .setselfdelegate,
      .approve])
    (h : run evm = .ok after) :
    after.state.accountReads = evm.state.accountReads ∧
      after.state.storageReads = evm.state.storageReads := by
  apply instruction_cases hrun <;> intro hf
  · have hs := (stackOnlyStep_sameContext hf h).state
    exact ⟨by rw [hs], by rw [hs]⟩
  · have hs := (controlFlowStep_sameContext hf h).state
    exact ⟨by rw [hs], by rw [hs]⟩
  · have hs := (memoryDataStep_sameContext hf h).state
    exact ⟨by rw [hs], by rw [hs]⟩
  · cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hf
    case «return» =>
      subst hf
      have hs := (returnStep_sameContext h).state
      exact ⟨by rw [hs], by rw [hs]⟩
    case revert =>
      split at hf
      · cases hf
        have hs := (revertStep_sameContext h).state
        exact ⟨by rw [hs], by rw [hs]⟩
      · cases hf
  · have hs := (environmentStep_sameContext hf h).state
    exact ⟨by rw [hs], by rw [hs]⟩
  · cases op <;> simp only [accountStep, reduceCtorEq] at hf <;> exact absurd (by simp) ordinary
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;>
      exact absurd (by simp) ordinary
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · have hs := (tloadStep_sameContext h).state
      exact ⟨by rw [hs], by rw [hs]⟩
    · obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨v, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · cases h
        have hs := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
          (chargeGas_sameContext h3)).state
        obtain ⟨ha, hst⟩ := State.TransactionState.reads_setTransientStorage e3.state
          e3.message.currentTarget (U256.toBeBytes w) v
        exact ⟨ha.trans (by rw [hs]), hst.trans (by rw [hs])⟩
    · obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨v, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · cases h
        have hs := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
          (chargeGas_sameContext h3)).state
        obtain ⟨ha, hst⟩ := State.TransactionState.reads_setVouchStorage e3.state
          e3.message.currentTarget (U256.toBeBytes w) v
        exact ⟨ha.trans (by rw [hs]), hst.trans (by rw [hs])⟩
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    exact ⟨by rw [hs], by rw [hs]⟩
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd (by simp) ordinary
  · have hs := (frameStep_sameContext hf (fun e => ordinary (by simp [e])) h).state
    exact ⟨by rw [hs], by rw [hs]⟩
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd (by simp) ordinary

end EthLib.Execution.Evm
