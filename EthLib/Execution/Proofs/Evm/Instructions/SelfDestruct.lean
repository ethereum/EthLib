module

public import EthLib.Execution.Evm.Gas.CallGas
public import EthLib.Execution.Evm.Instructions.SelfDestruct
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.State.Tracker
import EthLib.Base.Proofs.MapM

/-!
# Proofs: `Evm.Instructions.SelfDestruct`

This file proves what SELFDESTRUCT deletes, where its ether goes and what it costs.

It also proves what SELFDESTRUCT reads and what it logs.

From Hegotá, SENDALL transfers the balance and marks no account for deletion.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

omit [GasMeter Meter] in
/-- The steps of a successful end of SELFDESTRUCT: the frame is not static, then the transfer.

Only the frame after the run reads the refund. -/
structure FinishSelfdestructRun (beneficiary : Address) (refund : Nat) (evm : Evm fork Meter) where
  /-- At every fork, the frame before the end is not static. -/
  dynamicOk :
    -- By EIP-214, SELFDESTRUCT fails in a static frame, which STATICCALL opens from Byzantium.
    evm.message.isStatic = false
  /-- The state after the transfer of the balance of the current account to the beneficiary. -/
  state : TransactionState
  /-- At every fork, the transfer succeeds from the state of the frame before the end. -/
  stateOk : selfdestructTransfer fork evm.state evm.message.currentTarget beneficiary = .ok state

omit [GasMeter Meter] in
/-- The frame after a run: halted, with the state after the transfer and the substate updated. -/
abbrev FinishSelfdestructRun.result {beneficiary : Address} {refund : Nat}
    {evm : Evm fork Meter} (run : FinishSelfdestructRun beneficiary refund evm) : Evm fork Meter :=
  { evm with
    state := run.state
    running := false
    substate := { evm.substate with
      -- Before Cancun, the current account joins the accounts to delete.
      --
      -- From Cancun until Hegotá, it joins only if the transaction created it, by EIP-6780.
      --
      -- From Hegotá, SENDALL of EIP-4758 marks no account for deletion.
      accountsToDelete :=
        if fork < .dencun ∨
            (fork < .hegota ∧ evm.message.currentTarget ∈ run.state.createdAccounts) then
          evm.substate.accountsToDelete.insert evm.message.currentTarget
        else evm.substate.accountsToDelete
      -- From Glamsterdam, a move of a positive balance to another account adds a log, by EIP-7708.
      logs := pushTransferLog fork evm.substate.logs evm.message.currentTarget beneficiary
        (evm.state.getAccount evm.message.currentTarget).balance
      -- The simulated logs gain that log from Glamsterdam, and before it one for any positive move.
      simulatedLogs := pushSimulatedTransferLog fork evm.substate.simulatedLogs
        evm.message.currentTarget beneficiary
        (evm.state.getAccount evm.message.currentTarget).balance false
      -- The refund counter grows by the refund that the end is given.
      refundCounter := evm.substate.refundCounter + refund
      -- From Spurious Dragon, before Paris, a beneficiary empty after the move is touched.
      --
      -- A beneficiary that does not exist is not empty.
      touchedAccounts :=
        if fork ≥ .spuriousDragon ∧ fork < .paris ∧
            run.state.accountExistsAndIsEmpty beneficiary then
          evm.substate.touchedAccounts.insert beneficiary
        else evm.substate.touchedAccounts } }

omit [GasMeter Meter] in
/-- A successful end of SELFDESTRUCT gives a run whose result is the frame it returns. -/
theorem finishSelfdestruct_steps {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    ∃ run : FinishSelfdestructRun beneficiary refund evm, after = run.result := by
  unfold finishSelfdestruct at h
  split at h
  · cases h
  · rename_i dynamic
    obtain ⟨state, stateOk, h⟩ := Base.bind_ok_iff.mp h
    -- Nothing after the transfer can fail, so the frame that the step returns is `after`.
    cases h
    exact ⟨⟨Bool.eq_false_iff.mpr dynamic, state, Base.mapError_ok_iff.mp stateOk⟩, rfl⟩

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT stops the frame. -/
theorem running_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.running = false := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  rfl

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT succeeds only outside a static frame. -/
theorem isStatic_eq_false_of_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    evm.message.isStatic = false := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact run.dynamicOk

omit [GasMeter Meter] in
/-- Given a run, the end of SELFDESTRUCT succeeds and returns its result. -/
theorem finishSelfdestruct_eq_result {beneficiary : Address} {refund : Nat}
    {evm : Evm fork Meter} (run : FinishSelfdestructRun beneficiary refund evm) :
    finishSelfdestruct fork beneficiary refund evm = .ok run.result := by
  unfold finishSelfdestruct
  -- The frame is not static, and the transfer gives the state of the run.
  simp only [run.dynamicOk, Bool.false_eq_true, ↓reduceIte, run.stateOk, Except.mapError,
    bind, Except.bind]
  rfl

omit [GasMeter Meter] in
/-- From Cancun, an account that the transaction did not create is not recorded for deletion. -/
theorem finishSelfdestruct_keeps_account {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (cancun : fork ≥ .dencun)
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after)
    (old : evm.message.currentTarget ∉ after.state.createdAccounts) :
    after.substate.accountsToDelete = evm.substate.accountsToDelete := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  have : ¬ (fork < .dencun) := Nat.not_lt.mpr cancun
  simp_all

omit [GasMeter Meter] in
/-- Before Cancun, the current account is recorded for deletion. -/
theorem finishSelfdestruct_deletes {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (early : fork < .dencun)
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    evm.message.currentTarget ∈ after.substate.accountsToDelete := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  simp [early]

omit [GasMeter Meter] in
/-- From Hegotá, SENDALL adds no account to those marked for deletion. -/
theorem finishSelfdestruct_keeps_of_hegota {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (hegota : fork ≥ .hegota)
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.substate.accountsToDelete = evm.substate.accountsToDelete := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  have : ¬ (fork < .dencun) := Nat.not_lt.mpr (Nat.le_trans (by decide) hegota)
  have : ¬ (fork < .hegota) := Nat.not_lt.mpr hegota
  simp_all

omit [GasMeter Meter] in
/-- SENDALL also leaves the deletion set unchanged at the provisional fork. -/
theorem finishSelfdestruct_keeps_of_provisional {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (provisional : fork ≥ .provisional)
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.substate.accountsToDelete = evm.substate.accountsToDelete := by
  exact finishSelfdestruct_keeps_of_hegota (Nat.le_trans (by decide) provisional) h

/-- From London, SELFDESTRUCT gives no refund. -/
theorem refund_selfdestruct_of_london (london : fork ≥ .london) :
    selfdestructRefund fork = 0 := by
  simp [selfdestructRefund, london]

/-! ## The order of the errors -/

/-- A frame environment passed directly to the EVM before Hegotá gives an empty revert. -/
theorem selfdestructStep_of_frame (evm : Evm fork Meter)
    (framed : fork < .hegota ∧ evm.message.txEnv.frame.isSome = true) :
    selfdestructStep fork evm = .ok (revertWithoutOutput evm) := by
  simp [selfdestructStep, framed.1, framed.2, pure, Except.pure]

/-- From Glamsterdam, outside a frame transaction, a static frame fails before the pop. -/
theorem selfdestructStep_eq_error_of_isStatic (evm : Evm fork Meter)
    (plain : evm.message.txEnv.frame = none) (late : fork ≥ .glamsterdam)
    (static : evm.message.isStatic = true) :
    selfdestructStep fork evm = .error .writeInStaticContext := by
  simp [selfdestructStep, plain, late, static, throw, throwThe, MonadExceptOf.throw, bind,
    Except.bind]

/-- SENDALL fails before the pop in every static frame, including those in frame transactions. -/
theorem selfdestructStep_eq_error_of_hegota_isStatic (evm : Evm fork Meter)
    (late : fork ≥ .hegota) (static : evm.message.isStatic = true) :
    selfdestructStep fork evm = .error .writeInStaticContext := by
  have since : fork ≥ .glamsterdam := Nat.le_trans (by decide) late
  have active : ¬ (fork < .hegota) := Nat.not_lt.mpr late
  simp [selfdestructStep, active, since, static, throw, throwThe,
    MonadExceptOf.throw, bind, Except.bind]

/-- Outside a frame transaction, an empty stack fails once the static check has passed. -/
theorem selfdestructStep_eq_error_of_stack_eq_nil (evm : Evm fork Meter)
    (plain : evm.message.txEnv.frame = none) (empty : evm.stack.val = [])
    (allowed : ¬(fork ≥ .glamsterdam ∧ evm.message.isStatic = true)) :
    selfdestructStep fork evm = .error .stackUnderflow := by
  simp [selfdestructStep, plain, allowed, popWord_of_nil empty, bind, Except.bind]

/-- From Glamsterdam, a frame without the price for a beneficiary with an account fails.

It fails before the read of the beneficiary, outside a frame transaction. -/
theorem selfdestructStep_eq_error_of_gasLeft_lt (evm : Evm fork Meter) (word : U256)
    (rest : Stack) (plain : evm.message.txEnv.frame = none)
    (stack : evm.stack.val = word :: rest.val)
    (late : fork ≥ .glamsterdam) (dynamic : evm.message.isStatic = false)
    (short : let access := accessAddress { evm with stack := rest } (toAddressMasked word)
      GasMeter.gasLeft access.2.gas < selfdestructCost fork access.1 false) :
    selfdestructStep fork evm = .error .outOfGas := by
  simp only at short
  have pop : popWord evm = .ok (word, { evm with stack := rest }) := popWord_of_cons stack
  simp [selfdestructStep, plain, dynamic, pop, bind, Except.bind, checkGas, late, short, throw,
    throwThe, MonadExceptOf.throw]

/-- Once the gas check has passed, a failed charge halts the frame that read the beneficiary. -/
theorem selfdestructStep_eq_exceptionalHalt_of_charge_error (evm : Evm fork Meter)
    (word : U256) (rest : Stack) (plain : evm.message.txEnv.frame = none)
    -- The stack holds the word of the beneficiary on top of `rest`.
    (stack : evm.stack.val = word :: rest.val)
    -- From Glamsterdam, the frame is not static.
    (allowed : ¬(fork ≥ .glamsterdam ∧ evm.message.isStatic = true)) {e : EvmError}
    -- The error `e` does not abort the run.
    (aborts : e.aborts = false) :
    -- `beneficiary` is the address in the low 160 bits of the word.
    let beneficiary := toAddressMasked word
    -- `access` is whether the beneficiary was cold, with the popped frame that accesses it.
    let access := accessAddress { evm with stack := rest } beneficiary
    -- `readFrame` is that frame after it records the read of the beneficiary.
    let readFrame := recordAccountRead access.2 beneficiary
    -- `creates` is whether the beneficiary gets a new account.
    let creates := selfdestructCreatesAccount fork readFrame.state
      readFrame.message.currentTarget beneficiary
    -- The gas check at the price without a new account passes.
    checkGas access.2 (selfdestructCost fork access.1 false) = .ok () →
    -- The charge of the execution gas, then of the state gas, fails with `e`.
    (chargeGas readFrame (selfdestructCost fork access.1 creates) >>= fun charged =>
      chargeStateGas charged (selfdestructStateGas fork creates)) = .error e →
    -- The step halts `readFrame` with the error `e`.
    selfdestructStep fork evm = .ok (exceptionalHalt readFrame e) := by
  intro beneficiary access readFrame creates checked failed
  have pop : popWord evm = .ok (word, { evm with stack := rest }) := popWord_of_cons stack
  simp only [beneficiary, access, readFrame, creates] at checked failed ⊢
  simp only [selfdestructStep, plain, Option.isSome_none, Bool.false_eq_true, allowed, ite_false,
    bind, Except.bind, pop, checked]
  simp only [bind, Except.bind] at failed
  split at failed
  · cases failed
    simp [keepReads, aborts]
  · simp [failed, keepReads, aborts]

/-! ## The ether -/

/-- A successful transfer of SELFDESTRUCT takes one of three paths. -/
theorem selfdestructTransfer_eq_ok {state after : TransactionState}
    {originator beneficiary : Address}
    -- The transfer succeeds with the state `after`.
    (h : selfdestructTransfer fork state originator beneficiary = .ok after) :
    -- From Dencun, the balance of the originator moves to the beneficiary, giving `moved`.
    (fork ≥ .dencun ∧ ∃ moved,
        state.moveEther fork originator beneficiary (state.getAccount originator).balance =
          .ok moved ∧
        -- The first case is a fork before Glamsterdam and an originator created in the transaction.
        ((fork < .glamsterdam ∧ originator ∈ moved.createdAccounts) ∧
            -- The originator then has a balance of 0 in the result.
            moved.setAccountBalance fork originator 0 = .ok after ∨
          -- Otherwise, the result is the state after the move.
          ¬(fork < .glamsterdam ∧ originator ∈ moved.createdAccounts) ∧ after = moved)) ∨
      -- Before Dencun, the beneficiary gains the balance of the originator, giving `credited`.
      (¬fork ≥ .dencun ∧ ∃ credited,
        state.createEther fork beneficiary (state.getAccount originator).balance =
          .ok credited ∧
        -- Then the balance of the originator is set to 0.
        credited.setAccountBalance fork originator 0 = .ok after) := by
  unfold selfdestructTransfer at h
  dsimp only at h
  split at h
  · obtain ⟨moved, hmove, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact .inl ⟨‹_›, moved, hmove, .inl ⟨‹_›, h⟩⟩
    · cases h
      exact .inl ⟨‹_›, after, hmove, .inr ⟨‹_›, rfl⟩⟩
  · obtain ⟨credited, hcredit, h⟩ := Base.bind_ok_iff.mp h
    exact .inr ⟨‹_›, credited, hcredit, h⟩

/-- The account at each address after a successful transfer of SELFDESTRUCT, at every fork. -/
theorem getAccount_selfdestructTransfer {state after : TransactionState}
    {originator beneficiary : Address}
    -- The transfer succeeds with the state `after`.
    (h : selfdestructTransfer fork state originator beneficiary = .ok after)
    (address : Address) :
    -- The account at `address` after the transfer, read without storage, is as follows.
    after.getAccount address =
      -- The first case is the originator.
      if address = originator then
        -- Its account keeps every field but its balance.
        { state.getAccount originator with
          -- The originator keeps its balance only as its own beneficiary, if it burns nothing.
          balance :=
            -- The first condition is that the originator is its own beneficiary.
            if originator = beneficiary ∧
                -- It burns nothing: from Dencun, and from Glamsterdam if this transaction made it.
                ¬(fork < .dencun ∨ (fork < .glamsterdam ∧ originator ∈ state.createdAccounts)) then
              (state.getAccount originator).balance
            -- Otherwise its balance is 0.
            else 0 }
      -- Another beneficiary gains the balance of the originator.
      else if address = beneficiary then
        -- Its account keeps every other field.
        { state.getAccount beneficiary with
          balance :=
            (state.getAccount beneficiary).balance + (state.getAccount originator).balance }
      -- Every other account is unchanged.
      else state.getAccount address := by
  -- After a write of a balance, only the written address has a new balance.
  have set : ∀ {tx tx' : TransactionState} {a : Address} {v : U256},
      tx.setAccountBalance fork a v = .ok tx' → ∀ q, tx'.getAccount q =
        if q = a then { tx.getAccount a with balance := v } else tx.getAccount q := by
    intro tx tx' a v hs q
    obtain ⟨hself, hrest⟩ := TransactionState.getAccount_setAccountBalance hs
    split
    · subst q
      exact hself
    · simp only [TransactionState.getAccount, hrest q ‹_›]
  rcases selfdestructTransfer_eq_ok h with
      ⟨hd, moved, hm, ⟨hc, hs⟩ | ⟨hc, rfl⟩⟩ | ⟨hd, credited, hcr, hs⟩
  -- From Cancun to BPO5, the move, then a created originator drops to 0.
  · rw [TransactionState.createdAccounts_moveEther hm] at hc
    have burns : fork < .dencun ∨ (fork < .glamsterdam ∧ originator ∈ state.createdAccounts) :=
      .inr hc
    rw [set hs]
    by_cases same : originator = beneficiary
    · subst same
      obtain ⟨hself, hrest⟩ := TransactionState.moveEther_self hm
      split
      · simp [hself, burns]
      · rename_i hne
        simp [hrest address hne]
    · obtain ⟨-, -, ho, hb, hrest⟩ := TransactionState.moveEther_eq_ok same hm
      split
      · simp [ho, same]
      · rename_i hne
        split
        · subst address
          exact hb
        · exact hrest address hne ‹_›
  -- From Cancun, with nothing to burn, the move alone.
  · rw [TransactionState.createdAccounts_moveEther hm] at hc
    have keeps : ¬(fork < .dencun ∨ (fork < .glamsterdam ∧ originator ∈ state.createdAccounts)) :=
      fun burns => burns.elim (Nat.not_lt.mpr hd) hc
    by_cases same : originator = beneficiary
    · subst same
      obtain ⟨hself, hrest⟩ := TransactionState.moveEther_self hm
      split
      · subst address
        simp [hself, keeps]
      · rename_i hne
        simp [hrest address hne]
    · obtain ⟨-, -, ho, hb, hrest⟩ := TransactionState.moveEther_eq_ok same hm
      split
      · subst address
        simp [ho, same]
      · rename_i hne
        split
        · subst address
          exact hb
        · exact hrest address hne ‹_›
  -- Before Cancun, the credit of the beneficiary, then the originator drops to 0.
  · obtain ⟨account, hf, hb, hrest⟩ := TransactionState.modifyState_eq_ok hcr
    -- A credit that would overflow fails, so the credit here added the balance.
    unfold State.Account.credit at hf
    split at hf
    · cases hf
      have burns : fork < .dencun ∨ (fork < .glamsterdam ∧ originator ∈ state.createdAccounts) :=
        .inl (Nat.lt_of_not_le hd)
      rw [set hs]
      split
      · subst address
        by_cases same : originator = beneficiary
        · subst same
          simp [hb, burns]
        · simp [hrest originator same, burns]
      · rename_i hne
        split
        · subst address
          exact hb
        · exact hrest address ‹_›
    · cases hf

/-- From Glamsterdam, the transfer of SELFDESTRUCT moves the whole balance, and nothing more.

So SELFDESTRUCT burns no ether, by EIP-8246. -/
theorem selfdestructTransfer_of_glamsterdam (h : fork ≥ .glamsterdam) (state : TransactionState)
    (originator beneficiary : Address) :
    selfdestructTransfer fork state originator beneficiary =
      state.moveEther fork originator beneficiary (state.getAccount originator).balance := by
  have dencun : fork ≥ .dencun := Nat.le_trans (by decide) h
  have : ¬fork < .glamsterdam := Nat.not_lt.mpr h
  simp only [selfdestructTransfer, dencun, this, false_and, ↓reduceIte, bind_pure]

/-- From Glamsterdam, SELFDESTRUCT keeps the sum of the balances of originator and beneficiary. -/
theorem selfdestructTransfer_balance_of_glamsterdam
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    {state after : TransactionState} {originator beneficiary : Address}
    -- The transfer succeeds with the state `after`.
    (ht : selfdestructTransfer fork state originator beneficiary = .ok after) :
    -- The balances of the originator and the beneficiary sum to the same total as before.
    (after.getAccount originator).balance.toNat + (after.getAccount beneficiary).balance.toNat =
        -- When they are one account, its balance is counted once for each name.
        (state.getAccount originator).balance.toNat +
          (state.getAccount beneficiary).balance.toNat ∧
      -- Every other account is unchanged, so no ether is gone.
      ∀ other, other ≠ originator → other ≠ beneficiary →
        after.getAccount other = state.getAccount other := by
  rw [selfdestructTransfer_of_glamsterdam h] at ht
  exact TransactionState.moveEther_balance ht

omit [GasMeter Meter] in
/-- From Hegotá, SENDALL keeps every account's nonce and code hash. -/
theorem finishSelfdestruct_nonce_codeHash_of_hegota
    {beneficiary : Address} {refund : Nat} {evm after : Evm fork Meter}
    (late : fork ≥ .hegota)
    (hf : finishSelfdestruct fork beneficiary refund evm = .ok after) (address : Address) :
    (after.state.getAccount address).nonce = (evm.state.getAccount address).nonce ∧
      (after.state.getAccount address).codeHash = (evm.state.getAccount address).codeHash := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps hf
  have moved := run.stateOk
  rw [selfdestructTransfer_of_glamsterdam (Nat.le_trans (by decide) late)] at moved
  exact TransactionState.moveEther_nonce_codeHash moved address

/-- From Glamsterdam, an account that names itself as beneficiary reads as before.

That read covers its nonce, balance and code hash, but not its storage. -/
theorem getAccount_selfdestructTransfer_self_of_glamsterdam (h : fork ≥ .glamsterdam)
    {state after : TransactionState} {originator : Address}
    (ht : selfdestructTransfer fork state originator originator = .ok after) :
    after.getAccount originator = state.getAccount originator := by
  rw [selfdestructTransfer_of_glamsterdam h] at ht
  exact (TransactionState.moveEther_self ht).1

omit [GasMeter Meter] in
/-- From Glamsterdam, the end of SELFDESTRUCT keeps the sum of two balances. -/
theorem finishSelfdestruct_balance_of_glamsterdam
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    {beneficiary : Address} {refund : Nat} {evm after : Evm fork Meter}
    -- The end of SELFDESTRUCT succeeds with the frame `after`.
    (hf : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    -- The balances of the current account and the beneficiary sum to the same total as before.
    (after.state.getAccount evm.message.currentTarget).balance.toNat +
        (after.state.getAccount beneficiary).balance.toNat =
      -- When they are one account, its balance is counted once for each name.
      (evm.state.getAccount evm.message.currentTarget).balance.toNat +
        (evm.state.getAccount beneficiary).balance.toNat ∧
      -- Every other account is unchanged.
      ∀ other, other ≠ evm.message.currentTarget → other ≠ beneficiary →
        after.state.getAccount other = evm.state.getAccount other := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps hf
  exact selfdestructTransfer_balance_of_glamsterdam h run.stateOk

/-- From Cancun to BPO5, an account created in the transaction that names itself burns its ether.

Its balance drops to 0. -/
theorem selfdestructTransfer_self_burns (_h : fork ≥ .dencun) (hlt : fork < .glamsterdam)
    {state after : TransactionState} {originator : Address}
    (created : originator ∈ state.createdAccounts)
    (ht : selfdestructTransfer fork state originator originator = .ok after) :
    (after.getAccount originator).balance = 0 := by
  simp [getAccount_selfdestructTransfer ht, hlt, created]

/-! ## The price -/

/-- From Glamsterdam, a new beneficiary costs the write of an account, 9000 execution gas. -/
theorem selfdestructNewAccount_of_glamsterdam (h : fork ≥ .glamsterdam) :
    selfdestructNewAccountCost fork = 9000 := by
  simp only [selfdestructNewAccountCost, h, ↓reduceIte]
  rfl

/-- From Glamsterdam, a new beneficiary costs the state gas of a new account, 183600. -/
theorem selfdestructStateGas_of_glamsterdam (h : fork ≥ .glamsterdam) :
    selfdestructStateGas fork true = 183600 := by
  simp only [selfdestructStateGas, h, and_self, ↓reduceIte]
  rfl

/-- No SELFDESTRUCT pays state gas before Glamsterdam, nor without a new beneficiary. -/
theorem selfdestructStateGas_eq_zero (h : fork < .glamsterdam ∨ createsAccount = false) :
    selfdestructStateGas fork createsAccount = 0 := by
  unfold selfdestructStateGas
  rcases h with h | h
  · have : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
    simp [this]
  · simp [h]

/-- From Tangerine Whistle to Glamsterdam, a new beneficiary adds the price of a new account.

That price is what a CALL pays for the account that it creates. -/
theorem selfdestructCost_selfdestructCreatesAccount
    -- The fork is before Glamsterdam.
    (hlt : fork < .glamsterdam)
    -- Let `cold` say whether the access is cold, and take any state, originator and beneficiary.
    (cold : Bool) (state : TransactionState) (originator beneficiary : Address) :
    -- The price with the flag of a new account for the beneficiary is the following sum.
    selfdestructCost fork cold (selfdestructCreatesAccount fork state originator beneficiary) =
      -- The first term is the price without a new account.
      selfdestructCost fork cold false +
        -- Before Tangerine Whistle, there is no base price and no charge for the account.
        if selfdestructBaseCost fork = 0 then 0
        -- Otherwise it pays what a CALL of the balance to the beneficiary pays for a new account.
        else callNewAccountCost fork state beneficiary
          -- EIP-150, Specification, sets 25000; EIP-161 (b) keeps it for value to a dead account.
          (state.getAccount originator).balance := by
  have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hlt
  unfold selfdestructCost selfdestructCreatesAccount callNewAccountCost
  -- Split on the forks of EIP-150 and EIP-161, and on the facts that both prices read.
  by_cases ht : fork ≥ .tangerineWhistle <;> by_cases hs : fork ≥ .spuriousDragon <;>
    by_cases hb : (state.getAccount originator).balance = 0 <;>
    cases state.isAccountAlive beneficiary <;> cases state.accountExists beneficiary <;>
    simp [selfdestructBaseCost, selfdestructNewAccountCost, accountAccessCost, hg, ht, hs, hb,
      GasCosts.NEW_ACCOUNT]

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps memory. -/
theorem memory_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.memory = evm.memory := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  rfl

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps the message. -/
theorem message_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.message = evm.message := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  rfl

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps the code. -/
theorem code_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.code = evm.code := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  rfl

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps the error. -/
theorem error_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.error = evm.error := by
  obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
  rfl

/-- The transfer of SELFDESTRUCT adds the originator and the beneficiary to the account reads. -/
theorem accountReads_selfdestructTransfer {tx tx' : State.TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.accountReads = (tx.accountReads.insert originator).insert beneficiary := by
  rcases selfdestructTransfer_eq_ok h with
    ⟨-, mid, hmove, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, hcreate, h⟩
  · obtain ⟨hmid, -⟩ := State.TransactionState.reads_moveEther hmove
    obtain ⟨hset, -⟩ := State.TransactionState.reads_setAccountBalance h
    rw [hset, hmid]
    ext a
    simp [Std.ExtTreeSet.mem_insert, or_left_comm]
  · exact (State.TransactionState.reads_moveEther hmove).1
  · obtain ⟨hmid, -⟩ := State.TransactionState.reads_createEther hcreate
    obtain ⟨hset, -⟩ := State.TransactionState.reads_setAccountBalance h
    rw [hset, hmid]
    ext a
    simp [Std.ExtTreeSet.mem_insert, or_left_comm]

/-- The transfer of SELFDESTRUCT can read the written keys of the originator and beneficiary. -/
theorem getElem?_storageReads_selfdestructTransfer {tx tx' : State.TransactionState}
    {originator beneficiary : Address}
    -- The transfer succeeds with the state `tx'`.
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (address : Address) :
    -- The storage reads at `address` after the transfer are as follows.
    tx'.storageReads[address]? =
      -- The first case holds from Paris, for an account that the transfer leaves empty.
      if fork ≥ .paris ∧
          -- From Paris, an originator whose nonce and code are empty has its written keys read.
          ((address = originator ∧
              -- That holds even when the account is empty only for a moment.
              { tx.getAccount originator with balance := 0 } = State.EMPTY_ACCOUNT) ∨
            -- From Paris, a beneficiary that the transfer leaves empty has its written keys read.
            (address = beneficiary ∧ tx'.getAccount beneficiary = State.EMPTY_ACCOUNT)) then
        -- The reads are then those that a wipe of its storage gives, with its written keys.
        (tx.destroyStorage address).storageReads[address]?
      -- Every other address keeps its storage reads, and before Paris every address keeps them.
      else tx.storageReads[address]? := by
  unfold selfdestructTransfer at h
  dsimp only at h
  split at h
  · obtain ⟨mid, hmove, h⟩ := Base.bind_ok_iff.mp h
    have hsub : (tx.getAccount originator).balance - (tx.getAccount originator).balance = 0 :=
      BitVec.sub_self _
    split at h
    · obtain ⟨_, hf, hread, hother⟩ := State.TransactionState.modifyState_eq_ok h
      cases hf
      by_cases ha : address = originator
      · subst ha
        rw [State.TransactionState.getElem?_storageReads_modifyState_self h, hread]
        have hm := State.TransactionState.getElem?_storageReads_moveEther hmove address
        have hw := State.TransactionState.getD_storageWrites_moveEther hmove address
        rw [hsub] at hm hw
        have hmid_orig : mid.getAccount address =
            { tx.getAccount address with balance :=
                if address = beneficiary then (tx.getAccount address).balance else 0 } := by
          by_cases hab : address = beneficiary
          · subst hab
            rw [(State.TransactionState.moveEther_self hmove).1]
            cases tx.getAccount address
            simp
          · rw [(State.TransactionState.moveEther_eq_ok hab hmove).2.2.1, hsub]
            simp [hab]
        have hsame_empty : { mid.getAccount address with balance := 0 } = State.EMPTY_ACCOUNT ↔
            { tx.getAccount address with balance := 0 } = State.EMPTY_ACCOUNT := by
          rw [hmid_orig]
        by_cases hp : fork ≥ .paris
        · by_cases he : { tx.getAccount address with balance := 0 } = State.EMPTY_ACCOUNT
          · have he_mid : { mid.getAccount address with balance := 0 } = State.EMPTY_ACCOUNT :=
              hsame_empty.mpr he
            have hw0 : mid.storageWrites.getD address ∅ = ∅ := by
              rw [hw, ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, .inl ⟨rfl, he⟩⟩)]
            have hr0 : mid.storageReads[address]? =
                (tx.destroyStorage address).storageReads[address]? := by
              rw [hm, ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, .inl ⟨rfl, he⟩⟩)]
            have hd : (mid.destroyStorage address).storageReads[address]? =
                (tx.destroyStorage address).storageReads[address]? :=
              State.TransactionState.getElem?_storageReads_destroyStorage_of_wiped hw0 hr0
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, he_mid⟩),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, .inl ⟨rfl, he⟩⟩), hd]
          · have he_mid : { mid.getAccount address with balance := 0 } ≠ State.EMPTY_ACCOUNT :=
              mt hsame_empty.mp he
            have he_tx' : tx'.getAccount address ≠ State.EMPTY_ACCOUNT := by
              rw [hread]
              exact he_mid
            have he_mid_acc : mid.getAccount address ≠ State.EMPTY_ACCOUNT := by
              intro hc
              apply he_mid
              rw [hc]
              rfl
            have hr0 : mid.storageReads[address]? = tx.storageReads[address]? := by
              rw [hm, ite_eq_right_of_eq_false _ _ (eq_false fun hc => ?_)]
              rcases hc.2 with ⟨-, h1⟩ | ⟨rfl, h2⟩
              · exact he h1
              · exact he_mid_acc h2
            rw [ite_eq_right_of_eq_false _ _ (eq_false fun hc => he_mid hc.2), hr0,
              ite_eq_right_of_eq_false _ _ (eq_false fun hc => ?_)]
            rcases hc.2 with ⟨-, h1⟩ | ⟨rfl, h2⟩
            · exact he h1
            · exact he_tx' h2
        · rw [hm]
          simp [hp]
      · rw [State.TransactionState.getElem?_storageReads_modifyState_of_ne ha h,
          State.TransactionState.getElem?_storageReads_moveEther hmove address, hsub]
        by_cases hab : address = beneficiary
        · subst hab
          rw [hother address ha]
        · simp [ha, hab]
    · cases h
      rw [State.TransactionState.getElem?_storageReads_moveEther hmove address, hsub]
  · obtain ⟨mid, hcreate, h⟩ := Base.bind_ok_iff.mp h
    rw [State.TransactionState.getElem?_storageReads_modifyState_modifyState hcreate h address]
    obtain ⟨_, hf, hread, hother⟩ := State.TransactionState.modifyState_eq_ok h
    cases hf
    by_cases hp : fork ≥ .paris
    · by_cases ha : address = originator
      · subst ha
        by_cases hab : address = beneficiary
        · subst hab
          obtain ⟨-, hn, hc⟩ := State.TransactionState.getAccount_createEther hcreate address
          have heq_zero : { mid.getAccount address with balance := 0 } =
              { tx.getAccount address with balance := 0 } := by
            cases hmid_acc : mid.getAccount address
            cases htx_acc : tx.getAccount address
            rw [hmid_acc, htx_acc] at hn hc
            dsimp only at hn hc
            subst hn hc
            rfl
          have htx'_zero : tx'.getAccount address =
              { tx.getAccount address with balance := 0 } :=
            hread.trans heq_zero
          have hiff : (mid.getAccount address = State.EMPTY_ACCOUNT ∨
              tx'.getAccount address = State.EMPTY_ACCOUNT) ↔
              ({ tx.getAccount address with balance := 0 } = State.EMPTY_ACCOUNT ∨
                tx'.getAccount address = State.EMPTY_ACCOUNT) := by
            rw [htx'_zero, or_self]
            refine ⟨fun h => h.elim (fun hm => ?_) id, Or.inr⟩
            rw [← heq_zero, hm]
            rfl
          by_cases he : { tx.getAccount address with balance := 0 } = State.EMPTY_ACCOUNT
          · have h1 : mid.getAccount address = State.EMPTY_ACCOUNT ∨
                tx'.getAccount address = State.EMPTY_ACCOUNT :=
              hiff.mpr (.inl he)
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, by simpa using h1⟩),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, .inl ⟨rfl, he⟩⟩)]
          · have hne_tx' : tx'.getAccount address ≠ State.EMPTY_ACCOUNT := by
              rw [htx'_zero]
              exact he
            have h1 : ¬(mid.getAccount address = State.EMPTY_ACCOUNT ∨
                tx'.getAccount address = State.EMPTY_ACCOUNT) := by
              rw [hiff]
              exact not_or.mpr ⟨he, hne_tx'⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false fun hc => h1 (by simpa using hc.2)),
              ite_eq_right_of_eq_false _ _ (eq_false fun hc =>
                (not_or.mpr ⟨he, hne_tx'⟩) (by simpa using hc.2))]
        · obtain ⟨_, _, _, hrest⟩ := State.TransactionState.modifyState_eq_ok hcreate
          have hne_ba : address ≠ beneficiary := hab
          rw [hread, hrest address hne_ba]
          simp [hp, hab]
      · by_cases hab : address = beneficiary
        · subst hab
          rw [hother address ha]
          simp [hp, ha]
        · simp [hp, ha, hab]
    · simp [hp]

/-- The reads that the transfer of SELFDESTRUCT records, for accounts and for storage. -/
theorem reads_selfdestructTransfer {tx tx' : State.TransactionState}
    {originator beneficiary : Address}
    -- The transfer succeeds with the state `tx'`.
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    -- The originator and the beneficiary join the account reads.
    tx'.accountReads = (tx.accountReads.insert originator).insert beneficiary ∧
      -- The storage reads at each address are as follows.
      ∀ address, tx'.storageReads[address]? =
        -- The first case holds from Paris, for an account that the transfer leaves empty.
        if fork ≥ .paris ∧
            -- From Paris, it reads the written keys of an originator with empty nonce and code.
            ((address = originator ∧
                -- That holds even when the account is empty only for a moment.
                { tx.getAccount originator with balance := 0 } = State.EMPTY_ACCOUNT) ∨
              -- It also reads the written keys of a beneficiary that it leaves empty.
              (address = beneficiary ∧ tx'.getAccount beneficiary = State.EMPTY_ACCOUNT)) then
          -- The reads are then those that a wipe of its storage gives, with its written keys.
          (tx.destroyStorage address).storageReads[address]?
        -- Every other address keeps its storage reads, and before Paris every address keeps them.
        else tx.storageReads[address]? :=
  ⟨accountReads_selfdestructTransfer h, getElem?_storageReads_selfdestructTransfer h⟩

/-- SELFDESTRUCT keeps memory. -/
theorem memory_selfdestructOpStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  unfold selfdestructStep at h
  split at h
  · cases h
    rfl
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have m2 := (memory_accessAddress e1 (Base.toAddressMasked w)).trans (popWord_eq_ok h1).2.1
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    rw [memory_finishSelfdestruct h, memory_chargeStateGas h4, memory_chargeGas h3]
    exact m2
  · exact m2

/-- SELFDESTRUCT writes the transfer log of the balance it moves, none before Glamsterdam. -/
theorem finishSelfdestruct_logs {beneficiary : Address} {refund : Nat} {Meter : Type}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.substate.logs =
      pushTransferLog fork evm.substate.logs evm.message.currentTarget beneficiary
        (evm.state.getAccount evm.message.currentTarget).balance := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  rfl

end EthLib.Execution.Evm
