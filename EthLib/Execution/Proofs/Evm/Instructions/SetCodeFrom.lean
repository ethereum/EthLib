module

public import EthLib.Execution.Evm.Instructions.SetCodeFrom
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.Static
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: `Evm.Instructions.SetCodeFrom`

This file proves that SETCODEFROM halts in three frames:

- a static frame;
- the frame of a system contract;
- a frame that does not run the own code of its account.

That last halt keeps the read of a delegate that the check made.

Every frame that reaches the check already holds that read.

It also proves that SETCODEFROM keeps memory.

A valid source has its code hash recorded as pending for the current account, and 1 is pushed.

No account changes then: the hash waits for the end of the top-level frame or of the creation.

Any other source pushes 0, and the state changes only by the reads of the check and of the source.

The gas starts with an access to the source and a warm access for its code.

A valid source then adds a warm access to the current account.

A write follows when the hash differs from the pending one, or else from the code hash.

The write of the pending hashes gives each account its hash, and clears them.

[EIP-8298][eip8298] adds the instruction at Hegotá.

[eip8298]: https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#setcodefrom
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- SETCODEFROM in a static frame halts before it pops its word. -/
theorem setcodefromStep_of_isStatic {evm : Evm fork Meter} (h : evm.message.isStatic = true) :
    setcodefromStep fork evm = .error .writeInStaticContext := by
  unfold setcodefromStep
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

/-- SETCODEFROM in the frame of a system contract halts before it pops its word.

The frame must not be static, where the first halt comes first. -/
theorem setcodefromStep_of_isSystemContract {evm : Evm fork Meter}
    (hs : evm.message.isStatic = false)
    (h : Blocks.isSystemContract fork evm.message.currentTarget = true) :
    setcodefromStep fork evm = .error .codeChangeInSystemContract := by
  unfold setcodefromStep
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs])),
    ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

/-- SETCODEFROM in a frame that does not run the own code of its account halts after its pop.

It halts before any charge, and keeps the read that the check made.

That covers code that the account runs by DELEGATECALL or CALLCODE, such as a library. -/
theorem setcodefromStep_of_not_runsOwnCode {evm popped checked : Evm fork Meter} {word : U256}
    (hs : evm.message.isStatic = false)
    (hc : Blocks.isSystemContract fork evm.message.currentTarget = false)
    (hpop : popWord evm = .ok (word, popped)) (hown : runsOwnCode popped = .ok (false, checked)) :
    setcodefromStep fork evm = .ok (exceptionalHalt checked .codeChangeInDelegatedContext) := by
  unfold setcodefromStep
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs])),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp [hc])), hpop]
  simp only [bind, Except.bind, hown]
  rfl

/-- A record of the read of an account that the state already read changes nothing. -/
theorem _root_.EthLib.Execution.State.TransactionState.recordAccountRead_of_mem
    {tx : TransactionState} {address : Base.Address} (h : address ∈ tx.accountReads) :
    tx.recordAccountRead address = tx := by
  unfold TransactionState.recordAccountRead
  congr 1
  ext a
  rw [Std.ExtTreeSet.mem_insert]
  simp only [Std.compare_eq_iff_eq, or_iff_right_iff_imp]
  rintro rfl
  exact h

omit [GasMeter Meter] in
/-- The check of the own code keeps the frame when the delegate of the account is already read.

That holds on every frame that reaches the check, by EIP-8298.

Each frame of an account descends from the call that resolved its delegation.

That call read the delegate.

So the read that the check records changes nothing there. -/
theorem runsOwnCode_frame_of_read {evm after : Evm fork Meter} {own : Bool}
    (hread : ∀ code delegate,
      evm.state.getCode (evm.state.getAccount evm.message.currentTarget).codeHash = .ok code →
      delegatedAddress code = some delegate → delegate ∈ evm.state.accountReads)
    (h : runsOwnCode evm = .ok (own, after)) : after = evm := by
  unfold runsOwnCode at h
  dsimp only at h
  split at h
  · cases h
    rfl
  obtain ⟨code, hcode, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · next delegate hd =>
      cases h
      have hmem := hread code delegate ?_ hd
      · unfold recordAccountRead
        rw [TransactionState.recordAccountRead_of_mem hmem]
      · revert hcode
        cases evm.state.getCode (evm.state.getAccount evm.message.currentTarget).codeHash <;>
          simp [Except.mapError]
  · cases h
    rfl

/-- SETCODEFROM keeps memory. -/
theorem memory_setcodefromOpStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setcodefromOpStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory := by
  cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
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
  obtain ⟨⟨own, e1'⟩, ho, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- The pop and the check of the own code keep memory.
  have m1 : e1'.memory = evm.memory := by
    rcases runsOwnCode_frame ho with rfl | ⟨d, rfl⟩
    · exact (popWord_eq_ok h1).2.1
    · exact (popWord_eq_ok h1).2.1
  -- A halt from here, the refusal among them, keeps the memory of the check.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · exact m1
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The access, the charge and the read of the source keep memory.
  have m2 : e2.memory = evm.memory := (memory_chargeGas h2).trans
    ((memory_accessAddress e1' (Base.toAddressMasked w)).trans m1)
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (memory_pushWord h3).trans m2
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      have m4 : e4.memory = evm.memory := (memory_chargeGas h4).trans m2
      split at h
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (memory_pushWord h6).trans ((memory_chargeGas h7).trans m4)
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        cases h7
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (memory_pushWord h6).trans m4
  · exact m2

omit [GasMeter Meter] in
/-- A push sets the stack, with the word on top, and nothing else. -/
private theorem pushWord_eq_ok' {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) :
    after = { evm with stack := after.stack } ∧ after.stack.val = x :: evm.stack.val := by
  obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨rfl, (Stack.push_eq_ok_iff.mp hst).2⟩

/-- A charge of gas sets the gas meter, and nothing else. -/
private theorem chargeGas_eq_ok' {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) :
    GasMeter.charge evm.gas amount = .ok after.gas ∧ after = { evm with gas := after.gas } := by
  obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h
  exact ⟨hg, rfl⟩

/-- The frame of SETCODEFROM once it popped the source and checked the own code.

The step halts on the frame of the check, or it accesses the source and pays for it.

Either way the state is that of the start, or that state with the read of one account.

The message is that of the start, and the stack lacks the source word. -/
private theorem setcodefromStep_start {evm after : Evm fork Meter}
    (h : setcodefromStep fork evm = .ok after) :
    (∃ (checked : Evm fork Meter) (e : EvmError),
      (checked.state = evm.state ∨ ∃ d, checked.state = evm.state.recordAccountRead d) ∧
      after = exceptionalHalt checked e) ∨
    ∃ (word : U256) (e2 : Evm fork Meter),
      GasMeter.charge evm.gas (externalBaseCost fork (accessAddress evm (toAddressMasked word)).1) =
        .ok e2.gas ∧
      (e2.state = evm.state ∨ ∃ d, e2.state = evm.state.recordAccountRead d) ∧
      e2.message = evm.message ∧ evm.stack.val = word :: e2.stack.val ∧
      (∃ (popped checked : Evm fork Meter) (own : Bool), popWord evm = .ok (word, popped) ∧
        runsOwnCode popped = .ok (own, checked) ∧ e2.state = checked.state) ∧
      keepReads (recordAccountRead e2 (toAddressMasked word)) id (do
        if !(← validSource (recordAccountRead e2 (toAddressMasked word)) (toAddressMasked word))
        then
          let evm ← pushWord (recordAccountRead e2 (toAddressMasked word)) 0
          return advance evm
        let evm ← chargeGas (recordAccountRead e2 (toAddressMasked word)) WARM_ACCESS
        let current := evm.message.currentTarget
        let evm := recordAccountRead evm current
        let codeHash := (evm.state.getAccount (toAddressMasked word)).codeHash
        let replaced := evm.state.pendingCode.getD current (evm.state.getAccount current).codeHash
        let evm ← if replaced ≠ codeHash then chargeGas evm ACCOUNT_WRITE else pure evm
        let evm := { evm with state := evm.state.setPendingCode current codeHash }
        let evm ← pushWord evm 1
        return advance evm) = .ok after := by
  unfold setcodefromStep at h
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨⟨own, e1'⟩, ho, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨hpop, -, -⟩ := popWord_eq_ok h1
  -- The pop sets the stack only, and the check of the own code the reads only.
  have he1 : e1' = { evm with stack := e1'.stack, state := e1'.state } ∧ e1'.stack = e1.stack ∧
      (e1'.state = evm.state ∨ ∃ d, e1'.state = evm.state.recordAccountRead d) := by
    obtain ⟨⟨_, _⟩, -, h1⟩ := Base.bind_ok_iff.mp h1
    cases h1
    rcases runsOwnCode_frame ho with rfl | ⟨d, rfl⟩
    · exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inr ⟨d, rfl⟩⟩
  -- The check of the own code passes, or the step halts on its frame.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · exact .inl ⟨e1', e, he1.2.2, rfl⟩
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨acc, hacc⟩ := accessAddress_snd e1' (toAddressMasked word)
  obtain ⟨hg2, he2⟩ := chargeGas_eq_ok' h2
  have hcold : (accessAddress e1' (toAddressMasked word)).1 =
      (accessAddress evm (toAddressMasked word)).1 := by
    rw [he1.1]
    unfold accessAddress
    split <;> rfl
  refine .inr ⟨word, e2, ?_, ?_, ?_, ?_, ⟨e1, e1', own, h1, ho, by rw [he2, hacc]⟩, h⟩
  · have hgas : (accessAddress e1' (toAddressMasked word)).2.gas = evm.gas := by
      rw [hacc, he1.1]
    rw [← hcold, ← hgas]
    exact hg2
  · rw [he2, hacc]
    exact he1.2.2
  · rw [he2, hacc, he1.1]
  · rw [he2, hacc, he1.2.1, hpop]

omit [GasMeter Meter] in
/-- A frame whose state differs from another by at most one read agrees with it on accounts.

It also agrees on pending code hashes.

When both count the same accounts as created before the message, it agrees on each source. -/
private theorem readsAtMostOne {e2 evm : Evm fork Meter}
    (h : e2.state = evm.state ∨ ∃ d, e2.state = evm.state.recordAccountRead d) :
    (∀ a, e2.state.getAccount a = evm.state.getAccount a) ∧
      (∀ a, e2.state.getAccountOptional a = evm.state.getAccountOptional a) ∧
      e2.state.pendingCode = evm.state.pendingCode ∧
      (e2.message.txEnv.createdEarlier = evm.message.txEnv.createdEarlier →
        ∀ a, validSource e2 a = validSource evm a) := by
  rcases h with h | ⟨d, h⟩ <;> refine ⟨fun a => ?_, fun a => ?_, ?_, fun hm a => ?_⟩ <;>
    (try unfold validSource) <;> (try rw [hm]) <;> rw [h] <;> rfl

/-- A SETCODEFROM that goes on with a valid source records its code hash for the current account.

The frame `checked` is the one that the check of the own code gives after the pop.

That check may read the delegate of the account, and else leaves the state as it was.

The step then reads the source and the current account, and writes no account.

It pushes 1 in place of the source, and the recorded hash replaces any earlier one. -/
theorem setcodefromStep_of_valid {evm popped checked after : Evm fork Meter} {word : U256}
    {own : Bool} (hpop : popWord evm = .ok (word, popped))
    (hcheck : runsOwnCode popped = .ok (own, checked))
    (hvalid : validSource evm (toAddressMasked word) = .ok true)
    (h : setcodefromStep fork evm = .ok after) (hok : after.error = none) :
    after.state = ((checked.state.recordAccountRead (toAddressMasked word)).recordAccountRead
        evm.message.currentTarget).setPendingCode evm.message.currentTarget
        (evm.state.getAccount (toAddressMasked word)).codeHash ∧
      after.stack.val = 1 :: popped.stack.val := by
  rcases setcodefromStep_start h with ⟨c, e, -, rfl⟩ | ⟨w, e2, -, hs2, hm2, hk2, hpc, h⟩
  · simp [exceptionalHalt] at hok
  obtain ⟨popped', checked', own', hp', hc', hst⟩ := hpc
  rw [hpop, Except.ok.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl⟩ := hp'
  rw [hcheck, Except.ok.injEq, Prod.mk.injEq] at hc'
  obtain ⟨-, rfl⟩ := hc'
  obtain ⟨hacct, -, -, hvs⟩ := readsAtMostOne hs2
  replace hvs := hvs (by rw [hm2])
  -- The pop leaves the stack that the step goes on with.
  have hk2 : popped.stack.val = e2.stack.val :=
    (List.cons.inj ((popWord_eq_ok hpop).1.symm.trans hk2)).2
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at hok
  obtain ⟨valid, hv, h⟩ := Base.bind_ok_iff.mp h
  -- The check reads only the state, which the read of the source extends.
  rw [validSource_of_readsMore (staticStep_recordAccountRead e2 _).tracker
    (by rw [(staticStep_recordAccountRead e2 _).message]), hvs, hvalid,
    Except.ok.injEq] at hv
  subst hv
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨-, he4⟩ := chargeGas_eq_ok' h4
  -- The write charge, if any, sets the gas only.
  obtain ⟨e7, he7, h⟩ : ∃ e7 : Evm fork Meter,
      e7 = { recordAccountRead e4 e4.message.currentTarget with gas := e7.gas } ∧
      pushWord { e7 with state := (e7.state.setPendingCode e4.message.currentTarget
          ((recordAccountRead e4 e4.message.currentTarget).state.getAccount
            (toAddressMasked word)).codeHash) } 1 >>= (fun evm => pure (advance evm)) =
        .ok after := by
    split at h
    · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
      exact ⟨e7, (chargeGas_eq_ok' h7).2, h⟩
    · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
      cases h7
      exact ⟨_, rfl, h⟩
  obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨he6, hk6⟩ := pushWord_eq_ok' h6
  refine ⟨?_, ?_⟩
  · change e6.state = _
    rw [he6, he7, he4]
    show ((e2.state.recordAccountRead (toAddressMasked word)).recordAccountRead
      e2.message.currentTarget).setPendingCode e2.message.currentTarget
        (e2.state.getAccount (toAddressMasked word)).codeHash = _
    rw [hm2, hacct, hst]
  · change e6.stack.val = _
    rw [hk6, he7, he4]
    exact congrArg _ hk2.symm

/-- SETCODEFROM changes no account: a code hash that it records waits for a later write. -/
theorem getAccountOptional_setcodefromStep {evm after : Evm fork Meter}
    (h : setcodefromStep fork evm = .ok after) (address : Base.Address) :
    after.state.getAccountOptional address = evm.state.getAccountOptional address := by
  rcases setcodefromStep_start h with ⟨c, e, hc, rfl⟩ | ⟨w, e2, -, hs2, -, -, -, h⟩
  · exact (readsAtMostOne hc).2.1 address
  rw [← (readsAtMostOne hs2).2.1 address]
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · rfl
  obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨he3, -⟩ := pushWord_eq_ok' h3
    change e3.state.getAccountOptional address = _
    rw [he3]
    rfl
  · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨-, he4⟩ := chargeGas_eq_ok' h4
    dsimp only at h
    -- The write charge, if any, sets the gas only.
    obtain ⟨e7, he7, h⟩ : ∃ e7 : Evm fork Meter,
        e7 = { recordAccountRead e4 e4.message.currentTarget with gas := e7.gas } ∧
        pushWord { e7 with state := (e7.state.setPendingCode e4.message.currentTarget
            ((recordAccountRead e4 e4.message.currentTarget).state.getAccount
              (toAddressMasked w)).codeHash) } 1 >>= (fun evm => pure (advance evm)) =
          .ok after := by
      split at h
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        exact ⟨e7, (chargeGas_eq_ok' h7).2, h⟩
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        cases h7
        exact ⟨_, rfl, h⟩
    obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨he6, -⟩ := pushWord_eq_ok' h6
    change e6.state.getAccountOptional address = _
    rw [he6, he7, he4]
    rfl

/-- A SETCODEFROM that goes on with an invalid source pushes 0 in place of the source.

The frame `checked` is the one that the check of the own code gives after the pop.

The step changes the state of that frame only by the read of the source. -/
theorem setcodefromStep_of_invalid {evm popped checked after : Evm fork Meter} {word : U256}
    {own : Bool} (hpop : popWord evm = .ok (word, popped))
    (hcheck : runsOwnCode popped = .ok (own, checked))
    (hinvalid : validSource evm (toAddressMasked word) = .ok false)
    (h : setcodefromStep fork evm = .ok after) (hok : after.error = none) :
    after.state = checked.state.recordAccountRead (toAddressMasked word) ∧
      after.stack.val = 0 :: popped.stack.val := by
  rcases setcodefromStep_start h with ⟨c, e, -, rfl⟩ | ⟨w, e2, -, hs2, hm2, hk2, hpc, h⟩
  · simp [exceptionalHalt] at hok
  obtain ⟨popped', checked', own', hp', hc', hst⟩ := hpc
  rw [hpop, Except.ok.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl⟩ := hp'
  rw [hcheck, Except.ok.injEq, Prod.mk.injEq] at hc'
  obtain ⟨-, rfl⟩ := hc'
  obtain ⟨-, -, -, hvs⟩ := readsAtMostOne hs2
  replace hvs := hvs (by rw [hm2])
  -- The pop leaves the stack that the step goes on with.
  have hk2 : popped.stack.val = e2.stack.val :=
    (List.cons.inj ((popWord_eq_ok hpop).1.symm.trans hk2)).2
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at hok
  obtain ⟨valid, hv, h⟩ := Base.bind_ok_iff.mp h
  -- The check reads only the state, which the read of the source extends.
  rw [validSource_of_readsMore (staticStep_recordAccountRead e2 _).tracker
    (by rw [(staticStep_recordAccountRead e2 _).message]), hvs] at hv
  rw [hinvalid, Except.ok.injEq] at hv
  subst hv
  simp only [Bool.not_false, ↓reduceIte] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨he3, hk3⟩ := pushWord_eq_ok' h3
  refine ⟨?_, ?_⟩
  · change e3.state = _
    rw [he3, ← hst]
    rfl
  · change e3.stack.val = _
    rw [hk3]
    exact congrArg _ hk2.symm

/-- The gas that a SETCODEFROM which goes on charges, charge by charge.

It pays for the access to the source and a warm access to its code.

A valid source adds a warm access to the current account.

A write is added when the hash differs from the pending one, or else from the code hash. -/
theorem setcodefromStep_charges {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hstack : evm.stack.val = word :: rest) (h : setcodefromStep fork evm = .ok after)
    (hok : after.error = none) :
    ∃ gas, GasMeter.charge evm.gas
        (externalBaseCost fork (accessAddress evm (toAddressMasked word)).1) = .ok gas ∧
      (validSource evm (toAddressMasked word) = .ok false → after.gas = gas) ∧
      (validSource evm (toAddressMasked word) = .ok true →
        ∃ gas', GasMeter.charge gas WARM_ACCESS = .ok gas' ∧
          (evm.state.pendingCode.getD evm.message.currentTarget
                (evm.state.getAccount evm.message.currentTarget).codeHash =
              (evm.state.getAccount (toAddressMasked word)).codeHash → after.gas = gas') ∧
          (evm.state.pendingCode.getD evm.message.currentTarget
                (evm.state.getAccount evm.message.currentTarget).codeHash ≠
              (evm.state.getAccount (toAddressMasked word)).codeHash →
            GasMeter.charge gas' ACCOUNT_WRITE = .ok after.gas)) := by
  rcases setcodefromStep_start h with ⟨c, e, -, rfl⟩ | ⟨w, e2, hg2, hs2, hm2, hk2, -, h⟩
  · simp [exceptionalHalt] at hok
  obtain ⟨hacct, -, hpend, hvs⟩ := readsAtMostOne hs2
  replace hvs := hvs (by rw [hm2])
  rw [hstack] at hk2
  obtain ⟨rfl, -⟩ := List.cons.inj hk2
  refine ⟨e2.gas, hg2, ?_⟩
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at hok
  obtain ⟨valid, hv, h⟩ := Base.bind_ok_iff.mp h
  -- The check reads only the state, which the read of the source extends.
  rw [validSource_of_readsMore (staticStep_recordAccountRead e2 _).tracker
    (by rw [(staticStep_recordAccountRead e2 _).message]), hvs] at hv
  rw [hv]
  cases valid with
  | false =>
    refine ⟨fun _ => ?_, fun hc => by cases hc⟩
    simp only [Bool.not_false, ↓reduceIte] at h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨he3, -⟩ := pushWord_eq_ok' h3
    change e3.gas = _
    rw [he3]
    rfl
  | true =>
    refine ⟨fun hc => (by cases hc), fun _ => ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨hg4, he4⟩ := chargeGas_eq_ok' h4
    refine ⟨e4.gas, hg4, ?_⟩
    -- The current account and the source read as in the start state.
    have hcur : (e4.state.getAccount e4.message.currentTarget).codeHash =
        (evm.state.getAccount evm.message.currentTarget).codeHash := by
      rw [he4]
      simp only [recordAccountRead, hm2, State.TransactionState.getAccount_recordAccountRead,
        hacct]
    have hsrc : (e4.state.getAccount (toAddressMasked word)).codeHash =
        (evm.state.getAccount (toAddressMasked word)).codeHash := by
      rw [he4]
      simp only [recordAccountRead, State.TransactionState.getAccount_recordAccountRead, hacct]
    have hpc : (e4.state.recordAccountRead e4.message.currentTarget).pendingCode.getD
        e4.message.currentTarget = evm.state.pendingCode.getD evm.message.currentTarget := by
      rw [he4]
      show ((e2.state.recordAccountRead (toAddressMasked word)).recordAccountRead
        e2.message.currentTarget).pendingCode.getD e2.message.currentTarget = _
      rw [hm2]
      exact congrArg (fun m => m.getD evm.message.currentTarget) hpend
    split at h
    · rename_i hne
      obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨hg7, -⟩ := chargeGas_eq_ok' h7
      obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
      cases h
      obtain ⟨he6, -⟩ := pushWord_eq_ok' h6
      simp only [recordAccountRead, State.TransactionState.getAccount_recordAccountRead] at hne
      rw [hcur, hsrc, hpc] at hne
      refine ⟨fun heq => absurd heq hne, fun _ => ?_⟩
      change GasMeter.charge e4.gas ACCOUNT_WRITE = .ok e6.gas
      rw [he6]
      exact hg7
    · rename_i hsame
      obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
      cases h8
      obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
      cases h
      obtain ⟨he6, -⟩ := pushWord_eq_ok' h6
      simp only [recordAccountRead, State.TransactionState.getAccount_recordAccountRead, ne_eq,
        Decidable.not_not] at hsame
      rw [hcur, hsrc, hpc] at hsame
      refine ⟨fun _ => ?_, fun hne => absurd hsame hne⟩
      change e6.gas = _
      rw [he6]
      rfl

/-- At Hegotá, SETCODEFROM charges 3100 gas for a cold source and 200 for a warm one.

A valid source raises that to 3200 and 300, and a change of the code hash to 12200 and 9300. -/
theorem setcodefrom_gas_hegota :
    externalBaseCost .hegota true = 3100 ∧ externalBaseCost .hegota false = 200 ∧
      externalBaseCost .hegota true + WARM_ACCESS = 3200 ∧
      externalBaseCost .hegota false + WARM_ACCESS = 300 ∧
      externalBaseCost .hegota true + WARM_ACCESS + ACCOUNT_WRITE = 12200 ∧
      externalBaseCost .hegota false + WARM_ACCESS + ACCOUNT_WRITE = 9300 := by
  decide

/-! ## The deferred write -/

/-- Adoptions at other addresses keep the account at an address. -/
private theorem getAccountOptional_foldl_adoptCode_of_not_mem
    (l : List (Base.Address × Base.Hash32)) (t : TransactionState) {address : Base.Address}
    (h : ∀ p ∈ l, p.1 ≠ address) :
    (l.foldl (fun t p => t.adoptCode p.1 p.2) t).getAccountOptional address =
      t.getAccountOptional address := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    exact TransactionState.getAccountOptional_adoptCode_of_ne _ _
      (Ne.symm (h p List.mem_cons_self))

/-- From Hegotá, the write gives each account with a pending code hash that hash.

It keeps every other account. -/
theorem getAccountOptional_writePendingCode (tx : TransactionState) (hfork : .hegota ≤ fork)
    (address : Base.Address) :
    (tx.writePendingCode fork).getAccountOptional address =
      match tx.pendingCode[address]? with
      | some codeHash => (tx.getAccountOptional address).map ({ · with codeHash })
      | none => tx.getAccountOptional address := by
  unfold TransactionState.writePendingCode
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Std.not_lt.mpr hfork))]
  change (tx.pendingCode.foldl _ tx).getAccountOptional address = _
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have distinct := Std.ExtTreeMap.distinct_keys_toList (t := tx.pendingCode)
  split
  · next codeHash hcode =>
      obtain ⟨l₁, l₂, hl⟩ :=
        List.append_of_mem (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hcode)
      rw [hl] at distinct ⊢
      obtain ⟨-, d₂, d₁₂⟩ := List.pairwise_append.mp distinct
      have ne : ∀ p q : Base.Address × Base.Hash32, ¬compare p.1 q.1 = .eq → p.1 ≠ q.1 :=
        fun p q hpq heq => hpq (heq ▸ Std.ReflCmp.compare_self)
      rw [List.foldl_append, List.foldl_cons,
        getAccountOptional_foldl_adoptCode_of_not_mem l₂ _
          (fun q hq => (ne _ _ (List.rel_of_pairwise_cons d₂ hq)).symm),
        TransactionState.getAccountOptional_adoptCode_self,
        getAccountOptional_foldl_adoptCode_of_not_mem l₁ _
          (fun q hq => ne _ _ (d₁₂ q hq _ List.mem_cons_self))]
  · next hcode =>
      refine getAccountOptional_foldl_adoptCode_of_not_mem _ _ (fun p hp heq => ?_)
      rw [← heq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp] at hcode
      cases hcode

/-- From Hegotá, the write clears every pending code hash. -/
theorem pendingCode_writePendingCode (tx : TransactionState) (hfork : .hegota ≤ fork) :
    (tx.writePendingCode fork).pendingCode = ∅ := by
  unfold TransactionState.writePendingCode
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Std.not_lt.mpr hfork))]

end EthLib.Execution.Evm
