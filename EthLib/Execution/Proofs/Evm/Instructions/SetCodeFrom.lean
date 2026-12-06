module

public import EthLib.Execution.Evm.Instructions.SetCodeFrom
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.Static
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: `Evm.Instructions.SetCodeFrom`

This file proves that SETCODEFROM halts in a static frame and in the frame of a system contract.

It also proves that SETCODEFROM keeps memory.

A valid source gives its code hash to the current account, and 1 is pushed.

Any other source pushes 0, and the state changes only by the read of the source.

The gas starts with an access to the source and a warm access for its code.

A valid source then adds a warm access to the current account.

A write follows when the code hash changes.

[EIP-8298][eip8298] adds the instruction at Hegotá.

[eip8298]: https://github.com/ethereum/EIPs/blob/f4a9f9655ee88ed923ceac6cb6271820477e11c5/EIPS/eip-8298.md#setcodefrom
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 toAddressMasked)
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
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access, the charge and the read of the source keep memory.
  have m2 : e2.memory = evm.memory := (memory_chargeGas h2).trans
    ((memory_accessAddress e1 (Base.toAddressMasked w)).trans (popWord_eq_ok h1).2.1)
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
        obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        have m8 : e8.memory = e7.memory := by
          cases h8
          rfl
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (memory_pushWord h6).trans (m8.trans ((memory_chargeGas h7).trans m4))
      · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        cases h8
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

/-- The frame of SETCODEFROM once it popped the source, accessed it and paid for it.

Its state, message and stack are those of the start, less the source word. -/
private theorem setcodefromStep_start {evm after : Evm fork Meter} {word : U256}
    {rest : List U256} (hstack : evm.stack.val = word :: rest)
    (h : setcodefromStep fork evm = .ok after) :
    ∃ e2 : Evm fork Meter,
      GasMeter.charge evm.gas (externalBaseCost fork (accessAddress evm (toAddressMasked word)).1) =
        .ok e2.gas ∧
      e2.state = evm.state ∧ e2.message = evm.message ∧ e2.stack.val = rest ∧
      keepReads (recordAccountRead e2 (toAddressMasked word)) id (do
        if !(← validSource (recordAccountRead e2 (toAddressMasked word)) (toAddressMasked word))
        then
          let evm ← pushWord (recordAccountRead e2 (toAddressMasked word)) 0
          return advance evm
        let evm ← chargeGas (recordAccountRead e2 (toAddressMasked word)) WARM_ACCESS
        let current := evm.message.currentTarget
        let evm := recordAccountRead evm current
        let codeHash := (evm.state.getAccount (toAddressMasked word)).codeHash
        let evm ← if (evm.state.getAccount current).codeHash ≠ codeHash then do
            let evm ← chargeGas evm ACCOUNT_WRITE
            let state ← (evm.state.adoptCode fork current codeHash).mapError .state
            pure { evm with state }
          else pure evm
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
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨hpop, -, -⟩ := popWord_eq_ok h1
  rw [hstack] at hpop
  obtain ⟨rfl, hrest⟩ := List.cons.inj hpop
  -- The pop sets the stack only.
  have he1 : e1 = { evm with stack := e1.stack } := by
    obtain ⟨⟨_, _⟩, -, h1⟩ := Base.bind_ok_iff.mp h1
    cases h1
    rfl
  obtain ⟨acc, hacc⟩ := accessAddress_snd e1 (toAddressMasked word)
  obtain ⟨hg2, he2⟩ := chargeGas_eq_ok' h2
  have hcold : (accessAddress e1 (toAddressMasked word)).1 =
      (accessAddress evm (toAddressMasked word)).1 := by
    rw [he1]
    unfold accessAddress
    split <;> rfl
  refine ⟨e2, ?_, ?_, ?_, ?_, h⟩
  · have hgas : (accessAddress e1 (toAddressMasked word)).2.gas = evm.gas := by
      rw [hacc, he1]
    rw [← hcold, ← hgas]
    exact hg2
  · rw [he2, hacc, he1]
  · rw [he2, hacc, he1]
  · rw [he2, hacc, hrest]

/-- A SETCODEFROM that goes on with a valid source gives the current account its code hash.

It pushes 1 in place of the source. -/
theorem setcodefromStep_of_valid {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hstack : evm.stack.val = word :: rest)
    (hvalid : validSource evm (toAddressMasked word) = .ok true)
    (h : setcodefromStep fork evm = .ok after) (hok : after.error = none) :
    (after.state.getAccount evm.message.currentTarget).codeHash =
        (evm.state.getAccount (toAddressMasked word)).codeHash ∧
      after.stack.val = 1 :: rest := by
  obtain ⟨e2, -, hs2, hm2, hk2, h⟩ := setcodefromStep_start hstack h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at hok
  obtain ⟨valid, hv, h⟩ := Base.bind_ok_iff.mp h
  -- The read of the source keeps it valid.
  --
  -- The check reads only the state, which the read of the source extends.
  have hvs : validSource e2 (toAddressMasked word) = validSource evm (toAddressMasked word) := by
    unfold validSource
    rw [hs2]
  rw [validSource_of_readsMore (staticStep_recordAccountRead e2 _).tracker, hvs] at hv
  rw [hvalid, Except.ok.injEq] at hv
  subst hv
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨-, he4⟩ := chargeGas_eq_ok' h4
  split at h
  · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨-, he7⟩ := chargeGas_eq_ok' h7
    obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
    cases h8
    obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨he6, hk6⟩ := pushWord_eq_ok' h6
    obtain ⟨mid, hmid, rfl⟩ := State.TransactionState.adoptCode_eq_ok (Base.mapError_ok_iff.mp hst)
    obtain ⟨account, hf, hself, -⟩ := State.TransactionState.modifyState_eq_ok hmid
    cases hf
    refine ⟨?_, ?_⟩
    · -- The written code hash is the one the source had.
      change ((advance e6).state.getAccount evm.message.currentTarget).codeHash = _
      rw [he6]
      change (mid.getAccount evm.message.currentTarget).codeHash = _
      rw [he7, he4] at hself
      simp only [recordAccountRead, hm2, State.TransactionState.getAccount_recordAccountRead,
        hs2] at hself
      rw [hself]
    · change e6.stack.val = _
      rw [hk6, he7, he4]
      exact congrArg _ hk2
  · rename_i hsame
    obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
    cases h8
    obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨he6, hk6⟩ := pushWord_eq_ok' h6
    refine ⟨?_, ?_⟩
    · -- The code hash was already the one the source has.
      change ((advance e6).state.getAccount evm.message.currentTarget).codeHash = _
      rw [he6, he4]
      rw [he4] at hsame
      simp only [advance, recordAccountRead, hm2,
        State.TransactionState.getAccount_recordAccountRead, hs2, ne_eq, Decidable.not_not]
        at hsame ⊢
      exact hsame
    · change e6.stack.val = _
      rw [hk6, he4]
      exact congrArg _ hk2

/-- A SETCODEFROM that goes on with an invalid source pushes 0 in place of the source.

Its state changes only by the read of the source. -/
theorem setcodefromStep_of_invalid {evm after : Evm fork Meter} {word : U256}
    {rest : List U256} (hstack : evm.stack.val = word :: rest)
    (hinvalid : validSource evm (toAddressMasked word) = .ok false)
    (h : setcodefromStep fork evm = .ok after) (hok : after.error = none) :
    after.state = evm.state.recordAccountRead (toAddressMasked word) ∧
      after.stack.val = 0 :: rest := by
  obtain ⟨e2, -, hs2, hm2, hk2, h⟩ := setcodefromStep_start hstack h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at hok
  obtain ⟨valid, hv, h⟩ := Base.bind_ok_iff.mp h
  -- The check reads only the state, which the read of the source extends.
  have hvs : validSource e2 (toAddressMasked word) = validSource evm (toAddressMasked word) := by
    unfold validSource
    rw [hs2]
  rw [validSource_of_readsMore (staticStep_recordAccountRead e2 _).tracker, hvs] at hv
  rw [hinvalid, Except.ok.injEq] at hv
  subst hv
  simp only [Bool.not_false, ↓reduceIte] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨he3, hk3⟩ := pushWord_eq_ok' h3
  refine ⟨?_, ?_⟩
  · change e3.state = _
    rw [he3]
    change e2.state.recordAccountRead _ = _
    rw [hs2]
  · change e3.stack.val = _
    rw [hk3]
    exact congrArg _ hk2

/-- The gas that a SETCODEFROM which goes on charges, charge by charge.

It pays for the access to the source and a warm access to its code.

A valid source adds a warm access to the current account.

A write is added when the code hash changes. -/
theorem setcodefromStep_charges {evm after : Evm fork Meter} {word : U256} {rest : List U256}
    (hstack : evm.stack.val = word :: rest) (h : setcodefromStep fork evm = .ok after)
    (hok : after.error = none) :
    ∃ gas, GasMeter.charge evm.gas
        (externalBaseCost fork (accessAddress evm (toAddressMasked word)).1) = .ok gas ∧
      (validSource evm (toAddressMasked word) = .ok false → after.gas = gas) ∧
      (validSource evm (toAddressMasked word) = .ok true →
        ∃ gas', GasMeter.charge gas WARM_ACCESS = .ok gas' ∧
          ((evm.state.getAccount evm.message.currentTarget).codeHash =
              (evm.state.getAccount (toAddressMasked word)).codeHash → after.gas = gas') ∧
          ((evm.state.getAccount evm.message.currentTarget).codeHash ≠
              (evm.state.getAccount (toAddressMasked word)).codeHash →
            GasMeter.charge gas' ACCOUNT_WRITE = .ok after.gas)) := by
  obtain ⟨e2, hg2, hs2, hm2, -, h⟩ := setcodefromStep_start hstack h
  refine ⟨e2.gas, hg2, ?_⟩
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at hok
  obtain ⟨valid, hv, h⟩ := Base.bind_ok_iff.mp h
  -- The check reads only the state, which the read of the source extends.
  have hvs : validSource e2 (toAddressMasked word) = validSource evm (toAddressMasked word) := by
    unfold validSource
    rw [hs2]
  rw [validSource_of_readsMore (staticStep_recordAccountRead e2 _).tracker, hvs] at hv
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
        hs2]
    have hsrc : (e4.state.getAccount (toAddressMasked word)).codeHash =
        (evm.state.getAccount (toAddressMasked word)).codeHash := by
      rw [he4]
      simp only [recordAccountRead, State.TransactionState.getAccount_recordAccountRead, hs2]
    split at h
    · rename_i hne
      obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨hg7, -⟩ := chargeGas_eq_ok' h7
      obtain ⟨st, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
      cases h8
      obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
      cases h
      obtain ⟨he6, -⟩ := pushWord_eq_ok' h6
      simp only [recordAccountRead, State.TransactionState.getAccount_recordAccountRead] at hne
      rw [hcur, hsrc] at hne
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
      rw [hcur, hsrc] at hsame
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

end EthLib.Execution.Evm
