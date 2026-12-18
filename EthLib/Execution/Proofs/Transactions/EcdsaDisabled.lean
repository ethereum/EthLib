module

public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.Evm.Call.TransientStorageAway
public import EthLib.Execution.Transactions.Authorization
public import EthLib.Execution.Transactions.Inclusion

/-!
# Proofs: the accounts whose ECDSA key is disabled

From Hegotá, an account whose code is an indicator of EIP-7851 loses its ECDSA authority.

This file proves the three rules of validation of that EIP, and the rule of EIP-8151:

- a transaction that such an account signs fails its inclusion check;
- an authorization that such an account signs is skipped;
- ECRECOVER returns nothing for such an account, unless code running as it vouched for the call;
- the same holds for any signer whose code is neither empty nor an indicator of EIP-7702;
- with a vouch and the gas for the check, ECRECOVER keeps the address that it recovered;
- each such indicator is still a delegation, so calls run its delegate.

[EIP-7851][eip7851] states the rules of validation.

[EIP-8151][eip8151] keeps the address only for empty code or an indicator of EIP-7702.

It keeps it too when the account vouches in its transient storage.

A run that reaches no frame at the signer keeps its transient storage, so the run adds no vouch.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#validation
[eip8151]: https://github.com/ethereum/EIPs/blob/aa898f9d7fb96663cb153d90f97319749a0bffa0/EIPS/eip-8151.md#modified-ecrecover-behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

/-! ## Transactions -/

/-- The code under the code hash of an account whose code is an indicator is not empty.

So that code hash is not the hash of the empty code. -/
private theorem codeHash_ne_of_getCode {state : TransactionState} {address : Address}
    {code : ByteArray} (hcode : state.getCode (state.getAccount address).codeHash = .ok code)
    (hsize : code.size = DELEGATION_SIZE) :
    (state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
  intro he
  rw [he] at hcode
  simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
  subst hcode
  simp [DELEGATION_SIZE] at hsize

/-- A transaction signed by an account whose code is an indicator of EIP-7851 fails its check.

The check of the sender fails, whatever the nonce and the balance. -/
theorem checkSender_ne_ok_of_isEcdsaDisabledDelegation {fork : Fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} {code : ByteArray}
    (hcode : state.getCode (state.getAccount sender).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true) (skipNonce : Bool) :
    checkSender fork state sender tx true skipNonce ≠ .ok () := by
  have hne := codeHash_ne_of_getCode hcode (size_of_isEcdsaDisabledDelegation hd)
  have hv := isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd
  intro h
  unfold checkSender at h
  dsimp only at h
  -- The code of the sender, once every check before it passes, fails the last check.
  have last : ∀ c, Except.mapError (fun _ => InclusionError.missingCode
      (state.getAccount sender).codeHash) (state.getCode (state.getAccount sender).codeHash) =
        .ok c → failIf (decide ((state.getAccount sender).codeHash ≠ EMPTY_CODE_HASH ∧
          (!decide (fork ≥ Fork.pectra ∧ isValidDelegation c = true)) = true))
          (InclusionError.senderNotEoa sender) ≠ .ok () := by
    intro c hc
    rw [hcode] at hc
    cases hc
    simp [failIf, hne, hv]
  -- Every check before the code passes, else the result is an error already.
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    simp only [↓reduceIte] at h
    obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
    exact last c hc h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    simp only [↓reduceIte] at h
    obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
    exact last c hc h

/-! ## Authorizations -/

/-- An authority whose code is an indicator of EIP-7851 takes no authorization. -/
theorem authorityAccepts_of_isEcdsaDisabledDelegation {state : TransactionState}
    {authority : Address} {auth : Authorization} {code : ByteArray}
    (hcode : state.getCode (state.getAccount authority).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true) :
    authorityAccepts state authority auth = .ok false := by
  have hv := isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd
  have hsize := size_of_isEcdsaDisabledDelegation hd
  unfold authorityAccepts
  simp [State.TransactionState.getAccountCode, hcode, hv, hsize, DELEGATION_SIZE, bind,
    Except.bind, pure, Except.pure]

/-! ## ECRECOVER -/

/-- From Hegotá, ECRECOVER returns a signer with non-empty code, not of EIP-7702, only on a vouch.

The check of the code of the signer leaves an empty output, or halts the frame with none.

Otherwise the signer vouches for the call in its own transient storage, and the output stays. -/
theorem output_checkSignerCode_of_not_isEmpty_of_not_isValidDelegation {fork : Fork}
    {Meter : Type} [GasMeter Meter] {signer : Address} {evm after : Evm fork Meter}
    {code : ByteArray}
    -- The code of the account `signer` is `code`.
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    -- That code is not empty.
    (hne : code.isEmpty = false)
    -- It is not an indicator of EIP-7702.
    (hv : isValidDelegation code = false)
    -- The check of the code of the signer gives the frame `after`.
    (h : checkSignerCode signer evm = .ok after) :
    -- The output is empty.
    after.output = .empty ∨
      -- Or the signer holds a vouch at the slot of the call in its transient storage.
      (evm.state.getTransientStorage signer
          (Precompiles.Ecrecover.vouchSlot evm.message.calldata) ≠ 0 ∧
        -- Then the output stays.
        after.output = evm.output) := by
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · cases h
    exact .inl rfl
  · next paid hpaid =>
      obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
      -- The charge and the access keep the frame but its gas and accesses.
      obtain ⟨g, -, hp⟩ := Base.bind_ok_iff.mp hpaid
      cases hp
      have hs : (accessAddress evm signer).2.state = evm.state := by
        unfold accessAddress
        split <;> rfl
      have hm : (accessAddress evm signer).2.output = evm.output := by
        unfold accessAddress
        split <;> rfl
      -- A read of an account changes no account and no code.
      have hr : ((recordAccountRead { (accessAddress evm signer).2 with gas := g }
          signer).state.getAccountCode signer).mapError EvmError.state =
            (evm.state.getCode (evm.state.getAccount signer).codeHash).mapError .state := by
        rw [← hs]
        rfl
      rw [hr, hcode] at hc
      cases hc
      simp only [hne, hv, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hvouch
        cases h
        refine .inr ⟨?_, hm⟩
        rw [← hs]
        exact hvouch
      · cases h
        exact .inl rfl

/-- From Hegotá, ECRECOVER returns nothing for a signer with non-empty code, not of EIP-7702.

The signer holds 0 at the slot of the call in its own transient storage. -/
theorem output_checkSignerCode_of_not_isEmpty_of_not_isValidDelegation_of_unvouched
    {fork : Fork} {Meter : Type} [GasMeter Meter] {signer : Address}
    {evm after : Evm fork Meter} {code : ByteArray}
    -- The code of the account `signer` is `code`.
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    -- That code is not empty.
    (hne : code.isEmpty = false)
    -- It is not an indicator of EIP-7702.
    (hv : isValidDelegation code = false)
    -- The signer holds 0 at the vouch slot of the call in its transient storage.
    (unvouched : evm.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot evm.message.calldata) = 0)
    -- The check of the code of the signer gives the frame `after`.
    (h : checkSignerCode signer evm = .ok after) :
    -- The output is empty.
    after.output = .empty :=
  (output_checkSignerCode_of_not_isEmpty_of_not_isValidDelegation hcode hne hv h).resolve_right
    fun vouched => vouched.1 unvouched

/-- An indicator of EIP-7851 is non-empty code. -/
theorem isEmpty_eq_false_of_isEcdsaDisabledDelegation {code : ByteArray}
    (hd : isEcdsaDisabledDelegation code = true) : code.isEmpty = false := by
  simp [ByteArray.isEmpty, size_of_isEcdsaDisabledDelegation hd, DELEGATION_SIZE]

/-- From Hegotá, ECRECOVER returns a signer whose code is an indicator of EIP-7851 only on a vouch.

The check of the code of the signer leaves an empty output, or halts the frame with none.

Otherwise the signer vouches for the call in its own transient storage, and the output stays. -/
theorem output_checkSignerCode_of_isEcdsaDisabledDelegation {fork : Fork} {Meter : Type}
    [GasMeter Meter] {signer : Address} {evm after : Evm fork Meter} {code : ByteArray}
    -- The code of the account `signer` is `code`.
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    -- It is an indicator of EIP-7851.
    (hd : isEcdsaDisabledDelegation code = true)
    -- The check of the code of the signer gives the frame `after`.
    (h : checkSignerCode signer evm = .ok after) :
    -- The output is empty.
    after.output = .empty ∨
      -- Or the signer holds a vouch at the slot of the call in its transient storage.
      (evm.state.getTransientStorage signer
          (Precompiles.Ecrecover.vouchSlot evm.message.calldata) ≠ 0 ∧
        -- Then the output stays.
        after.output = evm.output) :=
  output_checkSignerCode_of_not_isEmpty_of_not_isValidDelegation hcode
    (isEmpty_eq_false_of_isEcdsaDisabledDelegation hd)
    (isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd) h

/-- From Hegotá, ECRECOVER returns nothing for a signer at an indicator of EIP-7851 with no vouch.

The signer holds 0 at the slot of the call in its own transient storage. -/
theorem output_checkSignerCode_of_isEcdsaDisabledDelegation_of_unvouched {fork : Fork}
    {Meter : Type} [GasMeter Meter] {signer : Address} {evm after : Evm fork Meter}
    {code : ByteArray}
    -- The code of the account `signer` is `code`.
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    -- It is an indicator of EIP-7851.
    (hd : isEcdsaDisabledDelegation code = true)
    -- The signer holds 0 at the vouch slot of the call in its transient storage.
    (unvouched : evm.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot evm.message.calldata) = 0)
    -- The check of the code of the signer gives the frame `after`.
    (h : checkSignerCode signer evm = .ok after) :
    -- The output is empty.
    after.output = .empty :=
  output_checkSignerCode_of_not_isEmpty_of_not_isValidDelegation_of_unvouched hcode
    (isEmpty_eq_false_of_isEcdsaDisabledDelegation hd)
    (isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd) unvouched h

/-- The check that ECRECOVER runs from Hegotá keeps the address when the signer vouches for a call.

The signer holds a non-zero word at the slot of the call in its own transient storage.

The frame must pay for the access to the signer and its code.

The check then keeps the output, whatever the code of the signer, an indicator of EIP-7851 too. -/
theorem output_checkSignerCode_of_vouched {fork : Fork} {Meter : Type} [GasMeter Meter]
    {signer : Address} {evm after : Evm fork Meter}
    (vouched : evm.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot evm.message.calldata) ≠ 0)
    (enough : ∃ gas, GasMeter.charge evm.gas
      (externalBaseCost fork (accessAddress evm signer).1) = .ok gas)
    (h : checkSignerCode signer evm = .ok after) : after.output = evm.output := by
  -- The access changes only the accessed addresses.
  have hg : (accessAddress evm signer).2.gas = evm.gas := by
    unfold accessAddress
    split <;> rfl
  have hs : (accessAddress evm signer).2.state = evm.state := by
    unfold accessAddress
    split <;> rfl
  have hm : (accessAddress evm signer).2.output = evm.output := by
    unfold accessAddress
    split <;> rfl
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · -- The frame pays the charge, so it does not halt.
    rename_i e he
    obtain ⟨gas, hgas⟩ := enough
    simp [chargeGas, hg, hgas, bind, Except.bind, pure, Except.pure] at he
  · next paid hpaid =>
      obtain ⟨c, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨g, -, hp⟩ := Base.bind_ok_iff.mp hpaid
      cases hp
      split at h
      · cases h
        exact hm
      · split at h
        · cases h
          exact hm
        · -- The read of the account keeps the transient storage, which holds the vouch.
          rename_i hnot
          rw [← hs] at vouched
          exact absurd vouched hnot

/-- From Hegotá, a call to ECRECOVER returns nothing for a signer that has not vouched.

The signer has non-empty code that is not an indicator of EIP-7702.

This covers both an out-of-gas halt and a completed code check with 0 at the vouch slot. -/
theorem output_runPrecompile_ecrecover_of_not_isEmpty_of_not_isValidDelegation_of_unvouched
    {fork : Fork} {Meter : Type} [GasMeter Meter] {signer : Address}
    {evm after : Evm fork Meter} {code : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- ECRECOVER recovers the address `signer` from the call data.
    (hsigner : Precompiles.Ecrecover.outputSigner
      (Precompiles.Ecrecover.compute evm.message.calldata) = some signer)
    -- The code of the account `signer` is `code`.
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    -- That code is not empty.
    (hne : code.isEmpty = false)
    -- It is not an indicator of EIP-7702.
    (hv : isValidDelegation code = false)
    -- The signer holds 0 at the vouch slot of the call in its transient storage.
    (unvouched : evm.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot evm.message.calldata) = 0)
    -- ECRECOVER runs on the frame `evm` and gives `after`.
    (h : runPrecompile fork 0x01 evm = .ok (some after)) :
    -- The output is empty.
    after.output = .empty := by
  unfold runPrecompile at h
  have hpre : Precompiles.isPrecompile fork 0x01 = true := by
    cases fork <;> rfl
  by_cases hgas : GasMeter.gasLeft evm.gas < Precompiles.Ecrecover.ecrecoverGas fork
  · have hrun : Precompiles.run fork 0x01 evm.message.calldata (GasMeter.gasLeft evm.gas) =
        some (.error (.ecrecover (.outOfGas (Precompiles.Ecrecover.ecrecoverGas fork)
          (GasMeter.gasLeft evm.gas)))) := by
      simp [Precompiles.run, hpre, Precompiles.Ecrecover.ecrecover, hgas, Except.mapError]
    rw [hrun] at h
    simp only [Except.ok.injEq, Option.some.injEq] at h
    subst h
    rfl
  · have hrun : Precompiles.run fork 0x01 evm.message.calldata (GasMeter.gasLeft evm.gas) =
        some (.ok (Precompiles.Ecrecover.compute evm.message.calldata)) := by
      simp [Precompiles.run, hpre, Precompiles.Ecrecover.ecrecover, hgas, Except.mapError]
    rw [hrun] at h
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h
      rfl
    · simp only [ge_iff_le, hfork, true_and, ↓reduceIte, hsigner] at h
      obtain ⟨res, hcheck, hres⟩ := Base.map_ok_iff.mp h
      cases hres
      exact output_checkSignerCode_of_not_isEmpty_of_not_isValidDelegation_of_unvouched
        (evm := { evm with
          gas := _, output := Precompiles.Ecrecover.compute evm.message.calldata,
          running := false })
        hcode hne hv unvouched hcheck

/-- From Hegotá, a call to ECRECOVER returns nothing for an EIP-7851 signer with no vouch. -/
theorem output_runPrecompile_ecrecover_of_isEcdsaDisabledDelegation_of_unvouched
    {fork : Fork} {Meter : Type} [GasMeter Meter] {signer : Address}
    {evm after : Evm fork Meter} {code : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- ECRECOVER recovers the address `signer` from the call data.
    (hsigner : Precompiles.Ecrecover.outputSigner
      (Precompiles.Ecrecover.compute evm.message.calldata) = some signer)
    -- The code of the account `signer` is `code`.
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    -- It is an indicator of EIP-7851.
    (hd : isEcdsaDisabledDelegation code = true)
    -- The signer holds 0 at the vouch slot of the call in its transient storage.
    (unvouched : evm.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot evm.message.calldata) = 0)
    -- ECRECOVER runs on the frame `evm` and gives `after`.
    (h : runPrecompile fork 0x01 evm = .ok (some after)) :
    -- The output is empty.
    after.output = .empty :=
  output_runPrecompile_ecrecover_of_not_isEmpty_of_not_isValidDelegation_of_unvouched hfork
    hsigner hcode (isEmpty_eq_false_of_isEcdsaDisabledDelegation hd)
    (isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd) unvouched h

/-- From Hegotá, a call to ECRECOVER from a reached frame returns nothing for the signer.

The signer has non-empty code that is not an indicator of EIP-7702.

The run starts with 0 at the vouch slot and reaches no frame at the signer.

That covers the whole run, also the frames after the call. -/
theorem output_runPrecompile_ecrecover_of_not_isEmpty_of_not_isValidDelegation_of_runsAway
    {fork : Fork} {Meter : Type} [GasMeter Meter] {signer : Address}
    {start : BurnStart fork Meter} {evm caller after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {substate entrySubstate : Substate} {entry : TransactionState}
    {meter : Meter} {code : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- No frame that the run from `start` reaches runs at the signer.
    (away : RunsAway signer start)
    -- The run from `start` reaches the frame `evm`.
    (reach : RunReaches fork Meter start evm)
    -- The step of `evm` starts a child frame with `message`, from the caller frame `caller`.
    (hstep : step fork evm = .ok (.child caller message resume))
    -- The frame of the message starts from the state `entry` and the substate `entrySubstate`.
    (entered : Entered fork message caller.state substate entry entrySubstate)
    -- At the start of the run, the signer holds 0 at the vouch slot in its transient storage.
    (unvouched : start.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot message.calldata) = 0)
    -- ECRECOVER recovers the address `signer` from the call data of `message`.
    (hsigner : Precompiles.Ecrecover.outputSigner
      (Precompiles.Ecrecover.compute message.calldata) = some signer)
    -- The code of the account `signer` in the state `entry` is `code`.
    (hcode : entry.getCode (entry.getAccount signer).codeHash = .ok code)
    -- That code is not empty.
    (hne : code.isEmpty = false)
    -- It is not an indicator of EIP-7702.
    (hv : isValidDelegation code = false)
    -- ECRECOVER runs on the first frame of `message` and gives `after`.
    (h : runPrecompile fork 0x01 (startFrame message entry entrySubstate meter) =
      .ok (some after)) :
    -- The output is empty.
    after.output = .empty := by
  have hunv :
      entry.getTransientStorage signer (Precompiles.Ecrecover.vouchSlot message.calldata) = 0 :=
    (getTransientStorage_entered entered signer
      (Precompiles.Ecrecover.vouchSlot message.calldata)).trans
      ((getTransientStorage_step_child hstep (away _ reach)
        (Precompiles.Ecrecover.vouchSlot message.calldata)).trans
        ((reach.getTransientStorage_eq_of_away away
          (Precompiles.Ecrecover.vouchSlot message.calldata)).trans unvouched))
  exact output_runPrecompile_ecrecover_of_not_isEmpty_of_not_isValidDelegation_of_unvouched
    (evm := startFrame message entry entrySubstate meter) hfork hsigner hcode hne hv hunv h

/-- From Hegotá, the same holds for a signer whose code is an indicator of EIP-7851.

The run starts with 0 at the vouch slot and reaches no frame at the signer.

That covers the whole run, also the frames after the call. -/
theorem output_runPrecompile_ecrecover_of_isEcdsaDisabledDelegation_of_runsAway
    {fork : Fork} {Meter : Type} [GasMeter Meter] {signer : Address}
    {start : BurnStart fork Meter} {evm caller after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {substate entrySubstate : Substate} {entry : TransactionState}
    {meter : Meter} {code : ByteArray}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- No frame that the run from `start` reaches runs at the signer.
    (away : RunsAway signer start)
    -- The run from `start` reaches the frame `evm`.
    (reach : RunReaches fork Meter start evm)
    -- The step of `evm` starts a child frame with `message`, from the caller frame `caller`.
    (hstep : step fork evm = .ok (.child caller message resume))
    -- The frame of the message starts from the state `entry` and the substate `entrySubstate`.
    (entered : Entered fork message caller.state substate entry entrySubstate)
    -- At the start of the run, the signer holds 0 at the vouch slot in its transient storage.
    (unvouched : start.state.getTransientStorage signer
      (Precompiles.Ecrecover.vouchSlot message.calldata) = 0)
    -- ECRECOVER recovers the address `signer` from the call data of `message`.
    (hsigner : Precompiles.Ecrecover.outputSigner
      (Precompiles.Ecrecover.compute message.calldata) = some signer)
    -- The code of the account `signer` in the state `entry` is `code`.
    (hcode : entry.getCode (entry.getAccount signer).codeHash = .ok code)
    -- It is an indicator of EIP-7851.
    (hd : isEcdsaDisabledDelegation code = true)
    -- ECRECOVER runs on the first frame of `message` and gives `after`.
    (h : runPrecompile fork 0x01 (startFrame message entry entrySubstate meter) =
      .ok (some after)) :
    -- The output is empty.
    after.output = .empty :=
  output_runPrecompile_ecrecover_of_not_isEmpty_of_not_isValidDelegation_of_runsAway hfork away
    reach hstep entered unvouched hsigner hcode (isEmpty_eq_false_of_isEcdsaDisabledDelegation hd)
    (isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd) h

end EthLib.Execution.Transactions
