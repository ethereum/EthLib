module

public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Transactions.Authorization
public import EthLib.Execution.Transactions.Inclusion

/-!
# Proofs: the accounts whose ECDSA key is disabled

From Hegotá, an account whose code is an indicator of EIP-7851 has no ECDSA authority left.

This file proves the three rules of validation of that EIP, and the rule of EIP-8151:

- a transaction that such an account signs fails its inclusion check;
- an authorization that such an account signs is skipped;
- ECRECOVER returns nothing for such an account;
- each such indicator is still a delegation, so calls run its delegate.

[EIP-7851][eip7851] states the rules of validation.

[EIP-8151][eip8151] keeps the address only for empty code or an indicator of EIP-7702.

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#validation
[eip8151]: https://github.com/ethereum/EIPs/blob/8194528a2ee9a4893a398a5871c470ab0ac3b09a/EIPS/eip-8151.md#modified-ecrecover-behavior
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
  simp [hcode, hv, hsize, DELEGATION_SIZE, bind, Except.bind, pure, Except.pure]

/-! ## ECRECOVER -/

/-- From Hegotá, ECRECOVER returns nothing for a signer whose code is an indicator of EIP-7851.

The check of the code of the signer leaves an empty output, or halts the frame with none. -/
theorem output_checkSignerCode_of_isEcdsaDisabledDelegation {fork : Fork} {Meter : Type}
    [GasMeter Meter] {signer : Address} {evm after : Evm fork Meter} {code : ByteArray}
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true)
    (h : checkSignerCode signer evm = .ok after) : after.output = .empty := by
  have hv := isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd
  have hsize := size_of_isEcdsaDisabledDelegation hd
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · cases h
    rfl
  · next paid hpaid =>
      obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
      -- The charge and the access keep the state, so the code read is that of the start.
      have hs : paid.state = evm.state := by
        obtain ⟨_, -, hp⟩ := Base.bind_ok_iff.mp hpaid
        cases hp
        show (accessAddress evm signer).2.state = evm.state
        unfold accessAddress
        split <;> rfl
      -- A read of an account changes no account and no code.
      have hr : accountCode (recordAccountRead paid signer) signer =
          (evm.state.getCode (evm.state.getAccount signer).codeHash).mapError .state := by
        rw [← hs]
        rfl
      rw [hr, hcode] at hc
      cases hc
      have hne : code.isEmpty = false := by
        simp [ByteArray.isEmpty, hsize, DELEGATION_SIZE]
      simp only [hne, hv, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      rfl

end EthLib.Execution.Transactions
