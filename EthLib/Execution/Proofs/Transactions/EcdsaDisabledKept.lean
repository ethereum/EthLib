module

public import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate
public import EthLib.Execution.Proofs.State.CodeAvailability
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabled

/-!
# Proofs: a disabled ECDSA key stays disabled

From Hegotá, an account whose code is an indicator of EIP-7851 loses its ECDSA authority.

Its key signs no transaction and no authorization of EIP-7702.

[EIP-7851][eip7851] makes that final: no rule gives the key its authority back.

Under [EIP-8565][eip8565], ECRECOVER can still return the address for a vouched signature.

Only VOUCH in the account's code, or the vouch operation of its default code, sets the vouch.

Three steps keep such an account at such an indicator:

- SETSELFDELEGATE changes no account, and stores only an indicator of EIP-7851;
- the write of the pending code hashes gives an account only a pending indicator of EIP-7851;
- an authorization of EIP-7702 that such an account signs is skipped, by the rules of validation.

The write needs each code stored under the hash of an indicator to be an indicator.

Where each code is under its own hash, that fails only for an explicit collision of Keccak-256.

A transaction and a block keep each account that holds an indicator, in their own files.

[eip8565]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#ecrecover
[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The code of the account at `address` is an indicator of EIP-7851, so its key is disabled. -/
def EcdsaDisabled (tx : TransactionState) (address : Address) : Prop :=
  ∃ code, tx.getCode (tx.getAccount address).codeHash = .ok code ∧
    isEcdsaDisabledDelegation code = true

/-- The record of an indicator keeps every disabled key disabled. -/
theorem ecdsaDisabled_selfDelegateState {tx : TransactionState} {address : Address}
    (authority delegate : Address) (h : EcdsaDisabled tx address) :
    EcdsaDisabled (selfDelegateState tx authority delegate) address := by
  obtain ⟨code, hc, hd⟩ := h
  rw [EcdsaDisabled, getAccount_selfDelegateState]
  rcases getCode_selfDelegateState tx authority delegate (tx.getAccount address).codeHash with
    e | ⟨-, -, e⟩
  · exact ⟨code, e.trans hc, hd⟩
  · exact ⟨_, e, isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate⟩

/-- The record of an indicator keeps each code under the hash of an indicator an indicator. -/
theorem indicatorsStored_selfDelegateState {tx : TransactionState}
    (authority delegate : Address) (h : IndicatorsStored tx) :
    IndicatorsStored (selfDelegateState tx authority delegate) := by
  intro other code hc
  rcases getCode_selfDelegateState tx authority delegate
      (keccak256 (ecdsaDisabledIndicator other)) with e | ⟨-, -, e⟩
  · rw [e] at hc
    exact h other code hc
  · rw [e] at hc
    cases hc
    exact isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate

/-- SETSELFDELEGATE keeps every disabled key disabled. -/
theorem ecdsaDisabled_setselfdelegateStep {evm after : Evm fork Meter}
    (h : setselfdelegateStep fork evm = .ok after) {address : Address}
    (disabled : EcdsaDisabled evm.state address) : EcdsaDisabled after.state address := by
  obtain ⟨-, word, e1, e2, code, e3, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
  have s3 : e3.state = evm.state := ((popWord_sameContext h1).trans
    ((chargeGas_sameContext h2).trans (chargeGas_sameContext h3))).state
  rw [s3]
  exact ecdsaDisabled_selfDelegateState _ _ disabled

/-- The write of the pending code hashes keeps every disabled key disabled.

Each pending hash is that of an indicator of EIP-7851, and the code stored under it is one. -/
theorem ecdsaDisabled_writePendingCode {tx : TransactionState} {address : Address}
    (valid : PendingCodesValid tx) (stored : IndicatorsStored tx)
    (disabled : EcdsaDisabled tx address) :
    EcdsaDisabled (tx.writePendingCode fork) address := by
  by_cases hf : fork < .hegota
  · rw [TransactionState.writePendingCode_of_lt tx hf]
    exact disabled
  have hfork : Fork.hegota ≤ fork := Std.not_lt.mp hf
  obtain ⟨code, hc, hd⟩ := disabled
  -- The write keeps every stored code.
  have codes : (tx.writePendingCode fork).getCode = tx.getCode := by
    obtain ⟨hp, -, hw, -⟩ := TransactionState.writePendingCode_fields fork tx
    funext codeHash
    simp only [TransactionState.getCode, hp, hw]
  have acc := getAccountOptional_writePendingCode tx hfork address
  unfold EcdsaDisabled
  rw [codes, TransactionState.getAccount, acc]
  split
  · next codeHash hpend =>
      cases hopt : tx.getAccountOptional address with
      | none =>
          refine ⟨code, ?_, hd⟩
          rw [TransactionState.getAccount, hopt] at hc
          exact hc
      | some account =>
          obtain ⟨⟨delegate, rfl⟩, held, hheld⟩ := valid address codeHash hpend
          exact ⟨held, hheld, stored delegate held hheld⟩
  · exact ⟨code, hc, hd⟩

/-- An authorization that a disabled account signs keeps its code.

The authorization is skipped before any write. -/
theorem authorityAccepts_of_ecdsaDisabled {tx : TransactionState} {address : Address}
    {auth : Authorization} (disabled : EcdsaDisabled tx address) :
    authorityAccepts tx address auth = .ok false := by
  obtain ⟨code, hc, hd⟩ := disabled
  exact authorityAccepts_of_isEcdsaDisabledDelegation hc hd

end EthLib.Execution.Transactions
