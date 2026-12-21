module

public import EthLib.Base.Address
public import EthLib.Base.Fork

/-!
# `Evm.Delegation`

The delegation indicator of an account, from Pectra.

Its first byte is `0xef`, and from London no creation may deploy code that starts with `0xef`.

[EIP-3541](https://eips.ethereum.org/EIPS/eip-3541#specification) sets that rule.

So the code of a contract deployed from London is never an indicator.

[EIP-7702](https://eips.ethereum.org/EIPS/eip-7702#delegation-indicator) defines it.

From Hegotá, a second marker, `0xef0101`, starts an indicator whose ECDSA key is disabled.

That key then authorizes no transaction and no authorization of EIP-7702.

That is [EIP-7851][eip7851], whose indicators run as those of EIP-7702.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base

/-- The zero address: twenty zero bytes.

An authorization to it clears the code of its authority, and SETSELFDELEGATE to it halts.

Step 8 of the behavior of [EIP-7702][eip-7702] writes no delegation indicator for it.

[eip-7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior -/
def NULL_ADDRESS : Address := Vector.replicate 20 0

/-- The three bytes that start a delegation indicator.

They are the `0xef0100` of `0xef0100 || address` in step 8 of [EIP-7702][eip-7702].

[eip-7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior -/
def DELEGATION_MARKER : ByteArray := ⟨#[0xef, 0x01, 0x00]⟩

/-- The three bytes that start an indicator whose account no ECDSA key may sign for, by EIP-7851. -/
def ECDSA_DISABLED_MARKER : ByteArray := ⟨#[0xef, 0x01, 0x01]⟩

/-- The size of a delegation indicator: the 3 bytes of the marker and the 20 of an address.

It is the length of `0xef0100 || address` in [EIP-7702][eip-7702].

[eip-7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior -/
def DELEGATION_SIZE : Nat := 23

/-- The delegation indicator of an address: the marker, then the address.

A set code transaction writes it as the code of each account that authorizes it. -/
def delegationIndicator (address : Address) : ByteArray :=
  -- EIP-7702: `0xef0100 || address`, the three bytes, then the 20 bytes of the delegate.
  DELEGATION_MARKER ++ ⟨address.toArray⟩

/-- The indicator of EIP-7851 for an address: its marker, then the address.

From Hegotá, SETSELFDELEGATE records it for the account that runs the instruction. -/
def ecdsaDisabledIndicator (address : Address) : ByteArray :=
  -- EIP-7851: `0xef0101 || delegate_address`.
  ECDSA_DISABLED_MARKER ++ ⟨address.toArray⟩

/-- Whether some code is an indicator of EIP-7702: its marker, then exactly one address.

The key of its account may still sign for it. -/
def isValidDelegation (code : ByteArray) : Bool :=
  -- The 23 bytes of `0xef0100 || address`, and nothing else.
  code.size = DELEGATION_SIZE && code.extract 0 3 = DELEGATION_MARKER

/-- Whether some code is an indicator of EIP-7851: its marker, then exactly one address.

No ECDSA key may sign for its account: no transaction, and no authorization of EIP-7702. -/
def isEcdsaDisabledDelegation (code : ByteArray) : Bool :=
  -- The 23 bytes of `0xef0101 || address`, and nothing else.
  code.size = DELEGATION_SIZE && code.extract 0 3 = ECDSA_DISABLED_MARKER

/-- Whether some code is a delegation indicator at `fork`.

From Hegotá, the indicators of EIP-7851 count too. -/
def isDelegation (fork : Fork) (code : ByteArray) : Bool :=
  -- EIP-7851: clients treat `0xef0101 || address` as `0xef0100 || address` for execution.
  isValidDelegation code || (fork ≥ .hegota && isEcdsaDisabledDelegation code)

/-- The address that a delegation indicator at `fork` delegates to, or none for any other code. -/
def delegatedAddress (fork : Fork) (code : ByteArray) : Option Address :=
  if h : isDelegation fork code then
    -- An indicator has 23 bytes, so the 20 bytes after the marker are in bounds.
    some (Vector.ofFn fun i : Fin 20 => code[3 + i.val]'(by
      have : code.size = DELEGATION_SIZE := by
        simp only [isDelegation, isValidDelegation, isEcdsaDisabledDelegation, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨-, h⟩ <;> exact h.1
      rw [this, DELEGATION_SIZE]
      omega))
  else none

end EthLib.Execution.Evm
