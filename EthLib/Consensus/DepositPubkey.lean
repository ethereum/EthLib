module

public import EthLib.Base.Bytes
public import EthLib.Consensus.Xmss
public import EthLib.Cryptography.Hash.Keccak

/-!
# `Consensus.DepositPubkey`

[EIP-8530, Key Migration and Execution Requests][eip] specifies the two request key formats.

The input is a raw `Bytes48` (`Vector UInt8 48`), not a `BLSPubkey`: it can also name an XMSS key.

[eip]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Hash.Keccak

/-- The 16 zero bytes before an XMSS key in an execution request. -/
def XMSS_DEPOSIT_PREFIX : Vector UInt8 16 := Vector.replicate 16 0

/-- The byte appended to the old key to derive an XMSS key. -/
def LEGACY_XMSS_PUBKEY_DOMAIN : UInt8 := 0

/-- The byte appended to the old key to derive a VRF root. -/
def LEGACY_VRF_ROOT_DOMAIN : UInt8 := 1

/-- A request key is legacy when its first 16 bytes are not all zero. -/
def isLegacyPubkey (key : Vector UInt8 48) : Bool :=
  key.extract 0 16 != XMSS_DEPOSIT_PREFIX

/-- The XMSS key assigned to an unregistered validator or builder at the fork. -/
def computeLegacyXmssPubkey (key : Vector UInt8 48) : XMSSPubkey :=
  -- Keccak-256 of the old key followed by one zero byte.
  ⟨keccak256 ((packBytes key).push LEGACY_XMSS_PUBKEY_DOMAIN)⟩

/-- The VRF root assigned to an unregistered validator at the fork. -/
def computeLegacyVrfRoot (key : Vector UInt8 48) : Bytes32 :=
  -- Keccak-256 of the old key followed by the byte 0x01.
  keccak256 ((packBytes key).push LEGACY_VRF_ROOT_DOMAIN)

/-- The XMSS key named by a deposit's 48-byte public key field. -/
def computeDepositPubkey (key : Vector UInt8 48) : XMSSPubkey :=
  -- A legacy deposit names the same derived key as the fork migration.
  if isLegacyPubkey key then computeLegacyXmssPubkey key
  -- With the zero prefix, the final 32 bytes are already the XMSS key.
  else ⟨key.extract 16 48⟩

end EthLib.Consensus
