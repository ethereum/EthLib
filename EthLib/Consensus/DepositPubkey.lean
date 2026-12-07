module

public import EthLib.Base.Bytes
public import EthLib.Base.Fork
public import EthLib.Cryptography.Bls.Types
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Xmss.Types

/-!
# `Consensus.DepositPubkey`

[EIP-8530, Execution Requests][requests] specifies the two request key formats.

[EIP-8530, Key Migration][migration] derives an XMSS key and a VRF root from a BLS key.

The input is 48 raw bytes, not a `BLSPubkey`: it can also name an XMSS key.

[requests]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
[migration]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Hash.Keccak Cryptography.Xmss

/-- The 16 zero bytes before an XMSS key in a 48-byte key field. -/
def XMSS_DEPOSIT_PREFIX : Vector UInt8 16 := Vector.replicate 16 0

/-- The byte appended to a BLS key to derive an XMSS key. -/
def LEGACY_XMSS_PUBKEY_DOMAIN : UInt8 := 0

/-- The byte appended to a BLS key to derive a VRF root. -/
def LEGACY_VRF_ROOT_DOMAIN : UInt8 := 1

/-- The 48-byte form of a leanXMSS key that requests name, 16 zero bytes then the key. -/
def requestPubkey (key : XMSSPubkey) : Cryptography.Bls.BLSPubkey :=
  ⟨XMSS_DEPOSIT_PREFIX ++ key.bytes⟩

/-- A request key is legacy when its first 16 bytes are not all zero. -/
def isLegacyPubkey (key : Vector UInt8 48) : Bool :=
  -- A compressed BLS key sets the top bit of its first byte, so its prefix is never zero.
  key.extract 0 16 != XMSS_DEPOSIT_PREFIX

/-- The XMSS key derived from a BLS key, as for an unregistered validator or builder. -/
def computeLegacyXmssPubkey (key : Vector UInt8 48) : XMSSPubkey :=
  -- Keccak-256 of the 48-byte BLS key followed by the byte 0x00.
  ⟨keccak256 ((packBytes key).push LEGACY_XMSS_PUBKEY_DOMAIN)⟩

/-- The VRF root derived from a BLS key, as for an unregistered validator. -/
def computeLegacyVrfRoot (key : Vector UInt8 48) : Bytes32 :=
  -- Keccak-256 of the 48-byte BLS key followed by the byte 0x01.
  keccak256 ((packBytes key).push LEGACY_VRF_ROOT_DOMAIN)

/-- The XMSS key named by a deposit's 48-byte public key field. -/
def computeDepositPubkey (key : Vector UInt8 48) : XMSSPubkey :=
  -- A legacy deposit names the same derived key as the fork migration.
  if isLegacyPubkey key then computeLegacyXmssPubkey key
  -- With the zero prefix, the final 32 bytes are already the XMSS key.
  else ⟨key.extract 16 48⟩

/-- The key that a deposit names a validator or builder by, in the form the registry holds.

From PQ that is the request form of the leanXMSS key, and a legacy BLS key names its derived key.
-/
def depositRegistryKey (fork : Fork) (pubkey : Cryptography.Bls.BLSPubkey) :
    Cryptography.Bls.BLSPubkey :=
  if .pq ≤ fork then requestPubkey (computeDepositPubkey pubkey.bytes) else pubkey

/-- The key that a builder exit names a builder by, in the form the registry holds.

From PQ only the last 32 bytes count, whatever the first 16 bytes are. -/
def builderExitRegistryKey (fork : Fork) (pubkey : Cryptography.Bls.BLSPubkey) :
    Cryptography.Bls.BLSPubkey :=
  if .pq ≤ fork then requestPubkey ⟨pubkey.bytes.extract 16 48⟩ else pubkey

/-- The VRF root of the validator that a deposit creates: from a legacy key, the derived one.

Else the first 32 bytes of the signature field, which a deposit of PQ does not sign with. -/
def computeDepositVrfRoot (key : Vector UInt8 48) (signature : Vector UInt8 96) : Bytes32 :=
  if isLegacyPubkey key then computeLegacyVrfRoot key
  -- Byte `i` of the root is byte `i` of the signature field.
  else Vector.ofFn fun i => signature[i.val]

end EthLib.Consensus
