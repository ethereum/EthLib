module

public import EthLib.Base.U256
public import EthLib.Cryptography.Bls.Types
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Xmss.Types

/-!
# The registration proof of possession in EIP-8483

A [validator][validator] and a [builder][builder] sign the same message for the same chain and keys.

[validator]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[builder]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open Base Cryptography.Bls Cryptography.Hash.Keccak Cryptography.Xmss

/-- The 40 bytes to sign with leanXMSS for validator self-registration or builder registration. -/
def xmssRegistrationMessage (chainId : U256) (bls : BLSPubkey) (xmss : XMSSPubkey) : Bytes40 :=
  -- Hash the domain label without a trailing zero.
  let domain := keccak256 "leanXMSS registration proof of possession v1".toUTF8
  let input := bytesOfVector domain
    -- The chain ID in 32 bytes, most significant byte first.
    ++ bytesOfVector (U256.toBeBytes chainId)
    -- The 48 bytes of the BLS public key.
    ++ bytesOfVector bls.bytes
    -- The 40 bytes of the leanXMSS key, P followed by the root.
    ++ bytesOfVector xmss.bytes
  -- Append eight zero bytes to the digest of the 152 bytes above.
  padToMessage (keccak256 input)

end EthLib.Execution.Blocks
