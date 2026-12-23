module

public import EthLib.Execution.Blocks.PqRegistrationMessage
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.U256

/-!
# Proofs: the proof of possession in EIP-8483

A [validator][v] and a [builder][b] sign the same message for the same chain and keys.

Both contracts call the [verifier][abi] with three dynamic byte strings.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
[abi]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#leanxmss-verifier-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (U256 bytesOfVector toAddressMasked)
open EthLib.Cryptography.Bls (BLSPubkey)
open EthLib.Cryptography.Xmss (XMSSPubkey)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The operand of STATICCALL that names the leanXMSS verifier. -/
def verifierWord : U256 := 0x0435cdb9d078c10dd7bf49838f916c1a260c8483

/-- The low 160 bits select the standalone verifier of EIP-8483. -/
theorem verifierWord_address : toAddressMasked verifierWord = LEANXMSS_VERIFIER_ADDRESS := by
  apply EthLib.Base.Address.toU256_injective
  apply BitVec.eq_of_toNat_eq
  rw [EthLib.Base.toNat_toU256_toAddressMasked, LEANXMSS_VERIFIER_ADDRESS,
    EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- The 152 bytes hashed by both contracts, without the extra PQ data or the sweep threshold. -/
def popPreimage (message : Message .hegota) : ByteArray :=
  -- The shared domain, Keccak-256 of `leanXMSS registration proof of possession v1`.
  wordBytes 0x2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed8589497
    -- The chain ID in 32 bytes, big-endian.
    ++ wordBytes (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
    -- The 48-byte BLS key.
    ++ message.calldata.extract 0 48
    -- The 40-byte leanXMSS key.
    ++ message.calldata.extract 48 88

/-- The 40-byte message signed by the leanXMSS key. -/
def popMessage (message : Message .hegota) : ByteArray :=
  -- Extend the Keccak-256 digest with eight zero bytes.
  wordBytes (keccak (popPreimage message)) ++ ByteArray.mk (Array.replicate 8 0)

/-- Storing the hash word keeps all 32 bytes of the Keccak-256 digest in order. -/
theorem popMessage_eq (message : Message .hegota) :
    popMessage message =
      ByteArray.mk (EthLib.Cryptography.Hash.Keccak.keccak256 (popPreimage message)).toArray ++
      ByteArray.mk (Array.replicate 8 0) := by
  rw [popMessage, wordBytes, keccak]
  erw [U256.toBeBytes_fromBeBytes]

/-- If the call data start with both keys, the verifier input uses the caller's signing message. -/
theorem popMessage_eq_xmssRegistrationMessage (message : Message .hegota)
    (bls : BLSPubkey) (xmss : XMSSPubkey)
    (hb : message.calldata.extract 0 48 = bytesOfVector bls.bytes)
    (hx : message.calldata.extract 48 88 = bytesOfVector xmss.bytes) :
    popMessage message = bytesOfVector
      (xmssRegistrationMessage (BitVec.ofNat 256 message.blockEnv.chainId.toNat) bls xmss) := by
  -- Replace the two slices before comparing the digests and their padding.
  rw [popMessage_eq, Base.byteArray_mk_append_mk, popPreimage, hb, hx]
  simp only [xmssRegistrationMessage, bytesOfVector, Cryptography.Xmss.padToMessage, wordBytes]
  -- The only remaining difference is the domain word embedded in the contract.
  congr
  apply Vector.toArray_inj.mp
  decide +kernel

/-- The ABI encoding of the call to `verify(bytes,bytes,bytes)` for a registration. -/
def verifierInput (message : Message .hegota) (sigOffset : Nat) : ByteArray :=
  -- The four-byte selector.
  ByteArray.mk #[0xde, 0x8f, 0x50, 0xa1]
    -- Offsets from the end of the selector to the three lengths.
    ++ wordBytes 0x60 ++ wordBytes 0xc0 ++ wordBytes 0x120
    -- The 40-byte leanXMSS key, padded to 64 bytes.
    ++ wordBytes 40 ++ message.calldata.extract 48 88 ++ ByteArray.mk (Array.replicate 24 0)
    -- The 40-byte signed message, padded to 64 bytes.
    ++ wordBytes 40 ++ popMessage message ++ ByteArray.mk (Array.replicate 24 0)
    -- The trailing signature, padded to 2272 bytes.
    ++ wordBytes 2264 ++ message.calldata.extract sigOffset (sigOffset + 2264)
    ++ ByteArray.mk (Array.replicate 8 0)

/-- The call data cover both keys and a full signature. -/
theorem registration_field_sizes {message : Message .hegota} {sigOffset : Nat}
    -- The signature extends from the given offset to the end of the call data.
    (hlen : message.calldata.size = sigOffset + 2264) :
    -- The BLS key occupies the first 48 bytes.
    (message.calldata.extract 0 48).size = 48 ∧
    -- The leanXMSS key occupies the next 40 bytes.
    (message.calldata.extract 48 88).size = 40 ∧
    -- The last 2264 bytes hold the signature.
    (message.calldata.extract sigOffset message.calldata.size).size = 2264 := by
  simp only [ByteArray.size_extract, hlen]
  omega

/-- The verifier input has exactly 2596 bytes on either registration path. -/
theorem size_verifierInput {message : Message .hegota} {sigOffset : Nat}
    (hlen : message.calldata.size = sigOffset + 2264) :
    (verifierInput message sigOffset).size = 2596 := by
  simp only [verifierInput, popMessage, ByteArray.size_append, size_wordBytes,
    ByteArray.size_extract, hlen, show (ByteArray.mk #[0xde, 0x8f, 0x50, 0xa1]).size = 4 by rfl,
    show ∀ n, (ByteArray.mk (Array.replicate n 0)).size = n from fun _ => Array.size_replicate]
  omega

/-- The operands and memory of the frame just before STATICCALL. -/
def VerifierReady (code : ByteArray) (message : Message .hegota) (pc sigOffset gas : Nat)
    (state : TransactionState) (substate : Substate) (evm : Evm .hegota Nat) : Prop :=
  ∃ mem gas',
    -- GAS, destination, input range, output range.
    At code message pc [BitVec.ofNat 256 gas', verifierWord, 0, 2596, 0, 32]
      mem gas' state substate .empty evm ∧
    -- The signature ends at byte 2588, so it takes 81 words of memory.
    mem.size = 2592 ∧
    -- The call grows memory by one word to cover the final padding.
    memoryReadBytes (memoryExtend mem 32) 0 2596 = verifierInput message sigOffset ∧
    -- At most 2000 gas went into preparing the proof of possession.
    gas ≤ gas' + 2000 ∧ gas' ≤ gas

end EthLib.Execution.Blocks.PqRegistrations
