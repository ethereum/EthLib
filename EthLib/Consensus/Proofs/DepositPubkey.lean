module

public import EthLib.Consensus.DepositPubkey

/-!
# Proofs: the 8-byte prefix decides how a 48-byte key field is read

[Draft EIP-8530, Execution Requests][eip] distinguishes legacy and XMSS keys.

The draft uses a 16-byte prefix and 32-byte values.

This PQ profile uses an 8-byte prefix and 40-byte values.

[eip]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

@[expose] public section

namespace EthLib.Consensus

open Cryptography.Xmss

/-- A key field is legacy exactly when its 8-byte prefix is not the zero prefix. -/
theorem isLegacyPubkey_append_iff (tag : Vector UInt8 8) (payload : Base.Bytes40) :
    isLegacyPubkey (tag ++ payload) = true ↔ tag ≠ XMSS_DEPOSIT_PREFIX := by
  have first : (tag ++ payload).extract 0 8 = tag :=
    (Vector.extract_append_left (xs := tag) (ys := payload)).trans (by simp)
  simp [isLegacyPubkey, first]

/-- The zero prefix followed by an XMSS key reads back as that key. -/
theorem computeDepositPubkey_prefixed (key : XMSSPubkey) :
    computeDepositPubkey (XMSS_DEPOSIT_PREFIX ++ key.bytes) = key := by
  have h := isLegacyPubkey_append_iff XMSS_DEPOSIT_PREFIX key.bytes
  have last : (XMSS_DEPOSIT_PREFIX ++ key.bytes).extract 8 48 = key.bytes :=
    (Vector.extract_append_right (xs := XMSS_DEPOSIT_PREFIX) (ys := key.bytes) (i := 40)).trans
      (by simp)
  simp [computeDepositPubkey, h, last]

/-- The last 40 bytes of the request form of a leanXMSS key are that key. -/
theorem extract_requestPubkey (key : XMSSPubkey) :
    (⟨(requestPubkey key).bytes.extract 8 48⟩ : XMSSPubkey) = key := by
  obtain ⟨bytes⟩ := key
  simp only [requestPubkey, XMSSPubkey.mk.injEq]
  exact (Vector.extract_append_right (xs := XMSS_DEPOSIT_PREFIX) (ys := bytes) (i := 40)).trans
    (by simp)

/-- With any other prefix, the deposit key is derived from all 48 bytes. -/
theorem computeDepositPubkey_legacy (tag : Vector UInt8 8) (payload : Base.Bytes40) :
    tag ≠ XMSS_DEPOSIT_PREFIX →
      computeDepositPubkey (tag ++ payload) = computeLegacyXmssPubkey (tag ++ payload) := by
  intro legacy
  simp [computeDepositPubkey, (isLegacyPubkey_append_iff tag payload).2 legacy]

/-- The request form of a leanXMSS key reads back as that key.

So distinct keys have distinct forms. -/
theorem requestPubkey_injective : Function.Injective requestPubkey := fun one two same => by
  have back :=
    congrArg (fun key : Cryptography.Bls.BLSPubkey => computeDepositPubkey key.bytes) same
  simpa only [requestPubkey, computeDepositPubkey_prefixed] using back

end EthLib.Consensus
