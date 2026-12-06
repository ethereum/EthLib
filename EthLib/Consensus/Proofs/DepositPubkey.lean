module

public import EthLib.Consensus.DepositPubkey

/-!
# Proofs: key identity across PQ deposit migration
-/

@[expose] public section

namespace EthLib.Consensus

/-- Withdrawal and consolidation guards classify a request by its first 16 bytes alone. -/
theorem isLegacyPubkey_append_iff (tag : Vector UInt8 16) (payload : Base.Bytes32) :
    isLegacyPubkey (tag ++ payload) = true ↔ tag ≠ XMSS_DEPOSIT_PREFIX := by
  have first : (tag ++ payload).extract 0 16 = tag :=
    (Vector.extract_append_left (xs := tag) (ys := payload)).trans (by simp)
  simp [isLegacyPubkey, first]

/-- A pending deposit rewritten at the fork names the migrated validator's key. -/
theorem computeDepositPubkey_prefixed (key : XMSSPubkey) :
    computeDepositPubkey (XMSS_DEPOSIT_PREFIX ++ key.bytes) = key := by
  have h := isLegacyPubkey_append_iff XMSS_DEPOSIT_PREFIX key.bytes
  have last : (XMSS_DEPOSIT_PREFIX ++ key.bytes).extract 16 48 = key.bytes :=
    (Vector.extract_append_right (xs := XMSS_DEPOSIT_PREFIX) (ys := key.bytes) (i := 32)).trans
      (by simp)
  simp [computeDepositPubkey, h, last]

/-- A legacy deposit names the same derived key as the fork migration. -/
theorem computeDepositPubkey_legacy (tag : Vector UInt8 16) (payload : Base.Bytes32) :
    tag ≠ XMSS_DEPOSIT_PREFIX →
      computeDepositPubkey (tag ++ payload) = computeLegacyXmssPubkey (tag ++ payload) := by
  intro legacy
  simp [computeDepositPubkey, (isLegacyPubkey_append_iff tag payload).2 legacy]

end EthLib.Consensus
