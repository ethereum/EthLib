module

public import EthLib.Consensus.Proofs.Transition.SyncAggregate
public import EthLib.Consensus.SyncCommittee
public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect
import EthLib.Cryptography.Proofs.Bls.AggregatePerm

/-!
# Proofs: the keys that a sync check reads sum to its signers

A sync check reads the aggregate key, that key less the absent keys, or the keys of the signers.

The scalars of the keys that it reads sum to those of the signers, in each of the three cases.

So the BLS check that accepts the keys that a sync check reads accepts the keys of its signers.

Both need the aggregate key of the committee to be the aggregate of its keys.

It is a module of its own, so that the other sync aggregate proofs do not import the BLS proofs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset}

/-- The scalars of the keys that a sync check reads sum to the scalars of its signers.

The aggregate key of the committee must be the aggregate of its keys.

Then each member key passes key validation, so each of their scalars is the one that it encodes.

When the signers' scalars sum to 0, the first two cases read the encoding of the point at infinity.

That key fails key validation, and its scalar is the fallback 0. -/
theorem syncParticipantPubkeys_keyScalar_sum {committee : SyncCommittee preset}
    {bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (aggregated : aggregatePubkeys committee.pubkeys.toArray = .ok committee.aggregatePubkey)
    {keys : Array BLSPubkey} (ok : syncParticipantPubkeys committee bits = .ok keys) :
    (keys.toList.map Signatures.keyScalar).sum =
      ((((committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2)).map
        (·.1)).toList.map Signatures.keyScalar).sum := by
  -- The aggregate key is the key of a point that represents the scalar sum of the members.
  obtain ⟨Q, -, aggregateEq, all⟩ :=
    Signatures.ethAggregatePubkeys_represents (mapError_ok_iff.mp aggregated)
  replace all : G1.Represents Q (committee.pubkeys.toList.map Signatures.keyScalar).sum := all
  -- The members split into those whose bit is set and the others.
  have zipped : (committee.pubkeys.toArray.zip bits.bits.toArray).toList.map (·.1) =
      committee.pubkeys.toList := by
    rw [Array.toList_zip]
    exact List.map_fst_zip (by simp)
  have split : ((((committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2)).map
        (·.1)).toList.map Signatures.keyScalar).sum +
      ((((committee.pubkeys.toArray.zip bits.bits.toArray).filter (!·.2)).map
        (·.1)).toList.map Signatures.keyScalar).sum =
      (committee.pubkeys.toList.map Signatures.keyScalar).sum := by
    rw [← zipped]
    simpa [List.map_map, Function.comp_def] using List.sum_map_filter_add_sum_map_filter_not
      (fun x : BLSPubkey × Bool => x.2 = true) (fun x => Signatures.keyScalar x.1)
      (committee.pubkeys.toArray.zip bits.bits.toArray).toList
  unfold syncParticipantPubkeys at ok
  dsimp only at ok
  split at ok
  · -- All members signed: the check reads the aggregate key alone.
    rename_i signedAll
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    -- No member is absent, so the signers are all the members.
    have none : ((((committee.pubkeys.toArray.zip bits.bits.toArray).filter (!·.2)).map
        (·.1)).toList.map Signatures.keyScalar).sum = 0 := by
      have every : ∀ b ∈ bits.bits.toList, b = true := by
        have count : bits.bits.toList.countP id = bits.bits.toList.length := by
          simpa using signedAll
        intro b member
        simpa using List.countP_eq_length.mp count b member
      have empty : (committee.pubkeys.toArray.zip bits.bits.toArray).filter (!·.2) = #[] := by
        apply Array.toList_inj.mp
        simp only [Array.toList_filter, Array.toList_zip, List.filter_eq_nil_iff,
          Bool.not_eq_eq_eq_not, Bool.not_true]
        intro pair member
        simp [every _ (List.of_mem_zip member).2]
      rw [empty]
      simp
    rw [none, add_zero] at split
    simp [aggregateEq, Signatures.keyScalar_pointToPubkey all, ← split]
  · split at ok
    · -- More than half signed: the aggregate key less the sum of the absent keys.
      simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨absentKey, absentOk, total, totalOk, absentPoint, absentPointOk, rfl⟩ := ok
      obtain ⟨absentSum, -, rfl, absentRep⟩ := Signatures.ethAggregatePubkeys_represents absentOk
      -- Both points decode to representatives of their sums.
      rw [aggregateEq] at totalOk
      obtain ⟨total', totalOk', totalRep⟩ := G1.uncompress_compress_of_represents all
      obtain rfl : total' = total := Except.ok.inj (totalOk'.symm.trans totalOk)
      obtain ⟨absent', absentOk', absentPointRep⟩ :=
        G1.uncompress_compress_of_represents absentRep
      obtain rfl : absent' = absentPoint := Except.ok.inj (absentOk'.symm.trans absentPointOk)
      -- Their difference is the sum of the members that signed.
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Signatures.keyScalar_pointToPubkey (totalRep.add absentPointRep.neg), ← split,
        add_neg_cancel_right]
    · -- At most half signed: the keys of the members that signed.
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      rfl

/-- The sum of the keys that a sync check reads, when it has a value, represents its signers.

It is a point that represents the sum of the scalars of the members whose bit is set.

The aggregate key of the committee must be the aggregate of its keys. -/
theorem syncParticipantPubkeys_represents {committee : SyncCommittee preset}
    {bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (aggregated : aggregatePubkeys committee.pubkeys.toArray = .ok committee.aggregatePubkey)
    {keys : Array BLSPubkey} (ok : syncParticipantPubkeys committee bits = .ok keys)
    {P : G1} (summed : Signatures.aggregatePubkeyPoint keys = .ok P) :
    G1.Represents P ((((committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2)).map
      (·.1)).toList.map Signatures.keyScalar).sum := by
  rw [← syncParticipantPubkeys_keyScalar_sum aggregated ok]
  exact Signatures.represents_of_aggregatePubkeyPoint (by simpa using summed)

/-- The BLS fast aggregate check that accepts the keys of a sync check accepts its signers' keys.

Those are the keys of the members whose bit is set, in committee order.

The aggregate key of the committee must be the aggregate of its keys. -/
theorem fastAggregateVerify_signers_of_syncParticipantPubkeys {committee : SyncCommittee preset}
    {bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (aggregated : aggregatePubkeys committee.pubkeys.toArray = .ok committee.aggregatePubkey)
    {keys : Array BLSPubkey} (ok : syncParticipantPubkeys committee bits = .ok keys)
    {message : ByteArray} {signature : BLSSignature}
    (accepted : Signatures.fastAggregateVerify keys message signature = true) :
    Signatures.fastAggregateVerify
      (((committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2)).map (·.1))
      message signature = true := by
  -- The aggregate of the committee has a value, so each member key passes key validation.
  obtain ⟨Q, summed, -, -⟩ :=
    Signatures.ethAggregatePubkeys_represents (mapError_ok_iff.mp aggregated)
  obtain ⟨-, valid⟩ := Signatures.aggregatePubkeyPoint_iff.mp ⟨Q, by simpa using summed⟩
  -- The check reads keys only through their sum, which is that of the signers.
  rw [← Array.toArray_toList (xs := keys)] at accepted
  rw [← Array.toArray_toList (xs := Array.map _ _)]
  exact Signatures.fastAggregateVerify_of_keyScalar_sum_eq
    (fun key member =>
      valid key (mem_pubkeys_of_mem_map_filter_zip (Array.mem_toList_iff.mp member)))
    (syncParticipantPubkeys_keyScalar_sum aggregated ok).symm accepted

/-- The sync check of BLS that accepts the keys it reads accepts its signers' keys.

Those are the keys of the members whose bit is set, in committee order.

The aggregate key of the committee must be the aggregate of its keys.

When the check reads no key, no bit is set, and the check passes for the point at infinity alone. -/
theorem syncAggregateVerify_signers_of_syncParticipantPubkeys {committee : SyncCommittee preset}
    {bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (aggregated : aggregatePubkeys committee.pubkeys.toArray = .ok committee.aggregatePubkey)
    {keys : Array BLSPubkey} (ok : syncParticipantPubkeys committee bits = .ok keys)
    {message : ByteArray} {signature : BLSSignature}
    (accepted : syncAggregateVerify .bls keys message signature = true) :
    syncAggregateVerify .bls
      (((committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2)).map (·.1))
      message signature = true := by
  unfold syncAggregateVerify at accepted ⊢
  rw [Bool.or_eq_true] at accepted ⊢
  rcases accepted with empty | verified
  · -- The check reads no key, so no bit is set.
    obtain rfl : keys = #[] := Array.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).1
    rw [map_filter_zip_eq_empty_of_syncParticipantPubkeys ok]
    exact .inl empty
  · exact .inr (fastAggregateVerify_signers_of_syncParticipantPubkeys aggregated ok verified)

end EthLib.Consensus
