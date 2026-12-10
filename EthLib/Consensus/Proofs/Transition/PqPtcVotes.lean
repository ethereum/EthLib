module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: payload timeliness vote accounting across the PQ upgrade

The PQ upgrade truncates each cached payload timeliness committee to its PQ size.

Indexing the same payload attestation after the upgrade drops exactly the votes on removed seats.

Source: [EIP-8530][eip-8530].

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Serialization.Ssz

variable {preset : Preset}

/-- Taking the first seats takes the same prefix of the seat and bit pairs. -/
private theorem zip_take_left {α β : Type} (xs : List α) (ys : List β) (n : Nat) :
    (xs.take n).zip ys = (xs.zip ys).take n := by
  induction n generalizing xs ys with
  | zero => simp
  | succ n ih => cases xs <;> cases ys <;> simp [ih]

/-- Slot lookup through the PQ upgrade cuts every successful lookup and keeps its error. -/
theorem getPtc_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (slot : Slot) :
    ∃ fits : (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat,
      getPtc config post (by decide) slot =
        (getPtc config pre (by decide) slot).map (cutPtc .pq fits) := by
  have sameSlot : post.slot = pre.slot := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    rfl
  have samePosition : ptcWindowPosition config post slot =
      ptcWindowPosition config pre slot := by
    unfold ptcWindowPosition committeeWindowPosition getCurrentEpoch
    rw [sameSlot]
  obtain ⟨fits, cut⟩ := cutPtcWindow_ok_iff.mp (upgradeToPq_ptcWindow upgraded)
  refine ⟨fits, ?_⟩
  unfold getPtc
  rw [samePosition, cut]
  simp only [bind, Except.bind, RootedVector.ofVector, Vector.getElem?_map, sameSlot]
  cases ptcWindowPosition config pre slot with
  | error _ => rfl
  | ok position =>
    dsimp only
    cases (pre.ptcWindow (by decide)).elements[position.toNat]? <;> rfl

/-- Cutting a payload timeliness committee discards only the votes on removed seat positions. -/
theorem ptcAttesters_cutPtc (old : PayloadTimelinessCommittee preset .hegota)
    (fits : (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat)
    (bits : PayloadTimelinessCommitteeBits preset) :
    ptcAttesters old bits = ptcAttesters (cutPtc .pq fits old) bits ++
      (((old.toList.zip bits.bits.toList).drop (ptcSize preset .pq).toNat).filterMap
        fun (member, bit) => if bit then some member else none) := by
  have kept : ptcAttesters (cutPtc .pq fits old) bits =
      ((old.toList.zip bits.bits.toList).take (ptcSize preset .pq).toNat).filterMap
        (fun (member, bit) => if bit then some member else none) := by
    simp only [ptcAttesters, cutPtc, Vector.toList_cast, Vector.toList_take, zip_take_left]
  rw [kept, ← List.filterMap_append, List.take_append_drop]
  rfl

/-- The seats removed at the PQ upgrade account for the exact loss of indexed signers.

A repeated validator is counted once for each seat whose bit is set. -/
theorem getIndexedPayloadAttestation_upgradeToPq {config : Config}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (vote : PayloadAttestation preset) {before : IndexedPayloadAttestation preset}
    (indexed : getIndexedPayloadAttestation config pre (by decide) vote = .ok before) :
    ∃ old : PayloadTimelinessCommittee preset .hegota,
      ∃ next : PayloadTimelinessCommittee preset .pq,
        ∃ after : IndexedPayloadAttestation preset,
          getPtc config pre (by decide) vote.data.slot = .ok old ∧
          getPtc config post (by decide) vote.data.slot = .ok next ∧
          getIndexedPayloadAttestation config post (by decide) vote = .ok after ∧
          before.data = after.data ∧ before.signature = after.signature ∧
          before.attestingIndices.data.toList.length =
            after.attestingIndices.data.toList.length +
              (((old.toList.zip vote.aggregationBits.bits.toList).drop
                (ptcSize preset .pq).toNat).filterMap
                fun (member, bit) => if bit then some member else none).length := by
  obtain ⟨old, oldOk, oldIndices, oldData, oldSignature⟩ :=
    getIndexedPayloadAttestation_spec indexed
  obtain ⟨fits, lookup⟩ := getPtc_upgradeToPq upgraded vote.data.slot
  have nextOk : getPtc config post (by decide) vote.data.slot = .ok (cutPtc .pq fits old) := by
    rw [lookup, oldOk]
    rfl
  generalize resultEq : getIndexedPayloadAttestation config post (by decide) vote = result
  cases result with
  | error _ =>
    simp [getIndexedPayloadAttestation, nextOk, bind, Except.bind, pure, Except.pure] at resultEq
  | ok after =>
    obtain ⟨found, foundOk, nextIndices, nextData, nextSignature⟩ :=
      getIndexedPayloadAttestation_spec resultEq
    have same : found = cutPtc .pq fits old := Except.ok.inj (foundOk.symm.trans nextOk)
    subst found
    refine ⟨old, cutPtc .pq fits old, after, oldOk, nextOk, rfl,
      oldData.trans nextData.symm, oldSignature.trans nextSignature.symm, ?_⟩
    rw [oldIndices, nextIndices, List.length_mergeSort, List.length_mergeSort,
      ptcAttesters_cutPtc, List.length_append]

end EthLib.Consensus
