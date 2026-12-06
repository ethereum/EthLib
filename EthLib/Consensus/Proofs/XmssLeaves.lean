module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.HonestValidator

/-!
# Proofs: the leaves of an honest leanXMSS signer

From PQ a validator signs each message at a leaf of its leanXMSS key, which it chooses.

A leaf that signs two messages exposes the key at that leaf, so an honest signer uses it once.

A counter of leaves is one way: each draw takes the leaf of the counter, and moves the counter past.

Between draws the signer may move the counter on, as when it restores a later record, never back.

[EIP-8530][eip-8530] states the risk of a leaf used twice.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#leaf-reuse
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The counter -/

/-- A draw gives the leaf of the counter, and moves the counter one leaf on. -/
theorem getNextXmssLeafIndex_ok_iff {counter next : XMSSLeafCounter} {leaf : UInt64} :
    getNextXmssLeafIndex counter = .ok (leaf, next) ↔
      counter.nextLeafIndex.toNat + 1 < 2 ^ 64 ∧ leaf = counter.nextLeafIndex ∧
        next.nextLeafIndex.toNat = counter.nextLeafIndex.toNat + 1 := by
  unfold getNextXmssLeafIndex
  cases moved : addChecked counter.nextLeafIndex 1 with
  | error error =>
    have overflow : ¬counter.nextLeafIndex.toNat + 1 < 2 ^ 64 := by
      intro fits
      rw [addChecked_of_lt (by simpa using fits)] at moved
      cases moved
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_and]
    exact fun fits => absurd fits overflow
  | ok value =>
    obtain ⟨fits, value⟩ := addChecked_ok_iff.mp moved
    simp only [UInt64.toNat_one] at fits value
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fits, rfl, value⟩
    · rintro ⟨-, rfl, moved⟩
      refine ⟨rfl, ?_⟩
      cases next
      congr
      exact UInt64.toNat_inj.mp (by simp only at moved; omega)

/-- A draw has a value whenever the counter is below the last 64-bit leaf. -/
theorem getNextXmssLeafIndex_ok_of_lt {counter : XMSSLeafCounter}
    (room : counter.nextLeafIndex.toNat + 1 < 2 ^ 64) :
    getNextXmssLeafIndex counter =
      .ok (counter.nextLeafIndex, { nextLeafIndex := counter.nextLeafIndex + 1 }) := by
  have moved := addChecked_of_lt (a := counter.nextLeafIndex) (b := 1) (by simpa using room)
  simp [getNextXmssLeafIndex, moved, bind, Except.bind, pure, Except.pure]

/-! ## The leaves that a counter draws -/

/-- The leaves that an honest signer draws from a counter, from a first counter to a last one.

Each draw takes the leaf of the counter and moves the counter past it.

Between draws the counter may move on, never back. -/
inductive XmssLeafHistory : XMSSLeafCounter → List UInt64 → XMSSLeafCounter → Prop where
  /-- No draw: the counter stays where it is. -/
  | done (counter : XMSSLeafCounter) : XmssLeafHistory counter [] counter
  /-- A draw of the leaf of the counter, then the draws from the counter that it leaves. -/
  | draw {counter next last : XMSSLeafCounter} {leaf : UInt64} {leaves : List UInt64}
      (drawn : getNextXmssLeafIndex counter = .ok (leaf, next))
      (rest : XmssLeafHistory next leaves last) : XmssLeafHistory counter (leaf :: leaves) last
  /-- A move of the counter to the same leaf or a later one, then the draws from there. -/
  | skip {counter later last : XMSSLeafCounter} {leaves : List UInt64}
      (forward : counter.nextLeafIndex ≤ later.nextLeafIndex)
      (rest : XmssLeafHistory later leaves last) : XmssLeafHistory counter leaves last

namespace XmssLeafHistory

/-- Every leaf drawn lies between the first counter and the last one, which only moves on. -/
theorem bounds {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) :
    counter.nextLeafIndex ≤ last.nextLeafIndex ∧
      ∀ leaf ∈ leaves, counter.nextLeafIndex ≤ leaf ∧ leaf < last.nextLeafIndex := by
  induction history with
  | done counter => exact ⟨UInt64.le_refl _, by simp⟩
  | draw drawn rest ih =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    obtain ⟨le, inside⟩ := ih
    rw [UInt64.le_iff_toNat_le] at le
    refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
    intro leaf member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨UInt64.le_refl _, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
    · obtain ⟨low, high⟩ := inside leaf member
      rw [UInt64.le_iff_toNat_le] at low
      exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), high⟩
  | skip forward rest ih =>
    obtain ⟨le, inside⟩ := ih
    exact ⟨UInt64.le_trans forward le, fun leaf member =>
      ⟨UInt64.le_trans forward (inside leaf member).1, (inside leaf member).2⟩⟩

/-- The leaves drawn strictly increase, in the order of the draws. -/
theorem increasing {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) : leaves.Pairwise (· < ·) := by
  induction history with
  | done counter => exact List.Pairwise.nil
  | draw drawn rest ih =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    refine List.Pairwise.cons (fun later member => ?_) ih
    -- Each later leaf is at least the moved counter, one past this leaf.
    have low := ((bounds rest).2 later member).1
    rw [UInt64.le_iff_toNat_le] at low
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  | skip _ _ ih => exact ih

/-- No leaf is drawn twice. -/
theorem nodup {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) : leaves.Nodup :=
  history.increasing.imp fun lt => UInt64.ne_of_lt lt

/-- Two draws at different places of a history give different leaves. -/
theorem getElem_ne {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) {i j : Nat} (hi : i < leaves.length)
    (hj : j < leaves.length) (apart : i ≠ j) : leaves[i] ≠ leaves[j] := fun same =>
  apart ((List.Nodup.getElem_inj_iff history.nodup).mp same)

/-- A history continued by another history from its last counter is a history. -/
theorem append {counter middle last : XMSSLeafCounter} {first second : List UInt64}
    (history : XmssLeafHistory counter first middle)
    (more : XmssLeafHistory middle second last) :
    XmssLeafHistory counter (first ++ second) last := by
  induction history with
  | done counter => exact more
  | draw drawn _ ih => exact .draw drawn (ih more)
  | skip forward _ ih => exact .skip forward (ih more)

/-- Two signatures made at two different draws of a history sign at two different leaves.

Each signature is a signature of some root by the key, at the leaf of its draw. -/
theorem signs_ne {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) {prover : XMSSProver} {key : Bytes32}
    {signatures : List XMSSSignature}
    (signed : List.Forall₂ (fun leaf signature => ∃ root, signature = prover.sign key leaf root)
      leaves signatures)
    {i j : Nat} (hi : i < signatures.length) (hj : j < signatures.length) (apart : i ≠ j) :
    ∃ leaf other rootLeaf rootOther, leaf ≠ other ∧
      signatures[i] = prover.sign key leaf rootLeaf ∧
        signatures[j] = prover.sign key other rootOther := by
  have length := signed.length_eq
  obtain ⟨rootLeaf, atLeaf⟩ := List.forall₂_iff_get.mp signed |>.2 i (by omega) hi
  obtain ⟨rootOther, atOther⟩ := List.forall₂_iff_get.mp signed |>.2 j (by omega) hj
  exact ⟨_, _, rootLeaf, rootOther, history.getElem_ne (by omega) (by omega) apart, atLeaf,
    atOther⟩

end XmssLeafHistory

/-! ## The duties sign at the leaves given -/

/-- From PQ a block signature signs the root of the block at the leaf given.

The root is under the proposer domain at the epoch of the slot. -/
theorem getBlockXmssSignature_signsAt {state : BeaconState preset fork} {prover : XMSSProver}
    {block : BeaconBlock preset fork} {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature}
    (signed : getBlockXmssSignature config state prover block key leaf = .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
      computeSigningRoot block domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ an aggregate and proof signature signs its root at the leaf given.

The root is under the aggregate and proof domain at the epoch of the slot of the aggregate. -/
theorem getAggregateAndProofXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : AggregateAndProof preset fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature}
    (signed : getAggregateAndProofXmssSignature config state prover message key leaf =
      .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_AGGREGATE_AND_PROOF
        (some (computeEpochAtSlot preset message.aggregate.data.slot)) = .ok domain ∧
      computeSigningRoot message domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ a payload attestation signature signs the root of its data at the leaf given.

The root is under the PTC attester domain at the epoch of the slot. -/
theorem getPayloadAttestationMessageXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : PayloadAttestationMessage fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature}
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_PTC_ATTESTER
        (some (computeEpochAtSlot preset message.data.slot)) = .ok domain ∧
      computeSigningRoot message.data domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ a signature of preferences signs their root at the leaf given.

The root is under the preferences domain, at the fork version of the proposal epoch. -/
theorem getProposerPreferencesXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {preferences : ProposerPreferences} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature}
    (signed : getProposerPreferencesXmssSignature config state prover preferences key leaf =
      .ok signature) :
    ∃ root, proposerPreferencesSigningRoot config state preferences = .ok root ∧
      signature = prover.sign key leaf root := by
  unfold getProposerPreferencesXmssSignature at signed
  obtain ⟨root, rooted, signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at rooted
  simp only [pure, Except.pure, Except.ok.injEq] at signed
  exact ⟨root, rooted, signed.symm⟩

/-- From PQ an attestation signature signs the root of its data at the leaf given.

The root is under the attester domain at the target epoch. -/
theorem getAttestationXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature}
    (signed : getAttestationXmssSignature config state prover data key leaf = .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_BEACON_ATTESTER
        (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

end EthLib.Consensus
