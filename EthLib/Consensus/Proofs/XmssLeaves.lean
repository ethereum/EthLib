module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Xmss

/-!
# Proofs: the leaves of an honest leanXMSS signer

From PQ a validator signs each message at one leaf of its leanXMSS tree.

A leaf that signs two messages exposes the key at that leaf, so an honest signer uses it once.

Each duty with a leaf of its own takes it from its kind and slot, or from its target epoch.

Distinct duties take distinct leaves, none of them reserved or among the leaves of bids.

This needs an attestation leaf among the leaves of attestations, for the first 2^29 target epochs.

The tree has 2^32 leaves, which holds the leaves of the first 335,540,224 slots.

The duties are those of a validator; the envelope of a payload is signed with the key of a builder.

[EIP-8530][eip-8530] specifies the signatures.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The leaves of the duties -/

/-- From PQ: a signing duty of a validator with a leaf of its own, and its slot or target epoch. -/
inductive XmssDuty where
  /-- The block of a slot. -/
  | block (slot : Slot)
  /-- The aggregate and proof of a slot. -/
  | aggregate (slot : Slot)
  /-- The payload attestation message of a slot. -/
  | payloadAttestation (slot : Slot)
  /-- The proposer preferences of a proposal slot. -/
  | preferences (slot : Slot)
  /-- The attestation of a target epoch. -/
  | attestation (epoch : Epoch)
  deriving DecidableEq

/-- The leaf at which a duty signs. -/
def XmssDuty.leafIndex : XmssDuty → Except ArithError UInt64
  | .block slot => computeXmssLeafIndex slot LEAF_OFFSET_BEACON_PROPOSER
  | .aggregate slot => computeXmssLeafIndex slot LEAF_OFFSET_AGGREGATE_AND_PROOF
  | .payloadAttestation slot => computeXmssLeafIndex slot LEAF_OFFSET_PTC_ATTESTER
  | .preferences slot => computeXmssLeafIndex slot LEAF_OFFSET_PROPOSER_PREFERENCES
  | .attestation epoch => computeXmssAttestationLeafIndex epoch

/-- The first leaf of the slots: after the reserved leaves, those of attestations and of bids. -/
def xmssSlotLeavesStart : Nat :=
  XMSS_RESERVED_LEAVES.toNat + XMSS_ATTESTATION_LEAVES.toNat + XMSS_BUILDER_BID_LEAVES.toNat

/-- Whether the leaves of a duty fit their range.

For a slot, every leaf of the slot is in the tree.

For a target epoch, its leaf is among the leaves of attestations. -/
def XmssDuty.InRange : XmssDuty → Prop
  | .block slot | .aggregate slot | .payloadAttestation slot | .preferences slot =>
    xmssSlotLeavesStart + XMSS_LEAVES_PER_SLOT.toNat * (slot.toNat + 1) ≤ LeanXmss.lifetime
  | .attestation epoch => epoch.toNat < XMSS_ATTESTATION_LEAVES.toNat

/-- Whether the leaf of a duty stays in the leaves of its kind, apart from those of other kinds.

A slot duty always does; an attestation does while its target epoch is below the attestation leaves.
-/
def XmssDuty.Disjoint : XmssDuty → Prop
  | .block _ | .aggregate _ | .payloadAttestation _ | .preferences _ => True
  | .attestation epoch => epoch.toNat < XMSS_ATTESTATION_LEAVES.toNat

/-- The values of the constants of the leaves. -/
private theorem leaf_constants :
    XMSS_RESERVED_LEAVES.toNat = 32768 ∧ XMSS_ATTESTATION_LEAVES.toNat = 536870912 ∧
      XMSS_BUILDER_BID_LEAVES.toNat = 1073741824 ∧ XMSS_LEAVES_PER_SLOT.toNat = 8 ∧
      LEAF_OFFSET_BEACON_PROPOSER.toNat = 0 ∧ LEAF_OFFSET_AGGREGATE_AND_PROOF.toNat = 1 ∧
      LEAF_OFFSET_PTC_ATTESTER.toNat = 2 ∧ LEAF_OFFSET_PROPOSER_PREFERENCES.toNat = 3 ∧
      xmssSlotLeavesStart = 1610645504 ∧ LeanXmss.lifetime = 4294967296 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [LeanXmss.lifetime, LeanXmss.logLifetime]

/-- The leaf of a kind at a slot follows the first leaf of the slots, by the slot and the offset. -/
theorem computeXmssLeafIndex_toNat {slot offset leaf : UInt64}
    (computed : computeXmssLeafIndex slot offset = .ok leaf) :
    leaf.toNat = xmssSlotLeavesStart + XMSS_LEAVES_PER_SLOT.toNat * slot.toNat + offset.toNat := by
  unfold computeXmssLeafIndex at computed
  obtain ⟨first, firstOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨second, secondOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨product, productOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨start, startOk, computed⟩ := bind_ok_iff.mp computed
  rw [addChecked_ok_iff] at firstOk secondOk startOk computed
  rw [mulChecked_ok_iff] at productOk
  obtain ⟨reserved, attestations, bids, perSlot, -⟩ := leaf_constants
  unfold xmssSlotLeavesStart
  rw [perSlot] at productOk ⊢
  omega

/-- The leaf of a kind at a slot exists when it is below `2^64`. -/
theorem computeXmssLeafIndex_ok_of_lt {slot offset : UInt64}
    (fits : xmssSlotLeavesStart + XMSS_LEAVES_PER_SLOT.toNat * slot.toNat + offset.toNat <
      2 ^ 64) :
    ∃ leaf, computeXmssLeafIndex slot offset = .ok leaf := by
  obtain ⟨reserved, attestations, bids, perSlot, -, -, -, -, start, -⟩ := leaf_constants
  rw [perSlot, start] at fits
  have first := addChecked_of_lt (a := XMSS_RESERVED_LEAVES) (b := XMSS_ATTESTATION_LEAVES)
    (by omega)
  have firstValue : (XMSS_RESERVED_LEAVES + XMSS_ATTESTATION_LEAVES).toNat = 536903680 := rfl
  have second := addChecked_of_lt (a := XMSS_RESERVED_LEAVES + XMSS_ATTESTATION_LEAVES)
    (b := XMSS_BUILDER_BID_LEAVES) (by omega)
  have secondValue :
      (XMSS_RESERVED_LEAVES + XMSS_ATTESTATION_LEAVES + XMSS_BUILDER_BID_LEAVES).toNat =
        1610645504 := rfl
  have product := mulChecked_of_lt (a := slot) (b := XMSS_LEAVES_PER_SLOT) (by rw [perSlot]; omega)
  have productValue : (slot * XMSS_LEAVES_PER_SLOT).toNat = slot.toNat * 8 := by
    rw [UInt64.toNat_mul, perSlot]
    exact Nat.mod_eq_of_lt (by omega)
  have startSum := addChecked_of_lt
    (a := XMSS_RESERVED_LEAVES + XMSS_ATTESTATION_LEAVES + XMSS_BUILDER_BID_LEAVES)
    (b := slot * XMSS_LEAVES_PER_SLOT) (by omega)
  have startValue : (XMSS_RESERVED_LEAVES + XMSS_ATTESTATION_LEAVES + XMSS_BUILDER_BID_LEAVES +
      slot * XMSS_LEAVES_PER_SLOT).toNat = 1610645504 + slot.toNat * 8 := by
    rw [toNat_add_of_lt (by omega), secondValue, productValue]
  have last := addChecked_of_lt
    (a := XMSS_RESERVED_LEAVES + XMSS_ATTESTATION_LEAVES + XMSS_BUILDER_BID_LEAVES +
      slot * XMSS_LEAVES_PER_SLOT) (b := offset) (by omega)
  exact ⟨_, by
    unfold computeXmssLeafIndex
    rw [first, ok_bind, second, ok_bind, product, ok_bind, startSum, ok_bind, last]⟩

/-- The leaf of an attestation follows the reserved leaves, by its target epoch. -/
theorem computeXmssAttestationLeafIndex_toNat {epoch leaf : UInt64}
    (computed : computeXmssAttestationLeafIndex epoch = .ok leaf) :
    leaf.toNat = XMSS_RESERVED_LEAVES.toNat + epoch.toNat :=
  (addChecked_ok_iff.mp computed).2

/-- The leaf of a duty, from its slot or its target epoch. -/
private theorem XmssDuty.leafIndex_toNat {duty : XmssDuty} {leaf : UInt64}
    (computed : duty.leafIndex = .ok leaf) :
    match duty with
    | .block slot => leaf.toNat = 1610645504 + 8 * slot.toNat
    | .aggregate slot => leaf.toNat = 1610645504 + 8 * slot.toNat + 1
    | .payloadAttestation slot => leaf.toNat = 1610645504 + 8 * slot.toNat + 2
    | .preferences slot => leaf.toNat = 1610645504 + 8 * slot.toNat + 3
    | .attestation epoch => leaf.toNat = 32768 + epoch.toNat := by
  obtain ⟨reserved, -, -, perSlot, proposer, aggregator, ptc, preferences, start, -⟩ :=
    leaf_constants
  cases duty with
  | block slot =>
    have value := computeXmssLeafIndex_toNat computed
    rw [start, perSlot, proposer] at value
    omega
  | aggregate slot =>
    have value := computeXmssLeafIndex_toNat computed
    rw [start, perSlot, aggregator] at value
    omega
  | payloadAttestation slot =>
    have value := computeXmssLeafIndex_toNat computed
    rw [start, perSlot, ptc] at value
    omega
  | preferences slot =>
    have value := computeXmssLeafIndex_toNat computed
    rw [start, perSlot, preferences] at value
    omega
  | attestation epoch =>
    have value := computeXmssAttestationLeafIndex_toNat computed
    rw [reserved] at value
    exact value

/-- A duty in range has a leaf, after the reserved leaves and inside the tree. -/
theorem XmssDuty.exists_leafIndex_of_inRange {duty : XmssDuty} (inRange : duty.InRange) :
    ∃ leaf, duty.leafIndex = .ok leaf ∧ XMSS_RESERVED_LEAVES.toNat ≤ leaf.toNat ∧
      leaf.toNat < LeanXmss.lifetime := by
  obtain ⟨reserved, attestations, -, perSlot, proposer, aggregator, ptc, preferences, start,
    leaves⟩ := leaf_constants
  -- A slot duty in range has a leaf below `2^64`, so its computation succeeds.
  have slotLeaf : ∀ slot offset : UInt64, offset.toNat < 8 →
      xmssSlotLeavesStart + XMSS_LEAVES_PER_SLOT.toNat * (slot.toNat + 1) ≤ LeanXmss.lifetime →
      ∃ leaf, computeXmssLeafIndex slot offset = .ok leaf ∧
        XMSS_RESERVED_LEAVES.toNat ≤ leaf.toNat ∧ leaf.toNat < LeanXmss.lifetime := by
    intro slot offset small fits
    rw [start, perSlot, leaves] at fits
    obtain ⟨leaf, computed⟩ := computeXmssLeafIndex_ok_of_lt (slot := slot) (offset := offset)
      (by rw [start, perSlot]; omega)
    have value := computeXmssLeafIndex_toNat computed
    rw [start, perSlot] at value
    exact ⟨leaf, computed, by omega, by omega⟩
  cases duty with
  | block slot => exact slotLeaf slot _ (by rw [proposer]; omega) inRange
  | aggregate slot => exact slotLeaf slot _ (by rw [aggregator]; omega) inRange
  | payloadAttestation slot => exact slotLeaf slot _ (by rw [ptc]; omega) inRange
  | preferences slot => exact slotLeaf slot _ (by rw [preferences]; omega) inRange
  | attestation epoch =>
    have below : epoch.toNat < 536870912 := attestations ▸ inRange
    have computed := addChecked_of_lt (a := XMSS_RESERVED_LEAVES) (b := epoch)
      (by rw [reserved]; omega)
    have value := computeXmssAttestationLeafIndex_toNat computed
    exact ⟨_, computed, by omega, by rw [leaves, value, reserved]; omega⟩

/-- Distinct duties sign at distinct leaves, when each attestation leaf stays in its range.

So an honest validator that signs once for each duty never signs twice at one leaf.

Two messages of one duty share its leaf, which the validator signs at most once. -/
theorem XmssDuty.eq_of_leafIndex_eq {duty other : XmssDuty} {leaf : UInt64}
    (computed : duty.leafIndex = .ok leaf) (otherComputed : other.leafIndex = .ok leaf)
    (disjoint : duty.Disjoint) (otherDisjoint : other.Disjoint) : duty = other := by
  have value := XmssDuty.leafIndex_toNat computed
  have otherValue := XmssDuty.leafIndex_toNat otherComputed
  obtain ⟨-, attestations, -⟩ := leaf_constants
  -- Slot leaves differ by slot and offset, and the leaves of attestations lie before them.
  cases duty <;> cases other <;>
    simp only [XmssDuty.Disjoint, attestations] at disjoint otherDisjoint
    <;> simp only [XmssDuty.block.injEq, XmssDuty.aggregate.injEq,
      XmssDuty.payloadAttestation.injEq, XmssDuty.preferences.injEq,
      XmssDuty.attestation.injEq, reduceCtorEq] <;> first
    | (rw [← UInt64.toNat_inj]; omega)
    | omega

/-- Distinct duties sign at distinct leaves, stated with the leaves.

Each attestation leaf must stay in its range. -/
theorem XmssDuty.leafIndex_ne {duty other : XmssDuty} {leaf otherLeaf : UInt64}
    (distinct : duty ≠ other) (computed : duty.leafIndex = .ok leaf)
    (otherComputed : other.leafIndex = .ok otherLeaf) (disjoint : duty.Disjoint)
    (otherDisjoint : other.Disjoint) : leaf ≠ otherLeaf := fun same =>
  distinct (XmssDuty.eq_of_leafIndex_eq computed (same ▸ otherComputed) disjoint otherDisjoint)

/-- The leaf of a duty is neither a reserved leaf nor a leaf of bids.

Each attestation leaf must stay in its range. -/
theorem XmssDuty.leafIndex_not_reserved_not_bid {duty : XmssDuty} {leaf : UInt64}
    (computed : duty.leafIndex = .ok leaf) (disjoint : duty.Disjoint) :
    XMSS_RESERVED_LEAVES.toNat ≤ leaf.toNat ∧
      (leaf.toNat < XMSS_RESERVED_LEAVES.toNat + XMSS_ATTESTATION_LEAVES.toNat ∨
        xmssSlotLeavesStart ≤ leaf.toNat) := by
  have value := XmssDuty.leafIndex_toNat computed
  obtain ⟨reserved, attestations, -, -, -, -, -, -, start, -⟩ := leaf_constants
  rw [reserved, attestations, start]
  cases duty <;> simp only [XmssDuty.Disjoint, attestations] at disjoint value <;> omega

/-! ## The duties sign at their leaves -/

/-- From PQ a block signature signs the root of the block at the leaf of blocks for its slot.

The root is under the proposer domain at the epoch of the slot. -/
theorem getBlockXmssSignature_signsAt {state : BeaconState preset fork} {prover : XMSSProver}
    {block : BeaconBlock preset fork} {key : Bytes32} {signature : XMSSSignature}
    (signed : getBlockXmssSignature config state prover block key = .ok signature) :
    ∃ domain root leaf, getDomain config state DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
      computeSigningRoot block domain = .ok root ∧
      (XmssDuty.block block.slot).leafIndex = .ok leaf ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ an aggregate and proof signature signs its root at the leaf of aggregates of the slot.

The root is under the aggregate and proof domain at the epoch of the slot of the aggregate. -/
theorem getAggregateAndProofXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : AggregateAndProof preset fork} {key : Bytes32}
    {signature : XMSSSignature}
    (signed : getAggregateAndProofXmssSignature config state prover message key = .ok signature) :
    ∃ domain root leaf, getDomain config state DOMAIN_AGGREGATE_AND_PROOF
        (some (computeEpochAtSlot preset message.aggregate.data.slot)) = .ok domain ∧
      computeSigningRoot message domain = .ok root ∧
      (XmssDuty.aggregate message.aggregate.data.slot).leafIndex = .ok leaf ∧
      signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ a payload attestation signature signs the root of its data at the leaf of its slot.

The root is under the PTC attester domain at the epoch of the slot. -/
theorem getPayloadAttestationMessageXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : PayloadAttestationMessage fork} {key : Bytes32}
    {signature : XMSSSignature}
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key =
      .ok signature) :
    ∃ domain root leaf, getDomain config state DOMAIN_PTC_ATTESTER
        (some (computeEpochAtSlot preset message.data.slot)) = .ok domain ∧
      computeSigningRoot message.data domain = .ok root ∧
      (XmssDuty.payloadAttestation message.data.slot).leafIndex = .ok leaf ∧
      signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ a signature of preferences signs their root at the leaf of preferences of the slot.

The root is under the preferences domain, at the fork version of the proposal epoch. -/
theorem getProposerPreferencesXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {preferences : ProposerPreferences} {key : Bytes32}
    {signature : XMSSSignature}
    (signed : getProposerPreferencesXmssSignature config state prover preferences key =
      .ok signature) :
    ∃ root leaf, proposerPreferencesSigningRoot config state preferences = .ok root ∧
      (XmssDuty.preferences preferences.proposalSlot).leafIndex = .ok leaf ∧
      signature = prover.sign key leaf root := by
  unfold getProposerPreferencesXmssSignature at signed
  obtain ⟨root, rooted, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨leaf, leafOk, signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at rooted leafOk
  simp only [pure, Except.pure, Except.ok.injEq] at signed
  exact ⟨root, leaf, rooted, leafOk, signed.symm⟩

/-- From PQ an attestation signature signs the root of its data at the leaf of its target epoch.

The root is under the attester domain at the target epoch. -/
theorem getAttestationXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {key : Bytes32} {signature : XMSSSignature}
    (signed : getAttestationXmssSignature config state prover data key = .ok signature) :
    ∃ domain root leaf, getDomain config state DOMAIN_BEACON_ATTESTER
        (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      (XmssDuty.attestation data.target.epoch).leafIndex = .ok leaf ∧
      signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

end EthLib.Consensus
