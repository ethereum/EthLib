module

public import EthLib.Consensus.HonestBuilder
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Cryptography.Proofs.Xmss.Checks
public import EthLib.Cryptography.Proofs.Xmss.Leaves
import EthLib.Consensus.Proofs.Signing

/-!
# Proofs: the leaves of the leanXMSS duties of an honest validator

From PQ a validator signs each message at a leaf of its leanXMSS key, which it chooses.

Each duty function signs the signing root of its object, under its domain, at the leaf given.

A validator that draws the leaves of all its duties from one signer run gives each its own leaf.

Duties of two kinds sign under two domain types, so they sign two roots unless SHA-256 collides.

[EIP-8530][eip-8530] states the risk of a leaf used twice.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#leaf-reuse
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The duties sign at the leaves given -/

/-- From PQ the block signature at a leaf is the signature of the block root there.

The root is under the proposer domain at the epoch of the slot.

The message is that root padded to 40 bytes. -/
theorem getBlockXmssSignature_eq_ok_iff {state : BeaconState preset fork} {prover : XMSSProver}
    {block : BeaconBlock preset fork} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature} :
    getBlockXmssSignature config state prover block key leaf = .ok signature ↔
      ∃ domain root, getDomain config state DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
        computeSigningRoot block domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  xmssSignAtEpoch_eq_ok_iff

/-- From PQ the attestation signature at a leaf is the signature of the root of its data there.

The root is under the attester domain at the target epoch.

The message is that root padded to 40 bytes. -/
theorem getAttestationXmssSignature_eq_ok_iff {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature} :
    getAttestationXmssSignature config state prover data key leaf = .ok signature ↔
      ∃ domain root, getDomain config state DOMAIN_BEACON_ATTESTER
          (some data.target.epoch) = .ok domain ∧
        computeSigningRoot data domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  xmssSignAtEpoch_eq_ok_iff

/-- From PQ the aggregate and proof signature at a leaf is the signature of its root there.

The root is under the aggregate and proof domain at the epoch of the slot of the aggregate.

The message is that root padded to 40 bytes. -/
theorem getAggregateAndProofXmssSignature_eq_ok_iff {state : BeaconState preset fork}
    {prover : XMSSProver} {message : AggregateAndProof preset fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature} :
    getAggregateAndProofXmssSignature config state prover message key leaf = .ok signature ↔
      ∃ domain root, getDomain config state DOMAIN_AGGREGATE_AND_PROOF
          (some (computeEpochAtSlot preset message.aggregate.data.slot)) = .ok domain ∧
        computeSigningRoot message domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  xmssSignAtEpoch_eq_ok_iff

/-- From PQ the payload attestation signature at a leaf is the signature of its data root there.

The root is under the PTC attester domain at the epoch of the slot.

The message is that root padded to 40 bytes. -/
theorem getPayloadAttestationMessageXmssSignature_eq_ok_iff {state : BeaconState preset fork}
    {prover : XMSSProver} {message : PayloadAttestationMessage fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature} :
    getPayloadAttestationMessageXmssSignature config state prover message key leaf =
        .ok signature ↔
      ∃ domain root, getDomain config state DOMAIN_PTC_ATTESTER
          (some (computeEpochAtSlot preset message.data.slot)) = .ok domain ∧
        computeSigningRoot message.data domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  xmssSignAtEpoch_eq_ok_iff

/-- From PQ the signature of preferences at a leaf is the signature of their root there.

The root is under the preferences domain, at the fork version of the proposal epoch.

The message is that root padded to 40 bytes. -/
theorem getProposerPreferencesXmssSignature_eq_ok_iff {state : BeaconState preset fork}
    {prover : XMSSProver} {preferences : ProposerPreferences} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature} :
    getProposerPreferencesXmssSignature config state prover preferences key leaf =
        .ok signature ↔
      ∃ root, proposerPreferencesSigningRoot config state preferences = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) := by
  unfold getProposerPreferencesXmssSignature
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨root, rooted, signed⟩
    exact ⟨root, rooted, signed.symm⟩
  · rintro ⟨root, rooted, rfl⟩
    exact ⟨root, rooted, rfl⟩

/-- From PQ a block signature signs the root of the block at the leaf given.

The message is that root padded to 40 bytes.

The root is under the proposer domain at the epoch of the slot. -/
theorem getBlockXmssSignature_signsAt {state : BeaconState preset fork} {prover : XMSSProver}
    {block : BeaconBlock preset fork} {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature}
    (signed : getBlockXmssSignature config state prover block key leaf = .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
      computeSigningRoot block domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  getBlockXmssSignature_eq_ok_iff.mp signed

/-- From PQ an aggregate and proof signature signs its root at the leaf given.

The message is that root padded to 40 bytes.

The root is under the aggregate and proof domain at the epoch of the slot of the aggregate. -/
theorem getAggregateAndProofXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : AggregateAndProof preset fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature}
    (signed : getAggregateAndProofXmssSignature config state prover message key leaf =
      .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_AGGREGATE_AND_PROOF
        (some (computeEpochAtSlot preset message.aggregate.data.slot)) = .ok domain ∧
      computeSigningRoot message domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  getAggregateAndProofXmssSignature_eq_ok_iff.mp signed

/-- From PQ a payload attestation signature signs the root of its data at the leaf given.

The message is that root padded to 40 bytes.

The root is under the PTC attester domain at the epoch of the slot. -/
theorem getPayloadAttestationMessageXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : PayloadAttestationMessage fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature}
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_PTC_ATTESTER
        (some (computeEpochAtSlot preset message.data.slot)) = .ok domain ∧
      computeSigningRoot message.data domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  getPayloadAttestationMessageXmssSignature_eq_ok_iff.mp signed

/-- From PQ a signature of preferences signs their root at the leaf given.

The message is that root padded to 40 bytes.

The root is under the preferences domain, at the fork version of the proposal epoch. -/
theorem getProposerPreferencesXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {preferences : ProposerPreferences} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature}
    (signed : getProposerPreferencesXmssSignature config state prover preferences key leaf =
      .ok signature) :
    ∃ root, proposerPreferencesSigningRoot config state preferences = .ok root ∧
      signature = prover.sign key leaf (padToMessage root) :=
  getProposerPreferencesXmssSignature_eq_ok_iff.mp signed

/-- From PQ an attestation signature signs the root of its data at the leaf given.

The message is that root padded to 40 bytes.

The root is under the attester domain at the target epoch. -/
theorem getAttestationXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature}
    (signed : getAttestationXmssSignature config state prover data key leaf = .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_BEACON_ATTESTER
        (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
        signature = prover.sign key leaf (padToMessage root) :=
  getAttestationXmssSignature_eq_ok_iff.mp signed

/-! ## One run for every duty -/

/-- A duty for which a validator signs with its leanXMSS key, from PQ.

The theorems below give each duty its own leaf.

A leaf then signs one message only if the validator signs one message per duty, not proved here. -/
inductive XmssDuty where
  /-- A vote for a target epoch. -/
  | attestation (target : Epoch)
  /-- A block at a slot. -/
  | proposal (slot : Slot)
  /-- An aggregate and proof, for an aggregate at a slot. -/
  | aggregate (slot : Slot)
  /-- A payload attestation at a slot, as a member of its PTC. -/
  | payloadAttestation (slot : Slot)
  /-- The preferences of a proposer for a proposal slot. -/
  | preferences (proposalSlot : Slot)
  /-- The envelope of the payload of a block that its proposer builds itself, by the block root. -/
  | envelope (beaconBlockRoot : Root)
  deriving DecidableEq

/-- A signature made for a duty by the signer of that duty, with a key at a leaf.

Each signer signs a message of the duty, for its target epoch or its slot.

For an envelope, it signs a message for the root of its self-built block. -/
def XmssDuty.SignedAt (config : Config) (state : BeaconState preset fork) (prover : XMSSProver)
    (key : Bytes32) (leaf : UInt64) (signature : XMSSSignature) : XmssDuty → Prop
  | .attestation target => ∃ data : AttestationData, data.target.epoch = target ∧
      getAttestationXmssSignature config state prover data key leaf = .ok signature
  | .proposal slot => ∃ block : BeaconBlock preset fork, block.slot = slot ∧
      getBlockXmssSignature config state prover block key leaf = .ok signature
  | .aggregate slot => ∃ message : AggregateAndProof preset fork,
      message.aggregate.data.slot = slot ∧
      getAggregateAndProofXmssSignature config state prover message key leaf = .ok signature
  | .payloadAttestation slot => ∃ message : PayloadAttestationMessage fork,
      message.data.slot = slot ∧
      getPayloadAttestationMessageXmssSignature config state prover message key leaf =
        .ok signature
  | .preferences proposalSlot => ∃ preferences : ProposerPreferences,
      preferences.proposalSlot = proposalSlot ∧
      getProposerPreferencesXmssSignature config state prover preferences key leaf = .ok signature
  | .envelope beaconBlockRoot => ∃ envelope : ExecutionPayloadEnvelope preset fork,
      envelope.beaconBlockRoot = beaconBlockRoot ∧
      envelope.builderIndex = BUILDER_INDEX_SELF_BUILD ∧
      getExecutionPayloadEnvelopeXmssSignature config state prover envelope key leaf =
        .ok signature

/-- The signature of a duty is a signature of some root by the key, at its leaf.

The message is that root padded to 40 bytes. -/
theorem XmssDuty.SignedAt.signs {state : BeaconState preset fork} {prover : XMSSProver}
    {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature} {duty : XmssDuty}
    (signed : duty.SignedAt config state prover key leaf signature) :
    ∃ root, signature = prover.sign key leaf (padToMessage root) := by
  cases duty with
  | attestation =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getAttestationXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | proposal =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getBlockXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | aggregate =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getAggregateAndProofXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | payloadAttestation =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getPayloadAttestationMessageXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | preferences =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨root, -, signs⟩ := getProposerPreferencesXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | envelope =>
    obtain ⟨_, -, -, made⟩ := signed
    unfold getExecutionPayloadEnvelopeXmssSignature at made
    obtain ⟨root, -, made⟩ := bind_ok_iff.mp made
    simp only [pure, Except.pure, Except.ok.injEq] at made
    exact ⟨root, made.symm⟩

/-- A validator that draws the leaves of all its duties from one signer run reuses none.

The duties may be of every kind, from votes and blocks to preferences and envelopes.

The leaves of the duties, in the order of their draws, are among those that one run releases.

The run may crash, restart and persist its counter between the draws.

A leaf then signs one message only if the validator signs one message per duty, not proved here. -/
theorem XmssDuty.leaf_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {duty other : XmssDuty} (listed : duty ∈ duties) (otherListed : other ∈ duties)
    (apart : duty ≠ other) : leafOf duty ≠ leafOf other :=
  run.leaf_ne drawn listed otherListed apart

/-- Two different duties drawn from one signer run are signed by their signers at two leaves.

Each duty has its signature, made by its signer at its leaf, on a state of its own.

This covers only signatures made at one fork.

A leaf then signs one message only if the validator signs one message per duty, not proved here.

The message is that root padded to 40 bytes. -/
theorem XmssDuty.signsAt_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {stateOf : XmssDuty → BeaconState preset fork} {prover : XMSSProver} {key : Bytes32}
    {signatureOf : XmssDuty → XMSSSignature}
    (signed : ∀ duty ∈ duties,
      duty.SignedAt config (stateOf duty) prover key (leafOf duty) (signatureOf duty))
    {duty other : XmssDuty} (listed : duty ∈ duties) (otherListed : other ∈ duties)
    (apart : duty ≠ other) :
    leafOf duty ≠ leafOf other ∧
      (∃ root, signatureOf duty = prover.sign key (leafOf duty) (padToMessage root)) ∧
      ∃ root, signatureOf other = prover.sign key (leafOf other) (padToMessage root) :=
  ⟨XmssDuty.leaf_ne run drawn listed otherListed apart, (signed duty listed).signs,
    (signed other otherListed).signs⟩

/-- The leaf that a signer run draws for a duty is a leaf of the key.

The leaves of the duties, in the order of their draws, are among those that one run releases. -/
theorem XmssDuty.lt_keyLeaves_of_run {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {duty : XmssDuty} (listed : duty ∈ duties) : leafOf duty < XMSS_KEY_LEAVES :=
  run.lt_keyLeaves _ (drawn.subset (List.mem_map_of_mem listed))

/-- From PQ, under a key pair, the checks accept a duty signed at a leaf of the key.

They accept it for the padded root that it signs.

The message is that root padded to 40 bytes. -/
theorem XmssDuty.SignedAt.verify_of_keyPair {state : BeaconState preset fork}
    {prover : XMSSProver} {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature}
    {duty : XmssDuty} (signed : duty.SignedAt config state prover key leaf signature)
    {checks : XMSSChecks} {pubkey : XMSSPubkey} (pair : checks.KeyPairOn prover key pubkey)
    (inKey : leaf < XMSS_KEY_LEAVES) :
    ∃ root, signature = prover.sign key leaf (padToMessage root) ∧
      checks.verify pubkey (padToMessage root) signature = true := by
  obtain ⟨root, signs⟩ := signed.signs
  refine ⟨root, signs, ?_⟩
  -- The key pair accepts what the key signs at a leaf of the key.
  rw [signs]
  exact pair leaf (padToMessage root) inKey

/-- From PQ, a duty whose leaf an honest signer run draws signs at a fresh leaf of its key.

The leaves of the duties, in the order of their draws, are among those that one run releases.

The leaf of the duty is a leaf of the key, and no other duty of the list has it.

Under a key pair, the checks accept the signature of the duty for the padded root that it signs.

A leaf then signs one message only if the validator signs one message per duty, not proved here.

The message is that root padded to 40 bytes. -/
theorem XmssDuty.verify_of_run {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {stateOf : XmssDuty → BeaconState preset fork} {prover : XMSSProver} {key : Bytes32}
    {signatureOf : XmssDuty → XMSSSignature}
    (signed : ∀ duty ∈ duties,
      duty.SignedAt config (stateOf duty) prover key (leafOf duty) (signatureOf duty))
    {checks : XMSSChecks} {pubkey : XMSSPubkey} (pair : checks.KeyPairOn prover key pubkey)
    {duty : XmssDuty} (listed : duty ∈ duties) :
    leafOf duty < XMSS_KEY_LEAVES ∧
      (∀ other ∈ duties, other ≠ duty → leafOf other ≠ leafOf duty) ∧
      ∃ root, signatureOf duty = prover.sign key (leafOf duty) (padToMessage root) ∧
        checks.verify pubkey (padToMessage root) (signatureOf duty) = true :=
  ⟨XmssDuty.lt_keyLeaves_of_run run drawn listed,
    fun _ otherListed apart => XmssDuty.leaf_ne run drawn otherListed listed apart,
    (signed duty listed).verify_of_keyPair pair (XmssDuty.lt_keyLeaves_of_run run drawn listed)⟩

/-! ## Duties drawn in order from a counter -/

/-- The leaf of a duty when a signer draws the leaves of a list of duties in order from a counter.

The duty at place `i` of the list gets the counter plus `i`.

A duty not in the list gets the counter plus the length of the list.

The liveness conditions ask every duty whose leaf they read to be in the list. -/
def XmssDuty.drawnLeaf (counter : XMSSLeafCounter) (duties : List XmssDuty) (duty : XmssDuty) :
    UInt64 :=
  counter.nextLeafIndex + (duties.idxOf duty).toUInt64

/-- A running signer whose counter has room for a list of duties draws their leaves in one run.

The duties are all different, and the key has a leaf left for each from the counter in memory. -/
theorem XmssDuty.exists_run_of_room {signer : XmssSigner} {counter : XMSSLeafCounter}
    (running : signer.memory = some counter) {duties : List XmssDuty} (nodup : duties.Nodup)
    (room : counter.nextLeafIndex.toNat + duties.length ≤ XMSS_KEY_LEAVES.toNat) :
    ∃ last, XmssSignerRun signer (duties.map (XmssDuty.drawnLeaf counter duties)) last := by
  obtain ⟨last, run⟩ := XmssSignerRun.exists_of_room running room
  -- The duty at place `i` gets the counter plus `i`, as the run draws them.
  have same : duties.map (XmssDuty.drawnLeaf counter duties) =
      (List.range duties.length).map fun i => counter.nextLeafIndex + i.toUInt64 := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp [XmssDuty.drawnLeaf, nodup.idxOf_getElem]
  exact ⟨last, same ▸ run⟩

/-- With room in a counter for a list of different duties, each duty gets a leaf of the key. -/
theorem XmssDuty.drawnLeaf_lt_keyLeaves {counter : XMSSLeafCounter} {duties : List XmssDuty}
    (nodup : duties.Nodup)
    (room : counter.nextLeafIndex.toNat + duties.length ≤ XMSS_KEY_LEAVES.toNat)
    {duty : XmssDuty} (listed : duty ∈ duties) :
    XmssDuty.drawnLeaf counter duties duty < XMSS_KEY_LEAVES := by
  -- A signer with that counter in memory draws the leaves in one run.
  obtain ⟨_, run⟩ :=
    XmssDuty.exists_run_of_room (signer := ⟨counter, some counter⟩) rfl nodup room
  exact XmssDuty.lt_keyLeaves_of_run run (.refl _) listed

/-- With room in a counter for a list of different duties, two duties get two leaves. -/
theorem XmssDuty.drawnLeaf_ne {counter : XMSSLeafCounter} {duties : List XmssDuty}
    (nodup : duties.Nodup)
    (room : counter.nextLeafIndex.toNat + duties.length ≤ XMSS_KEY_LEAVES.toNat)
    {duty other : XmssDuty} (listed : duty ∈ duties) (otherListed : other ∈ duties)
    (apart : duty ≠ other) :
    XmssDuty.drawnLeaf counter duties duty ≠ XmssDuty.drawnLeaf counter duties other := by
  -- A signer with that counter in memory draws the leaves in one run.
  obtain ⟨_, run⟩ :=
    XmssDuty.exists_run_of_room (signer := ⟨counter, some counter⟩) rfl nodup room
  exact XmssDuty.leaf_ne run (.refl _) listed otherListed apart

/-- With room in a counter for a list of different duties, a key pair accepts each duty's leaf.

It accepts what the key signs at the leaf of a duty of the list, for every message. -/
theorem XmssDuty.verify_drawnLeaf {counter : XMSSLeafCounter} {duties : List XmssDuty}
    -- The duties of the list are different.
    (nodup : duties.Nodup)
    -- The counter leaves a leaf for each duty of the list.
    (room : counter.nextLeafIndex.toNat + duties.length ≤ XMSS_KEY_LEAVES.toNat)
    -- The duty is in the list, and `checks` and `prover` verify and sign.
    {duty : XmssDuty} (listed : duty ∈ duties) {checks : XMSSChecks} {prover : XMSSProver}
    -- The keys `key` and `pubkey` form a key pair for them.
    {key : Bytes32} {pubkey : XMSSPubkey} (pair : checks.KeyPairOn prover key pubkey)
    -- Any message.
    (message : Bytes40) :
    -- The checks accept the signature of the message at the duty's leaf.
    checks.verify pubkey message
      (prover.sign key (XmssDuty.drawnLeaf counter duties duty) message) = true :=
  pair _ message (XmssDuty.drawnLeaf_lt_keyLeaves nodup room listed)

/-! ## The leanXMSS signing of the validators -/

/-- How the validators sign with leanXMSS from PQ, and how their signatures are proved and merged.

One prover signs, proves the signatures of every committee and merges the proofs of every block.

Each validator has one key and one signer.

The signer starts with a counter in its memory, and draws its leaves for a list of duties.

It draws them in the order of the list, from the counter. -/
structure XmssSigning where
  /-- The algorithms that sign, prove the signatures of a committee, and merge proofs.

  It signs at a leaf with a key, and merges the proofs of the attestations of a block into one. -/
  prover : XMSSProver
  /-- The secret leanXMSS key of each validator. -/
  key : ValidatorIndex → Bytes32
  /-- The counter in the memory of each validator's signer, before its first draw.

  The state holds no counter, so nothing ties it to the signatures made before. -/
  counter : ValidatorIndex → XMSSLeafCounter
  /-- The duties of each validator, in the order in which its signer draws their leaves. -/
  duties : ValidatorIndex → List XmssDuty

/-- A signing with the zero prover and no duties.

A statement that reads no leanXMSS signature, such as one before PQ, may take it.

From PQ no block step is honest for it, since it lists no duty. -/
instance : Inhabited XmssSigning where
  default := ⟨.zero, fun _ => default, fun _ => ⟨0⟩, fun _ => []⟩

/-- The key of each validator, as the duty functions of a fork from PQ read it. -/
def XmssSigning.sinceKey (signing : XmssSigning) {fork : Fork} (index : ValidatorIndex) :
    Since .pq fork Bytes32 :=
  fun _ => signing.key index

/-- The leaf at which a validator signs for a duty. -/
def XmssSigning.leaf (signing : XmssSigning) (index : ValidatorIndex) (duty : XmssDuty) : UInt64 :=
  XmssDuty.drawnLeaf (signing.counter index) (signing.duties index) duty

/-- The leaf of the vote of a validator for an epoch, as its signer draws it from its counter. -/
def drawnAttestationLeaf {fork : Fork} (signing : XmssSigning) (index : ValidatorIndex)
    (epoch : Epoch) : Since .pq fork UInt64 :=
  fun _ => signing.leaf index (.attestation epoch)

/-- The signers of a set of validators have room for their duties.

Each one has a list of different duties.

Its counter plus the number of its duties is at most `XMSS_KEY_LEAVES`. -/
def XmssSigning.Room (signing : XmssSigning) (validators : Finset ValidatorIndex) : Prop :=
  ∀ index ∈ validators, (signing.duties index).Nodup ∧
    (signing.counter index).nextLeafIndex.toNat + (signing.duties index).length ≤
      XMSS_KEY_LEAVES.toNat

/-- With room, the signer of a validator draws the leaves of all its duties in one run.

The run starts from the counter in its memory. -/
theorem XmssSigning.Room.exists_run {signing : XmssSigning} {validators : Finset ValidatorIndex}
    (room : signing.Room validators) {index : ValidatorIndex} (member : index ∈ validators) :
    ∃ last, XmssSignerRun ⟨signing.counter index, some (signing.counter index)⟩
      ((signing.duties index).map (signing.leaf index)) last :=
  XmssDuty.exists_run_of_room rfl (room index member).1 (room index member).2

/-- With room, a validator signs for a duty of its list at a leaf of its key. -/
theorem XmssSigning.Room.leaf_lt_keyLeaves {signing : XmssSigning}
    {validators : Finset ValidatorIndex} (room : signing.Room validators) {index : ValidatorIndex}
    (member : index ∈ validators) {duty : XmssDuty} (listed : duty ∈ signing.duties index) :
    signing.leaf index duty < XMSS_KEY_LEAVES :=
  XmssDuty.drawnLeaf_lt_keyLeaves (room index member).1 (room index member).2 listed

/-- With room, a validator signs for two different duties of its list at two leaves. -/
theorem XmssSigning.Room.leaf_ne {signing : XmssSigning} {validators : Finset ValidatorIndex}
    (room : signing.Room validators) {index : ValidatorIndex} (member : index ∈ validators)
    {duty other : XmssDuty} (listed : duty ∈ signing.duties index)
    (otherListed : other ∈ signing.duties index) (apart : duty ≠ other) :
    signing.leaf index duty ≠ signing.leaf index other :=
  XmssDuty.drawnLeaf_ne (room index member).1 (room index member).2 listed otherListed apart

/-- With room, a key pair accepts what a validator signs for a duty of its list, on any message. -/
theorem XmssSigning.Room.verify {signing : XmssSigning} {validators : Finset ValidatorIndex}
    (room : signing.Room validators) {index : ValidatorIndex} (member : index ∈ validators)
    {duty : XmssDuty} (listed : duty ∈ signing.duties index) {checks : XMSSChecks}
    {pubkey : XMSSPubkey} (pair : checks.KeyPairOn signing.prover (signing.key index) pubkey)
    (message : Bytes40) :
    checks.verify pubkey message
      (signing.prover.sign (signing.key index) (signing.leaf index duty) message) = true :=
  XmssDuty.verify_drawnLeaf (room index member).1 (room index member).2 listed pair message

/-! ## Duties of two kinds sign two roots -/

/-- The domain type under which a duty signs. -/
def XmssDuty.domainType : XmssDuty → DomainType
  | .attestation _ => DOMAIN_BEACON_ATTESTER
  | .proposal _ => DOMAIN_BEACON_PROPOSER
  | .aggregate _ => DOMAIN_AGGREGATE_AND_PROOF
  | .payloadAttestation _ => DOMAIN_PTC_ATTESTER
  | .preferences _ => DOMAIN_PROPOSER_PREFERENCES
  | .envelope _ => DOMAIN_BEACON_BUILDER

/-- Duties of two kinds sign under two domain types. -/
theorem XmssDuty.domainType_ne {duty other : XmssDuty} (apart : duty.ctorIdx ≠ other.ctorIdx) :
    duty.domainType ≠ other.domainType := by
  cases duty <;> cases other <;>
    first | exact absurd rfl apart | (dsimp only [XmssDuty.domainType]; decide)

/-- The domain that a state gives for a domain type is that type, at a fork version. -/
private theorem getDomain_computeDomain {state : BeaconState preset fork}
    {domainType : DomainType} {epoch : Option Epoch} {domain : Domain}
    (computed : getDomain config state domainType epoch = .ok domain) :
    ∃ version,
      computeDomain config domainType version state.genesisValidatorsRoot = .ok domain := by
  unfold getDomain at computed
  rw [mapError_ok_iff] at computed
  exact ⟨_, computed⟩

/-- A signed duty signs the signing root of an object, under a domain of its domain type. -/
private theorem XmssDuty.SignedAt.signingRoot {state : BeaconState preset fork}
    {prover : XMSSProver} {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature}
    {duty : XmssDuty} (signed : duty.SignedAt config state prover key leaf signature) :
    ∃ (α : Type) (_ : SszType α) (object : α) (version : Version) (domain : Domain) (root : Root),
      computeDomain config duty.domainType version state.genesisValidatorsRoot = .ok domain ∧
      computeSigningRoot object domain = .ok root ∧
      signature = prover.sign key leaf (padToMessage root) := by
  cases duty with
  | attestation =>
    obtain ⟨data, -, made⟩ := signed
    obtain ⟨domain, root, dom, sr, signs⟩ := getAttestationXmssSignature_signsAt made
    obtain ⟨version, dom⟩ := getDomain_computeDomain dom
    exact ⟨_, _, data, version, domain, root, dom, sr, signs⟩
  | proposal =>
    obtain ⟨block, -, made⟩ := signed
    obtain ⟨domain, root, dom, sr, signs⟩ := getBlockXmssSignature_signsAt made
    obtain ⟨version, dom⟩ := getDomain_computeDomain dom
    exact ⟨_, _, block, version, domain, root, dom, sr, signs⟩
  | aggregate =>
    obtain ⟨message, -, made⟩ := signed
    obtain ⟨domain, root, dom, sr, signs⟩ := getAggregateAndProofXmssSignature_signsAt made
    obtain ⟨version, dom⟩ := getDomain_computeDomain dom
    exact ⟨_, _, message, version, domain, root, dom, sr, signs⟩
  | payloadAttestation =>
    obtain ⟨message, -, made⟩ := signed
    obtain ⟨domain, root, dom, sr, signs⟩ :=
      getPayloadAttestationMessageXmssSignature_signsAt made
    obtain ⟨version, dom⟩ := getDomain_computeDomain dom
    exact ⟨_, _, message.data, version, domain, root, dom, sr, signs⟩
  | preferences =>
    obtain ⟨preferences, -, made⟩ := signed
    obtain ⟨root, pr, signs⟩ := getProposerPreferencesXmssSignature_signsAt made
    unfold proposerPreferencesSigningRoot at pr
    obtain ⟨domain, dom, sr⟩ := bind_ok_iff.mp pr
    exact ⟨_, _, preferences, _, domain, root, dom, sr, signs⟩
  | envelope =>
    obtain ⟨envelope, -, -, made⟩ := signed
    unfold getExecutionPayloadEnvelopeXmssSignature at made
    obtain ⟨root, br, ret⟩ := bind_ok_iff.mp made
    rw [mapError_ok_iff] at br
    simp only [pure, Except.pure, Except.ok.injEq] at ret
    unfold builderSigningRoot at br
    obtain ⟨domain, dom, sr⟩ := bind_ok_iff.mp br
    unfold liftAccessor at dom
    rw [mapError_ok_iff] at dom
    unfold liftSsz at sr
    rw [mapError_ok_iff] at sr
    obtain ⟨version, dom⟩ := getDomain_computeDomain dom
    exact ⟨_, _, envelope, version, domain, root, dom, sr, ret.symm⟩

/-- Two duties of two kinds, signed with one key, sign two different roots, or SHA-256 collides.

Each root is that of signing data under a domain of the domain type of its duty.

The forks, configurations, states and leaves of the two signatures may differ.

The collision is between messages of the two signing data.

The message is that root padded to 40 bytes. -/
theorem XmssDuty.SignedAt.root_ne_or_collision {otherFork : Base.Fork} {otherConfig : Config}
    {state : BeaconState preset fork} {otherState : BeaconState preset otherFork}
    {prover : XMSSProver} {key : Bytes32} {leaf otherLeaf : UInt64}
    {signature otherSignature : XMSSSignature} {duty other : XmssDuty}
    (signed : duty.SignedAt config state prover key leaf signature)
    (otherSigned : other.SignedAt otherConfig otherState prover key otherLeaf otherSignature)
    (apart : duty.ctorIdx ≠ other.ctorIdx) :
    ∃ (domain otherDomain : Domain) (objectRoot otherObjectRoot root otherRoot : Root),
      -- Each domain is one of the domain type of its duty.
      (∃ version, computeDomain config duty.domainType version state.genesisValidatorsRoot =
        .ok domain) ∧
      (∃ version, computeDomain otherConfig other.domainType version
        otherState.genesisValidatorsRoot = .ok otherDomain) ∧
      -- Each root is that of the signing data of an object root under its domain.
      SszType.hashTreeRoot (SigningData.mk objectRoot domain) = .ok root ∧
      SszType.hashTreeRoot (SigningData.mk otherObjectRoot otherDomain) = .ok otherRoot ∧
      -- Each signature signs its root, padded to 40 bytes, with the key, at its leaf.
      signature = prover.sign key leaf (padToMessage root) ∧
      otherSignature = prover.sign key otherLeaf (padToMessage otherRoot) ∧
      (root ≠ otherRoot ∨ ∃ x ∈ signingDataMessages objectRoot domain,
        ∃ y ∈ signingDataMessages otherObjectRoot otherDomain, MessageCollision x y) := by
  obtain ⟨_, _, object, version, domain, root, dom, sr, signs⟩ := signed.signingRoot
  obtain ⟨_, _, otherObject, otherVersion, otherDomain, otherRoot, otherDom, otherSr,
    otherSigns⟩ := otherSigned.signingRoot
  -- Each signing root is the root of the signing data of the root of its object.
  obtain ⟨objectRoot, objectRooted, rooted⟩ := bind_ok_iff.mp sr
  obtain ⟨otherObjectRoot, otherObjectRooted, otherRooted⟩ := bind_ok_iff.mp otherSr
  refine ⟨domain, otherDomain, objectRoot, otherObjectRoot, root, otherRoot, ⟨version, dom⟩,
    ⟨otherVersion, otherDom⟩, rooted, otherRooted, signs, otherSigns, ?_⟩
  exact computeSigningRoot_ne_or_collision_of_domainType_ne (XmssDuty.domainType_ne apart) dom
    otherDom objectRooted otherObjectRooted sr otherSr

end EthLib.Consensus
