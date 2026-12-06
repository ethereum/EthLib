module

public import EthLib.Consensus.Proofs.DirectSafety.Indices
public import EthLib.Consensus.Proofs.DirectSafety.SignedSafety

/-!
# Accountable safety counted by index

The headline bounds of direct accountable safety, with validators named by their index in the
registry of the shared prefix and weighed by their own effective balance.

Each follows from its form keyed by BLS key, since the keys of a run from genesis are distinct.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The unslashed active indices of `x` whose key at `x` signed two different roots of conflicting
objects.

They are the indices whose key at `x` is among the signers of conflicting objects. -/
noncomputable def signedConflictIndices (config : Config) (genesisRoot : Root)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes32 → Prop)
    (x : ForkedBeaconState preset) : Finset ValidatorIndex := by
  classical
  exact (unslashedIndices x.state).filter fun i =>
    SignedConflict config genesisRoot x signed xmssSigned (keyAt x.state i.toNat)

/-- With distinct keys, the signers of conflicting objects are the keys of their indices. -/
theorem signedConflictKeys_eq_image {x : ForkedBeaconState preset} {genesisRoot : Root}
    {signed : BLSPubkey → ByteArray → Prop} {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (unique : PubkeysDistinct x.state) :
    signedConflictKeys config genesisRoot signed xmssSigned x =
      (signedConflictIndices config genesisRoot signed xmssSigned x).image
        fun i => keyAt x.state i.toNat := by
  classical
  unfold signedConflictKeys signedConflictIndices
  rw [unslashedKeys_eq_image unique, Finset.filter_image]

/-- With distinct keys, the signers of conflicting objects weigh what their indices weigh. -/
theorem stake_signedConflictKeys {x : ForkedBeaconState preset} {genesisRoot : Root}
    {signed : BLSPubkey → ByteArray → Prop} {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (unique : PubkeysDistinct x.state) :
    Models.stake (effectiveWeight x.state)
        (signedConflictKeys config genesisRoot signed xmssSigned x) =
      Models.stake (indexWeight x.state)
        (signedConflictIndices config genesisRoot signed xmssSigned x) := by
  classical
  rw [signedConflictKeys_eq_image unique]
  refine stake_image_keyAt unique _ fun i member => ?_
  obtain ⟨-, v, found, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp member).1
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- Direct accountable safety, counted by index.

The unslashed active stake at `x` is at most three times the stake of the accountable indices,
plus twice the larger drift of the two tails.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

The hypotheses are those of the form keyed by BLS key. -/
theorem accountable_safety_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state) (accountableIndices shared left right) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  have unique := shared.pubkeysDistinct genesis
  rw [← stake_unslashedKeys unique, ← stake_accountableKeys shared left right unique]
  exact accountable_safety shared left right parameters genesis enoughA enoughB ordered conflict

/-- Direct accountable safety in its one-third form, counted by index.

The accountable indices hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

The hypotheses are those of the one-third form keyed by BLS key. -/
theorem accountable_safety_third_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state) (accountableIndices shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  have unique := shared.pubkeysDistinct genesis
  rw [← stake_unslashedKeys unique, ← stake_accountableKeys shared left right unique]
  exact accountable_safety_third shared left right parameters genesis enoughA enoughB ordered
    conflict stableA stableB

/-- Direct accountable safety for the signers of conflicting objects, counted by index.

The unslashed active stake at `x` is at most three times the stake of the signing indices, plus
twice the larger drift of the two tails.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

The hypotheses are those of the signed form keyed by BLS key, at every fork. -/
theorem accountable_safety_signed_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state)
          (signedConflictIndices config g.state.genesisValidatorsRoot signed xmssSigned x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  have unique := shared.pubkeysDistinct genesis
  rw [← stake_unslashedKeys unique, ← stake_signedConflictKeys unique]
  exact accountable_safety_signed shared left right parameters genesis enoughA enoughB ordered
    conflict upgraded aggregate single stark proofs xmssSingle

/-- Direct accountable safety for the signers of conflicting objects, one-third form, by index.

The signing indices hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

The hypotheses are those of the signed one-third form keyed by BLS key, at every fork. -/
theorem accountable_safety_signed_third_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned)
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state)
          (signedConflictIndices config g.state.genesisValidatorsRoot signed xmssSigned x) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  have unique := shared.pubkeysDistinct genesis
  rw [← stake_unslashedKeys unique, ← stake_signedConflictKeys unique]
  exact accountable_safety_signed_third shared left right parameters genesis enoughA enoughB
    ordered conflict upgraded aggregate single stark proofs xmssSingle stableA stableB

end EthLib.Consensus.DirectSafety
