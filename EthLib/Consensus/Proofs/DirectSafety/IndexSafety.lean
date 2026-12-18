module

public import EthLib.Consensus.Proofs.DirectSafety.Indices
public import EthLib.Consensus.Proofs.DirectSafety.SignedSafety

/-!
# Accountable safety counted by index

The headline bounds of direct accountable safety.

Validators are named by their index in the registry of the shared prefix.

They are weighed by their own effective balance.

Each follows from a bound keyed by BLS key.

A key of the prefix names one index there, unless two keys derive one legacy key at PQ.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The unslashed active indices of `x` whose key at `x` signed two roots of conflicting objects.

The two roots are different.

They are the indices whose key at `x` is among the signers of conflicting objects. -/
noncomputable def signedConflictIndices (config : Config) (genesisRoot : Root)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes40 → Prop)
    (x : ForkedBeaconState preset) : Finset ValidatorIndex := by
  classical
  exact (unslashedIndices x.state).filter fun i =>
    SignedConflict config genesisRoot x signed xmssSigned (keyAt x.state i.toNat)

/-- With distinct keys, the signers of conflicting objects are the keys of their indices. -/
theorem signedConflictKeys_eq_image {x : ForkedBeaconState preset} {genesisRoot : Root}
    {signed : BLSPubkey → ByteArray → Prop} {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    (unique : PubkeysDistinct x.state) :
    signedConflictKeys config genesisRoot signed xmssSigned x =
      (signedConflictIndices config genesisRoot signed xmssSigned x).image
        fun i => keyAt x.state i.toNat := by
  classical
  unfold signedConflictKeys signedConflictIndices
  rw [unslashedKeys_eq_image unique, Finset.filter_image]

/-- With distinct keys, the signers of conflicting objects weigh what their indices weigh. -/
theorem stake_signedConflictKeys {x : ForkedBeaconState preset} {genesisRoot : Root}
    {signed : BLSPubkey → ByteArray → Prop} {xmssSigned : XMSSPubkey → Bytes40 → Prop}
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

The unslashed active stake at `x` is at most the sum of two terms.

The first is three times the stake of the accountable indices.

The second is twice the larger drift of the two tails.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides at 40 bytes.

The hypotheses are those of the form keyed by BLS key.

When both runs end before PQ, that last alternative cannot hold. -/
theorem accountable_safety_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state) (accountableIndices shared left right) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr keys)
  have unique := shared.pubkeysDistinct_of_keys genesis keys
  -- Only votes from the left finalized epoch count, and each is a vote by the index of its key.
  have le := stake_accountableFrom_le_accountableIndices shared left right parameters genesis
    (PqInSharedPrefix.pqUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.pqUncrossed fun late => upgraded (.inr late)) keys
    (conflict_starts shared left right _ _ ordered conflict)
  rw [← stake_unslashedKeys unique]
  rcases accountable_safety_from shared left right parameters genesis upgraded enoughA enoughB
    ordered conflict with bound | hashes | collision
  · exact .inl (by omega)
  · exact .inr (.inl hashes)
  · exact absurd collision keys

/-- Direct accountable safety, counted by index, before PQ.

The unslashed active stake at `x` is at most the sum of two terms.

The first is three times the stake of the accountable indices.

The second is twice the larger drift of the two tails.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

The hypotheses are those of the form keyed by BLS key; both runs end before PQ. -/
theorem accountable_safety_indices_of_lt_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state) (accountableIndices shared left right) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  (accountable_safety_indices shared left right parameters genesis
    (pqInSharedPrefix_of_lt_pq earlyA earlyB) enoughA enoughB ordered conflict).imp_right
    fun result => result.resolve_right (shared.not_legacyKeyCollision_of_lt_pq
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA))

/-- Direct accountable safety in its one-third form, counted by index.

The accountable indices hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides at 40 bytes.

The hypotheses are those of the one-third form keyed by BLS key.

When both runs end before PQ, that last alternative cannot hold. -/
theorem accountable_safety_third_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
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
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      LegacyKeyCollision shared.legacyKeys := by
  -- The epoch of `x` is at or before the earlier finalized epoch, so within the window.
  have startEpoch : (getCurrentEpoch x.state).toNat ≤
      b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have earlier := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  have zeroA := derivedDrift_eq_zero_of_stableKeys _ left startEpoch stableA
  have zeroB := derivedDrift_eq_zero_of_stableKeys _ right startEpoch stableB
  rcases accountable_safety_indices shared left right parameters genesis upgraded enoughA enoughB
    ordered conflict with bound | hashes | keys
  · rw [zeroA, zeroB] at bound
    exact .inl (by simpa using bound)
  · exact .inr (.inl hashes)
  · exact .inr (.inr keys)

/-- Direct accountable safety in its one-third form, counted by index, before PQ.

The accountable indices hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

The hypotheses are those of the one-third form keyed by BLS key; both runs end before PQ.
-/
theorem accountable_safety_third_indices_of_lt_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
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
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  (accountable_safety_third_indices shared left right parameters genesis
    (pqInSharedPrefix_of_lt_pq earlyA earlyB) enoughA enoughB ordered conflict stableA
    stableB).imp_right fun result => result.resolve_right (shared.not_legacyKeyCollision_of_lt_pq
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA))

/-- Direct accountable safety for the signers of conflicting objects, counted by index.

The unslashed active stake at `x` is at most the sum of two terms.

The first is three times the stake of the signing indices.

The second is twice the larger drift of the two tails.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides at 40 bytes.

The hypotheses are those of the signed form keyed by BLS key. -/
theorem accountable_safety_signed_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- From PQ it needs the assumptions on the proof and leanXMSS calls of both runs.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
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
      SigningEvidence (shared.append left) (shared.append right) ∨
      LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr (.inr keys))
  have unique := shared.pubkeysDistinct_of_keys genesis keys
  rw [← stake_unslashedKeys unique, ← stake_signedConflictKeys unique]
  exact accountable_safety_signed shared left right parameters genesis enoughA enoughB ordered
    conflict upgraded aggregate single stark proofs xmssSingle

/-- Direct accountable safety for the signers of conflicting objects, counted by index, before PQ.

The unslashed active stake at `x` is at most the sum of two terms.

The first is three times the stake of the signing indices.

The second is twice the larger drift of the two tails.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

The hypotheses are those of the signed form keyed by BLS key before PQ.

Both runs end before PQ, where its leanXMSS assumptions hold. -/
theorem accountable_safety_signed_indices_of_lt_pq {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the proof, and `g` is a genesis from deposits.
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- Both runs end before PQ.
    (beforeA : a.fork < .pq) (beforeB : b.fork < .pq)
    -- A relation of BLS keys and messages.
    {signed : BLSPubkey → ByteArray → Prop}
    -- Each accepted aggregate BLS check of both runs is signed under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- Each accepted check of one BLS signature of both runs is signed under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- A relation of leanXMSS keys and messages, which no check before PQ reads.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop} :
    -- The unslashed stake at `x` is bounded by the stake that signed conflicts.
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state)
          (signedConflictIndices config g.state.genesisValidatorsRoot signed xmssSigned x) +
        -- It is at most three times that stake plus twice the larger observed drift.
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise the hash objects of the two runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  obtain ⟨stark, proofs, xmssSingle⟩ :=
    xmssSoundOn_of_lt_pq shared left right beforeA beforeB xmssSigned
  exact (accountable_safety_signed_indices shared left right parameters genesis enoughA enoughB
    ordered conflict (pqInSharedPrefix_of_lt_pq beforeA beforeB) aggregate single stark proofs
    xmssSingle).imp_right fun rest => rest.imp_right fun rest => rest.resolve_right
      (shared.not_legacyKeyCollision_of_lt_pq
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) beforeA))

/-- Direct accountable safety for the signers of conflicting objects, one-third form, by index.

The signing indices hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides at 40 bytes.

The hypotheses are those of the signed one-third form keyed by BLS key. -/
theorem accountable_safety_signed_third_indices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- From PQ it needs the assumptions on the proof and leanXMSS calls of both runs.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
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
      SigningEvidence (shared.append left) (shared.append right) ∨
      LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr (.inr keys))
  have unique := shared.pubkeysDistinct_of_keys genesis keys
  rw [← stake_unslashedKeys unique, ← stake_signedConflictKeys unique]
  exact accountable_safety_signed_third shared left right parameters genesis enoughA enoughB
    ordered conflict upgraded aggregate single stark proofs xmssSingle stableA stableB

/-- One-third form of direct accountable safety by index, before PQ.

It is for the signers of conflicting objects.

The signing indices hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

The hypotheses are those of the signed one-third form keyed by BLS key before PQ.

Both runs end before PQ, where its leanXMSS assumptions hold. -/
theorem accountable_safety_signed_third_indices_of_lt_pq {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the proof, and `g` is a genesis from deposits.
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- Both runs end before PQ.
    (beforeA : a.fork < .pq) (beforeB : b.fork < .pq)
    -- A relation of BLS keys and messages.
    {signed : BLSPubkey → ByteArray → Prop}
    -- Each accepted aggregate BLS check of both runs is signed under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- Each accepted check of one BLS signature of both runs is signed under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- A relation of leanXMSS keys and messages, which no check before PQ reads.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- Each state of the left run by one epoch past the later finalized epoch keeps the keys of `x`.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    -- So does each state of the right run by one epoch past the later finalized epoch.
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    -- The unslashed stake at `x` is at most three times the stake that signed conflicts.
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state)
          (signedConflictIndices config g.state.genesisValidatorsRoot signed xmssSigned x) ∨
      -- Otherwise the hash objects of the two runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  obtain ⟨stark, proofs, xmssSingle⟩ :=
    xmssSoundOn_of_lt_pq shared left right beforeA beforeB xmssSigned
  exact (accountable_safety_signed_third_indices shared left right parameters genesis enoughA
    enoughB ordered conflict (pqInSharedPrefix_of_lt_pq beforeA beforeB) aggregate single stark
    proofs xmssSingle stableA stableB).imp_right fun rest => rest.imp_right fun rest =>
      rest.resolve_right (shared.not_legacyKeyCollision_of_lt_pq
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) beforeA))

end EthLib.Consensus.DirectSafety
