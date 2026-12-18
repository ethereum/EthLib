module

public import EthLib.Consensus.Enr
public import EthLib.Consensus.Proofs.ForkDigest
public import EthLib.Networking.Proofs.Enr.Consensus
public import EthLib.Networking.Proofs.Enr.V4

/-!
# Proofs: the consensus entries that a node writes

The digest and the whole `eth2` and `nfd` values stay the same up to the next fork epoch.

At a BPO epoch, the fork does not change, so the next fork version is the current version.

A record built from these entries reads back at the writer's fork and subnet count.

A node never disconnects for a different next fork before the earlier next fork epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Serialization.Ssz
open Networking.Enr
open Networking.Proofs.Enr.Consensus
open Cryptography.Secp256k1

/-! ## The next fork -/

/-- In a sorted list, the first epoch after an epoch comes at or before every other such epoch. -/
private theorem le_of_find? {epochs : List Epoch} (sorted : epochs.Pairwise (· < ·))
    {epoch first : Epoch} (h : epochs.find? (epoch < ·) = some first) {start : Epoch}
    (member : start ∈ epochs) (after : epoch < start) : first ≤ start := by
  obtain ⟨_, before, rest, rfl, skipped⟩ := List.find?_eq_some_iff_append.mp h
  rcases List.mem_append.mp member with early | late
  · -- The epochs before the first one are not after the epoch.
    have := skipped start early
    simp [after] at this
  · rcases List.mem_cons.mp late with rfl | later
    · exact UInt64.le_refl _
    · -- The list is sorted, so an epoch after the first one is larger.
      have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 start later
      exact UInt64.le_of_lt this

/-- No epoch of the list after an epoch comes before the next fork epoch of its `eth2` value. -/
theorem nextForkEpoch_le_of_enrForkId {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch} {e : EnrForkId} (h : enrForkId config genesisValidatorsRoot epoch = .ok e)
    {start : Epoch} (member : start ∈ config.digestEpochs) (after : epoch < start) :
    e.nextForkEpoch ≤ start := by
  unfold enrForkId at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  unfold Config.nextDigestEpoch at h
  cases hf : config.digestEpochs.find? (epoch < ·) with
  | none =>
    -- No epoch of the list is after the epoch, which the start contradicts.
    have := List.find?_eq_none.mp hf start member
    simp [after] at this
  | some first =>
    have hle := le_of_find? Config.digestEpochs_sorted hf member after
    by_cases far : first = FAR_FUTURE_EPOCH
    · simp only [hf, far, Option.filter, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [far] at hle
      exact hle
    · simp only [hf, far, Option.filter, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hle

/-- The digest is the same at every epoch from an epoch up to its next fork epoch. -/
theorem computeForkDigest_of_lt_nextForkEpoch {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch} {e : EnrForkId} (h : enrForkId config genesisValidatorsRoot epoch = .ok e)
    {later : Epoch} (from_ : epoch ≤ later) (before : later < e.nextForkEpoch) :
    computeForkDigest config genesisValidatorsRoot later =
      computeForkDigest config genesisValidatorsRoot epoch := by
  apply computeForkDigest_eq_of_sameSide
  intro start member
  constructor
  · intro early
    -- An epoch of the list after the epoch would be at or after the next fork epoch.
    refine Classical.byContradiction fun late => ?_
    have bound := nextForkEpoch_le_of_enrForkId h member (UInt64.not_le.mp late)
    exact absurd (UInt64.lt_of_lt_of_le before bound) (UInt64.not_lt.mpr early)
  · intro early
    exact UInt64.le_trans early from_

/-- The next digest epoch is the first epoch of the list after the epoch, and comes after it. -/
private theorem nextDigestEpoch_spec {config : Config} {epoch next : Epoch}
    (hnext : config.nextDigestEpoch epoch = some next) :
    config.digestEpochs.find? (epoch < ·) = some next ∧ next ∈ config.digestEpochs ∧
      epoch < next := by
  unfold Config.nextDigestEpoch at hnext
  have found := (Option.filter_eq_some_iff.mp hnext).1
  exact ⟨found, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- The next digest epoch stays the same at every epoch from an epoch up to it. -/
theorem nextDigestEpoch_eq_of_lt {config : Config} {epoch later next : Epoch}
    (hnext : config.nextDigestEpoch epoch = some next)
    (from_ : epoch ≤ later) (before : later < next) :
    config.nextDigestEpoch later = some next := by
  obtain ⟨found, _, _⟩ := nextDigestEpoch_spec hnext
  unfold Config.nextDigestEpoch
  rw [List.find?_congr (p₂ := fun start => decide (epoch < start)) fun start member => ?_]
  · exact hnext
  · simp only [decide_eq_decide]
    refine ⟨UInt64.lt_of_le_of_lt from_, fun after => ?_⟩
    -- Any epoch of the list after the given epoch is at or after the next digest epoch.
    exact UInt64.lt_of_lt_of_le before
      (le_of_find? Config.digestEpochs_sorted found member after)

/-- Another epoch of the list is before the next digest epoch exactly when it is before the epoch.
-/
private theorem le_next_iff {config : Config} {epoch next : Epoch}
    (hnext : config.nextDigestEpoch epoch = some next) {start : Epoch}
    (member : start ∈ config.digestEpochs) (other : start ≠ next) :
    start ≤ next ↔ start ≤ epoch := by
  obtain ⟨found, _, after⟩ := nextDigestEpoch_spec hnext
  constructor
  · intro early
    -- An epoch of the list after the epoch is at or after the next one, so it is the next one.
    refine Classical.byContradiction fun late => other ?_
    exact UInt64.le_antisymm early
      (le_of_find? Config.digestEpochs_sorted found member (UInt64.not_le.mp late))
  · intro early
    exact UInt64.le_of_lt (UInt64.lt_of_le_of_lt early after)

/-- When the next digest epoch is the first epoch of no consensus fork, the fork stays the same.

Such an epoch is a BPO epoch: the first epoch of a blob schedule entry. -/
theorem consensusForkAtEpoch_nextDigestEpoch {config : Config} {epoch next : Epoch}
    (hnext : config.nextDigestEpoch epoch = some next)
    (notFork : next ∉ [config.ALTAIR_FORK_EPOCH, config.BELLATRIX_FORK_EPOCH,
      config.CAPELLA_FORK_EPOCH, config.DENEB_FORK_EPOCH, config.ELECTRA_FORK_EPOCH,
      config.FULU_FORK_EPOCH, config.GLOAS_FORK_EPOCH, config.HEZE_FORK_EPOCH,
      config.PQ_FORK_EPOCH]) :
    config.consensusForkAtEpoch next = config.consensusForkAtEpoch epoch := by
  obtain ⟨altair, bellatrix, capella, deneb, electra, fulu, gloas, heze, pq⟩ :=
    Config.forkEpochs_mem_digestEpochs (config := config)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at notFork
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := notFork
  -- Each fork epoch is on the same side of both epochs, so the fork reads the same.
  simp only [Config.consensusForkAtEpoch, le_next_iff hnext altair (Ne.symm n1),
    le_next_iff hnext bellatrix (Ne.symm n2), le_next_iff hnext capella (Ne.symm n3),
    le_next_iff hnext deneb (Ne.symm n4), le_next_iff hnext electra (Ne.symm n5),
    le_next_iff hnext fulu (Ne.symm n6), le_next_iff hnext gloas (Ne.symm n7),
    le_next_iff hnext heze (Ne.symm n8), le_next_iff hnext pq (Ne.symm n9)]

/-- The next fork epoch of an `eth2` value is the next digest epoch, when one is planned. -/
theorem nextForkEpoch_of_nextDigestEpoch {config : Config} {genesisValidatorsRoot : Root}
    {epoch next : Epoch} {e : EnrForkId} (h : enrForkId config genesisValidatorsRoot epoch = .ok e)
    (hnext : config.nextDigestEpoch epoch = some next) : e.nextForkEpoch = next := by
  unfold enrForkId at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  simp only [hnext, pure, Except.pure, Except.ok.injEq] at h
  subst h
  rfl

/-- At a BPO epoch, the next fork version of an `eth2` value is the current version.

A BPO epoch is a next digest epoch that is the first epoch of no consensus fork. -/
theorem nextForkVersion_of_nextDigestEpoch {config : Config} {genesisValidatorsRoot : Root}
    {epoch next : Epoch} {e : EnrForkId} (h : enrForkId config genesisValidatorsRoot epoch = .ok e)
    (hnext : config.nextDigestEpoch epoch = some next)
    (notFork : next ∉ [config.ALTAIR_FORK_EPOCH, config.BELLATRIX_FORK_EPOCH,
      config.CAPELLA_FORK_EPOCH, config.DENEB_FORK_EPOCH, config.ELECTRA_FORK_EPOCH,
      config.FULU_FORK_EPOCH, config.GLOAS_FORK_EPOCH, config.HEZE_FORK_EPOCH,
      config.PQ_FORK_EPOCH]) :
    e.nextForkVersion = config.computeForkVersion epoch := by
  unfold enrForkId at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  simp only [hnext, pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- The version reads only the fork, which is the same at both epochs.
  simp only [Config.computeForkVersion, consensusForkAtEpoch_nextDigestEpoch hnext notFork]

/-! ## Stability before the next fork -/

/-- The `eth2` value stays the same from an epoch up to its next digest epoch. -/
theorem enrForkId_eq_of_lt_nextDigestEpoch {config : Config} {genesisValidatorsRoot : Root}
    {epoch later next : Epoch} (hnext : config.nextDigestEpoch epoch = some next)
    (from_ : epoch ≤ later) (before : later < next) :
    enrForkId config genesisValidatorsRoot later =
      enrForkId config genesisValidatorsRoot epoch := by
  obtain ⟨digest, digested⟩ := computeForkDigest_total config genesisValidatorsRoot epoch
  have identified : enrForkId config genesisValidatorsRoot epoch =
      .ok ⟨digest, config.computeForkVersion next, next⟩ := by
    simp [enrForkId, digested, hnext, bind, Except.bind, pure, Except.pure]
  have sameDigest := computeForkDigest_of_lt_nextForkEpoch identified from_ before
  unfold enrForkId
  rw [sameDigest, nextDigestEpoch_eq_of_lt hnext from_ before, hnext]

/-- The `nfd` value stays the same from an epoch up to its next digest epoch. -/
theorem nextForkDigest_eq_of_lt_nextDigestEpoch {config : Config} {genesisValidatorsRoot : Root}
    {epoch later next : Epoch} (hnext : config.nextDigestEpoch epoch = some next)
    (from_ : epoch ≤ later) (before : later < next) :
    nextForkDigest config genesisValidatorsRoot later =
      nextForkDigest config genesisValidatorsRoot epoch := by
  simp only [nextForkDigest, nextDigestEpoch_eq_of_lt hnext from_ before, hnext]

/-- With no fork planned, no epoch of the list is after an epoch and at most a later epoch.

The later epoch comes before the far future epoch. -/
private theorem sameSide_of_nextDigestEpoch_eq_none {config : Config} {epoch later : Epoch}
    (hnone : config.nextDigestEpoch epoch = none) (from_ : epoch ≤ later)
    (before : later < FAR_FUTURE_EPOCH) :
    ∀ start ∈ config.digestEpochs, start ≤ later ↔ start ≤ epoch := by
  intro start member
  refine ⟨fun early => Classical.byContradiction fun late => ?_,
    fun early => UInt64.le_trans early from_⟩
  have after := UInt64.not_le.mp late
  unfold Config.nextDigestEpoch at hnone
  cases hf : config.digestEpochs.find? (epoch < ·) with
  | none =>
    -- The start is an epoch of the list after the epoch, so the search finds one.
    have := List.find?_eq_none.mp hf start member
    simp [after] at this
  | some first =>
    -- The filter drops only the far future epoch, which comes after the later epoch.
    have far : first = FAR_FUTURE_EPOCH := by
      simpa [hf, Option.filter] using hnone
    have hle := le_of_find? Config.digestEpochs_sorted hf member after
    rw [far] at hle
    exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le before (UInt64.le_trans hle early))

/-- At the far future epoch, the last epoch, no fork is planned. -/
private theorem nextDigestEpoch_farFuture (config : Config) :
    config.nextDigestEpoch FAR_FUTURE_EPOCH = none := by
  unfold Config.nextDigestEpoch
  rw [List.find?_eq_none.mpr fun start _ => ?_]
  · rfl
  · have := start.toNat_lt
    have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    omega

/-- With no fork planned, none is planned at any later epoch either. -/
theorem nextDigestEpoch_eq_none_of_le {config : Config} {epoch later : Epoch}
    (hnone : config.nextDigestEpoch epoch = none) (from_ : epoch ≤ later) :
    config.nextDigestEpoch later = none := by
  by_cases far : later = FAR_FUTURE_EPOCH
  · rw [far]
    exact nextDigestEpoch_farFuture config
  have before : later < FAR_FUTURE_EPOCH := by
    have := later.toNat_lt
    have := UInt64.toNat_inj.not.mpr far
    have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    rw [UInt64.lt_iff_toNat_lt]
    omega
  have sameSide := sameSide_of_nextDigestEpoch_eq_none hnone from_ before
  unfold Config.nextDigestEpoch at hnone ⊢
  rw [List.find?_congr (p₂ := fun start => decide (epoch < start)) fun start member => ?_]
  · exact hnone
  · simp only [decide_eq_decide]
    refine ⟨UInt64.lt_of_le_of_lt from_, fun after => UInt64.not_le.mp fun early => ?_⟩
    -- An epoch of the list at or before the later epoch is at or before the epoch.
    exact UInt64.not_le.mpr after ((sameSide start member).mp early)

/-- With no fork planned, the `eth2` value stays the same up to the far future epoch.

At the far future epoch itself, a fork left there starts, so the value can change. -/
theorem enrForkId_eq_of_nextDigestEpoch_eq_none {config : Config} {genesisValidatorsRoot : Root}
    {epoch later : Epoch} (hnone : config.nextDigestEpoch epoch = none)
    (from_ : epoch ≤ later) (before : later < FAR_FUTURE_EPOCH) :
    enrForkId config genesisValidatorsRoot later =
      enrForkId config genesisValidatorsRoot epoch := by
  have sameSide := sameSide_of_nextDigestEpoch_eq_none hnone from_ before
  unfold enrForkId
  -- The digest and the version read only the side of each epoch of the list.
  rw [computeForkDigest_eq_of_sameSide sameSide, nextDigestEpoch_eq_none_of_le hnone from_, hnone]
  simp only [Config.computeForkVersion, Config.consensusForkAtEpoch_eq_of_sameSide sameSide]

/-- With no fork planned, the `nfd` value stays the same at every later epoch. -/
theorem nextForkDigest_eq_of_nextDigestEpoch_eq_none {config : Config}
    {genesisValidatorsRoot : Root} {epoch later : Epoch}
    (hnone : config.nextDigestEpoch epoch = none) (from_ : epoch ≤ later) :
    nextForkDigest config genesisValidatorsRoot later =
      nextForkDigest config genesisValidatorsRoot epoch := by
  simp only [nextForkDigest, nextDigestEpoch_eq_none_of_le hnone from_, hnone]

/-! ## Reading back the written entries -/

/-- A record built from a node's consensus pairs reads back at the node's fork and subnet count.

The sync committee subnets read back from Altair until PQ.

The custody group count and `nfd` read back from Fulu. -/
theorem readConsensusEntries_consensusPairs {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch}
    -- The SSZ laws of a bit vector assume at least one bit, so at least one attestation subnet.
    [NeZero (config.attestationSubnetCount (config.consensusForkAtEpoch epoch)).toNat]
    {attnets : Attnets (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))}
    {syncnets : Syncnets} {cgc : UInt64}
    {pairs : List (ByteArray × Serialization.Rlp.Item)} {eth2 : EnrForkId} {nfd : ForkDigest}
    {sk : Fn} {seq : UInt64} {r : Enr}
    -- The node's consensus entries at the epoch are the pairs `pairs`.
    (hp : consensusPairs config genesisValidatorsRoot epoch attnets syncnets cgc = .ok pairs)
    -- The node's `eth2` value at the epoch is `eth2`.
    (heth2 : enrForkId config genesisValidatorsRoot epoch = .ok eth2)
    -- The node's `nfd` value at the epoch is `nfd`.
    (hnfd : nextForkDigest config genesisValidatorsRoot epoch = .ok nfd)
    -- The record `r` is signed with the key `sk`, at sequence number `seq`, over those pairs.
    (hr : makeRecordV4 sk seq pairs = .ok r) :
    -- Read at the fork of the epoch, `r` gives back `eth2` and the attestation subnets.
    readConsensusEntries (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))
        (config.consensusForkAtEpoch epoch) r =
      .ok
        { eth2
          attnets := some attnets
          -- From Altair, the sync committee subnets read back too.
          syncnets := if .altair ≤ config.consensusForkAtEpoch epoch ∧
            config.consensusForkAtEpoch epoch < .pq then some syncnets else none
          -- From Fulu, the custody group count reads back.
          cgc := if .fusaka ≤ config.consensusForkAtEpoch epoch then some cgc else none
          -- From Fulu, `nfd` reads back.
          nfd := if .fusaka ≤ config.consensusForkAtEpoch epoch then some nfd else none } := by
  simp only [consensusPairs, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hp
  obtain ⟨eth2', h1, eth2Bytes, heb, attB, hab, synB, hsb, nfd', h2, hpairs⟩ := hp
  rw [heth2, Except.ok.injEq] at h1
  rw [hnfd, Except.ok.injEq] at h2
  subst h1 h2 hpairs
  -- The builder's own keys are other keys, so each consensus key reads from the pairs.
  have look (k : ConsensusKey) := get_of_makeRecordV4 (key := k.name.toUTF8) hr
    (by cases k <;> decide) (by cases k <;> decide)
  -- From Fulu on, the node writes the Fulu entries.
  have fulu (hf : Fork.fusaka ≤ config.consensusForkAtEpoch epoch) :
      writesFuluEntries config epoch :=
    by simp [writesFuluEntries, hf]
  -- The sync committee subnets have four bits, so their bitvector reads back.
  have : NeZero Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT := ⟨by decide⟩
  apply readConsensusEntries_eq_ok_iff.mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Each key appears once among the pairs, which a comparison of byte literals shows.
  · have l := look .eth2
    cases hw : writesFuluEntries config epoch <;>
      by_cases ha : Fork.altair ≤ config.consensusForkAtEpoch epoch ∧
          config.consensusForkAtEpoch epoch < Fork.pq <;>
      simp +decide [hw, ha] at l <;>
      exact readSsz_eq_ok_some_iff.mpr ⟨_, l, heb⟩
  · have l := look .attnets
    cases hw : writesFuluEntries config epoch <;>
      by_cases ha : Fork.altair ≤ config.consensusForkAtEpoch epoch ∧
          config.consensusForkAtEpoch epoch < Fork.pq <;>
      simp +decide [hw, ha] at l <;>
      exact readSsz_eq_ok_some_iff.mpr ⟨_, l, hab⟩
  -- The sync committee subnets are read and written from Altair until PQ.
  · by_cases ha : Fork.altair ≤ config.consensusForkAtEpoch epoch ∧
        config.consensusForkAtEpoch epoch < Fork.pq
    · have l := look .syncnets
      have present : ConsensusKey.syncnets.existsAt (config.consensusForkAtEpoch epoch) = true := by
        simp [ConsensusKey.existsAt, ConsensusKey.since, ConsensusKey.removedAt?, ha.1, ha.2]
      cases hw : writesFuluEntries config epoch <;>
        simp +decide [hw, ha] at l <;>
        simp only [readAt, present, ha, and_self, ↓reduceIte] <;>
        exact readSsz_eq_ok_some_iff.mpr ⟨_, l, hsb⟩
    · have absent : ConsensusKey.syncnets.existsAt (config.consensusForkAtEpoch epoch) = false := by
        by_cases started : Fork.altair ≤ config.consensusForkAtEpoch epoch
        · have late : ¬ config.consensusForkAtEpoch epoch < Fork.pq := fun lt => ha ⟨started, lt⟩
          simp [ConsensusKey.existsAt, ConsensusKey.removedAt?, late]
        · simp [ConsensusKey.existsAt, ConsensusKey.since, started]
      simp [readAt, absent, ha, pure, Except.pure]
  -- The custody group count and the next fork digest are read and written from Fulu.
  · by_cases hf : Fork.fusaka ≤ config.consensusForkAtEpoch epoch
    · have l := look .cgc
      by_cases ha : Fork.altair ≤ config.consensusForkAtEpoch epoch ∧
          config.consensusForkAtEpoch epoch < Fork.pq <;>
        simp +decide [fulu hf, ha] at l <;>
        simp only [hf, ↓reduceIte] <;>
        exact readRequiredAt_eq_ok_some_iff.mpr
          ⟨by simpa [ConsensusKey.since] using hf, readCgc_eq_ok_some_iff.mpr l⟩
    · simp [readRequiredAt, ConsensusKey.since, hf, pure, Except.pure]
  · by_cases hf : Fork.fusaka ≤ config.consensusForkAtEpoch epoch
    · have l := look .nfd
      by_cases ha : Fork.altair ≤ config.consensusForkAtEpoch epoch ∧
          config.consensusForkAtEpoch epoch < Fork.pq <;>
        simp +decide [fulu hf, ha] at l <;>
        simp only [hf, ↓reduceIte] <;>
        exact readRequiredAt_eq_ok_some_iff.mpr
          ⟨by simpa [ConsensusKey.since] using hf, readSsz_digest_eq_ok_some_iff.mpr l⟩
    · simp [readRequiredAt, ConsensusKey.since, hf, pure, Except.pure]

/-- Once Fulu has an epoch, a record built from the consensus pairs holds `cgc` and `nfd`. -/
private theorem lookup_fulu_of_consensusPairs {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch}
    {attnets : Attnets (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))}
    {syncnets : Syncnets}
    {cgc : UInt64} {pairs : List (ByteArray × Serialization.Rlp.Item)} {nfd : ForkDigest}
    {sk : Fn} {seq : UInt64} {r : Enr}
    -- The consensus entries at `epoch`, with the subnets and the custody group count, are `pairs`.
    (hp : consensusPairs config genesisValidatorsRoot epoch attnets syncnets cgc = .ok pairs)
    -- The digest of the next fork at `epoch` is `nfd`.
    (hnfd : nextForkDigest config genesisValidatorsRoot epoch = .ok nfd)
    -- The signed v4 record of `sk` with sequence number `seq` and these pairs is `r`.
    (hr : makeRecordV4 sk seq pairs = .ok r)
    -- Fulu has an epoch, maybe after `epoch`, and a node writes these entries once it has one.
    (scheduled : config.FULU_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) :
    -- The record holds the custody group count `cgc` under the key `cgc`.
    lookup r .cgc = some (.scalar cgc.toNat) ∧ lookup r .nfd = some (.bytes ⟨nfd.toArray⟩) := by
  simp only [consensusPairs, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hp
  obtain ⟨_, _, _, _, _, _, _, _, nfd', h2, hpairs⟩ := hp
  rw [hnfd, Except.ok.injEq] at h2
  subst h2 hpairs
  have hw : writesFuluEntries config epoch = true := by simp [writesFuluEntries, scheduled]
  have lCgc := get_of_makeRecordV4 (key := ConsensusKey.cgc.name.toUTF8) hr (by decide) (by decide)
  have lNfd := get_of_makeRecordV4 (key := ConsensusKey.nfd.name.toUTF8) hr (by decide) (by decide)
  -- Each key appears once among the pairs, which a comparison of byte literals shows.
  by_cases ha : Fork.altair ≤ config.consensusForkAtEpoch epoch ∧
      config.consensusForkAtEpoch epoch < Fork.pq <;>
    simp +decide [hw, ha] at lCgc lNfd <;>
    exact ⟨lCgc, lNfd⟩

/-- Once Fulu has an epoch, a record built from the consensus pairs holds the `cgc` written. -/
theorem lookup_cgc_of_consensusPairs {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch}
    {attnets : Attnets (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))}
    {syncnets : Syncnets}
    {cgc : UInt64} {pairs : List (ByteArray × Serialization.Rlp.Item)} {nfd : ForkDigest}
    {sk : Fn} {seq : UInt64} {r : Enr}
    -- The consensus entries at `epoch`, with the subnets and the custody group count, are `pairs`.
    (hp : consensusPairs config genesisValidatorsRoot epoch attnets syncnets cgc = .ok pairs)
    -- The digest of the next fork at `epoch` is `nfd`.
    (hnfd : nextForkDigest config genesisValidatorsRoot epoch = .ok nfd)
    -- The signed v4 record of `sk` with sequence number `seq` and these pairs is `r`.
    (hr : makeRecordV4 sk seq pairs = .ok r)
    -- Fulu has an epoch, maybe after `epoch`, and a node writes these entries once it has one.
    (scheduled : config.FULU_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) :
    -- The record holds the custody group count `cgc` under the key `cgc`.
    lookup r .cgc = some (.scalar cgc.toNat) :=
  (lookup_fulu_of_consensusPairs hp hnfd hr scheduled).1

/-- Once Fulu has an epoch, a record built from the consensus pairs holds the `nfd` written. -/
theorem lookup_nfd_of_consensusPairs {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch}
    {attnets : Attnets (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))}
    {syncnets : Syncnets}
    {cgc : UInt64} {pairs : List (ByteArray × Serialization.Rlp.Item)} {nfd : ForkDigest}
    {sk : Fn} {seq : UInt64} {r : Enr}
    -- The consensus entries at `epoch`, with the subnets and the custody group count, are `pairs`.
    (hp : consensusPairs config genesisValidatorsRoot epoch attnets syncnets cgc = .ok pairs)
    -- The digest of the next fork at `epoch` is `nfd`.
    (hnfd : nextForkDigest config genesisValidatorsRoot epoch = .ok nfd)
    -- The signed v4 record of `sk` with sequence number `seq` and these pairs is `r`.
    (hr : makeRecordV4 sk seq pairs = .ok r)
    -- Fulu has an epoch, maybe after `epoch`, and a node writes these entries once it has one.
    (scheduled : config.FULU_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) :
    -- The record holds the bytes of `nfd` under the key `nfd`.
    lookup r .nfd = some (.bytes ⟨nfd.toArray⟩) :=
  (lookup_fulu_of_consensusPairs hp hnfd hr scheduled).2

/-- From PQ, a record built from the consensus pairs holds no sync committee subnets. -/
theorem lookup_syncnets_of_consensusPairs {config : Config} {genesisValidatorsRoot : Root}
    {epoch : Epoch}
    {attnets : Attnets (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))}
    {syncnets : Syncnets}
    {cgc : UInt64} {pairs : List (ByteArray × Serialization.Rlp.Item)} {sk : Fn} {seq : UInt64}
    {r : Enr}
    (hp : consensusPairs config genesisValidatorsRoot epoch attnets syncnets cgc = .ok pairs)
    (hr : makeRecordV4 sk seq pairs = .ok r) (pq : .pq ≤ config.consensusForkAtEpoch epoch) :
    lookup r .syncnets = none := by
  simp only [consensusPairs, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpairs⟩ := hp
  subst hpairs
  have late : ¬ config.consensusForkAtEpoch epoch < Fork.pq := Nat.not_lt.mpr pq
  have l := get_of_makeRecordV4 (key := ConsensusKey.syncnets.name.toUTF8) hr (by decide)
    (by decide)
  -- No pair has the key: the other keys differ from it, which a comparison of byte literals shows.
  cases hw : writesFuluEntries config epoch <;> simp +decide [hw, late] at l <;> exact l

/-! ## Peers -/

/-- With the same digest, a node never disconnects before the earlier next fork epoch. -/
theorem mayDisconnect_of_lt {localId remoteId : EnrForkId} {localNfd remoteNfd : Option ForkDigest}
    {epoch : Epoch} (same : localId.forkDigest = remoteId.forkDigest)
    (before : epoch < min localId.nextForkEpoch remoteId.nextForkEpoch) :
    mayDisconnect localId remoteId localNfd remoteNfd epoch = false := by
  have : ¬ min localId.nextForkEpoch remoteId.nextForkEpoch ≤ epoch := UInt64.not_le.mpr before
  simp [mayDisconnect, same, this]

/-- With the same digest and other entries, a node may disconnect from the earlier next fork epoch.
-/
theorem mayDisconnect_of_le {localId remoteId : EnrForkId} {localNfd remoteNfd : Option ForkDigest}
    {epoch : Epoch} (differ : ¬ (localId = remoteId ∧ localNfd = remoteNfd))
    (boundary : min localId.nextForkEpoch remoteId.nextForkEpoch ≤ epoch) :
    mayDisconnect localId remoteId localNfd remoteNfd epoch = true := by
  simp only [mayDisconnect, differ, boundary, ite_false, decide_true, ite_self]

/-- A node may disconnect from a peer whose digest differs, at any epoch. -/
theorem mayDisconnect_of_ne {localId remoteId : EnrForkId} {localNfd remoteNfd : Option ForkDigest}
    {epoch : Epoch} (differ : localId.forkDigest ≠ remoteId.forkDigest) :
    mayDisconnect localId remoteId localNfd remoteNfd epoch = true := by
  simp [mayDisconnect, differ]

/-- A node never disconnects from a peer with the same entries. -/
theorem mayDisconnect_self (id : EnrForkId) (nfd : Option ForkDigest) (epoch : Epoch) :
    mayDisconnect id id nfd nfd epoch = false := by
  simp [mayDisconnect]

end EthLib.Consensus
