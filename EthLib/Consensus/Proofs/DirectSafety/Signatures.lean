module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Consensus.Proofs.Xmss
import EthLib.Consensus.Proofs.Containers.Misc

/-!
# Signatures of the accountable keys of direct safety

Two runs share a run from genesis to a state `x`, then split into two tails.

Each accountable key signed the signing roots of two conflicting objects.

This holds under three assumptions on the signature checks that blocks of the runs made.

They say that none of those checks accepted a forgery.

The third covers the header checks from PQ, which are leanXMSS checks, with a relation of its own.

From PQ the header evidence names a leanXMSS key, and the BLS key no longer names the validator.

This module does not show that a block of either run could include a slashing of those keys.

With a signature by the key alone on each data, a separate module shows when a state accepts one.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A step of a chain keeps the genesis validators root.

A slot keeps it, each upgrade that the slot reaches keeps it, and a block keeps it. -/
theorem genesisValidatorsRoot_chainStep {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) :
    y.state.genesisValidatorsRoot = x.state.genesisValidatorsRoot := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine processUpgrades_induction_due
      (property := fun forked => forked.state.genesisValidatorsRoot =
        x.state.genesisValidatorsRoot)
      (fun _ holds stepOk => (upgradeFrame_upgradeNext stepOk).genesisValidatorsRoot.trans holds)
      ?_ upgraded
    exact (advanceSlot_kept advancedOk).2.1
  | block engine signed _ computed =>
    obtain ⟨-, blockOk, -⟩ := applySignedBlock_ok computed
    exact (frame_processBlock blockOk).genesisValidatorsRoot

/-- Steps of a chain keep the genesis validators root of their first state. -/
theorem genesisValidatorsRoot_chainSteps {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) :
    y.state.genesisValidatorsRoot = x.state.genesisValidatorsRoot := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact (genesisValidatorsRoot_chainStep step).trans ih

/-- A run keeps the genesis validators root of its first state. -/
theorem _root_.EthLib.Consensus.Run.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    (run : Run config checks g a) :
    a.state.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
  genesisValidatorsRoot_chainSteps run.chainSteps

/-- A run from a genesis of deposits reaches only states that hold versions of the config. -/
theorem _root_.EthLib.Consensus.Run.forkVersions_ofConfig {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) :
    a.state.forkVersions.OfConfig config := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact forkVersions_ofConfig_of_genesis_chainSteps initialized run.chainSteps

/-- The state before a block of the run has the genesis validators root of the run. -/
theorem CheckSite.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (site : CheckSite run) :
    site.before.genesisValidatorsRoot = g.state.genesisValidatorsRoot := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact pre.genesisValidatorsRoot

/-- A step of a chain keeps a state before PQ before PQ, since the upgrade to PQ throws. -/
theorem fork_lt_pq_chainStep {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (before : x.fork < .pq) : y.fork < .pq := by
  cases step with
  | slot computed => exact advanceSlotAcross_fork_lt_pq before computed
  | block engine signed _ computed => exact before

/-- Steps of a chain keep a state before PQ before PQ. -/
theorem fork_lt_pq_chainSteps {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) (before : x.fork < .pq) :
    y.fork < .pq := by
  induction steps with
  | refl => exact before
  | tail _ step ih => exact fork_lt_pq_chainStep step ih

/-- A block of a run from a genesis of deposits is at a fork before PQ. -/
theorem CheckSite.fork_lt_pq {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (site : CheckSite run) (genesis : Genesis config checks g) : site.fork < .pq := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact fork_lt_pq_chainSteps pre.chainSteps (by rw [genesis.phase0]; decide)

/-- The aggregate calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature. -/
def aggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, ∃ domain root,
    (c.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
        return (← liftAccessor (getValidator c.checked index)).pubkey) = .ok call.1 ∧
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      call.2 = (packBytes root, c.indexed.signature)}

/-- The BLS calls of the accepted checks of slashed headers that blocks of the run made.

Each call holds the key of the proposer, the signing root of a header as bytes, and its signature.

Each proposer slashing before PQ gives two calls, one for each of its headers. -/
def verifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ domain root,
      ∃ before : c.fork < .pq,
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (key, packBytes root, header.signature before)}

/-- The leanXMSS calls of the accepted checks of slashed headers that blocks of the run made.

Each call holds the leanXMSS key of the proposer, the signing root of a header, and its signature.

Each proposer slashing from PQ gives two calls, one for each of its headers. -/
def xmssVerifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (XMSSPubkey × Bytes32 × XMSSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ domain root,
      ∃ later : .pq ≤ c.fork,
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (c.xmssKey, root, header.xmssSignature later)}

/-- A run from a genesis of deposits makes no leanXMSS header call.

The upgrade to PQ throws, so no block of the run is at PQ. -/
theorem xmssVerifyCalls_eq_empty {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) :
    xmssVerifyCalls run = ∅ := by
  ext call
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, c, _, _, _, _, later, -⟩
  exact absurd later (Nat.not_le.mpr (c.toCheckSite.fork_lt_pq genesis))

/-- Two runs from a genesis of deposits meet the assumption on leanXMSS header calls.

It holds for any check and any relation, since the runs make no such call. -/
theorem xmssVerifySoundOn_of_genesis {g a b : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (left : Run config checks g a)
    (right : Run config checks g b) (xmssSigned : XMSSPubkey → Bytes32 → Prop) :
    checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls left ∪ xmssVerifyCalls right) xmssSigned := by
  intro _ _ _ call
  simp [xmssVerifyCalls_eq_empty genesis] at call

/-- `key` signed `root`, the signing root of `object` in a domain of the given type and version.

The domain is that of the given genesis validators root and of the given fork version. -/
def SignedIn (config : Config) (genesisRoot : Root) (signed : BLSPubkey → ByteArray → Prop)
    (key : BLSPubkey) (domainType : DomainType) (version : Version) {α : Type} [SszType α]
    (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ signed key (packBytes root)

/-- The leanXMSS key `key` signed `root`, the signing root of `object` in a domain.

The domain is that of the given type, genesis validators root and fork version. -/
def XmssSignedIn (config : Config) (genesisRoot : Root)
    (xmssSigned : XMSSPubkey → Bytes32 → Prop) (key : XMSSPubkey) (domainType : DomainType)
    (version : Version) {α : Type} [SszType α] (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ xmssSigned key root

/-- The attestation data of the accepted checks of indexed attestations of the run.

Each comes with the attester domain that its check reads, at the target epoch of the data. -/
def attestationSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (AttestationData × Domain) :=
  {pair | ∃ key, ∃ c : AttestationCheck run key, c.indexed.data = pair.1 ∧
    getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
      .ok pair.2}

/-- The headers of the accepted checks of proposer slashings of the run.

Each comes with the proposer domain that its check reads, at the epoch of the slot of the header. -/
def headerSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BeaconBlockHeader × Domain) :=
  {pair | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], header.message = pair.1 ∧
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset header.message.slot)) = .ok pair.2}

/-- Two different inputs of the SHA-256 node hash with one digest, in signing roots of two runs.

The two inputs are messages of the signing roots of one or two checked objects of the runs.

Both objects are attestation data, or both are headers, each in the domain of its check. -/
def SigningEvidence {g a b : ForkedBeaconState preset} (one : Run config checks g a)
    (two : Run config checks g b) : Prop :=
  (∃ p ∈ attestationSignings one ∪ attestationSignings two,
    ∃ q ∈ attestationSignings one ∪ attestationSignings two,
      ∃ x ∈ signingMessages p.1 p.2, ∃ y ∈ signingMessages q.1 q.2, MessageCollision x y) ∨
    ∃ p ∈ headerSignings one ∪ headerSignings two,
      ∃ q ∈ headerSignings one ∪ headerSignings two,
        ∃ x ∈ signingMessages p.1 p.2, ∃ y ∈ signingMessages q.1 q.2, MessageCollision x y

/-- `key` signed the signing roots of two conflicting objects, and the two roots differ.

The two roots differ, so the two signatures are two signatures, not one.

The validator with `key` signs two headers with BLS before PQ, and with a leanXMSS key from PQ.

From PQ every BLS key of the registry is zero, so the BLS key names the validator only before PQ. -/
def SignedConflict (config : Config) (genesisRoot : Root) (reference : ForkedBeaconState preset)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes32 → Prop)
    (key : BLSPubkey) : Prop :=
  -- They are two attestation data that the test of slashable votes flags.
  --
  -- Each is in an attester domain.
  --
  -- The two attestation data may take two forks.
  (∃ (d₁ d₂ : AttestationData) (f₁ f₂ : Fork) (r₁ r₂ : Root),
      isSlashableAttestationData d₁ d₂ = true ∧ r₁ ≠ r₂ ∧
      -- Each domain is that of the given genesis validators root.
      --
      -- It is also that of the version of a fork of the config.
      SignedIn config genesisRoot signed key DOMAIN_BEACON_ATTESTER (config.forkVersion f₁) d₁
        r₁ ∧
      SignedIn config genesisRoot signed key DOMAIN_BEACON_ATTESTER (config.forkVersion f₂) d₂
        r₂) ∨
    -- Or they are two different headers of one slot, each in a proposer domain, under one fork.
    ∃ (h₁ h₂ : BeaconBlockHeader) (f : Fork) (r₁ r₂ : Root), h₁.slot = h₂.slot ∧
      h₁.proposerIndex = h₂.proposerIndex ∧ h₁ ≠ h₂ ∧ r₁ ≠ r₂ ∧
      -- Their proposer index holds `key` in the registry of the reference state.
      (∃ v, reference.state.validators.data[h₁.proposerIndex.toNat]? = some v ∧
        v.pubkey = key) ∧
      -- Both are BLS signatures by `key`, or both leanXMSS signatures by one leanXMSS key.
      ((SignedIn config genesisRoot signed key DOMAIN_BEACON_PROPOSER (config.forkVersion f) h₁
          r₁ ∧
        SignedIn config genesisRoot signed key DOMAIN_BEACON_PROPOSER (config.forkVersion f) h₂
          r₂) ∨
        ∃ xmssKey,
          XmssSignedIn config genesisRoot xmssSigned xmssKey DOMAIN_BEACON_PROPOSER
            (config.forkVersion f) h₁ r₁ ∧
          XmssSignedIn config genesisRoot xmssSigned xmssKey DOMAIN_BEACON_PROPOSER
            (config.forkVersion f) h₂ r₂)

/-- An accepted check of an indexed attestation that names `key` is a signature by `key`.

This needs the assumption on the aggregate calls of the run. -/
theorem AttestationCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    (sound : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed) :
    -- The data and domain of the check are a signing of the run, and the signed root is its root.
    ∃ domain root, (c.indexed.data, domain) ∈ attestationSignings run ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      -- The key signed the signing root of the data, in the attester domain of the run.
      --
      -- The version is what the state before the block reads at the target epoch of the data.
      SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_BEACON_ATTESTER
        (c.before.forkVersions.versionAt c.indexed.data.target.epoch) c.indexed.data root := by
  obtain ⟨pubkeys, domain, root, keysOk, domainOk, rootOk, verified⟩ :=
    isValidIndexedAttestation_signature c.valid
  -- The call is one of the aggregate calls of the run.
  have call : (pubkeys, packBytes root, c.indexed.signature) ∈ aggregateCalls run :=
    ⟨key, c, domain, root, keysOk, domainOk, rootOk, rfl⟩
  -- The data and its domain are one of the attestation signings of the run.
  have signing : (c.indexed.data, domain) ∈ attestationSignings run := ⟨key, c, rfl, domainOk⟩
  obtain ⟨i, member, v, found, rfl⟩ := c.signer
  -- The aggregate reads the key of each of its indices, so it holds the key of `i`.
  have holds : v.pubkey ∈ pubkeys := by
    simp only [bind_pure_comp, Array.mapM_eq_mapM_toList] at keysOk
    cases mapped : (c.indexed.attestingIndices.data.toList.mapM fun index =>
        Validator.pubkey <$> liftAccessor (getValidator c.checked index)) with
    | error e =>
      rw [mapped] at keysOk
      cases keysOk
    | ok ys =>
      rw [mapped] at keysOk
      simp only [Functor.map, Except.map, Except.ok.injEq] at keysOk
      subst keysOk
      obtain ⟨y, mem, read⟩ := exists_mem_of_mapM_ok mapped member
      simp [getValidator, found, liftAccessor, Except.mapError, Functor.map, Except.map] at read
      subst read
      simpa using mem
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    (c.site.frame.genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    c.site.frame.forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  exact ⟨domain, root, signing, rootOk, domain, domainOk, rootOk,
    sound _ _ _ call verified _ holds⟩

/-- Both headers of a checked proposer slashing are signatures by its proposer.

Before PQ they are BLS signatures by `key`; from PQ, leanXMSS signatures by the leanXMSS key.

This needs the assumptions on the BLS and leanXMSS header calls of the run. -/
theorem HeaderCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : HeaderCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (sound : checks.VerifySoundOn (· ∈ verifyCalls run) signed)
    (xmssSound : checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls run) xmssSigned) :
    ∀ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2],
      -- Each header and the domain of its check are a signing of the run.
      --
      -- The signed root is the root of that signing.
      ∃ domain root, (header.message, domain) ∈ headerSignings run ∧
        computeSigningRoot header.message domain = .ok root ∧
        -- The proposer signed the signing root of each header, in the proposer domain of the run.
        --
        -- The version is what the state before the block reads at the epoch of the header's slot.
        ((c.fork < .pq ∧ SignedIn config g.state.genesisValidatorsRoot signed key
            DOMAIN_BEACON_PROPOSER
            (c.before.forkVersions.versionAt (computeEpochAtSlot preset header.message.slot))
            header.message root) ∨
          (.pq ≤ c.fork ∧ XmssSignedIn config g.state.genesisValidatorsRoot xmssSigned c.xmssKey
            DOMAIN_BEACON_PROPOSER
            (c.before.forkVersions.versionAt (computeEpochAtSlot preset header.message.slot))
            header.message root)) := by
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    ((BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      c.earlier).genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  intro header member
  have checked : checkHeaderSignature config checks c.checked key c.xmssKey header = .ok () := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact c.first
    · exact c.second
  obtain ⟨domain, root, domainOk, rootOk, verified⟩ := checkHeaderSignature_ok checked
  -- The proposer signed the root: by a BLS call before PQ, and by a leanXMSS call from PQ.
  have signs : (c.fork < .pq ∧ signed key (packBytes root)) ∨
      (.pq ≤ c.fork ∧ xmssSigned c.xmssKey root) := by
    by_cases before : c.fork < .pq
    · rw [checks.verifyAt_of_lt_pq before] at verified
      exact .inl ⟨before, sound _ _ _
        ⟨key, c, header, member, domain, root, before, domainOk, rootOk, rfl⟩ verified⟩
    · have later : .pq ≤ c.fork := Nat.le_of_not_lt before
      rw [checks.verifyAt_of_pq_le later] at verified
      exact .inr ⟨later, xmssSound _ _ _
        ⟨key, c, header, member, domain, root, later, domainOk, rootOk, rfl⟩ verified⟩
  -- The header and its domain are one of the header signings of the run.
  have signing : (header.message, domain) ∈ headerSignings run :=
    ⟨key, c, header, member, rfl, domainOk⟩
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      c.earlier).forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  refine ⟨domain, root, signing, rootOk, ?_⟩
  rcases signs with ⟨before, signs⟩ | ⟨later, signs⟩
  · exact .inl ⟨before, domain, domainOk, rootOk, signs⟩
  · exact .inr ⟨later, domain, domainOk, rootOk, signs⟩

/-- The state before a block of a run from a genesis of deposits reads a version of the config.

At each epoch, that version is the version of a fork of the config. -/
theorem CheckSite.versionAt {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (site : CheckSite run) (genesis : Genesis config checks g) (epoch : Epoch) :
    ∃ read : Fork, site.before.forkVersions.versionAt epoch = config.forkVersion read := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact (pre.forkVersions_ofConfig genesis).versionAt epoch

/-- A block step of a tail, read as a block step of the run that the tail ends. -/
def CheckSite.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} (site : CheckSite tail) : CheckSite (shared.append tail) :=
  { site with member := (shared.contains_append tail _).mpr (.inr site.member) }

/-- A check of an indexed attestation by a tail, read as a check by the run that it ends. -/
def AttestationCheck.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} {key : BLSPubkey} (c : AttestationCheck tail key) :
    AttestationCheck (shared.append tail) key :=
  { c with toCheckSite := c.toCheckSite.lift shared }

/-- A check of a proposer slashing by a tail, read as a check by the run that it ends. -/
def HeaderCheck.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} {key : BLSPubkey} (c : HeaderCheck tail key) :
    HeaderCheck (shared.append tail) key :=
  { c with toCheckSite := c.toCheckSite.lift shared }

/-- The proposer of a proposer slashing checked in a tail holds its key at its index at `x`.

The key is at some index of the registry at `x`, and the runs start at a genesis from deposits.

The registry keeps its keys and their distinctness, so the proposer index is that index. -/
theorem HeaderCheck.proposerIndex_eq {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) {tail : Run config checks x a} {key : BLSPubkey}
    (c : HeaderCheck tail key) (genesis : Genesis config checks g) {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v) (keyEq : v.pubkey = key) :
    c.slashing.signedHeader1.message.proposerIndex.toNat = i := by
  obtain ⟨pre, -, -⟩ := tail.contains_split _ c.member
  -- The registry at `x` is a prefix of the registry before the block.
  have prefixed := (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps).1
  -- The block keeps the keys and their distinctness up to the check.
  have frame : BlockFrame c.before c.checked :=
    (frame_operationsInput c.started).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier)
  have distinct := frame.pubkeysDistinct ((shared.append pre).pubkeysDistinct genesis)
  -- The key of `x` stays at its index, and the proposer index holds the same key.
  obtain ⟨w, wFound, wKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (prefixed.trans frame.pubkeysPrefix) found
  obtain ⟨u, uFound, uKey, -⟩ := c.proposer
  exact distinct.index_eq uFound wFound ((uKey.trans keyEq.symm).trans wKey.symm)

/-- Two slashable attestation data among the signings of two runs have two different roots.

Otherwise the signings of the two runs show a collision of SHA-256. -/
private theorem attestationRoots_ne_or_evidence {g a b : ForkedBeaconState preset}
    {one : Run config checks g a} {two : Run config checks g b} {d₁ d₂ : AttestationData}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root} (slashable : isSlashableAttestationData d₁ d₂ = true)
    (first : (d₁, domain₁) ∈ attestationSignings one ∪ attestationSignings two)
    (second : (d₂, domain₂) ∈ attestationSignings one ∪ attestationSignings two)
    (firstSigned : computeSigningRoot d₁ domain₁ = .ok r₁)
    (secondSigned : computeSigningRoot d₂ domain₂ = .ok r₂) :
    r₁ ≠ r₂ ∨ SigningEvidence one two := by
  -- The test of slashable votes never flags one datum twice.
  have differ : d₁ ≠ d₂ := by
    rintro rfl
    rw [isSlashableAttestationData_self] at slashable
    exact Bool.false_ne_true slashable
  rcases computeSigningRoot_ne_or_collision (AttestationData.commitmentSized d₁)
      (AttestationData.commitmentSized d₂) differ firstSigned secondSigned with
    differ | ⟨m, mMember, n, nMember, collision⟩
  · exact .inl differ
  · exact .inr (.inl ⟨_, first, _, second, m, mMember, n, nMember, collision⟩)

/-- Two different headers among the signings of two runs have two different roots.

Otherwise the signings of the two runs show a collision of SHA-256. -/
private theorem headerRoots_ne_or_evidence {g a b : ForkedBeaconState preset}
    {one : Run config checks g a} {two : Run config checks g b} {h₁ h₂ : BeaconBlockHeader}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root} (differ : h₁ ≠ h₂)
    (first : (h₁, domain₁) ∈ headerSignings one ∪ headerSignings two)
    (second : (h₂, domain₂) ∈ headerSignings one ∪ headerSignings two)
    (firstSigned : computeSigningRoot h₁ domain₁ = .ok r₁)
    (secondSigned : computeSigningRoot h₂ domain₂ = .ok r₂) :
    r₁ ≠ r₂ ∨ SigningEvidence one two := by
  rcases computeSigningRoot_ne_or_collision (BeaconBlockHeader.commitmentSized h₁)
      (BeaconBlockHeader.commitmentSized h₂) differ firstSigned secondSigned with
    differ | ⟨m, mMember, n, nMember, collision⟩
  · exact .inl differ
  · exact .inr (.inr ⟨_, first, _, second, m, mMember, n, nMember, collision⟩)

/-- Every accountable key signed two different signing roots of two conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

From PQ the header evidence is two leanXMSS signatures by one leanXMSS key.

The BLS key names the validator only before PQ, since the registry holds zero BLS keys from PQ.

No run from a genesis reaches PQ yet, so the leanXMSS assumption holds for it by a lemma. -/
theorem signedConflict_of_accountable {g x a b : ForkedBeaconState preset}
    -- The runs start at a genesis from deposits.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- This needs the assumptions on the aggregate and header calls of both runs.
    --
    -- A check that accepted says nothing about who signed, unless an assumption links the two.
    --
    -- These cover only the accepted signature checks that blocks of the runs made.
    --
    -- For the relation of real signatures, they say that none of those checks accepted a forgery.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- From PQ the header checks are leanXMSS checks, so a third assumption covers them.
    --
    -- It reads leanXMSS keys, with a relation of its own.
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned)
    {key : BLSPubkey} (member : key ∈ accountableKeys shared left right) :
    -- The objects are two attestation data that the test of slashable votes flags.
    --
    -- Or they are two headers of one slot.
    --
    -- The proposer index of the two headers holds the key at `x`.
    --
    -- The states of the runs hold only versions of the config, so their checks read no other.
    --
    -- The two signed roots of a pair differ.
    SignedConflict config g.state.genesisValidatorsRoot x signed xmssSigned key ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  obtain ⟨unslashed, accountable⟩ := Finset.mem_filter.mp member
  -- An unslashed key at `x` is the key of a validator at some index of the registry at `x`.
  obtain ⟨i, v, found, keyEq⟩ :
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key := by
    simp only [unslashedKeys, activeKeys, keysAt, Finset.mem_filter, List.mem_toFinset,
      List.mem_filterMap, Option.map_eq_some_iff] at unslashed
    obtain ⟨⟨_, -, v, found, keyEq⟩, -⟩ := unslashed
    exact ⟨_, v, found, keyEq⟩
  -- A slashing in a tail gives two checks of its own, read as checks of the run it ends.
  have fromTail {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (evidence : tail.SlashingEvidence key)
      (votes : checks.AggregateSoundOn (· ∈ aggregateCalls (shared.append tail)) signed)
      (headers : checks.VerifySoundOn (· ∈ verifyCalls (shared.append tail)) signed)
      (xmssHeaders : checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls (shared.append tail))
        xmssSigned)
      (votesIn : attestationSignings (shared.append tail) ⊆
        attestationSignings (shared.append left) ∪ attestationSignings (shared.append right))
      (headersIn : headerSignings (shared.append tail) ⊆
        headerSignings (shared.append left) ∪ headerSignings (shared.append right)) :
      SignedConflict config g.state.genesisValidatorsRoot x signed xmssSigned key ∨
        SigningEvidence (shared.append left) (shared.append right) := by
    rcases checked_of_slashingEvidence evidence with ⟨one, two, conflict⟩ | ⟨c, conflict⟩
    · obtain ⟨f₁, read₁⟩ := (one.lift shared).versionAt genesis one.indexed.data.target.epoch
      obtain ⟨f₂, read₂⟩ := (two.lift shared).versionAt genesis two.indexed.data.target.epoch
      obtain ⟨domain₁, r₁, signing₁, rooted₁, first⟩ := (one.lift shared).signedIn votes
      obtain ⟨domain₂, r₂, signing₂, rooted₂, second⟩ := (two.lift shared).signedIn votes
      simp only [AttestationCheck.lift, CheckSite.lift] at first second read₁ read₂
      simp only [AttestationCheck.lift, CheckSite.lift] at signing₁ signing₂ rooted₁ rooted₂
      rw [read₁] at first
      rw [read₂] at second
      -- Equal roots of the two data would show evidence in the signings of the runs.
      rcases attestationRoots_ne_or_evidence conflict (votesIn signing₁) (votesIn signing₂)
        rooted₁ rooted₂ with differ | collides
      · exact .inl (.inl ⟨_, _, f₁, f₂, r₁, r₂, conflict, differ, first, second⟩)
      · exact .inr collides
    · -- The two headers share a slot, so the state reads one version for both.
      obtain ⟨f, read⟩ := (c.lift shared).versionAt genesis
        (computeEpochAtSlot preset c.slashing.signedHeader1.message.slot)
      obtain ⟨domain₁, r₁, signing₁, rooted₁, first⟩ :=
        (c.lift shared).signedIn headers xmssHeaders c.slashing.signedHeader1 List.mem_cons_self
      obtain ⟨domain₂, r₂, signing₂, rooted₂, second⟩ :=
        (c.lift shared).signedIn headers xmssHeaders c.slashing.signedHeader2
          (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [HeaderCheck.lift, CheckSite.lift] at first second read
      rw [read] at first
      rw [← conflict.1, read] at second
      -- Equal roots of the two headers would show evidence in the signings of the runs.
      rcases headerRoots_ne_or_evidence conflict.2.2 (headersIn signing₁) (headersIn signing₂)
        rooted₁ rooted₂ with differ | collides
      · have proposerAt : ∃ w,
            x.state.validators.data[c.slashing.signedHeader1.message.proposerIndex.toNat]? =
              some w ∧ w.pubkey = key := by
          refine ⟨v, ?_, keyEq⟩
          rw [c.proposerIndex_eq shared genesis found keyEq]
          exact found
        refine .inl (.inr ⟨_, _, f, r₁, r₂, conflict.1, conflict.2.1, conflict.2.2, differ,
          proposerAt, ?_⟩)
        -- The two headers are checked at one fork, so both are BLS or both leanXMSS signatures.
        rcases first with ⟨before, first⟩ | ⟨later, first⟩ <;>
          rcases second with ⟨before', second⟩ | ⟨later', second⟩
        · exact .inl ⟨first, second⟩
        · exact absurd later' (Nat.not_le.mpr before)
        · exact absurd later (Nat.not_le.mpr before')
        · exact .inr ⟨_, first, second⟩
      · exact .inr collides
  rcases accountable with ⟨d₁, d₂, first, second, conflict⟩ | evidence | evidence
  · -- Each accepted vote comes with an accepted aggregate check, so the key signed its data.
    have vote {data : AttestationData}
        (accepted : AcceptedEither (shared.append left) (shared.append right) key data) :
        ∃ (f : Fork) (domain : Domain) (root : Root),
          (data, domain) ∈
            attestationSignings (shared.append left) ∪ attestationSignings (shared.append right) ∧
          computeSigningRoot data domain = .ok root ∧
          SignedIn config g.state.genesisValidatorsRoot signed key
            DOMAIN_BEACON_ATTESTER (config.forkVersion f) data root := by
      rcases accepted with accepted | accepted
      · obtain ⟨c, rfl⟩ := Run.attestationCheck_of_accepted lookahead accepted
        obtain ⟨f, read⟩ := c.versionAt genesis c.indexed.data.target.epoch
        obtain ⟨domain, root, signing, rooted, signs⟩ :=
          c.signedIn fun _ _ _ call => aggregate _ _ _ (.inl call)
        exact ⟨f, domain, root, .inl signing, rooted, read ▸ signs⟩
      · obtain ⟨c, rfl⟩ := Run.attestationCheck_of_accepted lookahead accepted
        obtain ⟨f, read⟩ := c.versionAt genesis c.indexed.data.target.epoch
        obtain ⟨domain, root, signing, rooted, signs⟩ :=
          c.signedIn fun _ _ _ call => aggregate _ _ _ (.inr call)
        exact ⟨f, domain, root, .inr signing, rooted, read ▸ signs⟩
    obtain ⟨f₁, domain₁, r₁, signing₁, rooted₁, one⟩ := vote first
    obtain ⟨f₂, domain₂, r₂, signing₂, rooted₂, two⟩ := vote second
    -- Equal roots of the two data would show evidence in the signings of the runs.
    rcases attestationRoots_ne_or_evidence conflict signing₁ signing₂ rooted₁ rooted₂ with
      differ | collides
    · exact .inl (.inl ⟨d₁, d₂, f₁, f₂, r₁, r₂, conflict, differ, one, two⟩)
    · exact .inr collides
  · exact fromTail left evidence (fun _ _ _ call => aggregate _ _ _ (.inl call))
      (fun _ _ _ call => single _ _ _ (.inl call))
      (fun _ _ _ call => xmssSingle _ _ _ (.inl call)) Set.subset_union_left
      Set.subset_union_left
  · exact fromTail right evidence (fun _ _ _ call => aggregate _ _ _ (.inr call))
      (fun _ _ _ call => single _ _ _ (.inr call))
      (fun _ _ _ call => xmssSingle _ _ _ (.inr call)) Set.subset_union_right
      Set.subset_union_right

/-- The unslashed active keys at `x` that signed two different roots of two conflicting objects. -/
noncomputable def signedConflictKeys (config : Config) (genesisRoot : Root)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes32 → Prop)
    (x : ForkedBeaconState preset) : Finset BLSPubkey := by
  classical
  exact (unslashedKeys x.state).filter (SignedConflict config genesisRoot x signed xmssSigned)

/-- Every accountable key is among the keys that signed conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

This needs the assumptions on the aggregate and header calls of both runs.

The runs start at a genesis from deposits, with more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
-/
theorem accountableKeys_subset_signedConflictKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (genesis : Genesis config checks g)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned) :
    accountableKeys shared left right ⊆
        signedConflictKeys config g.state.genesisValidatorsRoot signed xmssSigned x ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  by_cases evidence : SigningEvidence (shared.append left) (shared.append right)
  · exact .inr evidence
  · -- Without evidence, every accountable key signed two conflicting objects.
    refine .inl fun key member => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
    exact (signedConflict_of_accountable shared left right genesis lookahead aggregate single
      xmssSingle member).resolve_right evidence

/-- Direct accountable safety, for the keys that signed conflicting objects.

Its hypotheses are those of direct accountable safety and the three signature assumptions.

From PQ the header evidence is two leanXMSS signatures by one leanXMSS key.

The BLS key names the validator only before PQ, since the registry holds zero BLS keys from PQ.

No run from a genesis reaches PQ yet, so the leanXMSS assumption holds for it by a lemma. -/
theorem accountable_safety_signed {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized checkpoints of the runs conflict, and the left epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- This needs the assumptions on the aggregate and header calls of both runs.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned) :
    -- The unslashed active stake at `x` is at most three times the stake of those keys at `x`.
    --
    -- Twice the larger drift of the two tails is added.
    --
    -- So those keys hold at least a third of that stake.
    --
    -- Two thirds of the larger drift of the tails are subtracted from that third.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed xmssSigned x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs.
      --
      -- Or a header or state has root zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    aggregate single xmssSingle with subset | collides
  · rcases accountable_safety shared left right parameters genesis enoughA enoughB ordered
      conflict with bound | hashes
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
  · exact .inr (.inr collides)

/-- Direct accountable safety, for the keys that signed conflicting objects, in its one-third form.

The signers of conflicting objects hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

When the unslashed active keys stay those of `x` on both tails, the drift is zero.

From PQ the header evidence is two leanXMSS signatures by one leanXMSS key.

The BLS key names the validator only before PQ, since the registry holds zero BLS keys from PQ.

No run from a genesis reaches PQ yet, so the leanXMSS assumption holds for it by a lemma. -/
theorem accountable_safety_signed_third {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the signed form, with stable unslashed active keys on both tails.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes32 → Prop}
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned)
    -- Stability holds up to one epoch past the later finalized epoch, as for the one-third form.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed xmssSigned x) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs.
      --
      -- Or a header or state has root zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    aggregate single xmssSingle with subset | collides
  · rcases accountable_safety_third shared left right parameters genesis enoughA enoughB ordered
      conflict stableA stableB with bound | hashes
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
  · exact .inr (.inr collides)

/-! ## The deposits of the keys of accepted calls -/

/-- A key of the registry before a block of a run from genesis is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it. -/
private theorem CheckSite.deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} (site : CheckSite run) {key : BLSPubkey}
    (member : key ∈ validatorKeys site.before) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = key ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨pre, post, same⟩ := run.contains_split _ site.member
  obtain ⟨data, input, key, accepted⟩ := (pre.depositsWitnessed initialized).keys _ member
  refine ⟨data, input.imp_right fun earlier => ?_, key, accepted⟩
  rw [same, Run.deposit_append]
  exact .inl (by simp only [Run.Deposit]; exact .inl earlier)

/-- Take an accepted aggregate check of an indexed attestation in a run from genesis.

Each of its keys is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it. -/
theorem aggregateCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ aggregateCalls run) {key : BLSPubkey} (hkey : key ∈ call.1) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = key ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, _, _, keysOk, _, _, _⟩ := hcall
  -- The key is read from the registry of the state that the check reads.
  obtain ⟨index, -, read⟩ := Base.array_mapM_ok_mem keysOk key hkey
  simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨validator, found, rfl⟩ := read
  have member : validator.pubkey ∈ validatorKeys c.checked :=
    List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (mem_of_getValidator found), rfl⟩
  -- The steps from the state before the block to that state keep the keys.
  have keys : validatorKeys c.checked = validatorKeys c.before :=
    (validatorKeys_eq_of_prefix_size c.site.frame.pubkeysPrefix c.site.sameSizes.1).trans
      (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
        c.started.validators_size_eq)
  exact c.deposited initialized (keys ▸ member)

/-- Take an accepted check of a slashed header in a run from genesis.

Its key is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it. -/
theorem verifyCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} {call : BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ verifyCalls run) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = call.1 ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, _, _, _, _, _, _, _, rfl⟩ := hcall
  -- The key is the one of the proposer in the registry of the state that the check reads.
  obtain ⟨validator, found, rfl, -⟩ := c.proposer
  have member : validator.pubkey ∈ validatorKeys c.checked :=
    List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩
  -- The proposer slashings before it and the steps before the operations keep the keys.
  have keys : validatorKeys c.checked = validatorKeys c.before :=
    (validatorKeys_eq_of_prefix_size
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier).pubkeysPrefix
      (foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
        (fun _ _ _ ok => sameSizes_processProposerSlashing ok) c.earlier).1).trans
      (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
        c.started.validators_size_eq)
  exact c.toCheckSite.deposited initialized (keys ▸ member)

end EthLib.Consensus.DirectSafety
