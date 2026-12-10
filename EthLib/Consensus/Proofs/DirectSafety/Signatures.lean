module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Cryptography.Proofs.Xmss.Checks
import EthLib.Consensus.Proofs.Containers.Misc

/-!
# The signature checks that blocks of a run make

Two runs share a run from genesis to a state `x`, then split into two tails.

Each check that a block of a run makes is a call of a signature check.

An accepted call is a signature by the key that it reads, under an assumption on those calls.

The assumption says that none of those calls accepted a forgery.

Before PQ the checks of attestations and headers are BLS checks, and from PQ leanXMSS checks.

With a signature by the key alone on each data, a separate module shows when a state accepts one.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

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
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    have blockOk := run.processedOk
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

/-- A block of a run that ends before PQ is at a fork before PQ. -/
theorem CheckSite.fork_lt_pq {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (site : CheckSite run) (early : a.fork < .pq) : site.fork < .pq :=
  Nat.lt_of_le_of_lt (run.fork_le_of_contains site.member) early

/-- The aggregate calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature.

Each check before PQ gives one call, since only then does an attestation carry a BLS signature. -/
def aggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, ∃ domain root, ∃ before : c.fork < .pq,
    (c.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
        return (← liftAccessor (getValidator c.checked index)).pubkey) = .ok call.1 ∧
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      call.2 = (packBytes root, c.indexed.signature before)}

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

The root is padded to 36 bytes, as leanXMSS signs it.

Each proposer slashing from PQ gives two calls, one for each of its headers. -/
def xmssVerifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (XMSSPubkey × Bytes36 × XMSSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ domain root,
      ∃ later : .pq ≤ c.fork,
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (c.xmssKey, padToMessage root, header.xmssSignature later)}

/-- A run that ends before PQ makes no leanXMSS header call, since no block of it is at PQ. -/
theorem xmssVerifyCalls_eq_empty {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (early : a.fork < .pq) : xmssVerifyCalls run = ∅ := by
  ext call
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, c, _, _, _, _, later, -⟩
  exact absurd later (Nat.not_le.mpr (c.toCheckSite.fork_lt_pq early))

/-- Two runs that end before PQ meet the assumption on leanXMSS header calls.

It holds for any check and any relation, since the runs make no such call. -/
theorem xmssVerifySoundOn_of_lt_pq {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b) (beforeA : a.fork < .pq)
    (beforeB : b.fork < .pq) (xmssSigned : XMSSPubkey → Bytes36 → Prop) :
    checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls left ∪ xmssVerifyCalls right) xmssSigned := by
  intro _ _ _ call
  simp [xmssVerifyCalls_eq_empty left beforeA, xmssVerifyCalls_eq_empty right beforeB] at call

/-- The proof calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds one statement and the bytes of the proof of the attestation.

The statement holds the leanXMSS keys that the check read, and the signing root of the data.

leanXMSS signs that root padded to 36 bytes.

Each check from PQ gives one call, since only then does an attestation carry a proof. -/
def xmssAggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array XMSSAggregateStatement × ByteArray) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, ∃ pubkeys domain root, ∃ later : .pq ≤ c.fork,
    (c.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
        return (← liftAccessor (getValidator c.checked index)).xmssPubkey) = .ok pubkeys ∧
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      call = (#[{ pubkeys, message := padToMessage root }], ⟨(c.indexed.proof later).data⟩)}

/-- A run that ends before PQ makes no proof call for an indexed attestation. -/
theorem xmssAggregateCalls_eq_empty {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (early : a.fork < .pq) : xmssAggregateCalls run = ∅ := by
  ext call
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, c, _, _, _, later, -⟩
  exact absurd later (Nat.not_le.mpr (c.toCheckSite.fork_lt_pq early))

/-- `key` signed `root`, the signing root of `object` in a domain of the given type and version.

The domain is that of the given genesis validators root and of the given fork version. -/
def SignedIn (config : Config) (genesisRoot : Root) (signed : BLSPubkey → ByteArray → Prop)
    (key : BLSPubkey) (domainType : DomainType) (version : Version) {α : Type} [SszType α]
    (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ signed key (packBytes root)

/-- The leanXMSS key `key` signed `root`, the signing root of `object` in a domain.

The domain is that of the given type, genesis validators root and fork version.

The signed message is that root padded to 36 bytes. -/
def XmssSignedIn (config : Config) (genesisRoot : Root)
    (xmssSigned : XMSSPubkey → Bytes36 → Prop) (key : XMSSPubkey) (domainType : DomainType)
    (version : Version) {α : Type} [SszType α] (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ xmssSigned key (padToMessage root)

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

/-- A key read at each index holds the key that it reads at a given index of the registry. -/
private theorem read_mem_of_mapM {β : Type} {fork : Fork} {state : BeaconState preset fork}
    {indices : List ValidatorIndex} (read : Validator → β) {keys : Array β}
    (mapped : (indices.toArray.mapM fun index => do
      return read (← liftAccessor (getValidator state index))) = .ok keys)
    {i : ValidatorIndex} (member : i ∈ indices) {v : Validator}
    (found : state.validators.data[i.toNat]? = some v) : read v ∈ keys := by
  simp only [bind_pure_comp, Array.mapM_eq_mapM_toList] at mapped
  cases listed : (indices.mapM fun index => read <$> liftAccessor (getValidator state index)) with
  | error e =>
    rw [listed] at mapped
    cases mapped
  | ok ys =>
    rw [listed] at mapped
    simp only [Functor.map, Except.map, Except.ok.injEq] at mapped
    subst mapped
    obtain ⟨y, mem, readOk⟩ := exists_mem_of_mapM_ok listed member
    simp [getValidator, found, liftAccessor, Except.mapError, Functor.map, Except.map] at readOk
    subst readOk
    simpa using mem

/-- From PQ, a valid indexed attestation carries a proof of the statement of its validators.

The statement holds their leanXMSS keys, in order, and the signing root of its data.

leanXMSS signs that root padded to 36 bytes. -/
private theorem isValidIndexedAttestation_proof {fork : Fork} {state : BeaconState preset fork}
    {attestation : IndexedAttestation preset fork} (later : .pq ≤ fork)
    (valid : isValidIndexedAttestation config checks state attestation = .ok true) :
    ∃ pubkeys domain signingRoot,
      attestation.attestingIndices.data.toList.toArray.mapM
          (fun index => do return (← liftAccessor (getValidator state index)).xmssPubkey) =
        .ok pubkeys ∧
      getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot attestation.data domain = .ok signingRoot ∧
      checks.xmss.verifyAggregates #[{ pubkeys, message := padToMessage signingRoot }]
        ⟨(attestation.proof later).data⟩ = true := by
  simp only [isValidIndexedAttestation] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · split at valid
    · rename_i before
      exact absurd later (Nat.not_le.mpr before)
    simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, pure, Except.pure,
      Except.ok.injEq] at valid
    obtain ⟨pubkeys, pubkeysOk, domain, domainOk, signingRoot, rootOk, verified⟩ := valid
    exact ⟨pubkeys, domain, signingRoot, pubkeysOk, domainOk, rootOk, verified⟩

/-- An accepted check of an indexed attestation that names `key` is a signature by `key`.

This needs the assumption on the aggregate calls of the run.

This holds before PQ, while attestations carry a BLS signature. -/
theorem AttestationCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) (before : c.fork < .pq)
    {signed : BLSPubkey → ByteArray → Prop}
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
    isValidIndexedAttestation_signature before c.valid
  -- The call is one of the aggregate calls of the run.
  have call : (pubkeys, packBytes root, c.indexed.signature before) ∈ aggregateCalls run :=
    ⟨key, c, domain, root, before, keysOk, domainOk, rootOk, rfl⟩
  -- The data and its domain are one of the attestation signings of the run.
  have signing : (c.indexed.data, domain) ∈ attestationSignings run := ⟨key, c, rfl, domainOk⟩
  obtain ⟨i, member, v, found, rfl⟩ := c.signer
  -- The aggregate reads the key of each of its indices, so it holds the key of `i`.
  have holds : v.pubkey ∈ pubkeys := read_mem_of_mapM Validator.pubkey keysOk member found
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

/-- From PQ, an accepted check of an indexed attestation that names `key` is a leanXMSS signature.

The signer is a validator with `key` in the checked state, and the key is its leanXMSS key.

This needs the assumption on the proof calls of the checks of indexed attestations of the run. -/
theorem AttestationCheck.xmssSignedIn {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {key : BLSPubkey} (c : AttestationCheck run key)
    (later : .pq ≤ c.fork) {xmssSigned : XMSSPubkey → Bytes36 → Prop}
    (sound : checks.xmss.AggregateSoundOn (· ∈ xmssAggregateCalls run) xmssSigned) :
    -- The data and domain of the check are a signing of the run, and the signed root is its root.
    ∃ domain root, (c.indexed.data, domain) ∈ attestationSignings run ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      -- A validator with `key` at the checked state signed the root with its leanXMSS key.
      --
      -- The version is what the state before the block reads at the target epoch of the data.
      ∃ v ∈ c.checked.validators.data, v.pubkey = key ∧
        XmssSignedIn config g.state.genesisValidatorsRoot xmssSigned v.xmssPubkey
          DOMAIN_BEACON_ATTESTER (c.before.forkVersions.versionAt c.indexed.data.target.epoch)
          c.indexed.data root := by
  obtain ⟨pubkeys, domain, root, keysOk, domainOk, rootOk, verified⟩ :=
    isValidIndexedAttestation_proof later c.valid
  -- The call is one of the proof calls of the run.
  have call : (#[{ pubkeys, message := padToMessage root }],
      (⟨(c.indexed.proof later).data⟩ : ByteArray)) ∈ xmssAggregateCalls run :=
    ⟨key, c, pubkeys, domain, root, later, keysOk, domainOk, rootOk, rfl⟩
  -- The data and its domain are one of the attestation signings of the run.
  have signing : (c.indexed.data, domain) ∈ attestationSignings run := ⟨key, c, rfl, domainOk⟩
  obtain ⟨i, member, v, found, rfl⟩ := c.signer
  -- The statement reads the leanXMSS key of each index, so it holds the key of `i`.
  have holds : v.xmssPubkey ∈ pubkeys := read_mem_of_mapM Validator.xmssPubkey keysOk member found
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
  exact ⟨domain, root, signing, rootOk, v, Array.mem_of_getElem? found, rfl, domain, domainOk,
    rootOk, sound _ _ call verified { pubkeys, message := padToMessage root } (by simp) _ holds⟩

/-- Both headers of a checked proposer slashing are signatures by its proposer.

Before PQ they are BLS signatures by `key`; from PQ, leanXMSS signatures by the leanXMSS key.

This needs the assumptions on the BLS and leanXMSS header calls of the run. -/
theorem HeaderCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : HeaderCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    {xmssSigned : XMSSPubkey → Bytes36 → Prop}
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
      (.pq ≤ c.fork ∧ xmssSigned c.xmssKey (padToMessage root)) := by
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

The key is at some index of the registry at `x`, and no two validators share a key at `x`.

The registry keeps its keys and their distinctness, so the proposer index is that index.

The tail must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem HeaderCheck.proposerIndex_eq {x a : ForkedBeaconState preset}
    {tail : Run config checks x a} {key : BLSPubkey} (c : HeaderCheck tail key)
    (distinctX : PubkeysDistinct x.state) (within : PqUncrossed x.fork a.fork) {i : Nat}
    {v : Validator} (found : x.state.validators.data[i]? = some v) (keyEq : v.pubkey = key) :
    c.slashing.signedHeader1.message.proposerIndex.toNat = i := by
  obtain ⟨pre, -, -⟩ := tail.contains_split _ c.member
  -- The registry at `x` is a prefix of the registry before the block, with distinct keys.
  obtain ⟨prefixed, carried⟩ := validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps
    (within_pq_split (fork_le_of_chainSteps pre.chainSteps) (tail.fork_le_of_contains c.member)
      within).1
  -- The block keeps the keys and their distinctness up to the check.
  have frame : BlockFrame c.before c.checked :=
    (frame_operationsInput c.started).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier)
  have distinct := frame.pubkeysDistinct (carried distinctX)
  -- The key of `x` stays at its index, and the proposer index holds the same key.
  obtain ⟨w, wFound, wKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (prefixed.trans frame.pubkeysPrefix) found
  obtain ⟨u, uFound, uKey, -⟩ := c.proposer
  exact distinct.index_eq uFound wFound ((uKey.trans keyEq.symm).trans wKey.symm)

/-! ## The deposits of the keys of accepted calls -/

/-- A key of the registry before a block of a run from genesis is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it.

The block is before PQ. -/
private theorem CheckSite.deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} (site : CheckSite run) (early : site.fork < .pq)
    {key : BLSPubkey} (member : key ∈ validatorKeys site.before) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = key ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨pre, post, same⟩ := run.contains_split _ site.member
  obtain ⟨data, input, key, accepted⟩ := (pre.depositsWitnessed initialized early).keys _ member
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
  obtain ⟨_, c, _, _, before, keysOk, _, _, _⟩ := hcall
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
  exact c.deposited initialized before (keys ▸ member)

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
  obtain ⟨_, c, _, _, _, _, before, _, _, rfl⟩ := hcall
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
  exact c.toCheckSite.deposited initialized before (keys ▸ member)

end EthLib.Consensus.DirectSafety
