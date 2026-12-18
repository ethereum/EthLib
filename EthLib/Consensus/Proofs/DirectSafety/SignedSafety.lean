module

public import EthLib.Consensus.Proofs.DirectSafety.Indices
public import EthLib.Consensus.Proofs.DirectSafety.StarkSite
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Signatures of the accountable keys of direct safety

Two runs share a run from genesis to a state `x`, then split into two tails.

Each accountable key signed the signing roots of two conflicting objects.

This holds under assumptions on the signature checks that blocks of the runs made.

They say that none of those checks accepted a forgery.

Before PQ a vote or a header is a BLS signature by the key.

From PQ it is a leanXMSS signature by the validator that holds the key at `x`.

It is under the leanXMSS key of that validator.

When a run reaches PQ, the theorems take that the upgrade lies in the shared prefix.

The keys stay distinct across the upgrade, unless SHAKE256 collides at 40 bytes in two legacy keys.

This module does not show that a block of either run could include a slashing of those keys.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The attestation data that the checks of the run read, each with the attester domain it reads.

They come from the checks of indexed attestations, and from PQ from the proof checks of blocks. -/
def voteSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (AttestationData × Domain) :=
  attestationSignings run ∪ starkSignings run

theorem attestationSignings_subset_voteSignings {g a : ForkedBeaconState preset}
    (run : Run config checks g a) : attestationSignings run ⊆ voteSignings run :=
  Set.subset_union_left

/-- A run that ends before PQ reads the vote signings of its checks of indexed attestations only. -/
theorem voteSignings_eq_of_lt_pq {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .pq) : voteSignings run = attestationSignings run := by
  rw [voteSignings, starkSignings_eq_empty run early, Set.union_empty]

/-- Two different inputs of the SHA-256 node hash with one digest, in signing roots of two runs.

The two inputs are messages of the signing roots of one or two checked objects of the runs.

Both objects are attestation data, or both are headers, each in the domain of its check. -/
def SigningEvidence {g a b : ForkedBeaconState preset} (one : Run config checks g a)
    (two : Run config checks g b) : Prop :=
  (∃ p ∈ voteSignings one ∪ voteSignings two, ∃ q ∈ voteSignings one ∪ voteSignings two,
      ∃ x ∈ signingMessages p.1 p.2, ∃ y ∈ signingMessages q.1 q.2, MessageCollision x y) ∨
    ∃ p ∈ headerSignings one ∪ headerSignings two,
      ∃ q ∈ headerSignings one ∪ headerSignings two,
        ∃ x ∈ signingMessages p.1 p.2, ∃ y ∈ signingMessages q.1 q.2, MessageCollision x y

/-- `key` signed `root`, the signing root of the vote `data` in an attester domain of a version.

It is a BLS signature by `key`.

Or the reference state is at PQ or later.

Then it is a leanXMSS signature by a validator with `key` there.

It is under the leanXMSS key that the validator holds there. -/
def VoteSignedIn (config : Config) (genesisRoot : Root) (reference : ForkedBeaconState preset)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes40 → Prop)
    (key : BLSPubkey) (version : Version) (data : AttestationData) (root : Root) : Prop :=
  SignedIn config genesisRoot signed key DOMAIN_BEACON_ATTESTER version data root ∨
    .pq ≤ reference.fork ∧ ∃ v ∈ reference.state.validators.data, v.pubkey = key ∧
      XmssSignedIn config genesisRoot xmssSigned v.xmssPubkey DOMAIN_BEACON_ATTESTER version data
        root

/-- `key` signed the signing roots of two conflicting objects, and the two roots differ.

The two roots differ, so the two signatures are two signatures, not one.

The validator with `key` signs with BLS before PQ, and with its leanXMSS key from PQ.

From PQ the BLS key field holds the request form of the leanXMSS key, not a BLS key.

So each leanXMSS key here is that of a validator with `key` in the reference state, at PQ or later.

A vote before PQ counts only under `key` itself.

So a pair across the PQ fork needs a BLS key equal to the key at the reference state. -/
def SignedConflict (config : Config) (genesisRoot : Root) (reference : ForkedBeaconState preset)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes40 → Prop)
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
      VoteSignedIn config genesisRoot reference signed xmssSigned key (config.forkVersion f₁) d₁
        r₁ ∧
      VoteSignedIn config genesisRoot reference signed xmssSigned key (config.forkVersion f₂) d₂
        r₂) ∨
    -- Or they are two different headers of one slot, each in a proposer domain, under one fork.
    ∃ (h₁ h₂ : BeaconBlockHeader) (f : Fork) (r₁ r₂ : Root), h₁.slot = h₂.slot ∧
      h₁.proposerIndex = h₂.proposerIndex ∧ h₁ ≠ h₂ ∧ r₁ ≠ r₂ ∧
      -- Their proposer index holds `key` in the registry of the reference state.
      ∃ v, reference.state.validators.data[h₁.proposerIndex.toNat]? = some v ∧ v.pubkey = key ∧
        -- Both are BLS signatures by `key`.
        --
        -- Or the reference state is at PQ or later, and both are leanXMSS signatures by `v`.
        ((SignedIn config genesisRoot signed key DOMAIN_BEACON_PROPOSER (config.forkVersion f) h₁
            r₁ ∧
          SignedIn config genesisRoot signed key DOMAIN_BEACON_PROPOSER (config.forkVersion f) h₂
            r₂) ∨
          (.pq ≤ reference.fork ∧
            XmssSignedIn config genesisRoot xmssSigned v.xmssPubkey DOMAIN_BEACON_PROPOSER
              (config.forkVersion f) h₁ r₁ ∧
            XmssSignedIn config genesisRoot xmssSigned v.xmssPubkey DOMAIN_BEACON_PROPOSER
              (config.forkVersion f) h₂ r₂))

/-- An accepted check of an indexed attestation that names `key` is a signature of its data.

Before PQ it is a BLS signature by `key`.

From PQ it is a leanXMSS signature by a validator with `key` in a reference state.

It is under the key that the validator holds there.

The reference state holds the keys of its fork and has a validator with `key`.

It is at PQ or later when the run ends at PQ or later.

This needs the assumptions on the aggregate and proof calls of the run.

It also needs a genesis built from deposits. -/
theorem AttestationCheck.voteSignedIn {g e : ForkedBeaconState preset}
    {run : Run config checks g e} {key : BLSPubkey} (c : AttestationCheck run key)
    (genesis : Genesis config checks g) {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed)
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    (proofs : checks.xmss.AggregateSoundOn (· ∈ xmssAggregateCalls run) xmssSigned)
    {reference : ForkedBeaconState preset} (keysRef : KeysOfFork reference.state)
    (held : ∃ r ∈ reference.state.validators.data, r.pubkey = key)
    (upgraded : .pq ≤ e.fork → .pq ≤ reference.fork) :
    -- The data and domain of the check are a signing of the run, and the signed root is its root.
    ∃ (f : Fork) (domain : Domain) (root : Root),
      (c.indexed.data, domain) ∈ attestationSignings run ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      VoteSignedIn config g.state.genesisValidatorsRoot reference signed xmssSigned key
        (config.forkVersion f) c.indexed.data root := by
  obtain ⟨f, read⟩ := c.versionAt genesis c.indexed.data.target.epoch
  by_cases early : c.fork < .pq
  · obtain ⟨domain, root, signing, rooted, signs⟩ := c.signedIn early aggregate
    rw [read] at signs
    exact ⟨f, domain, root, signing, rooted, .inl signs⟩
  · have later : .pq ≤ c.fork := Nat.le_of_not_lt early
    obtain ⟨domain, root, signing, rooted, v, member, keyEq, signs⟩ := c.xmssSignedIn later proofs
    rw [read] at signs
    -- The checked state follows a state of the run, so it holds the keys of its fork.
    obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
    have frame : Frame c.before c.checked :=
      (frame_operationsInput c.started).toFrame.trans c.site.frame
    have keysV := frame.keysOfFork (reachable_keysOfFork pre genesis) v member
    -- Both states are at PQ or later, and one BLS key field names one leanXMSS key there.
    obtain ⟨r, heldR, heldKey⟩ := held
    have refLater := upgraded (Nat.le_trans later (run.fork_le_last_of_contains c.member))
    have same := Validator.xmssPubkey_eq_of_keysAt later refLater keysV (keysRef r heldR)
      (keyEq.trans heldKey.symm)
    rw [same] at signs
    exact ⟨f, domain, root, signing, rooted, .inr ⟨refLater, r, heldR, heldKey, signs⟩⟩

/-- A vote that the run accepted for `data` and `key` is a signature of `data`.

Before PQ it is a BLS signature by `key`.

From PQ it is a leanXMSS signature by a validator with `key` in a reference state.

It is under the key that the validator holds there.

The reference state holds the keys of its fork and has a validator with `key`.

It is at PQ or later when the run ends at PQ or later.

This needs the assumptions on the aggregate and proof calls of the run.

It also needs a genesis built from deposits.

It further needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem _root_.EthLib.Consensus.Run.voteSignedIn_of_accepted {g e : ForkedBeaconState preset}
    {run : Run config checks g e} (genesis : Genesis config checks g)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed)
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    (stark : checks.xmss.AggregateSoundOn (· ∈ starkCalls run) xmssSigned)
    (proofs : checks.xmss.AggregateSoundOn (· ∈ xmssAggregateCalls run) xmssSigned)
    {key : BLSPubkey} {reference : ForkedBeaconState preset} (keysRef : KeysOfFork reference.state)
    (held : ∃ r ∈ reference.state.validators.data, r.pubkey = key)
    (upgraded : .pq ≤ e.fork → .pq ≤ reference.fork) {data : AttestationData}
    (accepted : run.Accepted key data) :
    -- The data and a domain are a signing of the run, and the signed root is its root.
    ∃ (f : Fork) (domain : Domain) (root : Root), (data, domain) ∈ voteSignings run ∧
      computeSigningRoot data domain = .ok root ∧
      VoteSignedIn config g.state.genesisValidatorsRoot reference signed xmssSigned key
        (config.forkVersion f) data root := by
  obtain ⟨u, w, step, member, accepted⟩ := accepted
  by_cases early : u.fork < .pq
  · -- Before PQ the block checked the BLS signature of the attestation.
    obtain ⟨c, -, rfl⟩ := Run.attestationCheck_of_step_accepted lookahead member early accepted
    obtain ⟨f, domain, root, signing, rooted, signs⟩ :=
      c.voteSignedIn genesis aggregate proofs keysRef held upgraded
    exact ⟨f, domain, root, attestationSignings_subset_voteSignings run signing, rooted, signs⟩
  · -- From PQ the block checked the proof of its attestations.
    have later : .pq ≤ u.fork := Nat.le_of_not_lt early
    obtain ⟨i, v, vote, found, keyEq⟩ := accepted
    obtain ⟨domain, root, signing, rooted, signs⟩ :=
      Run.xmssSignedIn_of_vote genesis lookahead member later vote stark found
    obtain ⟨pre, -, -⟩ := run.contains_split _ member
    obtain ⟨f, read⟩ := (pre.forkVersions_ofConfig genesis).versionAt data.target.epoch
    rw [read] at signs
    -- Both states are at PQ or later, and one BLS key field names one leanXMSS key there.
    obtain ⟨r, heldR, heldKey⟩ := held
    have refLater := upgraded (Nat.le_trans later (run.fork_le_last_of_contains member))
    have same := Validator.xmssPubkey_eq_of_keysAt later refLater
      (reachable_keysOfFork pre genesis v (Array.mem_of_getElem? found)) (keysRef r heldR)
      (keyEq.trans heldKey.symm)
    rw [same] at signs
    exact ⟨f, domain, root, Set.subset_union_right signing, rooted,
      .inr ⟨refLater, r, heldR, heldKey, signs⟩⟩

/-- Two slashable attestation data among the signings of two runs have two different roots.

Otherwise the signings of the two runs show a collision of SHA-256. -/
private theorem attestationRoots_ne_or_evidence {g a b : ForkedBeaconState preset}
    {one : Run config checks g a} {two : Run config checks g b} {d₁ d₂ : AttestationData}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root} (slashable : isSlashableAttestationData d₁ d₂ = true)
    (first : (d₁, domain₁) ∈ voteSignings one ∪ voteSignings two)
    (second : (d₂, domain₂) ∈ voteSignings one ∪ voteSignings two)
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

/-- Two runs that end before PQ meet the assumptions on the proof and leanXMSS calls.

They hold for any check and any relation, since the runs make no such call. -/
theorem xmssSoundOn_of_lt_pq {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a)
    -- The right run, and both runs end before PQ.
    (right : Run config checks x b) (beforeA : a.fork < .pq) (beforeB : b.fork < .pq)
    -- Any relation of leanXMSS keys and messages.
    (xmssSigned : XMSSPubkey → Bytes40 → Prop) :
    -- The proof checks of the attestations of blocks meet the assumption.
    checks.xmss.AggregateSoundOn
        (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned ∧
      -- So do the proof checks of the attestations of attester slashings.
      checks.xmss.AggregateSoundOn
        (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
        xmssSigned ∧
      -- So do the leanXMSS checks of the headers of proposer slashings.
      checks.xmss.VerifySoundOn
        (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
        xmssSigned := by
  refine ⟨fun _ _ call => ?_, fun _ _ call => ?_,
    xmssVerifySoundOn_of_lt_pq _ _ beforeA beforeB xmssSigned⟩
  · simp [starkCalls_eq_empty (shared.append left) beforeA,
      starkCalls_eq_empty (shared.append right) beforeB] at call
  · simp [xmssAggregateCalls_eq_empty (shared.append left) beforeA,
      xmssAggregateCalls_eq_empty (shared.append right) beforeB] at call

/-- Every accountable key signed two different signing roots of two conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

No two validators share a key at `x`.

Each check before PQ is a BLS check, and each check from PQ a leanXMSS check. -/
private theorem signedConflict_of_accountable_of_distinct {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a)
    -- The right run, and a genesis `g` built from deposits.
    (right : Run config checks x b) (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- When a run reaches PQ, the PQ upgrade lies in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- No two validators share a key at `x`.
    (distinctX : PubkeysDistinct x.state)
    -- A relation of BLS keys and messages.
    {signed : BLSPubkey → ByteArray → Prop}
    -- Each accepted aggregate BLS check of both runs is signed under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- Each accepted check of one BLS signature of both runs is signed under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- A relation of leanXMSS keys and messages.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- From PQ: the proofs of the attestations of blocks.
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    -- From PQ: the proofs of the attestations of attester slashings.
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
    -- From PQ: the leanXMSS signatures of the headers of proposer slashings.
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned)
    -- The key `key` is accountable for the conflict of the two runs.
    {key : BLSPubkey} (member : key ∈ accountableKeys shared left right) :
    -- The key signed two different roots of two conflicting objects.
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
  -- The state `x` is reached from genesis, so it holds the keys of its fork.
  have keysX := reachable_keysOfFork shared genesis
  have held : ∃ r ∈ x.state.validators.data, r.pubkey = key :=
    ⟨v, Array.mem_of_getElem? found, keyEq⟩
  have upgradedA : .pq ≤ a.fork → .pq ≤ x.fork := fun later => upgraded (.inl later)
  have upgradedB : .pq ≤ b.fork → .pq ≤ x.fork := fun later => upgraded (.inr later)
  -- A slashing in a tail gives two checks of its own, read as checks of the run it ends.
  have fromTail {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (upgradedZ : .pq ≤ z.fork → .pq ≤ x.fork)
      (evidence : tail.SlashingEvidence key)
      (votes : checks.AggregateSoundOn (· ∈ aggregateCalls (shared.append tail)) signed)
      (headers : checks.VerifySoundOn (· ∈ verifyCalls (shared.append tail)) signed)
      (voteProofs : checks.xmss.AggregateSoundOn (· ∈ xmssAggregateCalls (shared.append tail))
        xmssSigned)
      (xmssHeaders : checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls (shared.append tail))
        xmssSigned)
      (votesIn : attestationSignings (shared.append tail) ⊆
        voteSignings (shared.append left) ∪ voteSignings (shared.append right))
      (headersIn : headerSignings (shared.append tail) ⊆
        headerSignings (shared.append left) ∪ headerSignings (shared.append right)) :
      SignedConflict config g.state.genesisValidatorsRoot x signed xmssSigned key ∨
        SigningEvidence (shared.append left) (shared.append right) := by
    rcases checked_of_slashingEvidence evidence with ⟨one, two, conflict⟩ | ⟨c, conflict⟩
    · obtain ⟨f₁, domain₁, r₁, signing₁, rooted₁, first⟩ :=
        (one.lift shared).voteSignedIn genesis votes voteProofs keysX held upgradedZ
      obtain ⟨f₂, domain₂, r₂, signing₂, rooted₂, second⟩ :=
        (two.lift shared).voteSignedIn genesis votes voteProofs keysX held upgradedZ
      simp only [AttestationCheck.lift, CheckSite.lift] at first second
      simp only [AttestationCheck.lift, CheckSite.lift] at signing₁ signing₂ rooted₁ rooted₂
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
      · have proposerAt :
            x.state.validators.data[c.slashing.signedHeader1.message.proposerIndex.toNat]? =
              some v := by
          -- The tail ends before PQ, or starts at PQ since the upgrade lies in the shared prefix.
          have within : PqUncrossed x.fork z.fork :=
            (Classical.em (z.fork < .pq)).imp id fun late => upgradedZ (Nat.le_of_not_lt late)
          rw [c.proposerIndex_eq distinctX within found keyEq]
          exact found
        refine .inl (.inr ⟨_, _, f, r₁, r₂, conflict.1, conflict.2.1, conflict.2.2, differ,
          v, proposerAt, keyEq, ?_⟩)
        -- The two headers are checked at one fork, so both are BLS or both leanXMSS signatures.
        rcases first with ⟨before, first⟩ | ⟨later, first⟩ <;>
          rcases second with ⟨before', second⟩ | ⟨later', second⟩
        · exact .inl ⟨first, second⟩
        · exact absurd later' (Nat.not_le.mpr before)
        · exact absurd later (Nat.not_le.mpr before')
        · -- The proposer holds `key` at the check, with the leanXMSS key that the check read.
          obtain ⟨u, uFound, uKey, uXmss⟩ := c.proposer
          obtain ⟨pre, -, -⟩ := tail.contains_split _ c.member
          have frame : Frame c.before c.checked :=
            (frame_operationsInput c.started).toFrame.trans
              (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
                c.earlier).toFrame
          have keysU := frame.keysOfFork (reachable_keysOfFork (shared.append pre) genesis) u
            (Array.mem_of_getElem? uFound)
          -- Both states are at PQ or later, and one BLS key field names one leanXMSS key there.
          have refLater := upgradedZ (Nat.le_trans later (tail.fork_le_last_of_contains c.member))
          have same := Validator.xmssPubkey_eq_of_keysAt later refLater keysU
            (keysX v (Array.mem_of_getElem? found)) (uKey.trans keyEq.symm)
          rw [← uXmss, same] at first second
          exact .inr ⟨refLater, first, second⟩
      · exact .inr collides
  rcases accountable with ⟨d₁, d₂, first, second, conflict⟩ | evidence | evidence
  · -- Each accepted vote comes with an accepted check, so the key signed its data.
    have vote {data : AttestationData}
        (accepted : AcceptedEither (shared.append left) (shared.append right) key data) :
        ∃ (f : Fork) (domain : Domain) (root : Root),
          (data, domain) ∈ voteSignings (shared.append left) ∪ voteSignings (shared.append right) ∧
          computeSigningRoot data domain = .ok root ∧
          VoteSignedIn config g.state.genesisValidatorsRoot x signed xmssSigned key
            (config.forkVersion f) data root := by
      rcases accepted with accepted | accepted
      · obtain ⟨f, domain, root, signing, rooted, signs⟩ :=
          Run.voteSignedIn_of_accepted genesis lookahead
            (fun _ _ _ call => aggregate _ _ _ (.inl call)) (fun _ _ call => stark _ _ (.inl call))
            (fun _ _ call => proofs _ _ (.inl call)) keysX held upgradedA accepted
        exact ⟨f, domain, root, .inl signing, rooted, signs⟩
      · obtain ⟨f, domain, root, signing, rooted, signs⟩ :=
          Run.voteSignedIn_of_accepted genesis lookahead
            (fun _ _ _ call => aggregate _ _ _ (.inr call)) (fun _ _ call => stark _ _ (.inr call))
            (fun _ _ call => proofs _ _ (.inr call)) keysX held upgradedB accepted
        exact ⟨f, domain, root, .inr signing, rooted, signs⟩
    obtain ⟨f₁, domain₁, r₁, signing₁, rooted₁, one⟩ := vote first
    obtain ⟨f₂, domain₂, r₂, signing₂, rooted₂, two⟩ := vote second
    -- Equal roots of the two data would show evidence in the signings of the runs.
    rcases attestationRoots_ne_or_evidence conflict signing₁ signing₂ rooted₁ rooted₂ with
      differ | collides
    · exact .inl (.inl ⟨d₁, d₂, f₁, f₂, r₁, r₂, conflict, differ, one, two⟩)
    · exact .inr collides
  · exact fromTail left upgradedA evidence (fun _ _ _ call => aggregate _ _ _ (.inl call))
      (fun _ _ _ call => single _ _ _ (.inl call)) (fun _ _ call => proofs _ _ (.inl call))
      (fun _ _ _ call => xmssSingle _ _ _ (.inl call))
      ((attestationSignings_subset_voteSignings _).trans Set.subset_union_left)
      Set.subset_union_left
  · exact fromTail right upgradedB evidence (fun _ _ _ call => aggregate _ _ _ (.inr call))
      (fun _ _ _ call => single _ _ _ (.inr call)) (fun _ _ call => proofs _ _ (.inr call))
      (fun _ _ _ call => xmssSingle _ _ _ (.inr call))
      ((attestationSignings_subset_voteSignings _).trans Set.subset_union_right)
      Set.subset_union_right

/-- The unslashed active keys at `x` that signed two different roots of two conflicting objects. -/
noncomputable def signedConflictKeys (config : Config) (genesisRoot : Root)
    (signed : BLSPubkey → ByteArray → Prop) (xmssSigned : XMSSPubkey → Bytes40 → Prop)
    (x : ForkedBeaconState preset) : Finset BLSPubkey := by
  classical
  exact (unslashedKeys x.state).filter (SignedConflict config genesisRoot x signed xmssSigned)

/-- Every accountable key signed two different signing roots of two conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

Or two keys of the registry derive one legacy key at the upgrade to PQ, a SHAKE256 collision.

Each check before PQ is a BLS check, and each check from PQ a leanXMSS check.

When a run reaches PQ, the upgrade must lie in the shared prefix. -/
theorem signedConflict_of_accountable {g x a b : ForkedBeaconState preset}
    -- The runs start at a genesis from deposits.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- When a run reaches PQ, the PQ upgrade lies in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- This needs the assumptions on the signature and proof calls of both runs.
    --
    -- A check that accepted says nothing about who signed, unless an assumption links the two.
    --
    -- These cover only the accepted checks that blocks of the runs made.
    --
    -- For the relations of real signatures, they say that none of those checks accepted a forgery.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- From PQ: the proofs of the attestations of blocks.
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    -- From PQ: the proofs of the attestations of attester slashings.
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
    -- From PQ: the leanXMSS signatures of the headers of proposer slashings.
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned)
    {key : BLSPubkey} (member : key ∈ accountableKeys shared left right) :
    -- The objects are two attestation data that the test of slashable votes flags.
    --
    -- Or they are two headers of one slot, whose proposer index holds the key at `x`.
    --
    -- The two signed roots of a pair differ.
    SignedConflict config g.state.genesisValidatorsRoot x signed xmssSigned key ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or the upgrade to PQ of the shared run derives one legacy key from two keys.
      LegacyKeyCollision shared.legacyKeys := by
  rcases shared.pubkeysDistinct_or_legacyKeyCollision genesis with distinctX | legacy
  · exact (signedConflict_of_accountable_of_distinct shared left right genesis lookahead upgraded
      distinctX aggregate single stark proofs xmssSingle member).imp_right .inl
  · exact .inr (.inr legacy)

/-- Every accountable key signed two different signing roots of two conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

Both runs end before PQ, so each check is a BLS check. -/
theorem signedConflict_of_accountable_of_lt_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (genesis : Genesis config checks g)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Both runs end before PQ.
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    {key : BLSPubkey} (member : key ∈ accountableKeys shared left right) :
    SignedConflict config g.state.genesisValidatorsRoot x signed xmssSigned key ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  -- Neither run reaches PQ, so the runs make no proof or leanXMSS call.
  obtain ⟨stark, proofs, xmssSingle⟩ := xmssSoundOn_of_lt_pq shared left right earlyA earlyB
    xmssSigned
  exact signedConflict_of_accountable_of_distinct shared left right genesis lookahead
    (pqInSharedPrefix_of_lt_pq earlyA earlyB)
    (shared.pubkeysDistinct genesis
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA))
    aggregate single stark proofs xmssSingle member

/-- Every accountable key is among the keys that signed conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

Or two keys of the registry derive one legacy key at the upgrade to PQ, a SHAKE256 collision.

The hypotheses are those of the signatures of one accountable key. -/
theorem accountableKeys_subset_signedConflictKeys {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a)
    -- The right run, and a genesis `g` built from deposits.
    (right : Run config checks x b) (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- When a run reaches PQ, the PQ upgrade lies in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- A relation of BLS keys and messages.
    {signed : BLSPubkey → ByteArray → Prop}
    -- Each accepted aggregate BLS check of both runs is signed under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- Each accepted check of one BLS signature of both runs is signed under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- A relation of leanXMSS keys and messages.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- From PQ: the proofs of the attestations of blocks.
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    -- From PQ: the proofs of the attestations of attester slashings.
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
    -- From PQ: the leanXMSS signatures of the headers of proposer slashings.
    (xmssSingle : checks.xmss.VerifySoundOn
      (· ∈ xmssVerifyCalls (shared.append left) ∪ xmssVerifyCalls (shared.append right))
      xmssSigned) :
    -- Every accountable key is among the keys that signed conflicting objects.
    accountableKeys shared left right ⊆
        signedConflictKeys config g.state.genesisValidatorsRoot signed xmssSigned x ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or the upgrade to PQ of the shared run derives one legacy key from two keys.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  by_cases evidence : SigningEvidence (shared.append left) (shared.append right)
  · exact .inr (.inl evidence)
  by_cases legacy : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr legacy)
  -- Without evidence, every accountable key signed two conflicting objects.
  refine .inl fun key member => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
  rcases signedConflict_of_accountable shared left right genesis lookahead upgraded aggregate
      single stark proofs xmssSingle member with signs | collides | collides
  · exact signs
  · exact absurd collides evidence
  · exact absurd collides legacy

/-- Every accountable key is among the keys that signed conflicting objects, before PQ.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute. -/
theorem accountableKeys_subset_signedConflictKeys_of_lt_pq {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a)
    -- The right run, and a genesis `g` built from deposits.
    (right : Run config checks x b) (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Both runs end before PQ.
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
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
    -- Every accountable key is among the keys that signed conflicting objects.
    accountableKeys shared left right ⊆
        signedConflictKeys config g.state.genesisValidatorsRoot signed xmssSigned x ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  by_cases evidence : SigningEvidence (shared.append left) (shared.append right)
  · exact .inr evidence
  · -- Without evidence, every accountable key signed two conflicting objects.
    refine .inl fun key member => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
    exact (signedConflict_of_accountable_of_lt_pq shared left right genesis lookahead earlyA
      earlyB aggregate single member).resolve_right evidence

/-- Direct accountable safety, for the keys that signed conflicting objects.

Its hypotheses are those of direct accountable safety and the signature assumptions.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides at 40 bytes.

It assumes that a run that reaches PQ reaches it in the shared prefix.

Direct accountable safety assumes the same. -/
theorem accountable_safety_signed {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized checkpoints of the runs conflict, and the left epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- This needs the assumptions on the BLS signature calls of both runs.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- From PQ it needs those on the proof and leanXMSS calls of both runs.
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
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
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ, a SHAKE256 collision.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    upgraded aggregate single stark proofs xmssSingle with subset | collides | legacy
  · rcases accountable_safety shared left right parameters genesis upgraded enoughA enoughB
      ordered conflict with (bound | hashes) | legacy
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inr legacy))
  · exact .inr (.inr (.inl collides))
  · exact .inr (.inr (.inr legacy))

/-- Direct accountable safety, for the keys that signed conflicting objects, in its one-third form.

The signers of conflicting objects hold at least a third of the unslashed active stake at `x`.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides at 40 bytes.

When the unslashed active keys stay those of `x` on both tails, the drift is zero.

It assumes that a run that reaches PQ reaches it in the shared prefix.

Direct accountable safety assumes the same. -/
theorem accountable_safety_signed_third {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the signed form, with stable unslashed active keys on both tails.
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
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    (stark : checks.xmss.AggregateSoundOn
      (· ∈ starkCalls (shared.append left) ∪ starkCalls (shared.append right)) xmssSigned)
    (proofs : checks.xmss.AggregateSoundOn
      (· ∈ xmssAggregateCalls (shared.append left) ∪ xmssAggregateCalls (shared.append right))
      xmssSigned)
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
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ, a SHAKE256 collision.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    upgraded aggregate single stark proofs xmssSingle with subset | collides | legacy
  · rcases accountable_safety_third shared left right parameters genesis upgraded enoughA
      enoughB ordered conflict stableA stableB with bound | hashes | legacy
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inr legacy))
  · exact .inr (.inr (.inl collides))
  · exact .inr (.inr (.inr legacy))

/-- Direct accountable safety, for the keys that signed conflicting objects, before PQ.

Both runs end before PQ, so each signature is a BLS signature.

The signers are those of conflicting objects under no leanXMSS signature at all. -/
theorem accountable_safety_signed_of_lt_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- Both runs end before PQ.
    (beforeA : a.fork < .pq) (beforeB : b.fork < .pq)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed) :
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed (fun _ _ => False) x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  obtain ⟨stark, proofs, xmssSingle⟩ :=
    xmssSoundOn_of_lt_pq shared left right beforeA beforeB (fun _ _ => False)
  exact (accountable_safety_signed shared left right parameters genesis enoughA enoughB ordered
    conflict (pqInSharedPrefix_of_lt_pq beforeA beforeB) aggregate single stark proofs
    xmssSingle).imp_right fun rest => rest.imp_right fun rest => rest.resolve_right
      (shared.not_legacyKeyCollision_of_lt_pq
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) beforeA))

/-- One-third form of direct accountable safety, before PQ.

It is for the keys that signed conflicting objects.

Both runs end before PQ, so each signature is a BLS signature.

The signers are those of conflicting objects under no leanXMSS signature at all. -/
theorem accountable_safety_signed_third_of_lt_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (beforeA : a.fork < .pq) (beforeB : b.fork < .pq)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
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
          (signedConflictKeys config g.state.genesisValidatorsRoot signed (fun _ _ => False) x) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  obtain ⟨stark, proofs, xmssSingle⟩ :=
    xmssSoundOn_of_lt_pq shared left right beforeA beforeB (fun _ _ => False)
  exact (accountable_safety_signed_third shared left right parameters genesis enoughA enoughB
    ordered conflict (pqInSharedPrefix_of_lt_pq beforeA beforeB) aggregate single stark proofs
    xmssSingle stableA stableB).imp_right fun rest => rest.imp_right fun rest => rest.resolve_right
      (shared.not_legacyKeyCollision_of_lt_pq
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) beforeA))

end EthLib.Consensus.DirectSafety
