module

public import EthLib.Consensus.Gossip.Topics
public import EthLib.Consensus.Proofs.ShufflePermutation
public import EthLib.Networking.Proofs.Gossip.Subnet
public import EthLib.Networking.Proofs.Gossip.Topic

/-!
# `Consensus.Proofs.Gossip.Topics`

Properties of the gossip topics and of the subnets of messages.

- Each topic name parses back to its topic, so no two topics share a name.
- No topic name holds `/`, so the topic string of each topic parses back to it.
- Every subnet of a topic of a fork is below the number of subnets of its kind.
- Each subnet that a message is sent on is below that number.
- A node subscribes to as many attestation subnets as the configuration says.
- The topics of Gloas and Heze are those of Fulu, then the four topics that Gloas adds.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Gossip.Topics

open EthLib.Base
open EthLib.Consensus
open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Topic

/-- The name of a subnet topic holds a decimal digit, from its subnet ID. -/
theorem exists_digit_subnetTopicName (base : String) (subnet : SubnetID) :
    ∃ c ∈ (subnetTopicName base subnet).toList, c.isDigit = true := by
  obtain ⟨c, member⟩ :=
    List.exists_mem_of_ne_nil _ (Nat.toDigits_ne_nil (b := 10) (n := subnet.toNat))
  refine ⟨c, ?_, Nat.isDigit_of_mem_toDigits (by decide) (by decide) member⟩
  simp [subnetTopicName, member]

/-- No name of a topic with no subnet holds a decimal digit. -/
theorem no_digit_globalTopics : ∀ topic ∈ GossipTopic.globalTopics, ∀ c ∈ topic.name.toList,
    c.isDigit = false :=
  -- Instance search would decide the inner bound by checking every character, not the list.
  @of_decide_eq_true _ (@List.decidableBAll _ _ (fun _ => List.decidableBAll _ _) _) rfl

/-- The name of a subnet topic is not the name of a topic with no subnet. -/
theorem find?_global_subnetTopicName {t : GossipTopic} {base : String} {subnet : SubnetID}
    (named : t.name = subnetTopicName base subnet) :
    GossipTopic.globalTopics.find? (·.name == t.name) = none := by
  rw [List.find?_eq_none]
  intro topic member same
  obtain ⟨c, inside, digit⟩ := exists_digit_subnetTopicName base subnet
  rw [← named, ← (beq_iff_eq.mp same)] at inside
  simp [no_digit_globalTopics topic member c inside] at digit

/--
A base name reads no subnet in the names of another base name.

Neither base, followed by `_`, may start the other.
-/
theorem parseSubnetTopicName_other {base other : String} (subnet : SubnetID)
    (differ : (base ++ "_").toList.isPrefixOf (other ++ "_").toList = false ∧
      (other ++ "_").toList.isPrefixOf (base ++ "_").toList = false) :
    parseSubnetTopicName base (subnetTopicName other subnet) = none := by
  have shape : (subnetTopicName other subnet).toList =
      (other ++ "_").toList ++ Nat.toDigits 10 subnet.toNat := by
    simp [subnetTopicName]
  -- Two prefixes of one list are comparable, and the two base names are not.
  have notPrefix : ¬ ((base ++ "_").toList <+: (other ++ "_").toList ++
      Nat.toDigits 10 subnet.toNat) := by
    intro prefixed
    rcases List.prefix_or_prefix_of_prefix prefixed (List.prefix_append _ _) with left | right
    · rw [← List.isPrefixOf_iff_prefix, differ.1] at left
      cases left
    · rw [← List.isPrefixOf_iff_prefix, differ.2] at right
      cases right
  have fails : ((base ++ "_").toList.isPrefixOf
      ((other ++ "_").toList ++ Nat.toDigits 10 subnet.toNat)) = false := by
    rwa [Bool.eq_false_iff, ne_eq, List.isPrefixOf_iff_prefix]
  simp only [parseSubnetTopicName, isPrefixOf?_eq_ite, shape, fails]
  rfl

/-- The name of every topic parses back to the topic. -/
theorem ofName?_name (topic : GossipTopic) : GossipTopic.ofName? topic.name = some topic := by
  cases topic <;>
    first
    | rfl
    | (rename_i subnet
       rw [GossipTopic.ofName?, find?_global_subnetTopicName rfl]
       simp (disch := decide) only [GossipTopic.name, GossipTopic.subnetBases,
         List.findSome?_cons, parseSubnetTopicName_subnetTopicName, Option.map_some,
         parseSubnetTopicName_other, Option.map_none])

/-- Two topics with one name are one topic. -/
theorem name_injective : Function.Injective GossipTopic.name := fun a b same => by
  have := ofName?_name a
  rw [same, ofName?_name b] at this
  exact (Option.some.inj this).symm

/-- No topic name contains `/`, so the topic string of a name parses back to it. -/
theorem slash_not_mem_name (topic : GossipTopic) : '/' ∉ topic.name.toList := by
  cases topic <;>
    first
    | decide
    | exact slash_not_mem_subnetTopicName (by decide) _

/-- The topic string of a topic, with some digest, parses back to that digest and that topic. -/
theorem parseTopic_topicString_name (digest : ForkDigest) (topic : GossipTopic) :
    parseTopic (topicString digest topic.name) = .ok (digest, topic.name) :=
  parseTopic_topicString digest (slash_not_mem_name topic)

/-- Every attestation subnet topic of a fork is below the number of attestation subnets. -/
theorem gossipTopics_beaconAttestation {config : Config} {fork : Fork} {subnet : SubnetID}
    (member : .beaconAttestation subnet ∈ config.gossipTopics fork) :
    subnet < config.attestationSubnetCount fork := by
  unfold Config.gossipTopics at member
  -- Only the attestation subnets hold an attestation topic.
  simp only [subnetTopics, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_nil_iff, reduceCtorEq, or_false, false_or] at member
  rcases member with (((((⟨a, lt, same⟩ | other) | other) | other) | other) | other) | other
  · cases same
    exact Base.Uint64.toUInt64_lt_of_lt lt
  all_goals simp [GossipTopic.gloasTopics] at other

/-- A fork lists an attestation subnet topic exactly when the subnet is below the subnet count. -/
theorem beaconAttestation_mem_gossipTopics_iff {config : Config} {fork : Fork}
    {subnet : SubnetID} :
    .beaconAttestation subnet ∈ config.gossipTopics fork ↔
      subnet < config.attestationSubnetCount fork := by
  refine ⟨gossipTopics_beaconAttestation, fun below => ?_⟩
  -- Every fork lists the attestation subnets in order, starting at zero.
  have member : .beaconAttestation subnet ∈
      subnetTopics (config.attestationSubnetCount fork) .beaconAttestation :=
    List.mem_map.mpr ⟨subnet.toNat, List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp below),
      by simp⟩
  simp [Config.gossipTopics, member]

/-- From Gloas, the topics are those of Fulu, then the four topics that Gloas adds.

The fork is before PQ, whose topics differ. -/
theorem gossipTopics_gloas {config : Config} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (beforePq : fork < .pq) :
    config.gossipTopics fork = config.gossipTopics .fusaka ++ GossipTopic.gloasTopics := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  have fusaka : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have blobs : config.blobSidecarSubnetCount fork = config.blobSidecarSubnetCount .fusaka := by
    simp (config := { decide := true }) [Config.blobSidecarSubnetCount, fusaka]
  have notPq : ¬ (.pq ≤ fork) := Nat.not_le_of_lt beforePq
  have subnets : config.attestationSubnetCount fork = config.attestationSubnetCount .fusaka := by
    simp (config := { decide := true }) [Config.attestationSubnetCount, notPq]
  simp only [Config.gossipTopics, altair, shapella, fusaka, gloas, blobs, subnets, beforePq,
    ↓reduceIte, List.append_assoc]
  simp +decide [List.append_assoc]

/-- An attestation is sent on a subnet below the number of attestation subnets of its fork. -/
theorem computeSubnetForAttestation_lt {preset : Preset} {config : Config} {fork : Fork}
    {committeesPerSlot : UInt64} {slot : Slot} {committeeIndex : CommitteeIndex}
    {subnet : SubnetID}
    (computed : computeSubnetForAttestation preset config fork committeesPerSlot slot
      committeeIndex = .ok subnet) :
    subnet < config.attestationSubnetCount fork := by
  unfold computeSubnetForAttestation at computed
  by_cases zero : config.attestationSubnetCount fork = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  · simp only [zero, ite_false, bind, Except.bind, Except.mapError, pure, Except.pure] at computed
    repeat' split at computed
    all_goals try (cases computed; done)
    cases computed
    exact UInt64.mod_lt _ (UInt64.pos_iff_ne_zero.mpr zero)

/-- A blob sidecar is sent on a subnet below the number of blob subnets of its fork. -/
theorem computeSubnetForBlobSidecar_lt {config : Config} {fork : Fork} {blobIndex : BlobIndex}
    {subnet : SubnetID}
    (computed : computeSubnetForBlobSidecar config fork blobIndex = .ok subnet) :
    subnet < config.blobSidecarSubnetCount fork := by
  unfold computeSubnetForBlobSidecar at computed
  by_cases zero : config.blobSidecarSubnetCount fork = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  · simp only [zero, ite_false, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at computed
    subst computed
    exact UInt64.mod_lt _ (UInt64.pos_iff_ne_zero.mpr zero)

/-- A data column sidecar is sent on a subnet below the number of column subnets. -/
theorem computeSubnetForDataColumnSidecar_lt {config : Config} {columnIndex : UInt64}
    {subnet : SubnetID}
    (computed : computeSubnetForDataColumnSidecar config columnIndex = .ok subnet) :
    subnet < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT := by
  unfold computeSubnetForDataColumnSidecar at computed
  by_cases zero : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  · simp only [zero, ite_false, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at computed
    subst computed
    exact UInt64.mod_lt _ (UInt64.pos_iff_ne_zero.mpr zero)

/-- The shuffle of the preset places every index below a count of at most `2^40` below it.

The preset must have at most 256 rounds.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledIndex_bounded (preset : Preset)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    ∀ i n (seed : Bytes32), i < n → n.toNat ≤ 2 ^ 40 → ∃ p,
      computeShuffledIndex preset i n seed = .ok p ∧ p < n := by
  intro i n seed lt fits
  refine ⟨_, computeShuffledIndex_eq lt (.inr fits) rounds, ?_⟩
  have bound := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
    (seed := seed) (UInt64.lt_iff_toNat_lt.mp lt)
  exact Base.Uint64.toUInt64_lt_of_lt bound

/-- A node gets the subnets per node, each below the number of attestation subnets. -/
theorem computeSubscribedSubnets_ok {preset : Preset} {config : Config}
    {nodeId : NodeID} {epoch : Epoch}
    -- The count of attestation subnets is positive.
    (count : config.attestationSubnetCount (config.consensusForkAtEpoch epoch) ≠ 0)
    -- The count of epochs in a subscription period is positive.
    (epochs : config.EPOCHS_PER_SUBNET_SUBSCRIPTION ≠ 0)
    -- The prefix has at most 40 bits: `ceil(log2 n)` for the `n` subnets, plus the extra bits.
    (bits :
      Serialization.Ssz.depthFor
          (config.attestationSubnetCount (config.consensusForkAtEpoch epoch)).toNat +
        config.ATTESTATION_SUBNET_EXTRA_BITS.toNat ≤ 40)
    -- The epoch plus one subscription period is at most 2^64.
    (period : epoch.toNat + config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat ≤ 2 ^ 64)
    -- The count of subnets per node is at most 2^63.
    (perNode : (config.subnetsPerNode (config.consensusForkAtEpoch epoch)).toNat ≤ 2 ^ 63)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    -- The computation succeeds with a list `subnets`.
    ∃ subnets, computeSubscribedSubnets preset config nodeId epoch = .ok subnets ∧
      subnets.length = (config.subnetsPerNode (config.consensusForkAtEpoch epoch)).toNat ∧
      ∀ subnet ∈ subnets,
        subnet < config.attestationSubnetCount (config.consensusForkAtEpoch epoch) := by
  obtain ⟨subnets, chosen⟩ := Networking.Proofs.Gossip.Subnet.computeSubscribedSubnets_exists
    (config := config.subnetParametersAt epoch) (nodeId := nodeId) (epoch := epoch)
    count epochs (by simp only [Config.subnetParametersAt]; omega) period
    (fun i n seed lt fits => computeShuffledIndex_bounded preset rounds i n seed lt
      (Nat.le_trans fits (Nat.pow_le_pow_right (by decide) bits)))
    perNode
  exact ⟨subnets, chosen, Networking.Proofs.Gossip.Subnet.computeSubscribedSubnets_ok chosen⟩

/-- A topic with a subnet is named by its base name and the subnet. -/
theorem name_of_mem_subnetBases {base : String}
    {topic : Networking.Gossip.SubnetID → GossipTopic}
    (member : (base, topic) ∈ GossipTopic.subnetBases) (subnet : Networking.Gossip.SubnetID) :
    (topic subnet).name = Networking.Gossip.subnetTopicName base subnet := by
  simp only [GossipTopic.subnetBases, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at member
  rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The name of a base and a subnet reads back as the topic of that subnet. -/
theorem ofName?_of_mem_subnetBases {base : String}
    {topic : Networking.Gossip.SubnetID → GossipTopic}
    (member : (base, topic) ∈ GossipTopic.subnetBases) (subnet : Networking.Gossip.SubnetID) :
    GossipTopic.ofName? (Networking.Gossip.subnetTopicName base subnet) = some (topic subnet) := by
  rw [← name_of_mem_subnetBases member, ofName?_name]

end EthLib.Consensus.Proofs.Gossip.Topics
