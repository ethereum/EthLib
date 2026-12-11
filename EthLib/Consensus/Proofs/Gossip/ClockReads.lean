module

public import EthLib.Consensus.Gossip.Seen
public import EthLib.Consensus.Gossip.Topics
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Gossip.Topics

/-!
# Proofs: gossip clock ranges, signing roots and subnet parameters

A gossip check asks whether the clock lies in a range of slots, with a disparity at both ends.

An epoch is the range of its slots.

A signature at an epoch signs the root of an object under the domain of that epoch.

The attestation subnets of an epoch follow the numbers of the fork of that epoch.

Each topic with a subnet is named by its base name, an underscore and the subnet.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- A checked sum succeeds exactly when it fits, and it is then the wrapping sum. -/
private theorem addChecked_ok_iff_eq {a b c : UInt64} :
    addChecked a b = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  rw [Uint64.addChecked_ok_iff]
  constructor
  · rintro ⟨fits, value⟩
    exact ⟨fits, UInt64.toNat_inj.mp (by rw [value, Uint64.toNat_add_of_lt fits])⟩
  · rintro ⟨fits, rfl⟩
    exact ⟨fits, Uint64.toNat_add_of_lt fits⟩

/-- A checked product succeeds exactly when it fits, and it is then the wrapping product. -/
private theorem mulChecked_ok_iff_eq {a b c : UInt64} :
    mulChecked a b = .ok c ↔ a.toNat * b.toNat < 2 ^ 64 ∧ c = a * b := by
  rw [Uint64.mulChecked_ok_iff]
  constructor
  · rintro ⟨fits, value⟩
    exact ⟨fits, UInt64.toNat_inj.mp (by rw [value, UInt64.toNat_mul, Nat.mod_eq_of_lt fits])⟩
  · rintro ⟨fits, rfl⟩
    exact ⟨fits, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]⟩

/-- A checked decrement succeeds exactly from a nonzero value, and it is then the difference. -/
private theorem subChecked_one_ok_iff {a c : UInt64} :
    subChecked a 1 = .ok c ↔ a ≠ 0 ∧ c = a - 1 := by
  rw [Uint64.subChecked_ok_iff]
  constructor
  · rintro ⟨one, value⟩
    refine ⟨fun zero => by simp [zero] at one, UInt64.toNat_inj.mp ?_⟩
    rw [value, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr one)]
  · rintro ⟨nonzero, rfl⟩
    have one : (1 : UInt64).toNat ≤ a.toNat :=
      Nat.one_le_iff_ne_zero.mpr fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero))
    exact ⟨one, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr one)⟩

namespace Store

variable {config : Config} {store : Store preset}

/-- Whether the clock is in a range of slots, from slot `s` to `r` slots after it.

A slot that starts after the clock plus the disparity `d` is out of the range.

Otherwise slot `s + r + 1` must fit in 64 bits, and so must its start time `e`.

Then `e + d` must fit in 64 bits.

The clock is then in the range when it is at most `e + d`. -/
theorem isWithinSlotRange_eq_ok_iff {slot : Slot} {slotRange currentTimeMs : UInt64}
    {within : Bool} :
    store.isWithinSlotRange config slot slotRange currentTimeMs = .ok within ↔
      (store.isFutureSlot config slot currentTimeMs = .ok true ∧ within = false) ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        slot.toNat + slotRange.toNat + 1 < 2 ^ 64 ∧
        ∃ stop, computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) = .ok stop ∧
          stop.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat < 2 ^ 64 ∧
          within = decide (currentTimeMs ≤ stop + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY)) := by
  unfold isWithinSlotRange
  rcases store.isFutureSlot config slot currentTimeMs with error | _ | _
  · simp [bind, Except.bind]
  · simp only [bind_ok_iff, mapError_ok_iff, addChecked_ok_iff_eq, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, false_and, true_and, false_or,
      exists_eq_left']
    have flip (a b : UInt64) : (!decide (a < b)) = decide (b ≤ a) := by
      simp only [← UInt64.not_le, decide_not, Bool.not_not]
    constructor
    · rintro ⟨_, ⟨_, ⟨fit, rfl⟩, fits, rfl⟩, stop, time, _, ⟨room, rfl⟩, rfl⟩
      refine ⟨?_, stop, time, room, flip _ _⟩
      rw [toNat_add_of_lt fit] at fits
      simpa using fits
    · rintro ⟨fits, stop, time, room, rfl⟩
      have fit : slot.toNat + slotRange.toNat < 2 ^ 64 := by omega
      refine ⟨_, ⟨_, ⟨fit, rfl⟩, ?_, rfl⟩, stop, time, _, ⟨room, rfl⟩, flip _ _⟩
      rw [toNat_add_of_lt fit]
      simpa using fits
  · simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- Whether the clock is in an epoch `e` is the test of its range of slots.

It runs from the first slot of `e` to `SLOTS_PER_EPOCH - 1` slots after it.

The first slot must fit in 64 bits, and an epoch must have a slot. -/
theorem isWithinEpoch_eq_ok_iff {epoch : Epoch} {currentTimeMs : UInt64} {within : Bool} :
    store.isWithinEpoch config epoch currentTimeMs = .ok within ↔
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧ preset.SLOTS_PER_EPOCH ≠ 0 ∧
        store.isWithinSlotRange config (epoch * preset.SLOTS_PER_EPOCH)
          (preset.SLOTS_PER_EPOCH - 1) currentTimeMs = .ok within := by
  simp only [isWithinEpoch, computeStartSlotAtEpoch, bind_ok_iff, mapError_ok_iff,
    mulChecked_ok_iff_eq, subChecked_one_ok_iff]
  constructor
  · rintro ⟨_, ⟨fits, rfl⟩, _, ⟨nonzero, rfl⟩, within⟩
    exact ⟨fits, nonzero, within⟩
  · rintro ⟨fits, nonzero, within⟩
    exact ⟨_, ⟨fits, rfl⟩, _, ⟨nonzero, rfl⟩, within⟩

end Store

/-- The signing root at an epoch is computed exactly when:

- the domain of the domain type at that epoch is computed in the state;
- and the signing root of the object under that domain is computed, and is the root. -/
theorem signingRootAtEpoch_eq_ok_iff {α : Type} [Serialization.Ssz.SszType α] {config : Config}
    {state : BeaconState preset fork} {domainType : DomainType} {epoch : Epoch} {object : α}
    {root : Root} :
    signingRootAtEpoch config state domainType epoch object = .ok root ↔
      ∃ domain, getDomain config state domainType (some epoch) = .ok domain ∧
        computeSigningRoot object domain = .ok root := by
  simp only [signingRootAtEpoch, bind_ok_iff, mapError_ok_iff]

/-- From PQ, the subnet parameters take the number of subnets of PQ.

They also take its number of subnets per node. -/
theorem subnetParametersAt_of_pq {config : Config} {epoch : Epoch}
    (pq : .pq ≤ config.forkAtEpoch epoch) :
    config.subnetParametersAt epoch = { config.toSubnetParameters with
      ATTESTATION_SUBNET_COUNT := config.ATTESTATION_SUBNET_COUNT_PQ
      SUBNETS_PER_NODE := config.SUBNETS_PER_NODE_PQ } := by
  simp only [Config.subnetParametersAt, Config.attestationSubnetCount, Config.subnetsPerNode,
    pq, ↓reduceIte]

/-- In an epoch before PQ, the subnet parameters are those of the configuration. -/
theorem subnetParametersAt_of_lt_pq {config : Config} {epoch : Epoch}
    (before : config.forkAtEpoch epoch < .pq) :
    config.subnetParametersAt epoch = config.toSubnetParameters := by
  have notPq : ¬ .pq ≤ config.forkAtEpoch epoch := Nat.not_le.mpr before
  simp only [Config.subnetParametersAt, Config.attestationSubnetCount, Config.subnetsPerNode,
    notPq, ↓reduceIte]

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
  rw [← name_of_mem_subnetBases member, Proofs.Gossip.Topics.ofName?_name]

end EthLib.Consensus
