module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Networking.Gossip.Subnet
public import Mathlib.Data.Nat.ModEq
import EthLib.Base.Proofs.CodeInjective

/-!
# `Networking.Proofs.Gossip.Subnet`

What the choice of attestation subnets returns.

Each result holds for every shuffle, so it does not depend on how the consensus layer shuffles.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Subnet

open EthLib.Networking.Gossip

variable {ε : Type} {config : SubnetParameters}
  {shuffle : (index count : UInt64) → (seed : Base.Bytes32) → Except ε UInt64}
  {nodeId : NodeID} {epoch : UInt64}

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Gossip.SubnetError.code_injective
    (e₁ e₂ : SubnetError ε) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective SubnetError.code

/-- Every subnet is below the number of subnets. -/
theorem computeSubscribedSubnet_lt {index : UInt64} {subnet : SubnetID}
    (h : computeSubscribedSubnet config shuffle nodeId epoch index = .ok subnet) :
    subnet < config.ATTESTATION_SUBNET_COUNT := by
  have count : config.ATTESTATION_SUBNET_COUNT ≠ 0 := by
    intro zero
    simp [computeSubscribedSubnet, computeShuffledPrefix, computeAttestationSubnetPrefixBits, zero,
      bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  have positive : 0 < config.ATTESTATION_SUBNET_COUNT.toNat :=
    Nat.pos_of_ne_zero fun zero => count (UInt64.toNat_inj.mp (by simpa using zero))
  unfold computeSubscribedSubnet computeShuffledPrefix at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    Except.mapError] at h
  repeat' split at h
  all_goals try (cases h; done)
  simp only [Except.ok.injEq] at h
  subst h
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]
  exact Nat.mod_lt _ positive

/-- A node gets as many subnets as the subnets per node, each below the number of subnets. -/
theorem computeSubscribedSubnets_ok {subnets : List SubnetID}
    (h : computeSubscribedSubnets config shuffle nodeId epoch = .ok subnets) :
    subnets.length = config.SUBNETS_PER_NODE.toNat ∧
      ∀ subnet ∈ subnets, subnet < config.ATTESTATION_SUBNET_COUNT := by
  have length := Base.mapM_ok_length h
  have from_index := Base.mapM_ok_mem h
  refine ⟨by simpa using length, fun subnet member => ?_⟩
  obtain ⟨_, _, ok⟩ := from_index subnet member
  exact computeSubscribedSubnet_lt ok

/-- A prefix of `b` bits of a node ID is below `2^b`. -/
theorem nodePrefix_lt (nodeId : NodeID) {bits : Nat} (h : bits ≤ NODE_ID_BITS) :
    nodeId.toNat >>> (NODE_ID_BITS - bits) < 2 ^ bits := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    Nat.add_sub_cancel' h]
  exact nodeId.isLt

/-- The choice of one subnet succeeds when the parameters fit and the shuffle succeeds. -/
theorem computeSubscribedSubnet_exists {index : UInt64}
    -- The count of attestation subnets is nonzero.
    (count : config.ATTESTATION_SUBNET_COUNT ≠ 0)
    -- The epochs per subscription are nonzero.
    (epochs : config.EPOCHS_PER_SUBNET_SUBSCRIPTION ≠ 0)
    -- The number `b` of prefix bits, the subnet count's depth plus extra bits, is less than 64.
    (bits : Serialization.Ssz.depthFor config.ATTESTATION_SUBNET_COUNT.toNat +
      config.ATTESTATION_SUBNET_EXTRA_BITS.toNat < 64)
    -- The epoch plus the epochs per subscription is at most `2^64`.
    (period : epoch.toNat + config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat ≤ 2 ^ 64)
    -- The shuffle maps an index below `n` to a position below `n`, for any `n` at most `2^b`.
    (shuffled : ∀ i n seed, i < n → n.toNat ≤ 2 ^ (Serialization.Ssz.depthFor
      config.ATTESTATION_SUBNET_COUNT.toNat + config.ATTESTATION_SUBNET_EXTRA_BITS.toNat) →
      ∃ p, shuffle i n seed = .ok p ∧ p < n)
    -- The index is at most `2^63`.
    (small : index.toNat ≤ 2 ^ 63) :
    -- The choice returns a subnet.
    ∃ subnet, computeSubscribedSubnet config shuffle nodeId epoch index = .ok subnet := by
  have prefixBits : computeAttestationSubnetPrefixBits (ε := ε) config =
      .ok (Serialization.Ssz.depthFor config.ATTESTATION_SUBNET_COUNT.toNat +
        config.ATTESTATION_SUBNET_EXTRA_BITS.toNat) := by
    simp [computeAttestationSubnetPrefixBits, count, pure, Except.pure]
  generalize Serialization.Ssz.depthFor config.ATTESTATION_SUBNET_COUNT.toNat +
    config.ATTESTATION_SUBNET_EXTRA_BITS.toNat = b at prefixBits bits shuffled
  have below : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) bits
  have nodePrefix : nodeId.toNat >>> (NODE_ID_BITS - b) < 2 ^ b :=
    nodePrefix_lt nodeId (by unfold NODE_ID_BITS; omega)
  have offset :
      nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat <
        config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun zero => epochs (UInt64.toNat_inj.mp (by simpa using zero)))
  have toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have key := fun seed => shuffled (nodeId.toNat >>> (NODE_ID_BITS - b)).toUInt64
    (2 ^ b).toUInt64 seed (by
      rw [UInt64.lt_iff_toNat_lt, toNat_of_lt (by omega), toNat_of_lt below]
      exact nodePrefix) (toNat_of_lt below).le
  have bitsFit : ¬64 ≤ b := by omega
  have half : 2 ^ b ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have shifted := Base.Uint64.addChecked_of_lt (a := epoch)
    (b := (nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat).toUInt64)
    (by rw [toNat_of_lt (by omega)]; omega)
  unfold computeSubscribedSubnet computeShuffledPrefix
  simp only [prefixBits, bind, Except.bind, pure, Except.pure, Except.mapError, epochs, bitsFit,
    shifted, ↓reduceIte]
  split
  · rename_i e he
    split at he
    · rename_i e' he'
      obtain ⟨p, hp, _⟩ := key _
      rw [hp] at he'
      cases he'
    · cases he
  · rename_i p hp
    split at hp
    · cases hp
    · rename_i p' hp'
      cases hp
      obtain ⟨q, hq, hqn⟩ := key _
      rw [hq] at hp'
      cases hp'
      rw [UInt64.lt_iff_toNat_lt, toNat_of_lt below] at hqn
      rw [Base.Uint64.addChecked_of_lt (by omega)]
      exact ⟨_, rfl⟩

/-- The choice of the subnets of a node succeeds when the parameters fit and the shuffle does. -/
theorem computeSubscribedSubnets_exists
    -- The count of attestation subnets is nonzero.
    (count : config.ATTESTATION_SUBNET_COUNT ≠ 0)
    -- The epochs per subscription are nonzero.
    (epochs : config.EPOCHS_PER_SUBNET_SUBSCRIPTION ≠ 0)
    -- The number `b` of prefix bits, the subnet count's depth plus extra bits, is less than 64.
    (bits : Serialization.Ssz.depthFor config.ATTESTATION_SUBNET_COUNT.toNat +
      config.ATTESTATION_SUBNET_EXTRA_BITS.toNat < 64)
    -- The epoch plus the epochs per subscription is at most `2^64`.
    (period : epoch.toNat + config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat ≤ 2 ^ 64)
    -- The shuffle maps an index below `n` to a position below `n`, for any `n` at most `2^b`.
    (shuffled : ∀ i n seed, i < n → n.toNat ≤ 2 ^ (Serialization.Ssz.depthFor
      config.ATTESTATION_SUBNET_COUNT.toNat + config.ATTESTATION_SUBNET_EXTRA_BITS.toNat) →
      ∃ p, shuffle i n seed = .ok p ∧ p < n)
    -- The subnets per node are at most `2^63`.
    (perNode : config.SUBNETS_PER_NODE.toNat ≤ 2 ^ 63) :
    -- The choice returns the subnets.
    ∃ subnets, computeSubscribedSubnets config shuffle nodeId epoch = .ok subnets :=
  Base.mapM_exists_ok fun index member =>
    computeSubscribedSubnet_exists count epochs bits period shuffled (by
      have := List.mem_range.mp member
      have := config.SUBNETS_PER_NODE.toNat_lt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)

/-! ## Subscription periods -/

/-- Two epochs in one subscription period of a node give the node one shuffled prefix.

The offset of a node is its ID modulo the epochs per subscription.

The period is the epoch plus the node's offset, divided by the epochs per subscription.

With zero epochs per subscription, both sides are the same error at every epoch. -/
theorem computeShuffledPrefix_eq_of_period_eq {first second : UInt64}
    -- The first epoch plus the node's offset is below `2^64`.
    (firstFits : first.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat < 2 ^ 64)
    -- The second epoch plus the node's offset is below `2^64`.
    (secondFits :
      second.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat < 2 ^ 64)
    -- The two epochs plus the offset have one quotient by the epochs per subscription.
    (samePeriod :
      (first.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat) /
          config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat =
        (second.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat) /
          config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat) :
    -- The shuffled prefix is the same at both epochs, or the same error.
    computeShuffledPrefix config shuffle nodeId first =
      computeShuffledPrefix config shuffle nodeId second := by
  by_cases epochs : config.EPOCHS_PER_SUBNET_SUBSCRIPTION = 0
  · simp [computeShuffledPrefix, epochs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  have offsetToNat :
      (UInt64.ofNat (nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat)).toNat =
        nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat := by
    have below := Nat.mod_lt nodeId.toNat
      (Nat.pos_of_ne_zero fun zero => epochs (UInt64.toNat_inj.mp (by simpa using zero)))
    have := config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat_lt
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have period :
      (first + UInt64.ofNat (nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat)) /
          config.EPOCHS_PER_SUBNET_SUBSCRIPTION =
        (second + UInt64.ofNat (nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat)) /
          config.EPOCHS_PER_SUBNET_SUBSCRIPTION := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, UInt64.toNat_div,
      Base.Uint64.toNat_add_of_lt (by rw [offsetToNat]; exact firstFits),
      Base.Uint64.toNat_add_of_lt (by rw [offsetToNat]; exact secondFits), offsetToNat]
    exact samePeriod
  have firstSum := Base.Uint64.addChecked_of_lt (a := first) (by rw [offsetToNat]; exact firstFits)
  have secondSum :=
    Base.Uint64.addChecked_of_lt (a := second) (by rw [offsetToNat]; exact secondFits)
  simp only [computeShuffledPrefix, Nat.toUInt64, epochs, ↓reduceIte, bind, Except.bind, firstSum,
    secondSum, Except.mapError, period]

/-- Two epochs in one subscription period of a node give the node the same subnets.

The offset of a node is its ID modulo the epochs per subscription.

Without overflow, subnets change only at an epoch that the offset moves to a period start. -/
theorem computeSubscribedSubnets_eq_of_period_eq {first second : UInt64}
    -- The first epoch plus the node's offset is below `2^64`.
    (firstFits : first.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat < 2 ^ 64)
    -- The second epoch plus the node's offset is below `2^64`.
    (secondFits :
      second.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat < 2 ^ 64)
    -- The two epochs plus the offset have one quotient by the epochs per subscription.
    (samePeriod :
      (first.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat) /
          config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat =
        (second.toNat + nodeId.toNat % config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat) /
          config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat) :
    -- The subnets are the same at both epochs, or the same error.
    computeSubscribedSubnets config shuffle nodeId first =
      computeSubscribedSubnets config shuffle nodeId second := by
  simp only [computeSubscribedSubnets, computeSubscribedSubnet,
    computeShuffledPrefix_eq_of_period_eq firstFits secondFits samePeriod]

/-! ## Distinct subnets -/

/-- The choice returns a subnet exactly when the shuffled prefix plus the index fits in 64 bits.

The subnet is then that sum modulo the count. -/
theorem computeSubscribedSubnet_eq_ok_iff {index : UInt64} {subnet : SubnetID} :
    computeSubscribedSubnet config shuffle nodeId epoch index = .ok subnet ↔
      ∃ permuted, computeShuffledPrefix config shuffle nodeId epoch = .ok permuted ∧
        permuted.toNat + index.toNat < 2 ^ 64 ∧
        subnet.toNat = (permuted.toNat + index.toNat) % config.ATTESTATION_SUBNET_COUNT.toNat := by
  rw [computeSubscribedSubnet, Base.bind_ok_iff]
  apply exists_congr
  intro permuted
  apply and_congr_right
  intro _
  have mapError_ok {sum : UInt64} :
      (Base.Uint64.addChecked permuted index).mapError
          (fun _ => SubnetError.subnetOverflow permuted index)
        = (.ok sum : Except (SubnetError ε) UInt64) ↔
        Base.Uint64.addChecked permuted index = .ok sum := by
    cases Base.Uint64.addChecked permuted index <;> simp [Except.mapError]
  simp only [Base.bind_ok_iff, mapError_ok, Base.Uint64.addChecked_ok_iff, pure, Except.pure,
    Except.ok.injEq]
  constructor
  · rintro ⟨sum, ⟨fits, hsum⟩, rfl⟩
    exact ⟨fits, by rw [UInt64.toNat_mod, hsum]⟩
  · rintro ⟨fits, hsubnet⟩
    refine ⟨permuted + index, ⟨fits, Base.Uint64.toNat_add_of_lt fits⟩, ?_⟩
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, Base.Uint64.toNat_add_of_lt fits, hsubnet]

/-- Once the choice returns a subnet for one index, every index shares one shuffled prefix.

For each index, the choice returns a subnet exactly when the prefix plus the index is below 2^64.

The subnet is then that sum modulo the count. -/
theorem exists_prefix_of_computeSubscribedSubnet_eq_ok {index : UInt64} {subnet : SubnetID}
    (h : computeSubscribedSubnet config shuffle nodeId epoch index = .ok subnet) :
    ∃ permuted : UInt64, ∀ (index' : UInt64) (subnet' : SubnetID),
      computeSubscribedSubnet config shuffle nodeId epoch index' = .ok subnet' ↔
        permuted.toNat + index'.toNat < 2 ^ 64 ∧
        subnet'.toNat =
          (permuted.toNat + index'.toNat) % config.ATTESTATION_SUBNET_COUNT.toNat := by
  obtain ⟨permuted, hp, -⟩ := computeSubscribedSubnet_eq_ok_iff.mp h
  refine ⟨permuted, fun index' subnet' => ?_⟩
  rw [computeSubscribedSubnet_eq_ok_iff]
  constructor
  · rintro ⟨q, hq, rest⟩
    rw [hp] at hq
    cases hq
    exact rest
  · exact fun rest => ⟨permuted, hp, rest⟩

/-- A node gets distinct subnets when it takes no more subnets than there are. -/
theorem computeSubscribedSubnets_nodup {subnets : List SubnetID}
    (h : computeSubscribedSubnets config shuffle nodeId epoch = .ok subnets)
    (few : config.SUBNETS_PER_NODE ≤ config.ATTESTATION_SUBNET_COUNT) : subnets.Nodup := by
  have length := Base.mapM_ok_length h
  simp only [List.length_range] at length
  have perNode := config.SUBNETS_PER_NODE.toNat_lt
  have hfew := UInt64.le_iff_toNat_le.mp few
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij equal
  -- Both subnets come from the one shared prefix, at the indices `i` and `j`.
  have hi' : i < config.SUBNETS_PER_NODE.toNat := length ▸ hi
  have hj' : j < config.SUBNETS_PER_NODE.toNat := length ▸ hj
  have atI := Base.mapM_ok_getElem h i (by simpa using hi')
  have atJ := Base.mapM_ok_getElem h j (by simpa using hj')
  simp only [List.getElem_range] at atI atJ
  obtain ⟨p, hp, -, eqI⟩ := computeSubscribedSubnet_eq_ok_iff.mp atI
  obtain ⟨q, hq, -, eqJ⟩ := computeSubscribedSubnet_eq_ok_iff.mp atJ
  rw [hp] at hq
  cases hq
  have small {k : Nat} (hk : k < config.SUBNETS_PER_NODE.toNat) : k.toUInt64.toNat = k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [small hi'] at eqI
  rw [small hj'] at eqJ
  -- Two indices below the count with one remainder are equal.
  have modEq : p.toNat + i ≡ p.toNat + j [MOD config.ATTESTATION_SUBNET_COUNT.toNat] := by
    unfold Nat.ModEq
    rw [← eqI, ← eqJ, equal]
  have := (Nat.ModEq.add_left_cancel' _ modEq).eq_of_lt_of_lt (by omega) (by omega)
  omega

end EthLib.Networking.Proofs.Gossip.Subnet
