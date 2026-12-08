module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginDrift
public import EthLib.Consensus.Proofs.DirectSafety.Apriori

/-!
# The honest fall of the margin drift from the a priori drift

The drift reserve charges three times the fall of the unslashed active stake of honest validators.

The direct-safety bound already charges such falls over a window read from one state.

It charges the stake lost by the keys unslashed and active at that state.

It also charges the stake that has just left the active set.

So the a priori drift read at the source bounds twice the honest fall over four epochs.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {J : Set ValidatorIndex}

open Classical in
/-- The fall at one position of the source is within the loss and the boundary part of its key.

The key is that of the source's validator at the position, unslashed and active there. -/
private theorem fall_at_le {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (sourceKeys : PubkeysDistinct source) (stateKeys : PubkeysDistinct state)
    (indexable : source.RegistryIndexable) (indexableState : state.RegistryIndexable)
    {v : ValidatorIndex} (member : v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset)
    (clean : (slashedFlagAt state v.toNat).getD false = false) :
    ∃ a : Validator, source.validators.data[v.toNat]? = some a ∧
      a.pubkey ∈ (DirectSafety.unslashedKeys source).filter
        (¬ DirectSafety.SlashedAt state ·) ∧
      unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v ≤
        (DirectSafety.effectiveWeight source a.pubkey - supported (DirectSafety.recentKeys state)
          (DirectSafety.effectiveWeight state) a.pubkey) +
        supported (DirectSafety.recentKeys state \ DirectSafety.activeKeys state)
          (DirectSafety.effectiveWeight state) a.pubkey := by
  classical
  obtain ⟨a, found, active, unslashed⟩ :=
    (mem_unslashedActiveBalances_iff indexable).mp (List.mem_toFinset.mp member)
  -- The run keeps the key of the source at its position.
  obtain ⟨w, foundW, key⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps (Nat.lt_or_ge _ _)).1 found
  have cleanW : w.slashed = false := by simpa [slashedFlagAt, foundW] using clean
  have memberA : a ∈ source.validators.data.toList := by
    simpa using Array.mem_of_getElem? found
  have memberW : w ∈ state.validators.data.toList := by
    simpa using Array.mem_of_getElem? foundW
  have weightA : DirectSafety.effectiveWeight source a.pubkey = balanceAt source v.toNat := by
    rw [DirectSafety.effectiveWeight_of_member sourceKeys memberA]
    simp [balanceAt, found]
  have weightW : DirectSafety.effectiveWeight state a.pubkey = balanceAt state v.toNat := by
    rw [← key, DirectSafety.effectiveWeight_of_member stateKeys memberW]
    simp [balanceAt, foundW]
  have before : unslashedActiveBalanceAt source v = balanceAt source v.toNat := by
    simp only [unslashedActiveBalanceAt, member, ↓reduceIte]
  refine ⟨a, found, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (DirectSafety.mem_keysAt_epoch_of_indexable indexable _ _).mpr
      ⟨v.toNat, a, found, rfl, active⟩
  · exact DirectSafety.not_slashedAt sourceKeys memberA unslashed
  · exact key ▸ DirectSafety.not_slashedAt stateKeys memberW cleanW
  rw [before]
  cases activeW : isActiveValidator w (getCurrentEpoch state) with
  | true =>
    -- Still active: the loss of the key already counts the fall.
    have after : unslashedActiveBalanceAt state v = balanceAt state v.toNat := by
      simp only [unslashedActiveBalanceAt, List.mem_toFinset.mpr
        (mem_unslashedActiveBalances_of_found foundW activeW cleanW), ↓reduceIte]
    rw [after, weightA]
    unfold supported
    split_ifs <;> omega
  | false =>
    -- Inactive at the reached state: the key is not active, so a recent key is on the boundary.
    have absent : a.pubkey ∉ DirectSafety.activeKeys state := by
      intro present
      obtain ⟨i, u, foundU, keyU, activeU⟩ :=
        (DirectSafety.mem_keysAt_epoch_of_indexable indexableState _ _).mp present
      have same := stateKeys.index_eq foundU foundW (keyU.trans key.symm)
      rw [same, foundW] at foundU
      cases foundU
      rw [activeW] at activeU
      cases activeU
    rw [weightA]
    unfold supported
    split_ifs with recent boundary
    · omega
    · exact absurd (Finset.mem_sdiff.mpr ⟨recent, absent⟩) boundary
    all_goals omega

open Classical in
/-- The honest fall of a state reached from the source is within the loss and the boundary stake.

The keys are distinct, and each position of both registries fits a 64-bit index.

Every validator counted is unslashed at the reached state. -/
private theorem fall_le_loss_add_boundary {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (sourceKeys : PubkeysDistinct source) (stateKeys : PubkeysDistinct state)
    (indexable : source.RegistryIndexable) (indexableState : state.RegistryIndexable)
    {p : Finset ValidatorIndex}
    (clean : ∀ v ∈ p, (slashedFlagAt state v.toNat).getD false = false) :
    stake (fun v => unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v) p ≤
      DirectSafety.referenceLoss ⟨fork, source⟩ ⟨fork, state⟩ +
        DirectSafety.boundaryStake ⟨fork, state⟩ := by
  set U := ((unslashedActiveBalances source).map (·.1)).toFinset
  set fall := fun v => unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v
  set loss := fun k => DirectSafety.effectiveWeight source k -
    supported (DirectSafety.recentKeys state) (DirectSafety.effectiveWeight state) k
  set edge := fun k => supported (DirectSafety.recentKeys state \ DirectSafety.activeKeys state)
    (DirectSafety.effectiveWeight state) k
  let key : ValidatorIndex → Cryptography.Bls.BLSPubkey := fun v =>
    ((source.validators.data[v.toNat]?).map (·.pubkey)).getD default
  -- Only the positions unslashed and active at the source can fall.
  have restrict : stake fall p ≤ ∑ v ∈ p.filter (· ∈ U), fall v := by
    unfold stake
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with inside
    · exact le_rfl
    · have out : unslashedActiveBalanceAt source v = 0 :=
        ite_eq_right_of_eq_false _ _ (eq_false inside)
      simp only [fall, out, Nat.zero_sub, le_refl]
  -- Each position that can fall weighs at most the loss and the boundary part of its key.
  have pointwise : ∑ v ∈ p.filter (· ∈ U), fall v ≤
      ∑ v ∈ p.filter (· ∈ U), (loss (key v) + edge (key v)) := by
    refine Finset.sum_le_sum fun v member => ?_
    obtain ⟨inP, inU⟩ := Finset.mem_filter.mp member
    obtain ⟨a, found, -, bound⟩ :=
      fall_at_le run sourceKeys stateKeys indexable indexableState inU (clean v inP)
    simp only [key, found, Option.map_some, Option.getD_some]
    exact bound
  -- Distinct keys of the source give distinct positions distinct keys.
  have image : ∑ k ∈ (p.filter (· ∈ U)).image key, (loss k + edge k) =
      ∑ v ∈ p.filter (· ∈ U), (loss (key v) + edge (key v)) := by
    refine Finset.sum_image fun v one w two same => ?_
    obtain ⟨a, foundA, -⟩ := (mem_unslashedActiveBalances_iff indexable).mp
      (List.mem_toFinset.mp (Finset.mem_filter.mp one).2)
    obtain ⟨b, foundB, -⟩ := (mem_unslashedActiveBalances_iff indexable).mp
      (List.mem_toFinset.mp (Finset.mem_filter.mp two).2)
    have keys : a.pubkey = b.pubkey := by
      simpa only [key, foundA, foundB, Option.map_some, Option.getD_some] using same
    exact UInt64.toNat_inj.mp (sourceKeys.index_eq foundA foundB keys)
  -- The keys reached are charged by the loss.
  have lossPart : ∑ k ∈ (p.filter (· ∈ U)).image key, loss k ≤
      DirectSafety.referenceLoss ⟨fork, source⟩ ⟨fork, state⟩ := by
    unfold DirectSafety.referenceLoss
    refine Finset.sum_le_sum_of_subset fun k reached => ?_
    obtain ⟨v, member, rfl⟩ := Finset.mem_image.mp reached
    obtain ⟨inP, inU⟩ := Finset.mem_filter.mp member
    obtain ⟨a, found, charged, -⟩ :=
      fall_at_le run sourceKeys stateKeys indexable indexableState inU (clean v inP)
    simp only [key, found, Option.map_some, Option.getD_some]
    exact charged
  -- Their boundary parts sit inside the boundary stake.
  have edgePart : ∑ k ∈ (p.filter (· ∈ U)).image key, edge k ≤
      DirectSafety.boundaryStake ⟨fork, state⟩ := by
    unfold DirectSafety.boundaryStake stake
    simp only [edge, supported]
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  rw [Finset.sum_add_distrib] at image
  omega

/-- The a priori drift read at the source pays twice the honest fall within four epochs.

A run from a genesis state reaches the source, before Gloas.

The guard of the bound holds at the source, for the window up to four epochs after it. -/
theorem runFallWithin_of_drift {g : ForkedBeaconState preset} {source : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, source⟩)
    (genesis : Genesis (config := config) (checks := checks) g)
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (early : fork < .glamsterdam)
    (guard : DirectSafety.Apriori.aprioriGuardAt config ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3)) :
    RunFallWithin (config := config) (checks := checks) (J := J) source
      (DirectSafety.Apriori.drift (config := config) ⟨fork, source⟩
        ((getCurrentEpoch source).toNat + 3) / 2) := by
  intro state run gap clean p honest
  obtain ⟨tail⟩ := run
  have bound := DirectSafety.stateDrift_le_drift shared tail genesis parameters caps aligned
    twoSlots early (high := (getCurrentEpoch source).toNat + 3) (by omega) guard
  have fall := fall_le_loss_add_boundary tail
    (shared.pubkeysDistinct genesis (Nat.lt_trans early (by decide)))
    ((shared.append tail).pubkeysDistinct genesis (Nat.lt_trans early (by decide)))
    (BeaconState.RegistryWithinLimit.indexable (BeaconState.registryWithinLimit_of_lt early source))
    (BeaconState.RegistryWithinLimit.indexable (BeaconState.registryWithinLimit_of_lt early state))
    fun v member => clean v (honest v member)
  unfold DirectSafety.stateDrift at bound
  omega

end EthLib.Consensus.Models.Network
