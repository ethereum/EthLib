module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
import EthLib.Consensus.Proofs.Transition.RootLinks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Accountable stake for many distinct checkpoint roots at one epoch

`n` runs from one genesis share a prefix up to `x`.

Their views report pairwise distinct justified or finalized checkpoint roots at one epoch.

The stake weighed is the unslashed active stake at `x`.

For `n ≥ 2` and no drift, keys with evidence hold `(2n - 3) / (3n - 3)` of it or more.

The bound charges each branch its own observed drift and needs no hash assumption.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Transfer a two-thirds quorum at `y` back to `x`, separating accountable keys and drift. -/
private theorem two_mul_unslashed_le_accountable_add_rest
    {x y : ForkedBeaconState preset} {q bad : Finset BLSPubkey}
    -- The voters are recent unslashed keys at the call.
    (inside : q ⊆ recentKeys y.state)
    -- They hold at least two thirds of the active stake at the call.
    (count : 2 * stake (effectiveWeight y.state) (activeKeys y.state) ≤
      3 * stake (effectiveWeight y.state) q)
    -- The accountable set includes all reference keys slashed by then.
    (covered : ∀ k ∈ unslashedKeys x.state, SlashedAt y.state k → k ∈ bad) :
    -- At the split, count accountable keys and remaining voters separately, allowing for drift.
    2 * stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
      3 * stake (effectiveWeight x.state) bad +
      3 * stake (effectiveWeight x.state) (q ∩ (unslashedKeys x.state \ bad)) +
      stateDrift x y := by
  classical
  let w := effectiveWeight x.state
  let v := effectiveWeight y.state
  let R := unslashedKeys x.state
  let S := recentKeys y.state
  let F := R.filter (¬ SlashedAt y.state ·)
  have recent : 2 * stake v S ≤ 3 * stake v q + 2 * boundaryStake y := by
    have split := stake_add_stake_sdiff (w := v) S (activeKeys y.state)
    change 2 * stake v (activeKeys y.state) ≤ 3 * stake v q at count
    change 2 * stake v S ≤ 3 * stake v q + 2 * stake v (S \ activeKeys y.state)
    omega
  -- Removing slashed keys from the reference changes no weight on the recent keys.
  have gain : (∑ k ∈ S, (v k - supported F w k)) = referenceGain x y := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have fresh := (Finset.mem_filter.mp hk).2
    simp [supported, F, fresh, R, w, v]
  have charged : 2 * stake w F ≤ 3 * stake w (q ∩ F) + stateDrift x y := by
    have change := stake_add_weightChange_supported F S w v
    rw [gain] at change
    have bound :=
      two_mul_stake_le_add_weightChange (L := S) (w₀ := supported F w) inside recent
    have split := stake_add_stake_sdiff (w := supported F w) S F
    simp only [stake_supported, Finset.inter_self] at split bound change
    change 2 * stake w F ≤ 3 * stake w (q ∩ F) +
      (2 * (∑ k ∈ F, (w k - supported S v k)) + referenceGain x y + 2 * boundaryStake y)
    omega
  have cover : (q ∩ F) ∪ (R \ F) ⊆ bad ∪ (q ∩ (R \ bad)) := by
    intro k hk
    by_cases known : k ∈ bad
    · exact Finset.mem_union_left _ known
    rcases Finset.mem_union.mp hk with member | member
    · obtain ⟨vote, ref⟩ := Finset.mem_inter.mp member
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨vote, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ref).1, known⟩⟩)
    · obtain ⟨ref, gone⟩ := Finset.mem_sdiff.mp member
      exact (gone (Finset.mem_filter.mpr ⟨ref, fun h => known (covered k ref h)⟩)).elim
  have dis : Disjoint (q ∩ F) (R \ F) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have total := (stake_mono (w := w) cover).trans (stake_union_le _ _)
  have exactSum : stake w ((q ∩ F) ∪ (R \ F)) = stake w (q ∩ F) + stake w (R \ F) :=
    Finset.sum_union dis
  have split : stake w (R \ F) + stake w F = stake w R :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  change 2 * stake w R ≤ 3 * stake w bad + 3 * stake w (q ∩ (R \ bad)) + stateDrift x y
  omega

/-- Distinct checkpoint roots at one epoch across branches need stake of keys with evidence. -/
theorem accountable_stake_many_branches {n : Nat} {g x : ForkedBeaconState preset}
    -- The common prefix ends at the state that weighs the keys.
    (shared : Run config checks g x) {tip : Fin n → ForkedBeaconState preset}
    -- Each tail supplies a terminal view: its last state, or one justification step on it.
    (tail : ∀ i, Run config checks x (tip i)) (view : ∀ i, TerminalView (tip i))
    -- The preset meets the direct safety conditions and genesis comes from deposits.
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- Each run meets the stake floor at epoch calls through the following epoch.
    {epoch : Epoch} (enough : ∀ i, EnoughStake (shared.append (tail i)) epoch.toNat)
    -- A pulled view also meets the floor when its extra step needs it.
    (floor : ∀ i, (view i).enough epoch.toNat)
    -- Select one justified or finalized checkpoint from each view.
    (checkpoint : Fin n → Checkpoint)
    -- Each selected checkpoint is a justified or finalized field of its view.
    (field : ∀ i, checkpoint i = (view i).state.previousJustifiedCheckpoint ∨
      checkpoint i = (view i).state.currentJustifiedCheckpoint ∨
      checkpoint i = (view i).state.finalizedCheckpoint)
    -- All selected checkpoints have the same epoch.
    (same : ∀ i, (checkpoint i).epoch = epoch)
    -- All selected checkpoints have pairwise distinct roots.
    (distinct : Function.Injective fun i => (checkpoint i).root) :
    -- Count a single set of active keys that were unslashed at the split.
    ∃ bad : Finset BLSPubkey, bad ⊆ unslashedKeys x.state ∧
      -- A tail slashing names the key, or two runs accepted a double vote for it.
      (∀ k ∈ bad, (∃ i, (tail i).SlashingEvidence k) ∨
        ∃ i j, i ≠ j ∧ ∃ a b, (shared.append (tail i)).Accepted k a ∧
          (shared.append (tail j)).Accepted k b ∧ a.target = checkpoint i ∧
          b.target = checkpoint j ∧ isSlashableAttestationData a b = true) ∧
      -- Weigh each key once and charge each tail its own observed drift.
      (2 * n - 3) * stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * (n - 1) * stake (effectiveWeight x.state) bad +
        ∑ i, derivedDrift epoch.toNat (tail i) := by
  classical
  by_cases few : n < 2
  · refine ⟨∅, Finset.empty_subset _, fun k hk => (Finset.notMem_empty k hk).elim, ?_⟩
    simp [show 2 * n - 3 = 0 by omega]
  have many : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have different : (checkpoint i₀).root ≠ (checkpoint i₁).root :=
    distinct.ne (by simp [i₀, i₁])
  have incoming (i : Fin n) :
      checkpoint i = { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 } ∨
      ∃ q : ViewQuorum (shared.append (tail i)) (view i), q.target = checkpoint i := by
    rcases or_assoc.mpr (field i) with justified | final
    · exact view_justified_fields _ genesis _ _ justified
    · rcases view_finalized_quorums (shared.append (tail i)) genesis (view i) with init | new
      · exact .inl (final.trans init)
      · obtain ⟨_, _, _, ⟨q, hit⟩, _⟩ := new
        exact .inr ⟨q, hit.trans final.symm⟩
  -- A quorum never targets the genesis epoch, so the shared epoch is positive.
  have valid : 0 < epoch.toNat := by
    by_contra zero
    have initial (i) :
        checkpoint i = { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 } := by
      rcases incoming i with init | ⟨call, hit⟩
      · exact init
      have positive := view_quorum_target_epoch_pos call
      rw [hit, same i] at positive
      exact (zero positive).elim
    exact different (congrArg Checkpoint.root ((initial i₀).trans (initial i₁).symm))
  have chooseCall (i) := (incoming i).resolve_left fun eq => by
    rw [← same i, eq] at valid
    exact (Nat.lt_irrefl 0) valid
  choose q target using chooseCall
  have atEpoch (i) : (q i).target.epoch.toNat = epoch.toNat := by rw [target i, same i]
  -- Each target root was read at the end of some prefix, possibly the whole run.
  have reads (i) : ∃ (y : ForkedBeaconState preset) (pre : Run config checks g y)
      (post : Run config checks y (tip i)), shared.append (tail i) = pre.append post ∧
      getBlockRoot y.state epoch = .ok (checkpoint i).root := by
    rw [← same i, ← target i]
    obtain ⟨y, pre, post, split, read, -⟩ := view_target_prefix _ parameters (q i)
    exact ⟨y, pre, post, split, read⟩
  obtain ⟨_, boundary, starts⟩ : ∃ first, computeStartSlotAtEpoch preset epoch = .ok first ∧
      x.state.slot ≤ first := by
    obtain ⟨_, _, _, _, read⟩ := reads i₀
    obtain ⟨first, ok, _⟩ := getBlockRoot_ok_iff.mp read
    refine ⟨first, ok, UInt64.not_lt.mp fun past => ?_⟩
    -- If the shared run crossed this slot, both reads trace back to the same state.
    have early : ¬first < g.state.slot := by
      obtain ⟨_, _, _, _, init⟩ := genesis
      rw [(initializeBeaconStateFromEth1_checkpoints init).1, UInt64.lt_iff_toNat_lt]
      exact Nat.not_lt_zero _
    obtain ⟨_, b, pre, step, post, split, before, after⟩ :=
      shared.split_at_flip (fun s => first < s.state.slot) early past
    have mem : shared.Contains step := by
      rw [split, Run.contains_append]
      exact .inl (.last pre step)
    have fixed (i) : getBlockRootAtSlot b.state first = .ok (checkpoint i).root := by
      obtain ⟨_, p, r, eq, got⟩ := reads i
      obtain ⟨_, computed, atSlot⟩ := getBlockRoot_ok_iff.mp got
      cases Except.ok.inj (ok.symm.trans computed)
      have both := (Run.contains_append shared (tail i) step).mpr (.inl mem)
      rw [eq, Run.contains_append] at both
      rcases both with inside | outside
      · obtain ⟨_, rest, _⟩ := p.contains_split step inside
        exact getBlockRootAtSlot_of_chainSteps rest.chainSteps after atSlot
      · obtain ⟨rest, _, _⟩ := r.contains_split step outside
        exact (before (UInt64.lt_of_lt_of_le (getBlockRootAtSlot_read atSlot).1
          (UInt64.le_iff_toNat_le.mpr rest.slot_le))).elim
    exact different (Except.ok.inj ((fixed i₀).symm.trans (fixed i₁)))
  have start : x.state.slot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    (UInt64.le_iff_toNat_le.mp starts).trans_eq (computeStartSlotAtEpoch_ok_iff.mp boundary).2
  let R := unslashedKeys x.state
  let w := effectiveWeight x.state
  let B := R.filter fun k => (∃ i, (tail i).SlashingEvidence k) ∨
    ∃ i j, i ≠ j ∧ k ∈ (q i).voters ∧ k ∈ (q j).voters
  have sub : B ⊆ R := Finset.filter_subset _ _
  refine ⟨B, sub, ?_, ?_⟩
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with evidence | ⟨i, j, ne, left, right⟩
    · exact .inl evidence
    have vote (m) := view_quorum_attestations _ parameters genesis (q m) k
    obtain ⟨a, firstOk, _, ta⟩ := vote i left
    obtain ⟨b, secondOk, _, tb⟩ := vote j right
    rw [target i] at ta
    rw [target j] at tb
    refine .inr ⟨i, j, ne, a, b, firstOk, secondOk, ta, tb, ?_⟩
    refine isSlashableAttestationData_of_double ?_ (by rw [ta, tb, same i, same j])
    rintro rfl
    exact ne (distinct (congrArg Checkpoint.root (ta.symm.trans tb)))
  · let onlyHere := fun i => (q i).voters ∩ (R \ B)
    have per (i) : 2 * stake w R ≤ 3 * stake w B + 3 * stake w (onlyHere i) +
        derivedDrift epoch.toNat (tail i) := by
      have inside := view_voters_recent _ parameters genesis (q i)
      have count := view_quorum_count _ genesis (enough i) (floor i) (q i) (atEpoch i).le
      have drift := view_drift shared (tail i) parameters epoch.toNat epoch.toNat start (q i)
        (atEpoch i).ge (atEpoch i).le
      have slashed := view_quorum_slashed_evidence shared (tail i) parameters start (q i)
        (atEpoch i).ge
      refine (two_mul_unslashed_le_accountable_add_rest (x := x) (y := (q i).state) (bad := B)
        inside count ?_).trans (Nat.add_le_add_left drift _)
      -- A key unslashed at `x` and slashed at the quorum has evidence in the tail.
      rintro k hk ⟨v, found, rfl, flag⟩
      exact Finset.mem_filter.mpr
        ⟨hk, .inl ⟨i, (slashed v found flag).resolve_left (Finset.mem_filter.mp hk).2⟩⟩
    -- A key left in two quorums would already belong to the accountable set.
    have dis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint onlyHere := by
      intro i _ j _ ne
      refine Finset.disjoint_left.mpr fun k hi hj => ?_
      obtain ⟨left, mem⟩ := Finset.mem_inter.mp hi
      obtain ⟨ref, outside⟩ := Finset.mem_sdiff.mp mem
      exact outside (Finset.mem_filter.mpr
        ⟨ref, .inr ⟨i, j, ne, left, (Finset.mem_inter.mp hj).1⟩⟩)
    have rest : (∑ i, stake w (onlyHere i)) ≤ stake w (R \ B) := by
      unfold stake
      rw [← Finset.sum_biUnion dis]
      refine Finset.sum_le_sum_of_subset fun k hk => ?_
      obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hk
      exact (Finset.mem_inter.mp h).2
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at sum
    have split : stake w (R \ B) + stake w B = stake w R := Finset.sum_sdiff sub
    have reduce : (n - 1) * stake w B + stake w B = n * stake w B := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    change (2 * n - 3) * stake w R ≤
      3 * (n - 1) * stake w B + ∑ i, derivedDrift epoch.toNat (tail i)
    rw [Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega

end EthLib.Consensus.DirectSafety
