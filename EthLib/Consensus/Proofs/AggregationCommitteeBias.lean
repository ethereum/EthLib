module

public import EthLib.Consensus.Proofs.Accessors.SearchRandomOracle
public import VCVio.EvalDist.List

/-!
# Proofs: an unshuffled draw favours the first positions

Each draw of an aggregation committee picks one member, reading the candidates in order.

When they share one balance, earlier positions win more often.

Here a random oracle answers the hash of the draws.

No theorem bounds the draws under SHA-256.
-/

@[expose] public section

namespace EthLib.Consensus

open Base OracleComp OracleSpec ENNReal

/-- A one-member search from an empty selection returns the candidate of its first acceptance. -/
private theorem searchOfVerdicts_one_eq_ok_iff {verdict : Nat → Except AccessorError Bool}
    {indices : Array ValidatorIndex} {x : ValidatorIndex} :
    ∀ left, ∀ {i : Nat}, left = 2 ^ 64 - i →
      (searchOfVerdicts verdict indices id 1 #[] (Nat.zero_le _) i = .ok #v[x] ↔
        ∃ t, i ≤ t ∧ t + 1 < 2 ^ 64 ∧ (∀ s, i ≤ s → s < t → verdict s = .ok false) ∧
          verdict t = .ok true ∧ indices.getD (t % indices.size) 0 = x) := by
  intro left
  induction left using Nat.strongRecOn with
  | _ left ih =>
  intro i leftEq
  rw [searchOfVerdicts, dite_eq_right (by simp)]
  cases given : verdict i with
  | error e =>
    simp only [bind, Except.bind]
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨t, it, -, rejects, accepts, -⟩
    rcases Nat.eq_or_lt_of_le it with rfl | lt
    · rw [given] at accepts
      cases accepts
    · rw [rejects i le_rfl lt] at given
      cases given
  | ok b =>
    simp only [bind, Except.bind]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases iLt : i + 1 < 2 ^ 64
      · rw [ite_eq_left iLt, ih _ (by omega) rfl]
        constructor
        · rintro ⟨t, it, tl, rejects, accepts, found⟩
          refine ⟨t, by omega, tl, fun s si st => ?_, accepts, found⟩
          rcases Nat.eq_or_lt_of_le si with rfl | lt
          · exact given
          · exact rejects s lt st
        · rintro ⟨t, it, tl, rejects, accepts, found⟩
          have apart : t ≠ i := by
            rintro rfl
            rw [given] at accepts
            cases accepts
          exact ⟨t, by omega, tl, fun s si st => rejects s (by omega) st, accepts, found⟩
      · rw [ite_eq_right iLt]
        refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨t, it, tl, -, accepts, -⟩
        have apart : t ≠ i := by
          rintro rfl
          rw [given] at accepts
          cases accepts
        omega
    · simp only [↓reduceIte]
      by_cases iLt : i + 1 < 2 ^ 64
      · rw [ite_eq_left iLt, searchOfVerdicts, dite_eq_left (by simp)]
        constructor
        · intro h
          refine ⟨i, le_rfl, iLt, fun s si st => absurd st (by omega), given, ?_⟩
          simpa using h
        · rintro ⟨t, it, tl, rejects, accepts, found⟩
          have same : t = i := by
            by_contra apart
            rw [rejects i le_rfl (by omega)] at given
            cases given
          subst same
          simp [found]
      · rw [ite_eq_right iLt]
        refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨t, it, tl, rejects, -, -⟩
        have same : t = i := by
          by_contra apart
          rw [rejects i le_rfl (by omega)] at given
          cases given
        omega

/-- The chance of a union of pairwise exclusive events over a finite set is the sum of theirs. -/
private theorem prEvent_exists_finset_eq_sum {α ι : Type} (mx : ProbComp α) (s : Finset ι)
    (p : ι → α → Prop) (apart : ∀ a, ∀ i ∈ s, ∀ k ∈ s, p i a → p k a → i = k) :
    Pr{let a ← mx}[∃ i ∈ s, p i a] = ∑ i ∈ s, Pr{let a ← mx}[p i a] := by
  classical
  rw [prEvent_eq_tsum_ite, Finset.sum_congr rfl fun i _ => prEvent_eq_tsum_ite mx (p i),
    ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun a => ?_
  by_cases some : ∃ i ∈ s, p i a
  · obtain ⟨i, mem, holds⟩ := some
    rw [ite_eq_left ⟨i, mem, holds⟩, Finset.sum_eq_single i
      (fun k kmem ne => ite_eq_right fun other => ne (apart a k kmem i mem other holds))
      (fun out => absurd mem out), ite_eq_left holds]
  · rw [ite_eq_right some,
      Finset.sum_eq_zero fun i mem => ite_eq_right fun holds => some ⟨i, mem, holds⟩]

/-- A product with factor `q` below `t`, `r` at `t` and `1` above.

Over `N` factors it is `q^N` for `N ≤ t`, and `q^t * r` after. -/
private theorem prod_range_first (q r : ℝ≥0∞) (t : Nat) : ∀ N,
    ∏ i ∈ Finset.range N, (if i < t then q else if i = t then r else 1) =
      if N ≤ t then q ^ N else q ^ t * r := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases below : N + 1 ≤ t
    · rw [ite_eq_left (by omega), ite_eq_left below, ite_eq_left (by omega), pow_succ]
    · rw [ite_eq_right below]
      by_cases same : N = t
      · subst same
        rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right same, mul_one]

/-- From Electra, a draw of one candidate in order favours earlier positions.

The candidates are distinct and share one balance, so each draw accepts with chance `p`.

The chance that position `j + d` is drawn is at most `(1 - p)^d` times that of position `j`.

With the mainnet cap of 2048 ETH, a 32 ETH candidate has `p = 1/64`.

Among 128 candidates, the target size of a committee, the last is drawn less often.

Its chance is at most `(63/64)^127 < 0.14` times that of the first.
-/
theorem prEvent_querySearch_one_le_of_le (preset : Preset) (fork : Base.Fork)
    (electra : .pectra ≤ fork)
    -- The bound needs `0 < M` and `M * (2^16 - 1) < 2^64`, for the largest effective balance `M`.
    (fits : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat * (2 ^ 16 - 1) < 2 ^ 64)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (indices : Array ValidatorIndex) (distinct : indices.toList.Nodup)
    -- Every candidate has the balance `e ≤ M`.
    (balance : Gwei) (capped : balance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (seed : Bytes32) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    -- The cache must hold no hash input of a block of draws of the seed.
    (fresh : ∀ i < 2 ^ 64, cache (drawInput seed (i / drawsPerHash fork)) = none)
    {j d : Nat} (inside : j + d < indices.size) :
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (querySearch preset fork indices (Array.replicate indices.size balance) id seed 1)).run'
          cache}[z = .ok #v[indices[j + d]]] ≤
      -- Each draw accepts with chance `p = (⌊e * (2^16 - 1) / M⌋ + 1) / 2^16`.
      (1 - ((balance.toNat * (2 ^ 16 - 1) / preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + 1 : Nat) /
          2 ^ 16 : ℝ≥0∞)) ^ d *
        Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
          (querySearch preset fork indices (Array.replicate indices.size balance) id seed 1)).run'
            cache}[z = .ok #v[indices[j]]] := by
  classical
  have nonempty : 0 < indices.size := by omega
  simp only [querySearch, simulateQ_map, StateT.run'_map', prEvent_map]
  rw [(run_queryDraws_evalDistEq preset fork seed _ (2 ^ 64) cache le_rfl fresh).prEvent_eq,
    (run_queryDraws_evalDistEq preset fork seed _ (2 ^ 64) cache le_rfl fresh).prEvent_eq]
  set p : ℝ≥0∞ := ((balance.toNat * (2 ^ 16 - 1) / preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + 1 :
    Nat) / 2 ^ 16 : ℝ≥0∞) with hp
  set μ := List.mapM (fun i => (fun random => drawAccepts preset fork random i
      ((Array.replicate indices.size balance).getD (id (i % indices.size)) 0)) <$> ($ᵗ Bytes32))
    (List.range (2 ^ 64)) with hμ
  -- The draws before `t` reject and draw `t` accepts.
  let first (t : Nat) (i : Nat) (y : Except AccessorError Bool) : Prop :=
    (i < t → y = .ok false) ∧ (i = t → y = .ok true)
  -- The draw numbers that complete the search at position `k`.
  let S (k : Nat) := (Finset.range (2 ^ 64 - 1)).filter (· % indices.size = k)
  have each : ∀ t < 2 ^ 64,
      Pr{let z ← μ}[List.Forall₂ (first t) (List.range (2 ^ 64)) z] = (1 - p) ^ t * p := by
    intro t small
    rw [hμ, prEvent_mapM_forall₂, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    rw [Finset.prod_congr rfl (g := fun i => if i < t then 1 - p else if i = t then p else 1)
      fun i _ => ?_, prod_range_first, ite_eq_right (by omega)]
    rw [prEvent_map]
    have equal :
        (Array.replicate indices.size balance).getD (id (i % indices.size)) 0 = balance := by
      simp [Array.getD, Nat.mod_lt i nonempty]
    rw [equal]
    have accepts := prEvent_drawAccepts_uniform_of_pectra preset fork electra i balance positive
      capped fits
    have verdict := fun random =>
      drawAccepts_eq_of_pectra preset fork electra random i balance fits capped
    split_ifs with before same
    · rw [hp, ← accepts, ← prEvent_not_eq_one_sub]
      refine prEvent_congr _ _ _ fun random => ?_
      rw [verdict random]
      simp [first, before, show i ≠ t by omega]
    · subst same
      rw [hp, ← accepts]
      refine prEvent_congr _ _ _ fun random => ?_
      simp [first]
    · exact prEvent_eq_one_of_forall_mem_support _ _ fun random _ =>
        ⟨fun lt => absurd lt before, fun eq => absurd eq same⟩
  -- Position `k` is drawn exactly when the first acceptance has a draw number `≡ k mod n`.
  have chance : ∀ k, ∀ hk : k < indices.size,
      Pr{let z ← μ}[searchOfVerdicts (fun i => z.getD i (.ok false)) indices id 1 #[]
        (Nat.zero_le _) 0 = .ok #v[indices[k]]] = ∑ t ∈ S k, (1 - p) ^ t * p := by
    intro k hk
    calc _ = Pr{let z ← μ}[∃ t ∈ S k, List.Forall₂ (first t) (List.range (2 ^ 64)) z] :=
          prEvent_congr_of_support _ _ _ fun z mem => ?_
      _ = ∑ t ∈ S k, Pr{let z ← μ}[List.Forall₂ (first t) (List.range (2 ^ 64)) z] :=
          prEvent_exists_finset_eq_sum _ _ _ ?_
      _ = _ := Finset.sum_congr rfl fun t mem => each t ?_
    · have length : z.length = 2 ^ 64 := by simpa using List.length_of_mem_support_mapM _ _ z mem
      rw [searchOfVerdicts_one_eq_ok_iff _ rfl]
      simp only [S, Finset.mem_filter, Finset.mem_range]
      have pick : ∀ t, indices.getD (t % indices.size) 0 = indices[k] ↔ t % indices.size = k := by
        intro t
        have lt := Nat.mod_lt t nonempty
        have := distinct.getElem_inj_iff (i := t % indices.size) (j := k) (hi := by simpa)
          (hj := by simpa)
        simpa [Array.getD, lt] using this
      constructor
      · rintro ⟨t, -, tl, rejects, accepts, found⟩
        exact ⟨t, ⟨by omega, (pick t).mp found⟩,
          (forall₂_range_iff _ (.ok false) length).mpr fun i _ =>
            ⟨fun lt => rejects i (Nat.zero_le _) lt, fun eq => eq ▸ accepts⟩⟩
      · rintro ⟨t, ⟨tl, tk⟩, holds⟩
        rw [forall₂_range_iff _ (.ok false) length] at holds
        exact ⟨t, Nat.zero_le _, by omega, fun s _ st => (holds s (by omega)).1 st,
          (holds t (by omega)).2 rfl, (pick t).mpr tk⟩
    · intro z t tm t' tm' h h'
      simp only [S, Finset.mem_filter, Finset.mem_range] at tm tm'
      have length : z.length = 2 ^ 64 := by simpa using h.length_eq.symm
      rw [forall₂_range_iff _ (.ok false) length] at h h'
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · have rejects := (h' t (by omega)).1 lt
        rw [(h t (by omega)).2 rfl] at rejects
        cases rejects
      · have rejects := (h t' (by omega)).1 lt
        rw [(h' t' (by omega)).2 rfl] at rejects
        cases rejects
    · simp only [S, Finset.mem_filter, Finset.mem_range] at mem
      omega
  rw [chance _ inside, chance _ (by omega)]
  -- A later position is reached only after the draws of all earlier positions reject.
  --
  -- Shifting each draw number down by `d` maps the terms of `j + d` into those of `j`.
  have shift : ∀ t ∈ S (j + d), d ≤ t := fun t mem => by
    simp only [S, Finset.mem_filter] at mem
    have := Nat.mod_le t indices.size
    omega
  calc ∑ t ∈ S (j + d), (1 - p) ^ t * p
        = ∑ t ∈ S (j + d), (1 - p) ^ d * ((1 - p) ^ (t - d) * p) :=
        Finset.sum_congr rfl fun t mem => by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (shift t mem)]
    _ = (1 - p) ^ d * ∑ t ∈ S (j + d), (1 - p) ^ (t - d) * p := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 - p) ^ d * ∑ s ∈ S j, (1 - p) ^ s * p := by
        gcongr (1 - p) ^ d * ?_
        rw [← Finset.sum_image (f := fun s => (1 - p) ^ s * p) (g := fun t => t - d) (by
          intro t mem t' mem' same
          have := shift t mem
          have := shift t' mem'
          simp only at same
          omega)]
        refine Finset.sum_le_sum_of_subset fun s mem => ?_
        obtain ⟨t, tm, rfl⟩ := Finset.mem_image.mp mem
        have dt := shift t tm
        simp only [S, Finset.mem_filter, Finset.mem_range] at tm ⊢
        refine ⟨by omega, ?_⟩
        have split := Nat.div_add_mod t indices.size
        obtain ⟨q, hq⟩ : ∃ q, indices.size * (t / indices.size) = q := ⟨_, rfl⟩
        rw [show t - d = j + indices.size * (t / indices.size) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end EthLib.Consensus
