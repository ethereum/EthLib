module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.SliceSteps
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Compensation
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.StoppedPartner
import Mathlib.Data.BitVec

/-!
# Fresh leanXMSS proof: selection partners and the accounting

Proved here:

- L12: `prEvent_sel_le`.
- L13: `expect_Phi_le`.
- L14: `Slice.H_le`.
- L15: `theta_lt_one`, `expect_V_le` and `expect_VH_le`.
- L16: `accounting_le`.

L15 runs at each table.

The cells and codeword cells of a slice are Bernoulli trials with rate `p` (`countsTrials`).

So the Wald identities of V3 apply.

L14, the cap and AM-GM bound the reserve `V H / p` on each path (`reserve_le`).

The constants are compared as real numbers, with the exact codeword count.

L13 runs at each table too, with a slice read as a cache of VCVio's lazy random oracle on cells.

Its `H` and `Phi` are the occupied and partnered masses of the signer's scans.

The masses are summed over all messages and starts (`sum_cachedMass`, `sum_partneredMass`).

At a cold cell, VCVio's `compensate_sum` is the step of `run_compensated` (`compensate_slice`).

Every other step leaves the slice.

L12 is VCVio's `expected_credit_of_increments` at each table, with the credit `selCredit`.

The first signing step of `a` sets the credit to the bound of that step (`signStep_sel_le`).

VCVio's `stopped_partner_le` computes that bound.

It reads the signer's scan as a first-accepted scan (`scanTrials_slice`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

open randomOracle.Partners OracleComp.AcceptedScan

/-! ## The constants as real numbers -/

/-- `p`, as a real number: `|C| / N`. -/
@[irreducible] noncomputable def rateR : ℝ := (323504418562481994618807509487594 : ℝ) / 2 ^ 128

/-- `kappa = 2^-40`, as a real number. -/
@[irreducible] noncomputable def kappaR : ℝ := (2 : ℝ)⁻¹ ^ 40

/-- `p` is positive. -/
theorem rateR_pos : 0 < rateR := by unfold rateR; positivity

/-- `p` is below 1. -/
theorem rateR_lt_one : rateR < 1 := by unfold rateR; norm_num

/-- `kappa` is positive. -/
theorem kappaR_pos : 0 < kappaR := by unfold kappaR; positivity

/-- The codeword rate is the real `p`, by the exact codeword count. -/
theorem codewordRate_eq_ofReal : codewordRate = ENNReal.ofReal rateR := by
  have h1 : ENNReal.ofReal rateR =
      ENNReal.ofReal (323504418562481994618807509487594 : ℝ) / ENNReal.ofReal (2 ^ 128) := by
    unfold rateR
    exact ENNReal.ofReal_div_of_pos (by positivity)
  rw [h1, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, codewordRate, codeword_card, digestCount]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- `1 - p`, as a real number. -/
theorem one_sub_codewordRate : 1 - codewordRate = ENNReal.ofReal (1 - rateR) := by
  rw [codewordRate_eq_ofReal, ENNReal.ofReal_sub _ rateR_pos.le, ENNReal.ofReal_one]

/-- `kappa` is the real `kappa`. -/
theorem kappa_eq_ofReal : kappa = ENNReal.ofReal kappaR := by
  unfold kappaR
  rw [kappa, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- `N = 2^128`, as a real number. -/
theorem digestCount_eq_ofReal : digestCount = ENNReal.ofReal (2 ^ 128) := by
  rw [digestCount, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  norm_cast

/-- The numerator of `theta'`, as a real function of the cap. -/
noncomputable def thetaNum (q : ℝ) : ℝ :=
  (2 - rateR + 3 / 2 * kappaR) * q + (1 + 3 / (2 * kappaR)) * ((1 - rateR) / rateR)

/-- `theta' N` is the real numerator of `theta'`. -/
theorem theta_mul_digestCount (q' : Nat) :
    theta q' * digestCount = ENNReal.ofReal (thetaNum q') := by
  have hp : 0 < rateR := rateR_pos
  have hp1 : rateR < 1 := rateR_lt_one
  have hk : 0 < kappaR := kappaR_pos
  have h2 : (2 : ℝ≥0∞) - codewordRate = ENNReal.ofReal (2 - rateR) := by
    rw [codewordRate_eq_ofReal, ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_ofNat]
  have h32 : (3 / 2 : ℝ≥0∞) * kappa = ENNReal.ofReal (3 / 2 * kappaR) := by
    rw [kappa_eq_ofReal, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hc2 : (1 + 3 / (2 * kappa) : ℝ≥0∞) = ENNReal.ofReal (1 + 3 / (2 * kappaR)) := by
    rw [kappa_eq_ofReal, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hr : (1 - codewordRate) / codewordRate = ENNReal.ofReal ((1 - rateR) / rateR) := by
    rw [one_sub_codewordRate, codewordRate_eq_ofReal, ENNReal.ofReal_div_of_pos hp]
  have hN : digestCount ≠ 0 := by simp [digestCount]
  have hNT : digestCount ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [theta, ENNReal.div_mul_cancel hN hNT, mul_div_assoc, hr, hc2, h32, h2,
    ← ENNReal.ofReal_natCast q',
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by nlinarith) (by positivity),
    ← ENNReal.ofReal_add (by nlinarith [mul_pos hp hk]) (by positivity), thetaNum]
  congr 1
  ring

/-- L15: `theta' < 1` below the trivial range. -/
theorem theta_lt_one (q' : Nat) (hq : q' < 2 ^ 127) : theta q' < 1 := by
  have hN : digestCount ≠ 0 := by simp [digestCount]
  have hNT : digestCount ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_lt_mul_iff_left hN hNT, one_mul, theta_mul_digestCount, digestCount_eq_ofReal,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have hq' : (q' : ℝ) + 1 ≤ 2 ^ 127 := by exact_mod_cast hq
  have hc : 0 ≤ 2 - rateR + 3 / 2 * kappaR := by
    have : rateR < 1 := rateR_lt_one
    have : 0 < kappaR := kappaR_pos
    linarith
  have hmono : thetaNum q' ≤ thetaNum (2 ^ 127 - 1) := by
    unfold thetaNum
    have := mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ 2 ^ 127 - 1 by linarith) hc
    linarith
  refine hmono.trans_lt ?_
  unfold thetaNum rateR kappaR
  norm_num

/-! ## Expectations -/

/-- A bound on every outcome in the support bounds the expectation. -/
theorem expect_mono_of_support {α : Type} (mx : ProbComp α) {f f' : α → ℝ≥0∞}
    (h : ∀ z ∈ support mx, f z ≤ f' z) : expect mx f ≤ expect mx f' := by
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support mx
  · exact mul_le_mul_right (h z hz) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hz]

/-- Expectation is additive. -/
theorem expect_add {α : Type} (mx : ProbComp α) (f f' : α → ℝ≥0∞) :
    expect mx (fun z => f z + f' z) = expect mx f + expect mx f' := by
  simp only [expect, mul_add, tsum_add]

/-- A constant factor comes out of the expectation. -/
theorem expect_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expect mx (fun z => c * f z) = c * expect mx f := by
  simp only [expect, ← ENNReal.tsum_mul_left, mul_left_comm]

/-- Expectation commutes with finite sums. -/
theorem expect_sum {α ι : Type} (mx : ProbComp α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    expect mx (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, expect mx (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- A bound on every outcome bounds the expectation. -/
theorem expect_le_const {α : Type} (mx : ProbComp α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ z ∈ support mx, f z ≤ c) : expect mx f ≤ c :=
  (expect_mono_of_support mx h).trans (tsum_prEvent_mul_of_const_on_support mx fun _ _ => rfl).le

variable (A : Adversary)

/-- A bound `E[f] ≤ c E[h]` at every table holds for `G2`. -/
theorem expect_G2_le (f h : Outcome → ℝ≥0∞) (c : ℝ≥0∞)
    (hg : ∀ g, expect (run2 A g) (fun z => f (g, z)) ≤ c * expect (run2 A g) (fun z => h (g, z))) :
    expect (G2 A) f ≤ c * expect (G2 A) h := by
  rw [expect_G2, expect_G2, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun g => ?_
  rw [mul_left_comm]
  gcongr
  exact hg g

section SliceSets

-- Membership in these sets must not unfold.
--
-- Over `Finset.univ`, cells number `2^384`, randomizers `2^128` and answers `2^256`.
--
-- The section holds the lemmas whose elaboration would otherwise unfold them.
attribute [local irreducible] Slice.cells Slice.codewordCells Slice.K Slice.S acceptedAnswers rowsIn
  OracleComp.AcceptedScan.occupied randomOracle.Partners.validRows

/-! ## L14: the selection mass -/

/-- L14: the selection mass of a slice. -/
theorem Slice.H_le (sl : Slice) :
    sl.H ≤ sl.n + sl.V * (1 - codewordRate) / codewordRate := by
  have hp0 := codewordRate_ne_zero
  have hpT : codewordRate ≠ ⊤ := ne_top_of_lt codewordRate_lt_one
  have good : ∀ m ∈ (Finset.univ : Finset Message), ∀ ρ ∈ rowsIn sl.codewordCells m,
      ∃ w, sl.cache (cellAt m ρ) = some w ∧ w ∈ acceptedAnswers := by
    intro m _ ρ hρ
    exact (sl.mem_codewordCells (m, ρ)).1 (mem_rowsIn.1 hρ)
  have mass := AcceptedScan.mul_sum_sum_selectionWeight_le Finset.univ acceptedAnswers cellAt
    sl.cache (rowsIn sl.codewordCells) good
    increment signingAttemptLimit (fun m _ r => orbit_nodup m r)
  simp only [prEvent_accepted, selectionWeight_eq] at mass
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_eq_sum_rowsIn,
    ← card_eq_sum_rowsIn] at mass
  have hn : (sl.n : ℝ≥0∞) =
      ∑ m, ((OracleComp.AcceptedScan.occupied (cellAt m) sl.cache).card : ℝ≥0∞) := by
    rw [Slice.n, card_eq_sum_rowsIn]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrows : rowsIn sl.cells m = OracleComp.AcceptedScan.occupied (cellAt m) sl.cache := by
      ext ρ
      rw [mem_rowsIn, OracleComp.AcceptedScan.occupied, Finset.mem_filter, Slice.cells,
        Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl
    rw [hrows]
  rw [← hn] at mass
  rw [← ENNReal.mul_le_mul_iff_right hp0 hpT, mul_add, mul_div_assoc, mul_left_comm,
    ENNReal.mul_div_cancel hp0 hpT, mul_comm (sl.V : ℝ≥0∞)]
  exact mass

/-! ## Partners of a slice -/

/-- One key for every cell: VCVio's partners are then pairs of cells of the slice. -/
def keyOf (_ : Message × Randomness) : Unit := ()

/-- An answer decodes to its digest when the digest is a codeword. -/
noncomputable def decodeAns (y : HashOutput) : Option Digest :=
  if y ∈ acceptedAnswers then some (truncateHash y) else none

/-- An answer decodes to `d` exactly when it is accepted and truncates to `d`. -/
theorem decodeAns_eq_some {y : HashOutput} {d : Digest} :
    decodeAns y = some d ↔ y ∈ acceptedAnswers ∧ truncateHash y = d := by
  unfold decodeAns
  split <;> simp_all

/-- An answer that decodes is accepted. -/
theorem accepted_of_decodeAns (y : HashOutput) (d : Digest) (h : decodeAns y = some d) :
    y ∈ acceptedAnswers :=
  (decodeAns_eq_some.1 h).1

/-- A cell of `K` is a partnered cell in VCVio's sense. -/
theorem Slice.mem_K (sl : Slice) (u : Message × Randomness) :
    u ∈ sl.K ↔ Partner keyOf decodeAns sl.cache u := by
  rw [Slice.K, Finset.mem_filter, sl.mem_codewordCells]
  constructor
  · rintro ⟨⟨w, hw, hwa⟩, u', hu', hne, hd⟩
    obtain ⟨w', hw', hwa'⟩ := (sl.mem_codewordCells u').1 hu'
    refine ⟨w, hw, truncateHash w, decodeAns_eq_some.2 ⟨hwa, rfl⟩, u', hne, rfl, w', hw',
      decodeAns_eq_some.2 ⟨hwa', ?_⟩⟩
    have : (sl u').map truncateHash = (sl u).map truncateHash := hd
    rw [hw, hw'] at this
    exact Option.some.inj this
  · rintro ⟨w, hw, d, hd, b, hne, -, v, hv, hvd⟩
    obtain ⟨hwa, rfl⟩ := decodeAns_eq_some.1 hd
    obtain ⟨hva, hvt⟩ := decodeAns_eq_some.1 hvd
    refine ⟨⟨w, hw, hwa⟩, b, (sl.mem_codewordCells b).2 ⟨v, hv, hva⟩, hne, ?_⟩
    change (sl b).map truncateHash = (sl u).map truncateHash
    rw [show sl b = some v from hv, show sl u = some w from hw]
    exact congrArg some hvt

/-- A partnered cell is a codeword cell. -/
theorem Slice.K_subset (sl : Slice) {u : Message × Randomness} (hu : u ∈ sl.K) :
    u ∈ sl.codewordCells := by
  rw [Slice.K, Finset.mem_filter] at hu
  exact hu.1

/-- The family of scans: one per message and start. -/
noncomputable abbrev scanFamily : Finset (Message × Randomness) := Finset.univ

/-- VCVio's valid rows of message `m` are the slice's codeword cells of `m`. -/
theorem validRows_eq (sl : Slice) (m : Message) :
    validRows acceptedAnswers (cellAt m) sl.cache = rowsIn sl.codewordCells m := by
  ext ρ
  rw [mem_rowsIn, sl.mem_codewordCells]
  simp only [validRows, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨w, h, hw⟩, fun ⟨w, h, hw⟩ => ⟨w, hw, h⟩⟩

/-- VCVio's occupied mass, summed over messages and starts, is `H`. -/
theorem sum_cachedMass (sl : Slice) :
    ∑ i ∈ scanFamily, cachedMass acceptedAnswers (cellAt i.1)
      (orbit increment signingAttemptLimit i.2) sl.cache = sl.H := by
  rw [scanFamily, Fintype.sum_prod_type, Slice.H, sum_eq_sum_rowsIn]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sum_prEvent_scan_mem sl m (rowsIn sl.codewordCells m) fun ρ hρ =>
    (sl.mem_codewordCells _).1 (mem_rowsIn.1 hρ)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cachedMass, validRows_eq]

/-- The partnered masses of one message's scans, summed over the starts. -/
theorem sum_partneredMass_msg (sl : Slice) (m : Message) :
    ∑ r, partneredMass keyOf decodeAns acceptedAnswers (cellAt m)
      (orbit increment signingAttemptLimit r) sl.cache = ∑ ρ ∈ rowsIn sl.K m, sl.W (m, ρ) := by
  rw [← sum_prEvent_scan_mem sl m (rowsIn sl.K m) fun ρ hρ =>
    (sl.mem_codewordCells _).1 (sl.K_subset (mem_rowsIn.1 hρ))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [partneredMass]
  refine prEvent_congr _ _ _ fun z => ?_
  constructor
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨ρ, mem_rowsIn.2 ((sl.mem_K _).2 h2), h1⟩
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨ρ, h2, (sl.mem_K _).1 (mem_rowsIn.1 h1)⟩

/-- The weights of the partnered cells of one message are at most `Phi`. -/
theorem sum_rowsIn_K_le (sl : Slice) (m : Message) :
    ∑ ρ ∈ rowsIn sl.K m, sl.W (m, ρ) ≤ sl.Phi := by
  rw [Slice.Phi, sum_eq_sum_rowsIn]
  exact Finset.single_le_sum (f := fun m' => ∑ ρ ∈ rowsIn sl.K m', sl.W (m', ρ))
    (fun _ _ => zero_le) (Finset.mem_univ m)

/-- VCVio's partnered mass, summed over messages and starts, is `Phi`. -/
theorem sum_partneredMass (sl : Slice) :
    ∑ i ∈ scanFamily, partneredMass keyOf decodeAns acceptedAnswers (cellAt i.1)
      (orbit increment signingAttemptLimit i.2) sl.cache = sl.Phi := by
  rw [scanFamily, Fintype.sum_prod_type, Slice.Phi, sum_eq_sum_rowsIn]
  exact Finset.sum_congr rfl fun m _ => sum_partneredMass_msg sl m

/-- A cached cell written as a slice entry. -/
theorem Slice.cache_update (sl : Slice) (u : Message × Randomness) (v : HashOutput) :
    sl.cache.cacheQuery u v = Slice.cache (Function.update sl u (some v)) := by
  ext1 w
  by_cases hw : w = u
  · subst hw
    simp [Slice.cache]
  · rw [QueryCache.cacheQuery_of_ne _ _ hw]
    simp [Slice.cache, hw]

/-- Distinct randomizers give distinct cells of a message. -/
theorem cellAt_injective (m : Message) : Function.Injective (cellAt m) :=
  fun _ _ h => congrArg Prod.snd h

/-- Some answer is accepted, since the codeword rate is not zero. -/
theorem exists_accepted : ∃ y, y ∈ acceptedAnswers := by
  by_contra h
  push Not at h
  have h0 := prEvent_eq_zero_of_forall_mem_support ($ᵗ HashOutput) (· ∈ acceptedAnswers)
    fun y _ => h y
  rw [prEvent_accepted] at h0
  exact codewordRate_ne_zero h0

/-- A uniform answer decodes to a given digest with probability at most `1/N`. -/
theorem prEvent_decodeAns_le (d : Digest) :
    Pr{let w ← ($ᵗ HashOutput : ProbComp HashOutput)}[decodeAns w = some d] ≤ digestCount⁻¹ :=
  (prEvent_mono _ _ _ fun _ h => (decodeAns_eq_some.1 h).2).trans (prEvent_truncateHash_eq d).le

/-- A finite reserve: `H` is finite by L14. -/
theorem reserve_ne_top (sl : Slice) : (sl.V : ℝ≥0∞) * sl.H / codewordRate ≠ ⊤ := by
  have hp0 := codewordRate_ne_zero
  have hH : sl.H ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.sub_ne_top ENNReal.one_ne_top)) hp0⟩) (Slice.H_le sl)
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hH) hp0

/-- A new cell adds one to the number of codeword cells exactly when its answer is accepted. -/
theorem V_update_cast (sl : Slice) {u : Message × Randomness} (hu : sl u = none) (v : HashOutput) :
    (Slice.V (Function.update sl u (some v)) : ℝ≥0∞) =
      if v ∈ acceptedAnswers then (sl.V : ℝ≥0∞) + 1 else sl.V := by
  rw [Slice.V_update sl hu]
  by_cases h : v ∈ acceptedAnswers
  · have h' := (mem_acceptedAnswers v).1 h
    simp only [h, h', ↓reduceIte, Nat.cast_add, Nat.cast_one]
  · have h' : ¬IsCodewordDigest (truncateHash v) = true :=
      fun hh => h ((mem_acceptedAnswers v).2 hh)
    simp only [h, h', ↓reduceIte, Bool.false_eq_true, add_zero]

/-- L13's step: a cold query of a cell of the live slice.

It is VCVio's `compensate_sum`, scaled by `N/p`.

The instance has one key, the family of all messages and starts, and `epsilon = 1/N`. -/
theorem compensate_slice (sl : Slice) {u : Message × Randomness} (hu : sl u = none) :
    expect ($ᵗ HashOutput) (fun v => digestCount * Slice.Phi (Function.update sl u (some v))) +
        (sl.V : ℝ≥0∞) * sl.H / codewordRate ≤
      digestCount * sl.Phi + expect ($ᵗ HashOutput) (fun v =>
        (Slice.V (Function.update sl u (some v)) : ℝ≥0∞) * Slice.H (Function.update sl u (some v)) /
          codewordRate) := by
  have hp0 := codewordRate_ne_zero
  have hpT : codewordRate ≠ ⊤ := ne_top_of_lt codewordRate_lt_one
  have hN : digestCount ≠ 0 := by simp [digestCount]
  have hNT : digestCount ≠ ⊤ := ENNReal.natCast_ne_top _
  obtain ⟨ref, hr⟩ := exists_accepted
  have prior : priorPairRate keyOf decodeAns sl.cache u ≤ digestCount⁻¹ * sl.V :=
    priorPairRate_le keyOf decodeAns sl.cache u sl.codewordCells digestCount⁻¹
      (fun b _ w hw d hd => (sl.mem_codewordCells b).2 ⟨w, hw, accepted_of_decodeAns w d hd⟩)
      prEvent_decodeAns_le
  have h := compensate_sum scanFamily keyOf decodeAns acceptedAnswers (fun i => cellAt i.1)
    (fun i _ => cellAt_injective i.1) (fun i => orbit increment signingAttemptLimit i.2)
    (fun i _ => orbit_nodup i.1 i.2) sl.cache u hu ref hr digestCount⁻¹ sl.V prior
    accepted_of_decodeAns prEvent_decodeAns_le
  dsimp only at h
  simp only [Slice.cache_update, sum_cachedMass, sum_partneredMass, prEvent_accepted,
    ← V_update_cast sl hu] at h
  have h2 := mul_le_mul_right h (digestCount * codewordRate⁻¹)
  have e1 (X : ℝ≥0∞) : digestCount * codewordRate⁻¹ * (codewordRate * X) = digestCount * X := by
    rw [mul_assoc, ← mul_assoc codewordRate⁻¹, ENNReal.inv_mul_cancel hp0 hpT, one_mul]
  have e2 (Y : ℝ≥0∞) : digestCount * codewordRate⁻¹ * (digestCount⁻¹ * Y) = Y / codewordRate := by
    rw [mul_comm digestCount, mul_assoc, ← mul_assoc digestCount, ENNReal.mul_inv_cancel hN hNT,
      one_mul, mul_comm, div_eq_mul_inv]
  rw [mul_add, mul_add, e1, e1, e2, e2] at h2
  rw [expect_const_mul]
  simp only [div_eq_mul_inv] at h2 ⊢
  rw [expect_mul_const]
  exact h2

/-- The empty slice has no partnered weight. -/
theorem Slice.Phi_empty : Slice.Phi (fun _ => none) = 0 := by
  unfold Slice.Phi
  refine Finset.sum_eq_zero fun u hu => ?_
  have := (Slice.mem_codewordCells _ u).1 (Slice.K_subset _ hu)
  simp at this

/-- A uniform answer lands on a stored codeword digest with probability at most `|S|/N`. -/
theorem prEvent_storedDigest_le (sl : Slice) :
    Pr{let w ← ($ᵗ HashOutput : ProbComp HashOutput)}[w ∈ acceptedAnswers ∧
      StoredDigest keyOf decodeAns sl.cache () w] ≤ (sl.S.card : ℝ≥0∞) * digestCount⁻¹ := by
  refine (prEvent_mono _ _ (fun w => ∃ d ∈ sl.S, truncateHash w = d) ?_).trans
    ((prEvent_exists_finset_le _ _ _).trans ?_)
  · rintro w ⟨-, d, hd, b, -, u, hu, hud⟩
    obtain ⟨-, rfl⟩ := decodeAns_eq_some.1 hd
    obtain ⟨hua, hut⟩ := decodeAns_eq_some.1 hud
    refine ⟨truncateHash w, ?_, rfl⟩
    rw [Slice.S, Finset.mem_biUnion]
    refine ⟨b, (sl.mem_codewordCells b).2 ⟨u, hu, hua⟩, ?_⟩
    have : sl.digest b = some (truncateHash u) := by
      simp only [Slice.digest, show sl b = some u from hu, Option.map_some]
    rw [this, Option.mem_toFinset, Option.mem_def, hut]
  · refine (Finset.sum_le_sum fun d _ => (prEvent_truncateHash_eq d).le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]

end SliceSets

/-! ## L15: Wald's identities on a slice -/

/-- The cells and codeword cells of a slice move as Bernoulli trials with rate `p`.

A cold cell of `a`, queried before `a` is requested, is one more cell.

It is a codeword cell with probability `p`. -/
theorem countsTrials (g : Table) (a : LeafIndex) :
    BernoulliMoment.CountsTrialsUncapped (impl2 g) (fun q => (q.1.slice g a).n)
      (fun q => (q.1.slice g a).V) rateR := by
  intro t q
  by_cases hcold : ∃ x, t = .inl (.inr x) ∧ ColdCell g q.1 a x
  · right
    obtain ⟨x, rfl, hsnap, hc, u, rfl⟩ := hcold
    have hu : q.1.slice g a u = none := by
      simp only [RunState.slice, hsnap, Option.getD_none]
      exact hc
    rw [impl2_encoding g a u q hc]
    refine ⟨?_, fun z hz => ?_⟩
    · rw [prEvent_map, ← codewordRate_eq_ofReal, ← prEvent_accepted]
      refine prEvent_congr _ _ _ fun v => ?_
      beta_reduce
      rw [slice_cacheQuery_self g a u q.1 hsnap, Slice.V_update _ hu, mem_acceptedAnswers]
      by_cases h : IsCodewordDigest (truncateHash v) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero]
        exact ⟨fun hh => by omega, fun hh => hh.elim⟩
    · rw [support_map] at hz
      obtain ⟨v, -, rfl⟩ := hz
      beta_reduce
      rw [slice_cacheQuery_self g a u q.1 hsnap, Slice.n_update _ hu, Slice.V_update _ hu]
      refine ⟨rfl, ?_⟩
      by_cases h : IsCodewordDigest (truncateHash v) = true
      · exact Or.inl (by simp only [h, ↓reduceIte])
      · exact Or.inr (by simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero])
  · left
    intro z hz
    have h := impl2_slice g a t q (fun x hx hcc => hcold ⟨x, hx, hcc⟩) z hz
    exact ⟨congrArg Slice.n h, congrArg Slice.V h⟩

/-- L15 at a table: `E[V] ≤ p E[n]`. -/
theorem run2_V_le (g : Table) (a : LeafIndex) :
    expect (run2 A g) (fun z => ((z.2.1.slice g a).V : ℝ≥0∞)) ≤
      codewordRate * expect (run2 A g) (fun z => ((z.2.1.slice g a).n : ℝ≥0∞)) := by
  have h := (countsTrials g a).run_successes_le (advPrime A (publicKeyOfRest g.rest))
    (RunState.init, Ghost.init)
  simp only [RunState.slice_init, Slice.n_empty, Slice.V_empty, Nat.cast_zero, mul_zero,
    add_zero, zero_add] at h
  rw [codewordRate_eq_ofReal]
  exact h

/-- L15 at a table: the centered second moment, `E[(V/p - n)^2] ≤ ((1 - p)/p) E[n]`. -/
theorem run2_sq_le (g : Table) (a : LeafIndex) :
    expect (run2 A g) (fun z => ENNReal.ofReal
        ((((z.2.1.slice g a).V : ℝ) / rateR - (z.2.1.slice g a).n) ^ 2)) ≤
      ENNReal.ofReal ((1 - rateR) / rateR) *
        expect (run2 A g) (fun z => ((z.2.1.slice g a).n : ℝ≥0∞)) := by
  have h := (countsTrials g a).run_centered_sq_le rateR_pos (advPrime A (publicKeyOfRest g.rest))
    (RunState.init, Ghost.init)
  simp only [RunState.slice_init, Slice.n_empty, Slice.V_empty, Nat.cast_zero, mul_zero,
    add_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, zero_add] at h
  exact h

/-- The algebra of L15, with `delta = V/p - n`.

The reserve `V (n + V (1-p)/p) / p` is `(2-p) n^2 + (3-2p) n delta + (1-p) delta^2`.

AM-GM splits the cross term with `kappa`. -/
theorem reserve_le_real (p κ n V q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hk : 0 < κ) (hn : 0 ≤ n)
    (hnq : n ≤ q) :
    V * (n + V * (1 - p) / p) / p ≤
      (2 - p + 3 / 2 * κ) * q * n + (1 + 3 / (2 * κ)) * (V / p - n) ^ 2 := by
  set δ := V / p - n with hδ
  have hV : V = p * (n + δ) := by rw [hδ]; field_simp; ring
  have hL : V * (n + V * (1 - p) / p) / p =
      (2 - p) * n ^ 2 + (3 - 2 * p) * n * δ + (1 - p) * δ ^ 2 := by
    rw [hV]; field_simp; ring
  have hX : 2 * n * δ ≤ κ * n ^ 2 + δ ^ 2 / κ := by
    have h0 : 0 ≤ (κ * n - δ) ^ 2 / κ := by positivity
    have e : (κ * n - δ) ^ 2 / κ = κ * n ^ 2 - 2 * n * δ + δ ^ 2 / κ := by field_simp; ring
    linarith
  have hK : 0 ≤ κ * n ^ 2 + δ ^ 2 / κ := by positivity
  have h3 : (3 - 2 * p) * n * δ ≤ 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) := by
    have e : (3 - 2 * p) * n * δ = (3 / 2 - p) * (2 * n * δ) := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 3 / 2 - p)
    have h2 : (3 / 2 - p) * (κ * n ^ 2 + δ ^ 2 / κ) ≤ 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) := by
      nlinarith
    linarith
  have hq : (2 - p + 3 / 2 * κ) * n ^ 2 ≤ (2 - p + 3 / 2 * κ) * q * n := by
    have h1 : n ^ 2 ≤ q * n := by nlinarith
    have hc : 0 ≤ 2 - p + 3 / 2 * κ := by linarith
    have := mul_le_mul_of_nonneg_left h1 hc
    linarith
  have hδ2 : (1 - p) * δ ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  rw [hL]
  calc (2 - p) * n ^ 2 + (3 - 2 * p) * n * δ + (1 - p) * δ ^ 2
      ≤ (2 - p) * n ^ 2 + 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) + δ ^ 2 := by linarith
    _ = (2 - p + 3 / 2 * κ) * n ^ 2 + (1 + 3 / (2 * κ)) * δ ^ 2 := by field_simp; ring
    _ ≤ _ := by linarith

/-- L15 on one path: the reserve is at most `(2 - p + 3/2 kappa) q` per cell, plus a square term.

The square term is `(1 + 3/(2 kappa))` times the squared centered count. -/
theorem reserve_le (sl : Slice) (q : ℕ) (hn : sl.n ≤ q) :
    (sl.V : ℝ≥0∞) * sl.H / codewordRate ≤
      ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q) * sl.n +
        ENNReal.ofReal (1 + 3 / (2 * kappaR)) *
          ENNReal.ofReal (((sl.V : ℝ) / rateR - sl.n) ^ 2) := by
  have hp : 0 < rateR := rateR_pos
  have hp1 : rateR < 1 := rateR_lt_one
  have hk : 0 < kappaR := kappaR_pos
  have h1p : 0 ≤ 1 - rateR := by linarith
  have hV : (0 : ℝ) ≤ sl.V := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ sl.n := Nat.cast_nonneg _
  calc (sl.V : ℝ≥0∞) * sl.H / codewordRate
      ≤ (sl.V : ℝ≥0∞) * (sl.n + sl.V * (1 - codewordRate) / codewordRate) / codewordRate := by
        gcongr
        exact Slice.H_le sl
    _ = ENNReal.ofReal ((sl.V : ℝ) * (sl.n + sl.V * (1 - rateR) / rateR) / rateR) := by
        rw [one_sub_codewordRate, codewordRate_eq_ofReal, ← ENNReal.ofReal_natCast sl.V,
          ← ENNReal.ofReal_natCast sl.n, ← ENNReal.ofReal_mul hV,
          ← ENNReal.ofReal_div_of_pos hp, ← ENNReal.ofReal_add hn0 (by positivity),
          ← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_div_of_pos hp]
    _ ≤ ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q * sl.n +
          (1 + 3 / (2 * kappaR)) * ((sl.V : ℝ) / rateR - sl.n) ^ 2) :=
        ENNReal.ofReal_le_ofReal (reserve_le_real rateR kappaR sl.n sl.V q hp hp1 hk hn0
          (by exact_mod_cast hn))
    _ = _ := by
        have hc1 : 0 ≤ (2 - rateR + 3 / 2 * kappaR) * (q : ℝ) := by
          have : 0 ≤ 2 - rateR + 3 / 2 * kappaR := by linarith
          positivity
        rw [ENNReal.ofReal_add (mul_nonneg hc1 hn0) (by positivity), ENNReal.ofReal_mul hc1,
          ENNReal.ofReal_mul (p := 1 + 3 / (2 * kappaR)) (by positivity), ENNReal.ofReal_natCast]

/-- L15: Wald's identity for the codeword cells of a slice. -/
theorem expect_V_le (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞)) ≤
      codewordRate * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) :=
  expect_G2_le A _ _ _ fun g => run2_V_le A g a

/-- A cell count of a reachable outcome is at most the cap. -/
theorem n_le_cap (q' : Nat) (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q')
    (a : LeafIndex) : ∀ z ∈ support (G2 A), (Outcome.slice z a).n ≤ q' := by
  intro z hz
  have h := probes_add_targetQueries_add_cells_le A q' hcap z hz
  have h1 : (Outcome.slice z a).n ≤ ∑ b, (Outcome.slice z b).n :=
    Finset.single_le_sum (f := fun b => (Outcome.slice z b).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  omega

/-- L15: the second moment bounds the compensated reserve by `theta'` per cell. -/
theorem expect_VH_le (q' : Nat) (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q')
    (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate ≤
      theta q' * digestCount * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) := by
  have hp : 0 < rateR := rateR_pos
  have hp1 : rateR < 1 := rateR_lt_one
  have hk : 0 < kappaR := kappaR_pos
  have hsq := expect_G2_le A (fun z => ENNReal.ofReal
      ((((Outcome.slice z a).V : ℝ) / rateR - (Outcome.slice z a).n) ^ 2))
    (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) _ fun g => run2_sq_le A g a
  set En := expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞))
  calc expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate
      = expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H /
          codewordRate) := by
        simp only [div_eq_mul_inv]
        rw [expect_mul_const]
    _ ≤ expect (G2 A) (fun z => ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q') *
          (Outcome.slice z a).n + ENNReal.ofReal (1 + 3 / (2 * kappaR)) *
          ENNReal.ofReal ((((Outcome.slice z a).V : ℝ) / rateR - (Outcome.slice z a).n) ^ 2)) :=
        expect_mono_of_support _ fun z hz => reserve_le _ q' (n_le_cap A q' hcap a z hz)
    _ = ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q') * En +
          ENNReal.ofReal (1 + 3 / (2 * kappaR)) * expect (G2 A) (fun z => ENNReal.ofReal
            ((((Outcome.slice z a).V : ℝ) / rateR - (Outcome.slice z a).n) ^ 2)) := by
        rw [expect_add, expect_const_mul, expect_const_mul]
    _ ≤ ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q') * En +
          ENNReal.ofReal (1 + 3 / (2 * kappaR)) * (ENNReal.ofReal ((1 - rateR) / rateR) * En) := by
        gcongr
    _ = ENNReal.ofReal (thetaNum q') * En := by
        have hc1 : 0 ≤ (2 - rateR + 3 / 2 * kappaR) * (q' : ℝ) := by
          have : 0 ≤ 2 - rateR + 3 / 2 * kappaR := by linarith
          positivity
        have hr : 0 ≤ (1 - rateR) / rateR := div_nonneg (by linarith) hp.le
        rw [thetaNum, ENNReal.ofReal_add hc1 (by positivity),
          ENNReal.ofReal_mul (p := 1 + 3 / (2 * kappaR)) (by positivity)]
        ring
    _ = theta q' * digestCount * En := by rw [theta_mul_digestCount]

/-! ## L13: the compensated potential -/

/-- L13 at a table: `run_compensated` with value `N Phi` and reserve `V H / p`. -/
theorem run2_Phi_le (g : Table) (a : LeafIndex) :
    digestCount * expect (run2 A g) (fun z => (z.2.1.slice g a).Phi) ≤
      expect (run2 A g) (fun z =>
        ((z.2.1.slice g a).V : ℝ≥0∞) * (z.2.1.slice g a).H / codewordRate) := by
  have h := QueryImpl.run_compensated (impl2 g) (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun q => digestCount * (q.1.slice g a).Phi)
    (fun q => ((q.1.slice g a).V : ℝ≥0∞) * (q.1.slice g a).H / codewordRate)
    (fun q _ => reserve_ne_top _) (fun t q _ => ?_) (advPrime A (publicKeyOfRest g.rest))
    (RunState.init, Ghost.init) trivial
  · simp only [RunState.slice_init, Slice.Phi_empty, Slice.V_empty, Nat.cast_zero, zero_mul,
      mul_zero, ENNReal.zero_div, add_zero, zero_add] at h
    rw [← expect_const_mul]
    exact h
  · by_cases hcold : ∃ x, t = .inl (.inr x) ∧ ColdCell g q.1 a x
    · obtain ⟨x, rfl, hsnap, hc, u, rfl⟩ := hcold
      have hu : q.1.slice g a u = none := by
        simp only [RunState.slice, hsnap, Option.getD_none]
        exact hc
      rw [impl2_encoding g a u q hc]
      change expect _ _ + _ ≤ _ + expect _ _
      rw [expect_map, expect_map]
      simp only [Function.comp_def, slice_cacheQuery_self g a u q.1 hsnap]
      exact compensate_slice _ hu
    · have idle := impl2_slice g a t q fun x hx hcc => hcold ⟨x, hx, hcc⟩
      rw [tsum_prEvent_mul_of_const_on_support _ fun z hz => by rw [idle z hz],
        tsum_prEvent_mul_of_const_on_support _ fun z hz => by rw [idle z hz], add_comm]

/-- L13: the compensated potential bounds the expected partnered weight. -/
theorem expect_Phi_le (a : LeafIndex) :
    digestCount * expect (G2 A) (fun z => (Outcome.slice z a).Phi) ≤
      expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate := by
  have h := expect_G2_le A (fun z => digestCount * (Outcome.slice z a).Phi)
    (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H / codewordRate) 1
    fun g => by
      rw [one_mul, expect_const_mul]
      exact run2_Phi_le A g a
  rw [one_mul, expect_const_mul] at h
  simp only [div_eq_mul_inv] at h ⊢
  rw [← expect_mul_const]
  exact h

/-! ## L12: the signing step

A selection partnered after `a`'s first signing step was partnered at entry, or is a fresh codeword.

The fresh codeword lands on a stored digest (VCVio's `stopped_partner_le`).

Averaged over the start, the first case is the partnered weight `Phi / N`. -/

/-- An answer is accepted exactly when its digest decodes. -/
theorem accepted_iff_decode (u : HashOutput) :
    u ∈ acceptedAnswers ↔ (TargetSum.decodeDigest (truncateHash u)).isSome := by
  rw [mem_acceptedAnswers]
  rfl

/-- One increment moves trial `t` of a base to trial `t + 1`. -/
theorem increment_add (base : Randomness) (t : Nat) :
    increment (base + BitVec.ofNat randomnessBits t) =
      base + BitVec.ofNat randomnessBits (t + 1) := by
  change base + BitVec.ofNat randomnessBits t + 1 = _
  rw [add_assoc, BitVec.ofNat_add]
  rfl

/-- The signer's scan at a table, read on the slice of its leaf, is VCVio's first-accepted scan.

The scan runs over the cells `(m, rho)` of the slice. -/
theorem scanTrials_slice (g : Table) (a : LeafIndex) (m : Message) (base : Randomness) :
    ∀ fuel t (s : RunState),
      (fun y : Option (Randomness × Digest × Encoding) × RunState =>
          (y.1.map fun f => (f.1, f.2.1),
            Slice.cache (sliceOf (g (.inr .parameter)) a y.2.cache))) <$>
        simulateQ (tableAnswer g) ((scanTrials (g (.inr .parameter)) a m base fuel t).run s) =
      (fun z : Option (Randomness × HashOutput) ×
          ((Message × Randomness) →ₒ HashOutput).QueryCache =>
          (z.1.map fun f => (f.1, truncateHash f.2), z.2)) <$>
        (simulateQ randomOracle (scanWithAnswer acceptedAnswers (cellAt m)
          (orbit increment fuel (base + BitVec.ofNat randomnessBits t)))).run
          (Slice.cache (sliceOf (g (.inr .parameter)) a s.cache))
  | 0, t, s => by simp [scanTrials, orbit, scanWithAnswer]
  | fuel + 1, t, s => by
    rw [orbit_succ, increment_add]
    have ih := scanTrials_slice g a m base fuel (t + 1)
    simp only [scanTrials, scanWithAnswer, StateT.run_bind, simulateQ_bind, simulateQ_spec_query,
      map_bind]
    set ρ := base + BitVec.ofNat randomnessBits t
    have hx : (Slice.cache (sliceOf (g (.inr .parameter)) a s.cache)) (cellAt m ρ) =
        s.cache (encodingInput (g (.inr .parameter)) a (m, ρ)) := rfl
    rcases hc : s.cache (encodingInput (g (.inr .parameter)) a (m, ρ)) with _ | u
    · rw [QueryImpl.withCaching_run_none _ (hx.trans hc)]
      simp only [cacheOrFresh, StateT.run_mk, hc, simulateQ_bind, bind_assoc]
      rw [simulateQ_tableAnswer_sampleIn]
      simp only [uniformSampleImpl, bind_map_left]
      refine bind_congr fun u => ?_
      have hcq : (Slice.cache (sliceOf (g (.inr .parameter)) a s.cache)).cacheQuery (cellAt m ρ) u =
          Slice.cache (sliceOf (g (.inr .parameter)) a
            (s.cache.cacheQuery (encodingInput (g (.inr .parameter)) a (m, ρ)) u)) := by
        rw [sliceOf_cacheQuery_self, Slice.cache_update]
        rfl
      simp only [simulateQ_pure, pure_bind]
      rcases hd : TargetSum.decodeDigest (truncateHash u) with _ | x
      · have hu : u ∉ acceptedAnswers := by rw [accepted_iff_decode, hd]; simp
        simp only [hu, ↓reduceIte]
        rw [hcq]
        exact ih _
      · have hu : u ∈ acceptedAnswers := by rw [accepted_iff_decode, hd]; rfl
        simp only [StateT.run_pure, hu, ↓reduceIte, simulateQ_pure, map_pure,
          Option.map_some, hcq]
    · rw [QueryImpl.withCaching_run_some _ (hx.trans hc), pure_bind]
      simp only [cacheOrFresh, StateT.run_mk, hc, simulateQ_pure, pure_bind]
      rcases hd : TargetSum.decodeDigest (truncateHash u) with _ | x
      · have hu : u ∉ acceptedAnswers := by rw [accepted_iff_decode, hd]; simp
        simp only [hu, ↓reduceIte]
        exact ih _
      · have hu : u ∈ acceptedAnswers := by rw [accepted_iff_decode, hd]; rfl
        simp only [StateT.run_pure, hu, ↓reduceIte, simulateQ_pure, map_pure,
          Option.map_some]

/-- An event of a bind that, on every path, implies an event of the first stage. -/
theorem prEvent_bind_le_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (E : β → Prop) (E' : α → Prop) (h : ∀ x ∈ support mx, ∀ y ∈ support (f x), E y → E' x) :
    Pr{let y ← mx >>= f}[E y] ≤ Pr{let x ← mx}[E' x] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite mx E']
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · by_cases hE : E' x
    · simp only [hE, ↓reduceIte]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hy' => hE (h x hx y hy hy')]
      simp [hE]
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]

/-- The first request at a leaf sets a partnered selection no more often than its scan does.

The scan's event is a selection whose digest another cell of the slice shares, over a uniform start.
-/
theorem signStep_sel_le_scan (g : Table) (req : SignRequest) (s : RunState)
    (hs : s.snap req.leafIndex = none) :
    Pr{let y ← simulateQ (tableAnswer g) ((signStep req).run s)}[
        SelPartnered g y.2 req.leafIndex] ≤
      ∑' base, Pr{let r ← ($ᵗ Randomness : ProbComp Randomness)}[r = base] *
        Pr{let r ← simulateQ (tableAnswer g) ((scanTrials (g (.inr .parameter)) req.leafIndex
          req.message base signingAttemptLimit 0).run
            { s with snap := (Function.update s.snap req.leafIndex
              (some (sliceOf (g (.inr .parameter)) req.leafIndex s.cache))) })}[
          ∃ ρ D x, r.1 = some (ρ, D, x) ∧ ∃ u, u ≠ (req.message, ρ) ∧ ∃ y,
            sliceOf (g (.inr .parameter)) req.leafIndex r.2.cache u = some y ∧
              truncateHash y = D] := by
  simp only [signStep, StateT.run, StateT.mk, hs, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, simulateQ_bind]
  rw [simulateQ_tableAnswer_parameter, pure_bind, simulateQ_tableAnswer_sampleIn,
    prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun base => mul_le_mul_right
    (prEvent_bind_le_of_support _ _ _ _ fun x _ y hy hE => ?_) _
  have hfields : y.2.cache = x.2.cache ∧
      y.2.sel req.leafIndex = x.1.map fun f => ((req.message, f.1), f.2.1) := by
    rw [mem_support_bind_iff] at hy
    obtain ⟨tops, -, hy⟩ := hy
    split at hy
    · simp only [simulateQ_bind, mem_support_bind_iff, simulateQ_pure, mem_support_pure_iff] at hy
      obtain ⟨σ, -, rfl⟩ := hy
      simp
    · simp only [simulateQ_pure, mem_support_pure_iff] at hy
      subst hy
      simp
  obtain ⟨sel, hsel, u, hne, w, hw, ht⟩ := hE
  rw [hfields.2] at hsel
  obtain ⟨⟨ρ, D, c⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hsel
  refine ⟨ρ, D, c, hf, u, hne, w, ?_, ht⟩
  rw [← hfields.1]
  exact hw

/-- L12 for one start: a scan of message `m` from `base` ends on a partnered selection.

Its probability is at most the scan's partnered mass plus the stopped fresh rate `|S| / (N p)`. -/
theorem scan_sel_le (g : Table) (a : LeafIndex) (m : Message) (base : Randomness) (s : RunState) :
    Pr{let r ← simulateQ (tableAnswer g) ((scanTrials (g (.inr .parameter)) a m base
        signingAttemptLimit 0).run s)}[
      ∃ ρ D x, r.1 = some (ρ, D, x) ∧ ∃ u, u ≠ (m, ρ) ∧ ∃ y,
        sliceOf (g (.inr .parameter)) a r.2.cache u = some y ∧ truncateHash y = D] ≤
      partneredMass keyOf decodeAns acceptedAnswers (cellAt m)
          (orbit increment signingAttemptLimit base)
          (sliceOf (g (.inr .parameter)) a s.cache).cache +
        ((sliceOf (g (.inr .parameter)) a s.cache).S.card : ℝ≥0∞) * digestCount⁻¹ /
          codewordRate := by
  have hp0 := codewordRate_ne_zero
  have hpT : codewordRate ≠ ⊤ := ne_top_of_lt codewordRate_lt_one
  set sl := sliceOf (g (.inr .parameter)) a s.cache
  have hproj := scanTrials_slice g a m base signingAttemptLimit 0 s
  rw [show base + BitVec.ofNat randomnessBits 0 = base by simp] at hproj
  let F : Option (Randomness × Digest) × ((Message × Randomness) →ₒ HashOutput).QueryCache → Prop :=
    fun z => ∃ ρ D, z.1 = some (ρ, D) ∧ ∃ u, u ≠ (m, ρ) ∧ ∃ y, z.2 u = some y ∧ truncateHash y = D
  have hA : Pr{let r ← simulateQ (tableAnswer g) ((scanTrials (g (.inr .parameter)) a m base
        signingAttemptLimit 0).run s)}[
      ∃ ρ D x, r.1 = some (ρ, D, x) ∧ ∃ u, u ≠ (m, ρ) ∧ ∃ y,
        sliceOf (g (.inr .parameter)) a r.2.cache u = some y ∧ truncateHash y = D] =
      Pr{let y ← (fun y : Option (Randomness × Digest × Encoding) × RunState =>
          (y.1.map fun f => (f.1, f.2.1),
            Slice.cache (sliceOf (g (.inr .parameter)) a y.2.cache))) <$>
        simulateQ (tableAnswer g) ((scanTrials (g (.inr .parameter)) a m base
          signingAttemptLimit 0).run s)}[F y] := by
    rw [prEvent_map]
    refine prEvent_congr _ _ _ fun r => ?_
    constructor
    · rintro ⟨ρ, D, x, hr, u, hne, y, hy, ht⟩
      exact ⟨ρ, D, by simp [hr], u, hne, y, hy, ht⟩
    · rintro ⟨ρ, D, hr, u, hne, y, hy, ht⟩
      obtain ⟨⟨ρ', D', x⟩, hf, he⟩ := Option.map_eq_some_iff.1 hr
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨ρ', D', x, hf, u, hne, y, hy, ht⟩
  have h1 := hA.trans (by rw [hproj, prEvent_map])
  have h2 : Pr{let z ← (simulateQ randomOracle (scanWithAnswer acceptedAnswers (cellAt m)
        (orbit increment signingAttemptLimit base))).run sl.cache}[
        F (z.1.map fun f => (f.1, truncateHash f.2), z.2)] ≤
      Pr{let z ← (simulateQ randomOracle (scanWithAnswer acceptedAnswers (cellAt m)
        (orbit increment signingAttemptLimit base))).run sl.cache}[
        ∃ x w, z.1 = some (x, w) ∧ Partner keyOf decodeAns z.2 (cellAt m x)] := by
    refine prEvent_mono_of_support _ _ _ fun z hz hF => ?_
    obtain ⟨-, read, -⟩ := stopped_cache acceptedAnswers (cellAt m) _ sl.cache hz
    obtain ⟨ρ, D, hz1, u, hne, y, hy, ht⟩ := hF
    obtain ⟨⟨ρ', w⟩, hf, he⟩ := Option.map_eq_some_iff.1 hz1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hw, hwa⟩ := read ρ' w hf
    have hya : y ∈ acceptedAnswers := by
      rw [mem_acceptedAnswers, ht, ← mem_acceptedAnswers]
      exact hwa
    exact ⟨ρ', w, hf, w, hw, truncateHash w, decodeAns_eq_some.2 ⟨hwa, rfl⟩, u, hne, rfl, y, hy,
      decodeAns_eq_some.2 ⟨hya, ht⟩⟩
  have h3 := stopped_partner_le keyOf decodeAns acceptedAnswers (cellAt m)
    (orbit increment signingAttemptLimit base) (orbit_nodup m base) sl.cache () (fun _ => rfl)
    accepted_of_decodeAns
  dsimp only at h3
  rw [prEvent_accepted] at h3
  have h4 := (h3.trans (add_le_add le_rfl (prEvent_storedDigest_le sl)))
  rw [h1]
  refine h2.trans ?_
  rw [← ENNReal.mul_le_mul_iff_right hp0 hpT, mul_add, ENNReal.mul_div_cancel hp0 hpT]
  exact h4

/-- L12's step: the first request at `a` sets `Sel_a` with probability at most `Phi/N + |S|/(pN)`.

`Phi` and `S` are read on the snapshot the request takes. -/
theorem signStep_sel_le (g : Table) (req : SignRequest) (s : RunState)
    (hs : s.snap req.leafIndex = none) :
    Pr{let y ← simulateQ (tableAnswer g) ((signStep req).run s)}[
        SelPartnered g y.2 req.leafIndex] ≤
      (s.slice g req.leafIndex).Phi / digestCount +
        ((s.slice g req.leafIndex).S.card : ℝ≥0∞) / (codewordRate * digestCount) := by
  have hp0 := codewordRate_ne_zero
  have hpT : codewordRate ≠ ⊤ := ne_top_of_lt codewordRate_lt_one
  set sl := sliceOf (g (.inr .parameter)) req.leafIndex s.cache with hsl
  have hslice : s.slice g req.leafIndex = sl := by
    simp only [RunState.slice, hs, Option.getD_none]
    rfl
  have hunif (base : Randomness) :
      Pr{let r ← ($ᵗ Randomness : ProbComp Randomness)}[r = base] = digestCount⁻¹ := by
    rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bitVec, digestCount]
    rfl
  refine (signStep_sel_le_scan g req s hs).trans ?_
  set K := (sl.S.card : ℝ≥0∞) * digestCount⁻¹ / codewordRate
  refine (tsum_le_tsum fun base =>
    mul_le_mul_right (scan_sel_le g req.leafIndex req.message base _) _).trans ?_
  calc ∑' base, Pr{let r ← ($ᵗ Randomness : ProbComp Randomness)}[r = base] *
        (partneredMass keyOf decodeAns acceptedAnswers (cellAt req.message)
          (orbit increment signingAttemptLimit base) sl.cache + K)
      = digestCount⁻¹ * ∑ base, partneredMass keyOf decodeAns acceptedAnswers (cellAt req.message)
          (orbit increment signingAttemptLimit base) sl.cache + K := by
        simp only [mul_add]
        rw [tsum_add, tsum_prEvent_mul_of_const_on_support _ fun _ _ => rfl, tsum_fintype,
          Finset.mul_sum]
        simp only [hunif]
    _ ≤ digestCount⁻¹ * sl.Phi + K := by
        rw [sum_partneredMass_msg]
        gcongr
        exact sum_rowsIn_K_le sl req.message
    _ = (s.slice g req.leafIndex).Phi / digestCount +
        ((s.slice g req.leafIndex).S.card : ℝ≥0∞) / (codewordRate * digestCount) := by
        rw [hslice, div_eq_mul_inv, mul_comm, ENNReal.div_eq_inv_mul]
        simp only [K]
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hp0) (Or.inl hpT)]
        ring

/-- The credit of `Sel_a`: the weight of `a`'s first signing step, once that step is taken. -/
noncomputable def selCredit (g : Table) (a : LeafIndex) (q : RunState × Ghost) : ℝ≥0∞ :=
  if (q.1.snap a).isSome then (q.1.slice g a).Phi / digestCount +
    ((q.1.slice g a).S.card : ℝ≥0∞) / (codewordRate * digestCount) else 0

/-- A snapshot, once taken, stays. -/
theorem snap_isSome_step (g : Table) (a : LeafIndex) (t : (OracleWorld + SigningSpec).Domain)
    (q : RunState × Ghost) (h : (q.1.snap a).isSome) :
    ∀ z ∈ support ((impl2 g t).run q), (z.2.1.snap a).isSome := by
  intro z hz
  obtain ⟨hz1, -⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
  change (z.1, z.2.1) ∈ support (simulateQ (tableAnswer g) ((implO true true t).run q.1)) at hz1
  rcases t with (n | x) | req
  · simp [implO] at hz1
    rw [← hz1.2]
    exact h
  · rw [(hashStep_fields true true x q.1 _ (support_simulateQ_subset _ _ hz1)).1]
    exact h
  · rcases signStep_table g req q.1 _ hz1 with ⟨-, h'⟩ | ⟨-, c2, so, sa, tr, h', -⟩
    · rw [show z.2.1 = _ from congrArg Prod.snd h']
      exact h
    · have h'' : z.2.1 = _ := h'
      rw [h'']
      by_cases ha : a = req.leafIndex
      · subst ha
        simp
      · simpa [Function.update_of_ne ha] using h

/-- Only `a`'s first signing step moves `Sel_a`. -/
theorem selPartner_step (g : Table) (a : LeafIndex) (t : (OracleWorld + SigningSpec).Domain)
    (q : RunState × Ghost) (h : ¬∃ req, t = .inr req ∧ req.leafIndex = a ∧ q.1.snap a = none) :
    ∀ z ∈ support ((impl2 g t).run q), z.2.2.selPartner a = q.2.selPartner a := by
  intro z hz
  obtain ⟨-, hz2⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
  rw [hz2]
  rcases t with (n | x) | req
  · rfl
  · exact congrFun (ghostUpdate_hash g x q.1 z.2.1 z.1 q.2).1 a
  · obtain ⟨-, gfirst, grep⟩ := ghostUpdate_sign g req q.1 z.2.1 z.1 q.2
    rcases hl : q.1.snap req.leafIndex with _ | sl
    · rw [gfirst hl]
      have hne : a ≠ req.leafIndex := fun he => h ⟨req, rfl, he.symm, he ▸ hl⟩
      exact Function.update_of_ne hne _ _
    · rw [grep (by simp [hl])]

/-- L12 at a table: VCVio's `expected_credit_of_increments` with `selCredit`. -/
theorem run2_sel_le (g : Table) (a : LeafIndex) :
    Pr{let z ← run2 A g}[z.2.2.selPartner a = true] ≤
      expect (run2 A g) (fun z => (z.2.1.slice g a).Phi / digestCount +
        ((z.2.1.slice g a).S.card : ℝ≥0∞) / (codewordRate * digestCount)) := by
  classical
  have mono : ∀ t q z, z ∈ support ((impl2 g t).run q) → selCredit g a q ≤ selCredit g a z.2 := by
    intro t q z hz
    unfold selCredit
    by_cases h : (q.1.snap a).isSome
    · have hslice := impl2_slice g a t q (fun x _ hc => by
        rw [hc.1] at h
        exact absurd h (by simp)) z hz
      simp only [h, snap_isSome_step g a t q h z hz, ↓reduceIte, hslice, le_refl]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, zero_le]
  have credit := expected_credit_of_increments (impl2 g) (fun q => q.2.selPartner a = true)
    (selCredit g a) mono (fun t q hq => ?_) (advPrime A (publicKeyOfRest g.rest))
    (RunState.init, Ghost.init)
  · have hP := prEvent_le_expected_of_credit (run2 A g) (fun z => z.2.2.selPartner a = true)
      (fun z => selCredit g a z.2)
      (le_trans (by simp [selCredit, RunState.init, Ghost.init]) credit)
    refine hP.trans (expect_mono_of_support _ fun z _ => ?_)
    unfold selCredit
    split
    · exact le_rfl
    · exact zero_le
  · by_cases hfirst : ∃ req, t = .inr req ∧ req.leafIndex = a ∧ q.1.snap a = none
    · obtain ⟨req, rfl, rfl, hs⟩ := hfirst
      refine ⟨(q.1.slice g req.leafIndex).Phi / digestCount +
        ((q.1.slice g req.leafIndex).S.card : ℝ≥0∞) / (codewordRate * digestCount), ?_,
        fun z hz => ?_⟩
      · rw [impl2, QueryImpl.extendState_apply, bind_pure_comp, prEvent_map]
        refine le_of_eq_of_le (prEvent_congr _ _ _ fun p => ?_) (signStep_sel_le g req q.1 hs)
        simp only [(ghostUpdate_sign g req q.1 p.2 p.1 q.2).2.1 hs,
          Function.update_self, decide_eq_true_eq]
      · have hslice := impl2_slice g req.leafIndex (.inr req) q (fun x hx => by cases hx) z hz
        have hsnap : (z.2.1.snap req.leafIndex).isSome := by
          obtain ⟨hz1, -⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
          rcases signStep_table g req q.1 _ hz1 with ⟨h1, -⟩ | ⟨-, c2, so, sa, tr, h', -⟩
          · rw [hs] at h1
            cases h1
          · have h'' : z.2.1 = _ := h'
            rw [h'']
            simp
        simp only [selCredit, hs, hsnap, hslice, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, add_zero, le_refl]
    · refine ⟨0, le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hq ?_),
        fun z hz => by rw [zero_add]; exact mono t q z hz⟩
      rw [← selPartner_step g a t q hfirst z hz]
      exact hz'

/-- L12: `Sel_a` costs the partnered weight and the stopped fresh rate. -/
theorem prEvent_sel_le (a : LeafIndex) :
    Pr{let z ← G2 A}[Run.sel z.2 a] ≤
      expect (G2 A) (fun z => (Outcome.slice z a).Phi) / digestCount +
        expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) /
          (codewordRate * digestCount) := by
  have h : expect (G2 A) (fun z => (Outcome.slice z a).Phi) / digestCount +
      expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) /
        (codewordRate * digestCount) =
      expect (G2 A) (fun z => (Outcome.slice z a).Phi / digestCount +
        ((Outcome.slice z a).S.card : ℝ≥0∞) / (codewordRate * digestCount)) := by
    simp only [div_eq_mul_inv]
    rw [expect_add, expect_mul_const, expect_mul_const]
  rw [h, prEvent_G2, expect_G2]
  exact tsum_le_tsum fun g => mul_le_mul_right (run2_sel_le A g a) _

/-! ## L16: accounting -/

/-- L16, in expectation: probes, cold target queries and `(1 + theta')` per cell cost `2q'/N`. -/
theorem accounting_le (q' : Nat) (hq : q' < 2 ^ 127)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount +
        expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount +
        ∑ a, (1 + theta q') * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) /
          digestCount ≤
      ((2 * q' : Nat) : ℝ≥0∞) / digestCount := by
  have h2 : 1 + theta q' ≤ 2 := by
    have := theta_lt_one q' hq
    calc 1 + theta q' ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  have hpath : expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞) + z.2.2.2.targetQueries +
      2 * ∑ a, ((Outcome.slice z a).n : ℝ≥0∞)) ≤ ((2 * q' : Nat) : ℝ≥0∞) :=
    expect_le_const _ fun z hz => by
      have h := probes_add_targetQueries_add_cells_le A q' hcap z hz
      exact_mod_cast h
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← add_mul, ← add_mul]
  refine mul_le_mul_left (le_trans ?_ hpath) _
  rw [expect_add, expect_add, expect_const_mul, expect_sum, Finset.mul_sum]
  gcongr with a

end XmssSecurity.Fresh
