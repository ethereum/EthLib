module

public import EthLib.Cryptography.Proofs.Wots.AcceptedScan
public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.IdealSearch

/-!
# Proofs: the codeword search from any hash cache, in the random-oracle model

Source: the leanXMSS specification draft, section "WOTS+C", paragraphs "Codewords" and "Signing".

A cached trial uses its stored answer, and a fresh trial draws a uniform one.

So the chance that the search selects a randomizer, or a codeword, is a fold over its trials.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.Unforgeability

open OracleComp OracleSpec ENNReal AcceptedScan
open EthLib.Cryptography.Xmss
open EthLib.Cryptography.Xmss.Constants
open XmssSecurity (OracleWorld HashSpec HashOutput HashInput)

/-! ## The answers that stop the search -/

/-- The answers of `H` whose first 16 bytes are the digest of a codeword. -/
def codewordAnswers : Finset HashOutput :=
  Finset.univ.filter fun u => (codeword? (halfOf 0 (ofOutput u))).isSome

/-- An answer stops the search exactly when its digest is a codeword. -/
theorem mem_codewordAnswers (u : HashOutput) :
    u ∈ codewordAnswers ↔ (codeword? (halfOf 0 (ofOutput u))).isSome := by
  simp only [codewordAnswers, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A uniform answer stops the search with probability `|C| / 2^128`. -/
theorem prEvent_mem_codewordAnswers :
    Pr{let u ← $ᵗ HashOutput}[u ∈ codewordAnswers] = (CODE_SIZE : ℝ≥0∞) / 2 ^ 128 := by
  rw [← card_codeword, ← prEvent_halfOf_ofOutput]
  exact prEvent_congr _ _ _ fun u => mem_codewordAnswers u

/-- **A uniform answer gives a codeword `x` with probability `1 / 2^128`.**

Exactly one digest is the digest of `x`, and the first half of a uniform answer is uniform. -/
theorem prEvent_codeword_eq {d : Digest} {x : Vector (Fin CHAIN_LENGTH) V}
    (hd : codeword? d = some x) :
    Pr{let u ← $ᵗ HashOutput}[codeword? (halfOf 0 (ofOutput u)) = some x] =
      (1 : ℝ≥0∞) / 2 ^ 128 := by
  have hunique (d' : Digest) : codeword? d' = some x ↔ d' = d :=
    ⟨fun h => eq_of_codeword h hd, fun h => h ▸ hd⟩
  simp_rw [hunique]
  rw [prEvent_halfOf_ofOutput (fun d' => d' = d)]
  simp

/-! ## The search as a scan

The search reads one answer per trial, at the trial input `P | A_msg(l, e) | M | rho_j`.

VCVio's scan for the first accepted answer makes the same reads, and returns the counter. -/

/-- The search's result from the scan's.

Trial `j` with the answer `u` gives `rho_j` and the codeword of `u`. -/
def searchResult (base : Randomizer) (z : Option (ℕ × HashOutput)) :
    Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) :=
  z.bind fun p => (codeword? (halfOf 0 (ofOutput p.2))).map fun x => (trialRandomizer base p.1, x)

/-- Trials below `2^32` of one base hash distinct inputs. -/
theorem trialInput_inj (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) {j j' : ℕ} (hj : j < 2 ^ 32) (hj' : j' < 2 ^ 32)
    (h : trialInput publicParam layer e msg base j = trialInput publicParam layer e msg base j') :
    j = j' := by
  have hin := (thInput_inj (Hash.Keccak.lanesBytes_injective h)).2.2
  have hr := (Array.append_inj hin rfl).2
  simp only [Hash.Keccak.Lanes2.toArray, List.toArray, Array.mk.injEq, List.cons.injEq,
    and_true] at hr
  exact trialRandomizer_inj base hj hj' (Hash.Keccak.Lanes2.ext hr.1 hr.2)

/-- The trials of a window that ends by `2^32` hash distinct inputs. -/
theorem nodup_trialInput (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) {c fuel : ℕ} (hwindow : c + fuel ≤ 2 ^ 32) :
    ((List.range' c fuel).map (trialInput publicParam layer e msg base)).Nodup := by
  refine (List.nodup_range' (step := 1) (by decide)).map_on fun j hj j' hj' h => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hj
  obtain ⟨i', hi', rfl⟩ := List.mem_range'.mp hj'
  exact trialInput_inj publicParam layer e msg base (by omega) (by omega) h

/-- **Under the random oracle, the search is the scan of its trial inputs.**

Both make the same queries in the same order, so they leave the same cache. -/
theorem simulateQ_findCodeword_eq_scanWithAnswer (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    simulateQ HashSpec.romImpl
        (Internal.findCodeword queryH publicParam layer e msg base c fuel :
          OracleComp OracleWorld _) =
      searchResult base <$> simulateQ HashSpec.randomOracle
        (scanWithAnswer codewordAnswers (trialInput publicParam layer e msg base)
          (List.range' c fuel)) := by
  rw [Internal.findCodeword_eq, Wots.findFirst_map_monad (simulateQ HashSpec.romImpl)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f)]
  -- Each trial is one query to the random oracle, whose answer's digest is decoded.
  have htrial (rho : Randomizer) :
      simulateQ HashSpec.romImpl
          (codeword? <$> messageDigest queryH publicParam layer e msg rho :
            OracleComp OracleWorld _) =
        (fun u => codeword? (halfOf 0 (ofOutput u))) <$> HashSpec.randomOracle
          (Hash.Keccak.lanesBytes
            (thInput publicParam (Address.msg layer e) (msg ++ rho.toArray))) := by
    rw [codeword_messageDigest_queryH, simulateQ_map, roSim.simulateQ_liftM_spec_query]
  simp only [htrial]
  exact Wots.findFirst_eq_scanWithAnswer HashSpec.randomOracle (trialRandomizer base)
    (fun rho => Hash.Keccak.lanesBytes
      (thInput publicParam (Address.msg layer e) (msg ++ rho.toArray)))
    _ codewordAnswers mem_codewordAnswers c fuel

/-! ## The law of the search from any cache -/

/-- **The chance of any event on the search's result is a fold over its trials, from any cache.**

A cached trial stops the search when its answer is a codeword answer, and passes on otherwise.

A fresh trial draws a uniform answer.

The hypothesis `c + fuel <= 2^32` on the window `[c, c + fuel)` keeps its trial inputs distinct. -/
theorem prEvent_findCodeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) {c fuel : ℕ} (hwindow : c + fuel ≤ 2 ^ 32)
    (cache : HashSpec.QueryCache)
    (event : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V) → Prop) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (Internal.findCodeword queryH publicParam layer e msg base c fuel)).run cache}[
          event z.1] =
      answerProbability codewordAnswers (trialInput publicParam layer e msg base) cache
        (fun z => event (searchResult base z)) (List.range' c fuel) := by
  rw [simulateQ_findCodeword_eq_scanWithAnswer, StateT.run_map]
  simp only [prEvent_norm]
  exact prEvent_scanWithAnswer _ _ _ (nodup_trialInput publicParam layer e msg base hwindow)
    cache (fun z => event (searchResult base z))

/-- **The chance that the search selects the randomizer `target`, from any cache.**

It assumes the window bound `c + fuel <= 2^32`.

A cached codeword answer at trial `j` selects `rho_j`, and a cached other answer passes on.

A fresh trial selects `rho_j` with probability `|C| / 2^128`, and passes on otherwise. -/
theorem prEvent_findCodeword_randomizer (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base target : Randomizer) {c fuel : ℕ} (hwindow : c + fuel ≤ 2 ^ 32)
    (cache : HashSpec.QueryCache) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (Internal.findCodeword queryH publicParam layer e msg base c fuel)).run cache}[
          z.1.map Prod.fst = some target] =
      (List.range' c fuel).foldr (fun j tail =>
        match cache (trialInput publicParam layer e msg base j) with
        | some u => if u ∈ codewordAnswers then
            (if trialRandomizer base j = target then 1 else 0) else tail
        | none => (CODE_SIZE : ℝ≥0∞) / 2 ^ 128 * (if trialRandomizer base j = target then 1 else 0)
            + (1 - (CODE_SIZE : ℝ≥0∞) / 2 ^ 128) * tail) 0 := by
  classical
  refine (prEvent_findCodeword publicParam layer e msg base hwindow cache
    (fun r => r.map Prod.fst = some target)).trans ?_
  unfold answerProbability
  -- A codeword answer at trial `j` selects `rho_j`.
  have hsel (j : ℕ) {u : HashOutput} (hu : u ∈ codewordAnswers) :
      (searchResult base (some (j, u))).map Prod.fst = some target ↔
        trialRandomizer base j = target := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((mem_codewordAnswers u).mp hu)
    simp only [searchResult, Option.bind_some, hy, Option.map_some, Option.some.injEq]
  -- A fresh trial selects `rho_j` when its answer is a codeword answer and `rho_j` is the target.
  have hfresh (j : ℕ) :
      Pr{let u ← $ᵗ HashOutput}[u ∈ codewordAnswers ∧
        (searchResult base (some (j, u))).map Prod.fst = some target] =
        (CODE_SIZE : ℝ≥0∞) / 2 ^ 128 * (if trialRandomizer base j = target then 1 else 0) := by
    rw [← prEvent_mem_codewordAnswers]
    by_cases ht : trialRandomizer base j = target
    · simp only [ht, ↓reduceIte, mul_one]
      exact prEvent_congr _ _ _ fun u => ⟨And.left, fun hu => ⟨hu, (hsel j hu).mpr ht⟩⟩
    · simp only [ht, ↓reduceIte, mul_zero]
      refine (prEvent_congr _ _ _ fun u =>
        ⟨fun h => ht ((hsel j h.1).mp h.2), False.elim⟩).trans ?_
      simp
  -- An exhausted search selects nothing.
  have hnone : ¬(searchResult base none).map Prod.fst = some target := by simp [searchResult]
  simp only [hfresh, prEvent_not_eq_one_sub, prEvent_mem_codewordAnswers, hnone, ↓reduceIte]
  congr 1
  funext j tail
  cases cache (trialInput publicParam layer e msg base j) with
  | none => rfl
  | some u =>
    by_cases hu : u ∈ codewordAnswers
    · simp only [hu, ↓reduceIte, hsel j hu]
    · simp only [hu, ↓reduceIte]

/-- **The chance that the search selects the codeword `x`, from any cache.**

It assumes the window bound `c + fuel <= 2^32` and `codeword? d = some x` for a digest `d`.

A cached codeword answer at trial `j` decides: it counts when its codeword is `x`; others pass on.

A fresh trial gives `x` with probability `1 / 2^128`, and passes on with `1 - |C| / 2^128`. -/
theorem prEvent_findCodeword_codeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) {c fuel : ℕ} (hwindow : c + fuel ≤ 2 ^ 32)
    (cache : HashSpec.QueryCache) {d : Digest} {x : Vector (Fin CHAIN_LENGTH) V}
    (hd : codeword? d = some x) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (Internal.findCodeword queryH publicParam layer e msg base c fuel)).run cache}[
          z.1.map Prod.snd = some x] =
      (List.range' c fuel).foldr (fun j tail =>
        match cache (trialInput publicParam layer e msg base j) with
        | some u => if u ∈ codewordAnswers then
            (if codeword? (halfOf 0 (ofOutput u)) = some x then 1 else 0) else tail
        | none => (1 : ℝ≥0∞) / 2 ^ 128 + (1 - (CODE_SIZE : ℝ≥0∞) / 2 ^ 128) * tail) 0 := by
  classical
  refine (prEvent_findCodeword publicParam layer e msg base hwindow cache
    (fun r => r.map Prod.snd = some x)).trans ?_
  unfold answerProbability
  -- The search selects `x` exactly when the selected answer's codeword is `x`.
  have hrep (j : ℕ) (u : HashOutput) :
      (searchResult base (some (j, u))).map Prod.snd = some x ↔
        codeword? (halfOf 0 (ofOutput u)) = some x := by
    cases h : codeword? (halfOf 0 (ofOutput u)) <;>
      simp only [searchResult, Option.bind_some, h, Option.map_some, Option.map_none,
        Option.some.injEq, reduceCtorEq]
  -- A fresh answer whose codeword is `x` is a codeword answer.
  have hfresh (j : ℕ) :
      Pr{let u ← $ᵗ HashOutput}[u ∈ codewordAnswers ∧
        (searchResult base (some (j, u))).map Prod.snd = some x] = (1 : ℝ≥0∞) / 2 ^ 128 := by
    rw [← prEvent_codeword_eq hd]
    refine prEvent_congr _ _ _ fun u => ?_
    rw [hrep, mem_codewordAnswers]
    exact ⟨And.right, fun h => ⟨by rw [h]; rfl, h⟩⟩
  -- An exhausted search selects nothing.
  have hnone : ¬(searchResult base none).map Prod.snd = some x := by simp [searchResult]
  simp only [hfresh, prEvent_not_eq_one_sub, prEvent_mem_codewordAnswers, hnone, ↓reduceIte]
  congr 1
  funext j tail
  cases cache (trialInput publicParam layer e msg base j) with
  | none => rfl
  | some u => simp only [hrep]

end EthLib.Cryptography.Xmss.Unforgeability
