module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Good
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Lazy
public import EthLib.Cryptography.Proofs.BadOnBudget

/-!
# Proofs: the flag of the table world rises rarely

A fresh answer is uniform, or a fixed challenge with a uniform rest.

Its capacity hits one of the at most `2N` capacities seen with chance at most `2N · ε`.

Over at most `N` duplexing calls, the flag rises with chance at most `N · 2N · ε`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace EthLib.Cryptography.Sponge

namespace SeededDuplex

open OracleComp OracleSpec ENNReal

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-- The capacity of a uniform rest lies in a set `F` with chance at most `|F| · ε`. -/
theorem prEvent_capW_mem_le {ε : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ ε) (F : Finset Cp) :
    Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w ∈ F] ≤ F.card * ε := by
  refine le_trans (le_of_eq ?_) (prEvent_exists_finset_le_card_mul F _ (fun c w => D.capW w = c)
    fun c _ => hcap c)
  congr 2
  funext w
  simp

/-- The capacity of a fresh answer lies in a set `F` with chance at most `|F| · ε`. -/
theorem prEvent_cap_tableAnswer_le {ε : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ ε) (g : Root × Fin n → Z)
    (s : SeedState Dg St Root n) (x : St) (F : Finset Cp) :
    Pr{let y ← D.tableAnswer g s x}[D.cap y ∈ F] ≤ F.card * ε := by
  unfold tableAnswer
  split
  · rw [prEvent_map]
    simpa [Function.comp_def, cap] using D.prEvent_capW_mem_le hcap F
  · rw [← (uniform_build D).prEvent_eq (fun y => D.cap y ∈ F)]
    simp only [prEvent_norm, cap, Equiv.symm_apply_apply]
    rw [OracleComp.prEvent_bind_const]
    simpa using D.prEvent_capW_mem_le hcap F

/-- At most two capacities per answered state are seen, and the one of the first states. -/
theorem card_forb_le (s : SeedState Dg St Root n) : (D.forb s).card ≤ 2 * s.log.length + 1 := by
  unfold forb
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append, List.length_map]
  rcases s.iv <;> simp <;> omega

/-- A step whose outcomes keep the flag down raises it with chance zero. -/
theorem prEvent_bad_eq_zero {σ : Type} {α : Type} (oa : ProbComp (α × SeedState Dg St Root n × σ))
    (h : ∀ z ∈ support oa, z.2.1.bad = false) : Pr{let z ← oa}[z.2.1.bad = true] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hb => by simp [h z hz] at hb

/-- **The collision budget**: the flag rises with chance at most `N · 2N · ε`.

Here the computation makes at most `N` duplexing calls. -/
theorem prEvent_bad_le {ε : ℝ≥0∞} (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ ε)
    (g : Root × Fin n → Z) {α : Type} (X : OracleComp (DuplexRomSpec Msg Dg St) α) {N : ℕ}
    (hX : IsQueryBoundP X (isDuplexCallQuery (Dg := Dg) · = true) N) :
    Pr{let z ← (simulateQ (D.tableImpl g) X).run (SeedState.init, ∅)}[z.2.1.bad = true] ≤
      N * (2 * N * ε) := by
  -- The budget left and the answered states add up to at most `N`.
  refine prEvent_bad_le_of_isQueryBound (impl := D.tableImpl g)
    (fun b (s : SeedState Dg St Root n × (Msg →ₒ Dg).QueryCache) => s.1.log.length + b ≤ N)
    (fun s => s.1.bad = true) (fun b => b * (2 * N * ε)) ?_ ?_ hX (by simp [SeedState.init])
    (by simp [SeedState.init])
  · rintro t b ⟨s, c⟩ hq hinv - z hz -
    rcases t with k | m | x
    · rw [D.tableImpl_coin g k s c hz]
      simpa [isDuplexCallQuery] using hinv
    · rw [(D.tableImpl_hash g m s c hz).2]
      simp only [isDuplexCallQuery, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact hinv
    · have hb : 0 < b := by simpa [isDuplexCallQuery] using hq
      rcases D.tableImpl_call g x s c hz with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
        simp only [isDuplexCallQuery, ↓reduceIte]
        dsimp only at hinv
        omega
      · rw [h]
        simp only [log_record, List.length_cons, isDuplexCallQuery, ↓reduceIte]
        dsimp only at hinv
        omega
  · rintro t b ⟨s, c⟩ hq hinv hbad
    simp only [Bool.not_eq_true] at hbad
    rcases t with k | m | x
    · rw [prEvent_bad_eq_zero _ fun z hz => by rw [D.tableImpl_coin g k s c hz]; exact hbad]
      simp [isDuplexCallQuery]
    · rw [prEvent_bad_eq_zero _ fun z hz => by
        rw [(D.tableImpl_hash g m s c hz).2]; split_ifs <;> exact hbad]
      simp [isDuplexCallQuery]
    · have hb : 0 < b := by simpa [isDuplexCallQuery] using hq
      simp only [isDuplexCallQuery, ↓reduceIte]
      have hsplit : (b : ℝ≥0∞) * (2 * N * ε) = 2 * N * ε + ((b - 1 : ℕ) : ℝ≥0∞) * (2 * N * ε) := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb
        simp [add_mul, add_comm]
      rw [hsplit]
      gcongr
      rcases ha : s.answer x with _ | y
      · rw [D.tableImpl_call_fresh_run g x s c ha, prEvent_map]
        simp only [bad_record, hbad, Bool.false_or, decide_eq_true_eq]
        refine (D.prEvent_cap_tableAnswer_le hcap g s x _).trans ?_
        have hcard : (insert (D.cap x) (D.forb s)).card ≤ 2 * N := by
          have := D.card_forb_le s
          have := Finset.card_insert_le (D.cap x) (D.forb s)
          dsimp only at hinv
          omega
        have hcard' : ((insert (D.cap x) (D.forb s)).card : ℝ≥0∞) ≤ 2 * N := by
          exact_mod_cast hcard
        gcongr
      · rw [prEvent_bad_eq_zero _ fun z hz => by
          rw [D.tableImpl_call_run_of_answer g x s c ha] at hz
          rw [(mem_support_pure_iff _ _).mp hz]
          exact hbad]
        exact bot_le

end SeededDuplex

end EthLib.Cryptography.Sponge
