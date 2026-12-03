module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Lemmas
import Mathlib.Data.BitVec

/-!
# Fresh leanXMSS proof: how the steps of `G2` move the slices

The slice of slot `bd(a)` changes only at a cold query of `A'` at one of its cells while `a` is
not requested: the step draws a fresh answer and writes it into the cell. Every other step leaves
every slice as it is.

Proved here: L14 (`Slice.H_le`), and L16's pathwise count
(`probes_add_targetQueries_add_cells_le`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

-- Membership in these sets of cells must not unfold: `Finset.univ` over `Message × Randomness`
-- has `2^384` elements.
attribute [local irreducible] Slice.cells Slice.codewordCells Slice.K

/-! ## Cells of slot `bd(a)` -/

/-- Bottom-digest inputs of distinct leaves, or of distinct cells, are distinct. -/
theorem encodingInput_inj {P : PublicParameter} {a a' : LeafIndex} {u u' : Message × Randomness}
    (h : encodingInput P a u = encodingInput P a' u') : a = a' ∧ u = u' := by
  have ha : a = a' := HashDomain.encoding.inj (tweakableHashInput_inj h).1
  subst ha
  have := encodingCell_encodingInput P a u'
  rw [← h, encodingCell_encodingInput] at this
  exact ⟨rfl, Option.some.inj this⟩

/-- Writing a cell of slot `bd(a)` writes the slice at that cell. -/
theorem sliceOf_cacheQuery_self (P : PublicParameter) (a : LeafIndex) (c : QueryCache HashSpec)
    (u : Message × Randomness) (v : HashOutput) :
    sliceOf P a (c.cacheQuery (encodingInput P a u) v) = Function.update (sliceOf P a c) u (some v) := by
  funext w
  by_cases hw : w = u
  · subst hw
    simp [sliceOf]
  · rw [Function.update_of_ne hw]
    exact QueryCache.cacheQuery_of_ne _ _ fun h => hw (encodingInput_inj h).2

/-- Writing an input off slot `bd(a)` leaves its slice. -/
theorem sliceOf_cacheQuery_of_ne (P : PublicParameter) (a : LeafIndex) (c : QueryCache HashSpec)
    {x : HashInput} (hx : ∀ w, x ≠ encodingInput P a w) (v : HashOutput) :
    sliceOf P a (c.cacheQuery x v) = sliceOf P a c := by
  funext w
  exact QueryCache.cacheQuery_of_ne _ _ fun h => hx w h.symm

/-- A cache that changes only off slot `bd(a)` leaves its slice. -/
theorem sliceOf_congr (P : PublicParameter) (a : LeafIndex) {c c' : QueryCache HashSpec}
    (h : ∀ w, c' (encodingInput P a w) = c (encodingInput P a w)) : sliceOf P a c' = sliceOf P a c :=
  funext h

/-! ## Counting the cells of a slice -/

namespace Slice

/-- A new cell is one more cached cell. -/
theorem cells_update (sl : Slice) {u : Message × Randomness} (hu : sl u = none) (v : HashOutput) :
    Slice.cells (Function.update sl u (some v)) = insert u sl.cells := by
  ext w
  by_cases hw : w = u
  · subst hw
    simp [cells]
  · simp [cells, hw]

theorem n_update (sl : Slice) {u : Message × Randomness} (hu : sl u = none) (v : HashOutput) :
    Slice.n (Function.update sl u (some v)) = sl.n + 1 := by
  rw [n, cells_update sl hu, Finset.card_insert_of_notMem (by simp [cells, hu])]
  rfl

/-- A new cell is a codeword cell exactly when its answer truncates to a codeword. -/
theorem codewordCells_update (sl : Slice) {u : Message × Randomness} (hu : sl u = none)
    (v : HashOutput) :
    Slice.codewordCells (Function.update sl u (some v)) =
      if IsCodewordDigest (truncateHash v) = true then insert u sl.codewordCells
      else sl.codewordCells := by
  ext w
  by_cases hw : w = u
  · subst hw
    split <;> simp_all [codewordCells, digest]
  · split <;> simp [codewordCells, digest, hw]

theorem V_update (sl : Slice) {u : Message × Randomness} (hu : sl u = none) (v : HashOutput) :
    Slice.V (Function.update sl u (some v)) =
      sl.V + if IsCodewordDigest (truncateHash v) = true then 1 else 0 := by
  rw [V, codewordCells_update sl hu]
  by_cases hv : IsCodewordDigest (truncateHash v) = true
  · simp only [hv, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [codewordCells, digest, hu])]
    rfl
  · simp only [hv, ↓reduceIte, Bool.false_eq_true, add_zero]
    rfl

/-- The empty slice has no cells. -/
theorem n_empty : Slice.n (fun _ => none) = 0 := by
  simp [n, cells]

theorem V_empty : Slice.V (fun _ => none) = 0 := by
  simp [V, codewordCells, digest]

end Slice

/-! ## The steps of `G2` on a slice -/

/-- `x` is an empty cell of slot `bd(a)` and `a` is not requested: the only input whose query
moves the slice of `a`. -/
def ColdCell (g : Table) (s : RunState) (a : LeafIndex) (x : HashInput) : Prop :=
  s.snap a = none ∧ s.cache x = none ∧ ∃ u, x = encodingInput (g (.inr .parameter)) a u

/-- A step of `G2`'s run state at a table moves the slice of `a` only at a query of a cold cell
of `a`. -/
theorem implAt_slice (g : Table) (a : LeafIndex) (t : (OracleWorld + SigningSpec).Domain)
    (s : RunState) (h : ∀ x, t = .inl (.inr x) → ¬ColdCell g s a x) :
    ∀ y ∈ support ((implAt true g t).run s), y.2.slice g a = s.slice g a := by
  intro y hy
  change y ∈ support (simulateQ (tableAnswer g) ((implO true true t).run s)) at hy
  rcases t with (n | x) | req
  · simp [implO] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  · obtain ⟨hsnap, -⟩ := hashStep_fields true true x s y (support_simulateQ_subset _ _ hy)
    obtain ⟨-, hcache⟩ := hashStep_table g x s y hy
    unfold RunState.slice
    rw [hsnap]
    rcases hs : s.snap a with _ | sl
    · simp only [Option.getD_none]
      rcases hcache with hc | ⟨hc0, hc, -⟩
      · rw [hc]
      · rw [hc]
        exact sliceOf_cacheQuery_of_ne _ _ _ (fun w hw => h x rfl ⟨hs, hc0, w, hw⟩) _
    · rfl
  · rcases signStep_table g req s y hy with ⟨-, rfl⟩ | ⟨hnone, c2, so, sa, tr, hy2, hch, -⟩
    · rfl
    · unfold RunState.slice
      rw [hy2]
      dsimp only
      by_cases ha : a = req.leafIndex
      · subst ha
        rw [Function.update_self, hnone]
        rfl
      · rw [Function.update_of_ne ha]
        rcases s.snap a with _ | sl
        · refine sliceOf_congr _ _ fun w => ?_
          by_contra hne
          obtain ⟨-, w', hw'⟩ := hch _ hne
          exact ha (encodingInput_inj hw').1
        · rfl

/-- The same for `G2`'s handler with its ghost record. -/
theorem impl2_slice (g : Table) (a : LeafIndex) (t : (OracleWorld + SigningSpec).Domain)
    (q : RunState × Ghost) (h : ∀ x, t = .inl (.inr x) → ¬ColdCell g q.1 a x) :
    ∀ z ∈ support ((impl2 g t).run q), z.2.1.slice g a = q.1.slice g a := fun z hz =>
  implAt_slice g a t q.1 h (z.1, z.2.1)
    ((QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz).1

/-- A query of an empty bottom-digest cell draws a fresh answer and writes it to `c_A`. -/
theorem implAt_encoding (g : Table) (a : LeafIndex) (u : Message × Randomness) (s : RunState)
    (hc : s.cache (encodingInput (g (.inr .parameter)) a u) = none) :
    (implAt true g (.inl (.inr (encodingInput (g (.inr .parameter)) a u)))).run s =
      (fun v => (v, { s with cache := (s.cache.cacheQuery
        (encodingInput (g (.inr .parameter)) a u) v) })) <$> ($ᵗ HashOutput) := by
  change simulateQ (tableAnswer g) ((hashStep true true _).run s) = _
  rw [hashStep_table_free g true true _ s hc (by rw [chainSlot_encodingInput]; rfl),
    keygenCache_encodingInput]

/-- The same for `G2`'s handler with its ghost record. -/
theorem impl2_encoding (g : Table) (a : LeafIndex) (u : Message × Randomness)
    (q : RunState × Ghost) (hc : q.1.cache (encodingInput (g (.inr .parameter)) a u) = none) :
    (impl2 g (.inl (.inr (encodingInput (g (.inr .parameter)) a u)))).run q =
      (fun v => (v, ({ q.1 with cache := (q.1.cache.cacheQuery
          (encodingInput (g (.inr .parameter)) a u) v) },
        ghostUpdate g (.inl (.inr (encodingInput (g (.inr .parameter)) a u))) q.1 v
          { q.1 with cache := (q.1.cache.cacheQuery
            (encodingInput (g (.inr .parameter)) a u) v) } q.2))) <$> ($ᵗ HashOutput) := by
  simp only [impl2, QueryImpl.extendState_apply]
  rw [implAt_encoding g a u q.1 hc]
  simp [map_eq_bind_pure_comp]

/-- The write of a cold cell, read on the slice of its leaf. -/
theorem slice_cacheQuery_self (g : Table) (a : LeafIndex) (u : Message × Randomness)
    (s : RunState) (hs : s.snap a = none) (v : HashOutput) :
    RunState.slice g { s with cache := (s.cache.cacheQuery
      (encodingInput (g (.inr .parameter)) a u) v) } a =
      Function.update (s.slice g a) u (some v) := by
  simp only [RunState.slice, hs, Option.getD_none]
  exact sliceOf_cacheQuery_self _ _ _ _ _

/-! ## A slice as a cache of the lazy random oracle on cells

The signer's scan of message `m` is VCVio's first-accepted scan of the cells `(m, rho)`, along
the orbit of `rho -> rho + 1`; its selection weights are the slice's `W`. -/

/-- A slice as a cache of the lazy random oracle on cells. -/
def Slice.cache (sl : Slice) : QueryCache ((Message × Randomness) →ₒ HashOutput) :=
  QueryCache.ofFn sl

/-- The cell `(m, rho)` of message `m`. -/
def cellAt (m : Message) (ρ : Randomness) : Message × Randomness := (m, ρ)

theorem mem_acceptedAnswers (y : HashOutput) :
    y ∈ acceptedAnswers ↔ IsCodewordDigest (truncateHash y) = true := by
  simp [acceptedAnswers]

/-- A uniform answer truncates to a codeword with probability `p`. -/
theorem prEvent_accepted :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y ∈ acceptedAnswers] = codewordRate := by
  have h : Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y ∈ acceptedAnswers] =
      Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[IsCodewordDigest (truncateHash y) = true] :=
    prEvent_congr _ _ _ fun y => mem_acceptedAnswers y
  rw [h, ← prEvent_map ($ᵗ HashOutput) truncateHash (fun d => IsCodewordDigest d = true),
    EvalDistEq.prEvent_eq EthLib.Cryptography.HashSig.evalDist_truncate_uniformHashOutput,
    SampleableType.prEvent_uniformSample, codewordRate, digestCount, Fintype.card_bitVec]
  rfl

theorem prEvent_not_accepted :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y ∉ acceptedAnswers] = 1 - codewordRate := by
  rw [prEvent_not_eq_one_sub, prEvent_accepted]

/-- `rho -> rho - 1`, iterated `k` times. -/
theorem increment_symm_iterate (ρ : Randomness) (k : Nat) :
    (⇑increment.symm)^[k] ρ = ρ - BitVec.ofNat randomnessBits k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change ρ - BitVec.ofNat randomnessBits k - 1 = _
    rw [sub_sub, BitVec.ofNat_add]
    rfl

theorem increment_iterate (ρ : Randomness) (k : Nat) :
    (⇑increment)^[k] ρ = ρ + BitVec.ofNat randomnessBits k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change ρ + BitVec.ofNat randomnessBits k + 1 = _
    rw [add_assoc, BitVec.ofNat_add]
    rfl

/-- The signer's scan of `2^32` randomizers visits distinct cells. -/
theorem orbit_nodup (m : Message) (r : Randomness) :
    ((AcceptedScan.orbit increment signingAttemptLimit r).map (cellAt m)).Nodup := by
  refine List.Nodup.map (fun ρ ρ' h => congrArg Prod.snd h) ?_
  refine List.nodup_ofFn.2 fun i j h => Fin.ext ?_
  rw [increment_iterate, increment_iterate] at h
  have := congrArg BitVec.toNat (add_left_cancel h)
  have hi := i.isLt
  have hj := j.isLt
  simp only [signingAttemptLimit] at hi hj
  simp only [BitVec.toNat_ofNat, randomnessBits] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- VCVio's pass factor is the slice's. -/
theorem passFactor_eq (sl : Slice) (m : Message) (ρ : Randomness) :
    AcceptedScan.passFactor acceptedAnswers (cellAt m) sl.cache ρ = sl.passFactor (m, ρ) := by
  unfold AcceptedScan.passFactor Slice.passFactor Slice.digest
  have hc : sl.cache.toFn (cellAt m ρ) = sl (m, ρ) := rfl
  rw [hc]
  rcases sl (m, ρ) with _ | w
  · exact prEvent_not_accepted
  · simp only [Option.map_some, mem_acceptedAnswers]

/-- VCVio's selection weight is the slice's `W`. -/
theorem selectionWeight_eq (sl : Slice) (m : Message) (ρ : Randomness) :
    AcceptedScan.selectionWeight acceptedAnswers (cellAt m) increment signingAttemptLimit
      sl.cache ρ = sl.W (m, ρ) := by
  unfold AcceptedScan.selectionWeight Slice.W
  refine Finset.sum_congr rfl fun d _ => Finset.prod_congr rfl fun k _ => ?_
  rw [increment_symm_iterate, passFactor_eq]

/-- The randomizers `rho` with `(m, rho)` in a set of cells. -/
noncomputable def rowsIn (F : Finset (Message × Randomness)) (m : Message) : Finset Randomness :=
  Finset.univ.filter fun ρ => (m, ρ) ∈ F

theorem mem_rowsIn {F : Finset (Message × Randomness)} {m : Message} {ρ : Randomness} :
    ρ ∈ rowsIn F m ↔ (m, ρ) ∈ F := by
  rw [rowsIn, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- A sum over a set of cells, line by line. -/
theorem sum_eq_sum_rowsIn (F : Finset (Message × Randomness)) (f : Message × Randomness → ℝ≥0∞) :
    ∑ u ∈ F, f u = ∑ m, ∑ ρ ∈ rowsIn F m, f (m, ρ) := by
  rw [← Finset.filter_univ_mem F, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rowsIn, Finset.sum_filter, Finset.filter_univ_mem]

/-- The size of a set of cells, line by line. -/
theorem card_eq_sum_rowsIn (F : Finset (Message × Randomness)) :
    (F.card : ℝ≥0∞) = ∑ m, ((rowsIn F m).card : ℝ≥0∞) := by
  rw [Finset.cast_card, sum_eq_sum_rowsIn F (fun _ => 1)]
  exact Finset.sum_congr rfl fun m _ => (Finset.cast_card _).symm

open OracleComp.AcceptedScan in
/-- Summed over all starts, the scan of message `m` selects a cell of a set of cached codeword
cells with the summed weights of the set. -/
theorem sum_prEvent_scan_mem (sl : Slice) (m : Message) (F : Finset Randomness)
    (good : ∀ ρ ∈ F, ∃ w, sl (m, ρ) = some w ∧ w ∈ acceptedAnswers) :
    ∑ r, Pr{let z ← (simulateQ randomOracle (scan acceptedAnswers (cellAt m)
        (orbit increment signingAttemptLimit r))).run sl.cache}[∃ ρ ∈ F, z.1 = some ρ] =
      ∑ ρ ∈ F, sl.W (m, ρ) := by
  classical
  simp_rw [prEvent_exists_finset_eq_sum F _
    (fun (ρ : Randomness) (z : Option Randomness × ((Message × Randomness) →ₒ HashOutput).QueryCache) =>
      z.1 = some ρ)
    (fun z i _ j _ hi hj => Option.some_injective _ (hi.symm.trans hj))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨w, hw, ok⟩ := good ρ hρ
  rw [AcceptedScan.sum_prEvent_scan_eq_selectionWeight acceptedAnswers (cellAt m) increment
    signingAttemptLimit (orbit_nodup m) sl.cache (x := ρ) (w := w) hw ok, selectionWeight_eq]

/-- A cell is a codeword cell when its answer truncates to a codeword. -/
theorem Slice.mem_codewordCells (sl : Slice) (u : Message × Randomness) :
    u ∈ sl.codewordCells ↔ ∃ w, sl u = some w ∧ w ∈ acceptedAnswers := by
  simp [Slice.codewordCells, Slice.digest, mem_acceptedAnswers]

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


/-- No slice has a cell at the start. -/
theorem RunState.slice_init (g : Table) (a : LeafIndex) :
    RunState.init.slice g a = fun _ => none := rfl

/-! ## L16, pathwise: two units per query -/

/-- A hash step at a table counts at most one probe. -/
theorem hashStep_table_probes (g : Table) (x : HashInput) (s : RunState) :
    ∀ y ∈ support (simulateQ (tableAnswer g) ((hashStep true true x).run s)),
      y.2.probes ≤ s.probes + 1 := by
  intro y hy
  rcases hc : s.cache x with _ | u
  · rcases hp : (chainSlot (g (.inr .parameter)) x).filter (fun hv => s.hidden hv.1) with
      _ | ⟨h, v⟩
    · rw [hashStep_table_free g true true x s hc hp] at hy
      rcases hkx : keygenCache g x with _ | w <;> simp only [hkx] at hy
      · simp only [support_map, support_uniformSample, Set.image_univ, Set.mem_range] at hy
        obtain ⟨u, rfl⟩ := hy
        exact Nat.le_succ _
      · rw [mem_support_pure_iff] at hy
        subst hy
        exact Nat.le_succ _
    · rw [hashStep_table_probe g true true x s hc hp] at hy
      simp only [Bool.true_or, ↓reduceIte, support_map, support_uniformSample, Set.image_univ,
        Set.mem_range] at hy
      obtain ⟨u, rfl⟩ := hy
      exact le_rfl
  · rw [hashStep_table_warm g true true x s hc, mem_support_pure_iff] at hy
    subst hy
    split
    · exact le_rfl
    · exact Nat.le_succ _

/-- A hash step counts at most one cold target query. -/
theorem ghostUpdate_targetQueries_le_succ (g : Table) (x : HashInput) (s : RunState)
    (u : HashOutput) (s' : RunState) (gh : Ghost) :
    (ghostUpdate g (.inl (.inr x)) s u s' gh).targetQueries ≤ gh.targetQueries + 1 := by
  simp only [ghostUpdate]
  split
  · split
    · exact le_rfl
    · exact Nat.le_succ _
  · exact Nat.le_succ _

/-- The units that L16 counts: probes, cold target queries, and two per cell of each slice. -/
noncomputable def units (g : Table) (q : RunState × Ghost) : Nat :=
  q.1.probes + q.2.targetQueries + 2 * ∑ a, (q.1.slice g a).n

/-- A hash query of `A'` from a reachable state costs at most two units. A cold cell of `bd(a)`
before `a` is requested is no probe and has no target, since `a` has no selection yet. -/
theorem units_hash_le (g : Table) (x : HashInput) (q : RunState × Ghost) (hq : ProvInv g q) :
    ∀ z ∈ support ((impl2 g (.inl (.inr x))).run q), units g z.2 ≤ units g q + 2 := by
  intro z hz
  by_cases hcold : ∃ a, ColdCell g q.1 a x
  · obtain ⟨a, hsnap, hc, u, rfl⟩ := hcold
    rw [impl2_encoding g a u q hc, support_map] at hz
    obtain ⟨v, -, rfl⟩ := hz
    have hsel : q.1.sel a = none := by
      cases h : q.1.sel a
      · rfl
      · have := hq.revealMono.sel_snap a (by simp [h])
        rw [hsnap] at this
        cases this
    have htarget : targetAt g q.1 (encodingInput (g (.inr .parameter)) a u) = none := by
      rw [← readParameter_table g, targetAt_encodingInput]
      rw [hsel]
      rfl
    have hslice (b : LeafIndex) : (RunState.slice g { q.1 with cache :=
        (q.1.cache.cacheQuery (encodingInput (g (.inr .parameter)) a u) v) } b).n ≤
        (q.1.slice g b).n + if b = a then 1 else 0 := by
      by_cases hb : b = a
      · subst hb
        rw [slice_cacheQuery_self g b u q.1 hsnap, Slice.n_update]
        · simp
        · simp only [RunState.slice, hsnap, Option.getD_none]
          exact hc
      · have := impl2_slice g b (.inl (.inr (encodingInput (g (.inr .parameter)) a u))) q
          (fun x hx ⟨_, _, w, hw⟩ => by
            cases hx
            exact hb (encodingInput_inj hw).1.symm)
        rw [impl2_encoding g a u q hc, support_map] at this
        rw [this _ ⟨v, by simp, rfl⟩]
        simp [hb]
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hslice b
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    simp only [units, ghostUpdate_hash_untargeted g _ q.1 _ v q.2 htarget]
    omega
  · push Not at hcold
    obtain ⟨hz1, hz2⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
    have hslices : ∀ b, (z.2.1.slice g b).n = (q.1.slice g b).n := fun b => by
      rw [impl2_slice g b _ q (fun x' hx => by cases hx; exact hcold b) z hz]
    have hp : z.2.1.probes ≤ q.1.probes + 1 := hashStep_table_probes g x q.1 _ hz1
    have ht := ghostUpdate_targetQueries_le_succ g x q.1 z.1 z.2.1 q.2
    rw [← hz2] at ht
    simp only [units, hslices]
    omega

/-- Coins and signing requests cost nothing. -/
theorem units_other_le (g : Table) (t : (OracleWorld + SigningSpec).Domain) (ht : ¬IsAdvHash t)
    (q : RunState × Ghost) : ∀ z ∈ support ((impl2 g t).run q), units g z.2 ≤ units g q := by
  intro z hz
  have hslices : ∀ b, (z.2.1.slice g b).n = (q.1.slice g b).n := fun b => by
    rw [impl2_slice g b t q (fun x hx => by subst hx; exact (ht trivial).elim) z hz]
  obtain ⟨hz1, hz2⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
  change (z.1, z.2.1) ∈ support (simulateQ (tableAnswer g) ((implO true true t).run q.1)) at hz1
  rcases t with (n | x) | req
  · simp [implO] at hz1
    have hg : z.2.2 = q.2 := hz2
    simp only [units, hg, ← hz1.2]
    exact le_rfl
  · exact (ht trivial).elim
  · have hprobes : z.2.1.probes = q.1.probes := by
      rcases signStep_table g req q.1 _ hz1 with ⟨-, h⟩ | ⟨-, c2, so, sa, tr, h, -⟩
      · exact congrArg (fun p => p.2.probes) h
      · have h' : z.2.1 = _ := h
        rw [h']
    have htq : z.2.2.targetQueries = q.2.targetQueries := by
      rw [hz2]
      simp only [ghostUpdate]
      split <;> rfl
    simp only [units, hslices, hprobes, htq]
    exact le_rfl

variable (A : Adversary)

/-- L16, pathwise: each hash query of `A'` pays at most 2 units.

The proof uses the invariant-carrying weighted cap
`IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv` with the invariant `RevealMono`:
from an unreachable state with a selection but no snapshot a query can cost 3. -/
theorem probes_add_targetQueries_add_cells_le (q' : Nat)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    ∀ z ∈ support (G2 A),
      z.2.2.1.probes + z.2.2.2.targetQueries + 2 * ∑ a, (Outcome.slice z a).n ≤ 2 * q' := by
  intro z hz
  simp only [G2, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨g, -, r, hr, rfl⟩ := hz
  have h := IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv (ProvInv g)
    (units g) 2 (provInv_step g)
    (fun t ht q hq => by
      rcases t with (n | x) | req
      · exact (ht).elim
      · exact units_hash_le g x q hq
      · exact (ht).elim)
    (fun t ht q _ => units_other_le g t ht q)
    (hcap (publicKeyOfRest g.rest)) (RunState.init, Ghost.init) (ProvInv.init g) r hr
  have h0 : units g (RunState.init, Ghost.init) = 0 := by
    simp only [units, RunState.slice_init, Slice.n_empty, Finset.sum_const_zero, mul_zero,
      add_zero]
    rfl
  rw [h0, zero_add] at h
  exact h

end XmssSecurity.Fresh
