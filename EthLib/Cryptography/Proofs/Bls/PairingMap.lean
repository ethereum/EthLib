module

public import EthLib.Cryptography.Bls.Pairing
public import EthLib.Cryptography.Proofs.Bls.CurveMap

/-!
# Proofs: the BLS12-381 pairing under a map of base fields

A map of base fields that respects their operations commutes with each step of the pairing.

So the Miller loop, the final exponentiation and the pairing give the same value, once mapped.

The pairing check gives the same verdict.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open EthLib.Cryptography.BaseField (Hom)

variable {F G : Type} [BaseField F] [BaseField G]

theorem map_mulLine (f : Hom F G) (g : Fp12 F) (c0 c2 c3 : Fp2 F) :
    (g.mulLine c0 c2 c3).map f = (g.map f).mulLine (c0.map f) (c2.map f) (c3.map f) := by
  simp only [Fp12.mulLine, Fp12.map, Fp6.map_add, Fp6.map_sub, Fp6.map_mulBy01, Fp6.map_mulBy1,
    Fp6.map_mulByV, Fp2.map_add]

/-- A line of the loop, with each coefficient mapped. -/
def MillerLine.map (f : Hom F G) (l : MillerLine F) : MillerLine G :=
  { c0 := l.c0.map f, c2 := l.c2.map f, c3 := l.c3.map f }

theorem MillerLine.map_eval (f : Hom F G) (l : MillerLine F) (xp yp : F) (g : Fp12 F) :
    (l.eval xp yp g).map f = (l.map f).eval (f xp) (f yp) (g.map f) := by
  simp only [MillerLine.eval, MillerLine.map, map_mulLine, Fp2.map_mulFp]

theorem map_doubleLine (f : Hom F G) (T : G2 F) :
    Prod.map (G2.map f) (MillerLine.map f) (doubleLine T) = doubleLine (T.map f) := by
  -- The doubling in the step is the doubling of `G2`, with the squares it shares.
  have hd : ∀ T : G2 F, (if FieldOps.isZero T.z then T else T.doubleOf (FieldOps.square T.x)
      (FieldOps.square T.y) (FieldOps.square T.x + FieldOps.square T.x + FieldOps.square T.x)) =
      T.double := fun _ => rfl
  have hz : ∀ p : G2 F, Fp2.map f p.z = (G2.map f p).z := fun _ => rfl
  simp only [doubleLine, hd, Prod.map, MillerLine.map, hz, G2.map_double,
    Fp2.map_add, Fp2.map_sub, Fp2.map_mul, Fp2.map_neg, Fp2.map_square]
  rfl

theorem map_addLine (f : Hom F G) (T : G2 F) (xq yq : Fp2 F) :
    Prod.map (G2.map f) (MillerLine.map f) (addLine T xq yq)
      = addLine (T.map f) (xq.map f) (yq.map f) := by
  simp only [addLine, Prod.map, MillerLine.map, G2.map_add_fn,
    Fp2.map_sub, Fp2.map_mul, Fp2.map_neg, Fp2.map_square]
  simp only [G2.map, G1.map, Fp2.hom, Fp2.map_one]

theorem map_millerLinesFrom (f : Hom F G) (s : Nat) (q : Fp2 F × Fp2 F) (n : Nat) (T : G2 F) :
    (millerLinesFrom s q n T).map (List.map (MillerLine.map f))
      = millerLinesFrom s (Prod.map (Fp2.map f) (Fp2.map f) q) n (T.map f) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    simp only [millerLinesFrom]
    rw [← map_doubleLine]
    obtain ⟨T1, l1⟩ := doubleLine T
    dsimp only [Prod.map]
    split
    · rw [← map_addLine]
      obtain ⟨T2, l2⟩ := addLine T1 q.1 q.2
      dsimp only [Prod.map]
      rw [List.map_cons, ih]
      rfl
    · rw [List.map_cons, ih]
      rfl

theorem map_millerLinesOf (f : Hom F G) (s : Nat) (q : Fp2 F × Fp2 F) :
    (millerLinesOf s q).map (List.map (MillerLine.map f))
      = millerLinesOf s (Prod.map (Fp2.map f) (Fp2.map f) q) := by
  simp only [millerLinesOf, map_millerLinesFrom]
  simp only [G2.map, G1.map, Fp2.hom, Fp2.map_one, Prod.map]

/-- A pair of the Miller loop, with its lines and its point mapped. -/
def millerPairMap (f : Hom F G) (x : List (List (MillerLine F)) × (F × F)) :
    List (List (MillerLine G)) × (G × G) :=
  (x.1.map (List.map (MillerLine.map f)), Prod.map f f x.2)

private theorem map_foldl_eval (f : Hom F G) (ls : List (MillerLine F)) (xp yp : F) (g : Fp12 F) :
    (ls.foldl (fun g l => l.eval xp yp g) g).map f
      = (ls.map (MillerLine.map f)).foldl (fun g l => l.eval (f xp) (f yp) g) (g.map f) := by
  induction ls generalizing g with
  | nil => rfl
  | cons l ls ih => simp only [List.foldl_cons, List.map_cons, ih, MillerLine.map_eval]

theorem map_millerLines (f : Hom F G) (xs : List (List (List (MillerLine F)) × (F × F)))
    (g : Fp12 F) :
    Prod.map (List.map (millerPairMap f)) (Fp12.map f) (millerLines xs g)
      = millerLines (xs.map (millerPairMap f)) (g.map f) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ls, xp, yp⟩ := x
    cases ls with
    | nil => simp only [millerLines, List.map_cons, List.map_nil, millerPairMap, Prod.map, ← ih]
    | cons g ls =>
      simp only [millerLines, List.map_cons, millerPairMap, Prod.map, ← map_foldl_eval, ← ih]

theorem map_millerSteps (f : Hom F G) (n : Nat) (xs : List (List (List (MillerLine F)) × (F × F)))
    (g : Fp12 F) :
    (millerSteps n xs g).map f = millerSteps n (xs.map (millerPairMap f)) (g.map f) := by
  induction n generalizing xs g with
  | zero => rfl
  | succ n ih =>
    simp only [millerSteps]
    rw [← Fp12.map_square, ← map_millerLines]
    exact ih _ _

theorem map_millerLoopAll (f : Hom F G) (s : Nat) (pairs : List ((Fp2 F × Fp2 F) × (F × F))) :
    (millerLoopAll s pairs).map f
      = millerLoopAll s
        (pairs.map (Prod.map (Prod.map (Fp2.map f) (Fp2.map f)) (Prod.map f f))) := by
  simp only [millerLoopAll, map_millerSteps, Fp12.map_one, List.map_map]
  congr 2
  funext qp
  simp only [Function.comp, millerPairMap, map_millerLinesOf, Prod.map]

theorem map_millerLoop (f : Hom F G) (s : Nat) (q : Fp2 F × Fp2 F) (p : F × F) :
    (millerLoop s q p).map f
      = millerLoop s (Prod.map (Fp2.map f) (Fp2.map f) q) (Prod.map f f p) := by
  simp only [millerLoop, map_millerLoopAll, List.map_cons, List.map_nil]
  rfl

/-- The pairing check runs the joint Miller loop of its finite pairs. -/
theorem pairingCheck_eq_millerLoopAll (pairs : Array (G1 F × G2 F)) :
    pairingCheck pairs = (finalExponentiationCube (millerLoopAll blsX
      (pairs.toList.filterMap fun pq =>
        if pq.1.isInfinity || pq.2.isInfinity then none
        else some (pq.2.toAffine, pq.1.toAffine))).conjugate).isOne := by
  have h : (pairs.map fun pq => (pq.1, pairingLines pq.2)).toList.filterMap
        (fun pl => if pl.1.isInfinity then none else pl.2.map fun ls => (ls, pl.1.toAffine)) =
      (pairs.toList.filterMap fun pq =>
        if pq.1.isInfinity || pq.2.isInfinity then none
        else some (pq.2.toAffine, pq.1.toAffine)).map
          fun qp => (millerLinesOf blsX qp.1, qp.2) := by
    rw [Array.toList_map, List.filterMap_map, List.map_filterMap]
    congr 1
    funext pq
    simp only [Function.comp, pairingLines]
    cases pq.1.isInfinity <;> cases pq.2.isInfinity <;> rfl
  unfold pairingCheck pairingCheckLines millerLoopAll
  rw [h]

/-- The check of two pairs, given the lines of their points of `G2`, is the check of the pairs. -/
theorem pairingCheckLines_pair (P P' : G1 F) (Q Q' : G2 F) :
    pairingCheckLines #[(P, pairingLines Q), (P', pairingLines Q')] =
      pairingCheck #[(P, Q), (P', Q')] := by
  simp only [pairingCheck, List.map_toArray, List.map_cons, List.map_nil]

theorem map_finalExponentiation (f : Hom F G) (g : Fp12 F) :
    (finalExponentiation g).map f = finalExponentiation (g.map f) := by
  simp only [finalExponentiation, finalExpEasy, finalExpTail, Fp12.map_mul, Fp12.map_conjugate,
    Fp12.map_inverse, Fp12.map_frobenius, Fp12.map_cyclotomicPow, Fp12.map_compressedPow]

theorem map_finalExponentiationCube (f : Hom F G) (g : Fp12 F) :
    (finalExponentiationCube g).map f = finalExponentiationCube (g.map f) := by
  simp only [finalExponentiationCube, finalExpEasy, finalExpTail, Fp12.map_mul,
    Fp12.map_conjugate, Fp12.map_inverse, Fp12.map_frobenius, Fp12.map_cyclotomicSquare,
    Fp12.map_compressedPow]

/-- The factor of a pair commutes with the map. -/
private theorem map_pairFactor (f : Hom F G) (pq : G1 F × G2 F) :
    (pairFactor pq).map (Fp12.map f) = pairFactor (Prod.map (G1.map f.toHom) (G2.map f) pq) := by
  obtain ⟨p, q⟩ := pq
  unfold pairFactor
  simp only [Prod.map, G1.map_isInfinity, G2.map_isInfinity]
  split
  · rfl
  · rw [Option.map_some, ← G1.map_toAffine, ← G2.map_toAffine, ← map_millerLoop,
      ← Fp12.map_conjugate]

theorem map_pairing (f : Hom F G) (P : G1 F) (Q : G2 F) :
    (pairing P Q).map f = pairing (P.map f.toHom) (Q.map f) := by
  unfold pairing
  rw [show (P.map f.toHom, Q.map f) = Prod.map (G1.map f.toHom) (G2.map f) (P, Q) from rfl,
    ← map_pairFactor]
  cases pairFactor (P, Q) with
  | none => exact Fp12.map_one f
  | some x => exact map_finalExponentiation f x

/-- The affine coordinates of the finite pairs commute with the map. -/
private theorem map_filterMap_finite (f : Hom F G) (l : List (G1 F × G2 F)) :
    (l.map (Prod.map (G1.map f.toHom) (G2.map f))).filterMap (fun pq =>
        if pq.1.isInfinity || pq.2.isInfinity then none else some (pq.2.toAffine, pq.1.toAffine))
      = (l.filterMap fun pq =>
          if pq.1.isInfinity || pq.2.isInfinity then none
          else some (pq.2.toAffine, pq.1.toAffine)).map
        (Prod.map (Prod.map (Fp2.map f) (Fp2.map f)) (Prod.map f f)) := by
  induction l with
  | nil => rfl
  | cons pq l ih =>
    obtain ⟨p, q⟩ := pq
    simp only [List.map_cons, List.filterMap_cons, Prod.map, G1.map_isInfinity,
      G2.map_isInfinity]
    by_cases h : (p.isInfinity || q.isInfinity) = true
    · simp only [h, ↓reduceIte, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, ← G1.map_toAffine,
        ← G2.map_toAffine]
      rfl

theorem map_pairingCheck (f : Hom F G) (pairs : Array (G1 F × G2 F)) :
    pairingCheck (pairs.map (Prod.map (G1.map f.toHom) (G2.map f))) = pairingCheck pairs := by
  rw [pairingCheck_eq_millerLoopAll, pairingCheck_eq_millerLoopAll]
  rw [Array.toList_map, map_filterMap_finite, ← Fp12.map_isOne f (finalExponentiationCube _),
    map_finalExponentiationCube, Fp12.map_conjugate, map_millerLoopAll]

end EthLib.Cryptography.Bls
