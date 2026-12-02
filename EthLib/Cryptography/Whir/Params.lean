module

/-!
# WHIR parameters and level geometry

Constants, tabulated query counts and level-geometry derivation for multi-round WHIR openings.

The construction follows Arnon, Chiesa, Fenzi and Yogev, EUROCRYPT 2025, [ePrint 2024/1586][acfy25].

[acfy25]: https://eprint.iacr.org/2024/1586
-/

@[expose] public section

namespace EthLib.Cryptography.Whir

/-- The smallest rate exponent an opening admits, for code rate `2^(-r)`. -/
def MIN_LOG_INV_RATE : Nat := 1

/-- The largest rate exponent an opening admits. -/
def MAX_LOG_INV_RATE : Nat := 4

/-- The smallest stacked multilinear log-size an opening admits. -/
def MIN_STACKED_LOG : Nat := 16

/-- The largest stacked multilinear log-size an opening admits. -/
def MAX_STACKED_LOG : Nat := 30

/-- The number of variables folded at level 0, matching `2^6` lanes per level-0 leaf. -/
def INITIAL_FOLDING_FACTOR : Nat := 6

/-- The number of variables folded at each level after level 0. -/
def SUBSEQUENT_FOLDING_FACTOR : Nat := 4

/-- The bits by which the Reed-Solomon domain shrinks after level 0. -/
def RS_DOMAIN_INITIAL_REDUCTION_FACTOR : Nat := 3

/-- The bits by which the Reed-Solomon domain shrinks after each later level. -/
def RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR : Nat := 1

/-- Folding stops once at most this many variables remain, and the final level is sent in clear. -/
def RESIDUAL_MAX_LOG : Nat := 5

/-- The proof-of-work grinding bits before each level's query message. -/
def QUERY_GRINDING_BITS : Nat := 17

/-- The proof-of-work grinding bits before each fold challenge pair. -/
def FOLD_GRINDING_BITS : Nat := 7

/-- The proof-of-work grinding bits before level 0's batching message. -/
def BATCH_GRINDING_BITS : Nat := 13

/-- The proof-of-work grinding bits before each out-of-domain sample. -/
def OOD_GRINDING_BITS : Nat := 15

/-- Tabulated query counts per level for each admitted rate exponent `1..4` and stack log `16..30`.

This table is parameter data justified separately by the per-message soundness check. -/
def WHIR_QUERIES : Vector (Vector (List Nat) 15) 4 := #v[
  #v[[230, 60, 42], [225, 58, 38], [222, 57, 35], [220, 56, 34],
     [219, 55, 33, 27], [218, 55, 32, 25], [218, 55, 32, 24], [218, 55, 32, 23],
     [218, 55, 32, 23, 20], [218, 55, 32, 23, 19], [218, 55, 32, 23, 18], [218, 55, 32, 23, 18],
     [218, 55, 32, 23, 18, 16], [218, 55, 32, 23, 18, 15], [218, 55, 32, 23, 18, 15]],
  #v[[112, 47, 35], [111, 46, 32], [110, 45, 31], [110, 45, 29],
     [109, 44, 29, 24], [109, 44, 28, 23], [109, 44, 28, 22], [109, 44, 28, 21],
     [109, 44, 28, 21, 18], [109, 44, 28, 21, 17], [109, 44, 28, 21, 17], [109, 44, 28, 21, 17],
     [109, 44, 28, 21, 17, 15], [109, 44, 28, 21, 17, 15], [109, 44, 28, 21, 17, 15]],
  #v[[74, 39, 30], [74, 38, 28], [73, 37, 27], [73, 37, 26],
     [73, 37, 25, 22], [73, 37, 25, 20], [73, 37, 25, 20], [73, 37, 25, 19],
     [73, 37, 25, 19, 17], [73, 37, 25, 19, 16], [73, 37, 25, 19, 16], [73, 37, 25, 19, 16],
     [73, 37, 25, 19, 16, 15], [73, 37, 25, 19, 16, 14], [73, 37, 25, 19, 16, 15]],
  #v[[56, 33, 27], [55, 32, 25], [55, 32, 24], [55, 32, 23],
     [55, 32, 23, 20], [55, 32, 23, 19], [55, 32, 23, 18], [55, 32, 23, 18],
     [55, 32, 23, 18, 16], [55, 32, 23, 18, 15], [55, 32, 23, 18, 15], [55, 32, 23, 18, 15],
     [55, 32, 23, 18, 15, 14], [55, 32, 23, 18, 16, 14], [55, 32, 23, 18, 16, 14]]
]

/-- Why a parameter shape is rejected. -/
inductive ParamsError where
  /-- The stack log or rate exponent lies outside the admitted `16..30 x 1..4` grid. -/
  | shape (logN logInvRate : Nat)
  /-- The tabulated query list length disagrees with the derived number of levels. -/
  | queryCountLadder (levels queries : Nat)
  deriving DecidableEq, Repr

/-- The level geometry of one opening: rate exponents, fold counts and query counts. -/
structure WhirConfig where
  /-- The Reed-Solomon rate exponent at each level. -/
  logInvRates : List Nat
  /-- The number of variables folded at each level. -/
  folds : List Nat
  /-- The number of queried positions at each level. -/
  queries : List Nat
  deriving DecidableEq, Repr

/-- The tabulated query counts for a stack log and rate exponent, or nothing outside the grid. -/
def whirQueries (logN logInvRate : Nat) : Option (List Nat) :=
  if h : MIN_STACKED_LOG ≤ logN ∧ logN ≤ MAX_STACKED_LOG ∧
      MIN_LOG_INV_RATE ≤ logInvRate ∧ logInvRate ≤ MAX_LOG_INV_RATE then
    let row : Fin 4 := ⟨logInvRate - MIN_LOG_INV_RATE, by
      simp only [MIN_LOG_INV_RATE, MAX_LOG_INV_RATE] at h ⊢; omega⟩
    let col : Fin 15 := ⟨logN - MIN_STACKED_LOG, by
      simp only [MIN_STACKED_LOG, MAX_STACKED_LOG] at h ⊢; omega⟩
    some (WHIR_QUERIES[row][col])
  else
    none

/-- Derive the levels after level 0 while more than the residual cap of variables remain. -/
def deriveLadder (fuel remaining prevFold prevRate reduction : Nat) :
    List Nat × List Nat :=
  match fuel with
  | 0 => ([], [])
  | fuel + 1 =>
    if remaining ≤ RESIDUAL_MAX_LOG then
      ([], [])
    else
      -- Advance the rate exponent by the previous fold minus the domain reduction.
      let rate := prevRate + prevFold - reduction
      -- Fold four variables at a time, capped by the remaining variable count.
      let fold := min SUBSEQUENT_FOLDING_FACTOR remaining
      let (folds, rates) :=
        deriveLadder fuel (remaining - fold) fold rate RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
      (fold :: folds, rate :: rates)

/-- Derive the fold, rate and query ladder for an opening, rejecting invalid shapes. -/
def deriveConfig (logN logInvRate : Nat) : Except ParamsError WhirConfig := do
  -- Reject any pair outside the tabulated grid.
  let queries ← match whirQueries logN logInvRate with
    | some qs => .ok qs
    | none => .error (.shape logN logInvRate)
  -- Level 0 folds 6 variables, then later levels fold 4 while more than 5 remain.
  let (tailFolds, tailRates) :=
    deriveLadder logN (logN - INITIAL_FOLDING_FACTOR) INITIAL_FOLDING_FACTOR
      logInvRate RS_DOMAIN_INITIAL_REDUCTION_FACTOR
  let folds := INITIAL_FOLDING_FACTOR :: tailFolds
  let logInvRates := logInvRate :: tailRates
  -- Require one tabulated query count for every derived level.
  if queries.length = folds.length then
    .ok ⟨logInvRates, folds, queries⟩
  else
    .error (.queryCountLadder folds.length queries.length)

/-- One level of an opening, as the verifier walks it. -/
structure LevelShape where
  /-- The number of variables folded at this level. -/
  fold : Nat
  /-- The number of message variables remaining after this level's folds. -/
  vars : Nat
  /-- The Reed-Solomon rate exponent at this level. -/
  logInvRate : Nat
  /-- The number of queried positions at this level. -/
  queries : Nat
  /-- The number of 64-bit words in one leaf: `2^fold` at level 0 and `2 * 2^fold` deeper. -/
  leafWords : Nat
  deriving DecidableEq, Repr

/-- The height of a level's Merkle tree: message variables plus rate exponent. -/
def LevelShape.height (s : LevelShape) : Nat := s.vars + s.logInvRate

/-- Convert parallel fold, rate and query lists into level shapes, tracking remaining variables. -/
def buildLevels (level remaining : Nat) : List Nat → List Nat → List Nat → List LevelShape
  | f :: fs, r :: rs, q :: qs =>
    let vars := remaining - f
    -- Level-0 leaves hold one word per lane; deeper leaves hold two words per extension lane.
    let leafWords := if level = 0 then 2 ^ f else 2 * 2 ^ f
    ⟨f, vars, r, q, leafWords⟩ :: buildLevels (level + 1) vars fs rs qs
  | _, _, _ => []

/-- The level shapes of an opening in order, or empty when the shape is rejected. -/
def levelsOf (logN logInvRate : Nat) : List LevelShape :=
  match deriveConfig logN logInvRate with
  | .ok c => buildLevels 0 logN c.folds c.logInvRates c.queries
  | .error _ => []

/-- The 60 admitted pairs `(logN, logInvRate)` for `logN` in `16..30` and `logInvRate` in `1..4`. -/
def admittedShapes : List (Nat × Nat) :=
  (List.range 15).flatMap fun i => (List.range 4).map fun j => (16 + i, 1 + j)

end EthLib.Cryptography.Whir
