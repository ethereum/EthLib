module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed

/-!
# Proofs: challenges from a seeded duplex with branches, and their simulator

Each root's first state comes from the root and the hash of a label.

The first answer carries the first challenge, and each branch from it carries one more.

The simulator answers the duplexing calls from a random oracle of the challenges.

A fresh answer that repeats a capacity raises a flag.

Once the label is hashed, until the flag rises, the challenges are those of the oracle.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec

/-- **A seeded duplex with branches**, which derives `n` challenges for each root. -/
structure SeededDuplex (Msg Dg St Root Z W Cp : Type) (n : ℕ) where
  /-- The label whose hash seeds every derivation. -/
  label : Msg
  /-- The capacity of every first state, from the hash of the label. -/
  capInit : Dg → Cp
  /-- The first state of a root, from the hash of the label. -/
  first : Root → Dg → St
  /-- The state of a branch, from the first answer.

  Branch `0` is unused, but the law on capacities below also covers it. -/
  next : Fin n → St → St
  /-- A state as a challenge and a rest. -/
  build : Z × W ≃ St
  /-- The capacity of a rest. -/
  capW : W → Cp
  /-- Two roots have different first states. -/
  first_inj : ∀ d, Function.Injective (first · d)
  /-- There is at least one challenge. -/
  n_pos : 0 < n
  /-- Every first state has the capacity from the hash of the label. -/
  cap_first : ∀ r d, capW (build.symm (first r d)).2 = capInit d
  /-- A branch keeps the capacity of the first answer. -/
  cap_next : ∀ j y, capW (build.symm (next j y)).2 = capW (build.symm y).2
  /-- Two branches of one answer start at different states. -/
  next_inj : ∀ j j' y, j.val ≠ 0 → j'.val ≠ 0 → next j y = next j' y → j = j'

namespace SeededDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ} (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-- The capacity of a state. -/
def cap (x : St) : Cp := D.capW (D.build.symm x).2

/-- The challenge that an answer carries. -/
def out (y : St) : Z := (D.build.symm y).1

/-! ## The derivation -/

/-- The indices of the branches, `1` to `n - 1`. -/
def branchIdx (n : ℕ) : List (Fin n) := (List.finRange n).tail

/-- The branch indices are nonzero. -/
theorem branchIdx_ne_zero : ∀ j ∈ branchIdx n, j.val ≠ 0 := by
  intro j hj
  cases n with
  | zero => exact j.elim0
  | succ k =>
    simp only [branchIdx, List.finRange_succ, List.tail_cons, List.mem_map] at hj
    obtain ⟨i, -, rfl⟩ := hj
    exact Nat.succ_ne_zero _

/-- The branch indices are the nonzero indices. -/
theorem mem_branchIdx {j : Fin n} : j ∈ branchIdx n ↔ j.val ≠ 0 := by
  refine ⟨branchIdx_ne_zero j, fun hj => ?_⟩
  cases n with
  | zero => exact j.elim0
  | succ k =>
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ext_iff.not.mpr hj)
    simp [branchIdx, List.finRange_succ]

/-- The root whose first state is a given state, if there is one. -/
noncomputable def dec (d : Dg) (x : St) : Option Root :=
  open Classical in if h : ∃ r, D.first r d = x then some h.choose else none

/-- The root found is the root whose first state it is. -/
theorem dec_iff (d : Dg) (x : St) (r : Root) : D.dec d x = some r ↔ D.first r d = x := by
  unfold dec
  split_ifs with h
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · cases e
      exact h.choose_spec
    · exact congrArg some (D.first_inj d (h.choose_spec.trans e.symm))
  · exact ⟨fun e => (by cases e), fun e => absurd ⟨r, e⟩ h⟩

/-- The branch states of root `r` from its first answer `y`, each with its challenge. -/
def children (r : Root) (y : St) : List (St × (Root × Fin n)) :=
  (branchIdx n).map fun j => (D.next j y, (r, j))

/-- The branch states of a root are those of the nonzero indices. -/
theorem mem_children {r : Root} {y : St} {p : St × (Root × Fin n)} :
    p ∈ D.children r y ↔ ∃ k : Fin n, k.val ≠ 0 ∧ p = (D.next k y, (r, k)) := by
  simp only [children, List.mem_map, mem_branchIdx]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩

/-- **The challenges of a root**: the first answer's, then one per branch, in order. -/
def challenges (r : Root) : OracleComp (DuplexRomSpec Msg Dg St) (List Z) := do
  let iv ← duplexHashQuery D.label
  let y₀ ← duplexCallQuery (Msg := Msg) (Dg := Dg) (D.first r iv)
  let zs ← (branchIdx n).mapM fun j =>
    D.out <$> duplexCallQuery (Msg := Msg) (Dg := Dg) (D.next j y₀)
  pure (D.out y₀ :: zs)

/-! ## The simulator -/

/-- The oracles of the simulated world: coins, the hash, and a random oracle of the challenges.

The challenge oracle maps a root and an index to a challenge. -/
abbrev ChallengeSpec (Msg Dg Root Z : Type) (n : ℕ) :=
  (Msg →ₒ Dg).withDerivations (Root × Fin n) Z

/-- A query of the hash, in the simulated world. -/
abbrev hashQuery (m : Msg) : OracleComp (ChallengeSpec Msg Dg Root Z n) Dg :=
  liftM ((ChallengeSpec Msg Dg Root Z n).query (.inl (.inr m)))

/-- A query of challenge `j` of root `r`, in the simulated world. -/
abbrev challengeQuery (r : Root) (j : Fin n) : OracleComp (ChallengeSpec Msg Dg Root Z n) Z :=
  liftM ((ChallengeSpec Msg Dg Root Z n).query (.inr (r, j)))

/-- The challenges of root `r` in the simulated world, read from the random oracle in order. -/
noncomputable def oracleChallenges (r : Root) :
    OracleComp (ChallengeSpec Msg Dg Root Z n) (List Z) :=
  (List.finRange n).mapM (challengeQuery r)

/-- Whether a query of the simulated world is a hash. -/
def isDerivHashQuery : (ChallengeSpec Msg Dg Root Z n).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- The state of the simulator: its records, the hash of the label, and the flag. -/
structure SeedState (Dg St Root : Type) (n : ℕ) where
  /-- The answered states, with their answers and programmed challenges, newest first. -/
  log : List (St × St × Option (Root × Fin n))
  /-- The announced branch states, with their challenges. -/
  lab : List (St × (Root × Fin n))
  /-- The hash of the label, once asked. -/
  iv : Option Dg
  /-- A fresh answer repeated a capacity. -/
  bad : Bool

/-- The simulator starts with nothing recorded. -/
def SeedState.init : SeedState Dg St Root n := ⟨[], [], none, false⟩

section Seed

variable [DecidableEq St] [DecidableEq Root]

/-- The recorded answer at a state. -/
def SeedState.answer (s : SeedState Dg St Root n) (x : St) : Option St :=
  (s.log.find? (·.1 = x)).map (·.2.1)

/-- The challenges already programmed into an answer. -/
def SeedState.used (s : SeedState Dg St Root n) : List (Root × Fin n) := s.log.filterMap (·.2.2)

/-- The challenge announced for a branch state. -/
def SeedState.labOf (s : SeedState Dg St Root n) (x : St) : Option (Root × Fin n) :=
  (s.lab.find? (·.1 = x)).map (·.2)

/-- **The challenge that a fresh state would carry**.

A root's first state carries its first challenge, and an announced branch state its own. -/
noncomputable def efflab (s : SeedState Dg St Root n) (x : St) : Option (Root × Fin n) :=
  match s.iv with
  | some d => match D.dec d x with
    | some r => some (r, ⟨0, D.n_pos⟩)
    | none => s.labOf x
  | none => s.labOf x

variable [DecidableEq Cp]

/-- The capacities seen: of the answered states and their answers, and of the first states.

The first states count once the label is hashed. -/
def forb (s : SeedState Dg St Root n) : Finset Cp :=
  (s.log.map (D.cap ·.1) ++ s.log.map (D.cap ·.2.1) ++
    s.iv.toList.map D.capInit).toFinset

/-- **The record of a fresh answer** `y` at `x`, which carries the challenge `lbl`, if any.

The first answer of a root announces the branch states of that root.

The flag rises when the capacity of `y` is that of `x` or one seen before. -/
def SeedState.record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    SeedState Dg St Root n where
  log := (x, y, lbl) :: s.log
  lab := match lbl with
    | some (r, j) => if j.val = 0 then D.children r y ++ s.lab else s.lab
    | none => s.lab
  iv := s.iv
  bad := s.bad || decide (D.cap y ∈ insert (D.cap x) (D.forb s))

variable [SampleableType St] [SampleableType W]

/-- **The answer at a fresh state**, with the challenge it carries.

A state that carries an unused challenge gets that challenge and a uniform rest.

Every other fresh state gets a uniform answer. -/
noncomputable def freshAnswer (s : SeedState Dg St Root n) (x : St) :
    OracleComp (ChallengeSpec Msg Dg Root Z n) (St × Option (Root × Fin n)) :=
  match D.efflab s x with
  | some (r, j) =>
    if (r, j) ∈ s.used then (·, none) <$> (liftM ($ᵗ St) : OracleComp _ St)
    else do
      let z ← challengeQuery r j
      let w ← (liftM ($ᵗ W) : OracleComp _ W)
      pure (D.build (z, w), some (r, j))
  | none => (·, none) <$> (liftM ($ᵗ St) : OracleComp _ St)

variable [DecidableEq Msg]

/-- **The simulator** of the duplexing calls, which passes coins and hashes on.

It notes the hash of the label when the label is hashed.

It answers a recorded state as before, and records a fresh answer at a fresh state. -/
noncomputable def seedSim :
    QueryImpl (DuplexRomSpec Msg Dg St)
      (StateT (SeedState Dg St Root n) (OracleComp (ChallengeSpec Msg Dg Root Z n))) where
  toFun
    | .inl k => liftM (liftM (unifSpec.query k : ProbComp (Fin (k + 1))) :
        OracleComp (ChallengeSpec Msg Dg Root Z n) (Fin (k + 1)))
    | .inr (.inl m) => StateT.mk fun s => do
        let d ← hashQuery m
        pure (d, if m = D.label then { s with iv := some d } else s)
    | .inr (.inr x) => StateT.mk fun s =>
        match s.answer x with
        | some y => pure (y, s)
        | none => do
          let a ← D.freshAnswer s x
          pure (a.1, s.record D x a.1 a.2)

end Seed

end SeededDuplex

end EthLib.Cryptography.Sponge
