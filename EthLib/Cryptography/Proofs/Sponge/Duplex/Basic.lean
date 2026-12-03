module

public import EthLib.Cryptography.Proofs.Sponge.Simulator

/-!
# Proofs: the duplex, and games that call the permutation directly

A duplexing call after [Bertoni, Daemen, Peeters, Van Assche, SAC 2011][duplex], §4, Algorithm 2.

Their call pads its input and returns at most the rate.

A call here absorbs a block that the caller gives, and returns the whole new state.

Their duplex pads with the padding of the hash, so it is outside the results here.

In the ideal world, the hash and the duplexing calls are independent random oracles.

[duplex]: https://keccak.team/files/SpongeDuplex.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

variable {Dg E C Msg : Type}

/-! ## The duplex -/

section Duplexing

variable [XorOp Dg] [XorOp E]

/-- **A duplexing call**: absorb a block into the state, then permute it.

The caller reads its output from the new state. -/
def duplexing {m : Type → Type} [Monad m] (π : SpongeState Dg E C → m (SpongeState Dg E C))
    (s : SpongeState Dg E C) (B : Dg × E) : m (SpongeState Dg E C) :=
  π (absorb s B)

/-- **The duplexing-sponge lemma**, Lemma 3 of Bertoni et al., SAC 2011, on states.

Absorbing blocks into a sponge state is a run of duplexing calls, one per block. -/
theorem absorbAll_eq_foldlM_duplexing {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : SpongeState Dg E C → m (SpongeState Dg E C)) (s : SpongeState Dg E C)
    (bs : List (Dg × E)) :
    absorbAll π s bs = bs.foldlM (duplexing π) s := by
  induction bs generalizing s with
  | nil => rfl
  | cons B bs ih =>
    rw [absorbAll_cons, List.foldlM_cons]
    exact bind_congr fun y => ih y

end Duplexing

/-! ## Games with duplexing calls -/

/-- The oracles of a game with duplexing calls: those of a game, then the permutation forward.

A game's own procedures make their duplexing calls through the last oracle. -/
abbrev DuplexGameSpec (A Msg Dg : Type) := GameSpec A Msg Dg + (A →ₒ A)

/-- The two random oracles of the ideal world: the hash, then the duplexing calls. -/
abbrev DuplexOracleSpec (Msg Dg A : Type) := (Msg →ₒ Dg) + (A →ₒ A)

/-- The two random oracles of the ideal world, with coins. -/
abbrev DuplexRomSpec (Msg Dg A : Type) := unifSpec + DuplexOracleSpec Msg Dg A

/-- The real world: the hash built on `π`, and the permutation `π` for every other call. -/
def duplexRealImpl {A : Type} (H : (A → A) → Msg → Dg) (π : Equiv.Perm A) :
    QueryImpl (DuplexGameSpec A Msg Dg) ProbComp :=
  realImpl H π + (⟨fun x => pure (π x)⟩ : QueryImpl (A →ₒ A) ProbComp)

/-- The ideal world: the hash and the duplexing calls go to their random oracles.

The simulator `S` answers the permutation, and it may ask both random oracles. -/
def duplexIdealImpl {A σ : Type}
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) :
    QueryImpl (DuplexGameSpec A Msg Dg) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A))) where
  toFun
    | .inl (.inl (.inl n)) =>
      (liftM ((DuplexRomSpec Msg Dg A).query (.inl n)) :
        OracleComp (DuplexRomSpec Msg Dg A) (Fin (n + 1)))
    | .inl (.inl (.inr q)) => S q
    | .inl (.inr m) =>
      (liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inl m))) :
        OracleComp (DuplexRomSpec Msg Dg A) Dg)
    | .inr x =>
      (liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inr x))) :
        OracleComp (DuplexRomSpec Msg Dg A) A)

/-- The cost of a call: that of a game, and 1 for a duplexing call. -/
def duplexQueryCost {A : Type} (hashCost : Msg → ℕ) : ((ℕ ⊕ (A ⊕ A)) ⊕ Msg) ⊕ A → ℕ
  | .inl t => queryCost hashCost t
  | .inr _ => 1

/-- A game with duplexing calls whose calls cost at most `N` in total, on every run. -/
def WithinDuplexCost {A : Type} (hashCost : Msg → ℕ) {α : Type}
    (game : OracleComp (DuplexGameSpec A Msg Dg) α) (N : ℕ) : Prop :=
  IsQueryBound game N (fun t n => duplexQueryCost hashCost t ≤ n)
    fun t n => n - duplexQueryCost hashCost t

/-! ## The duplex discipline -/

/-- **The duplex discipline**: on every run, each duplexing call `x` satisfies `ok hist x`.

No permutation query follows a duplexing call.

The list `hist` holds the answers of the duplexing calls so far, the most recent first. -/
def DuplexCalls {A : Type} (ok : List A → A → Prop) {α : Type} :
    OracleComp (DuplexGameSpec A Msg Dg) α → List A → Prop
  | .pure _, _ => True
  | .liftBind (.inr x) k, hist => ok hist x ∧ ∀ y, DuplexCalls ok (k y) (y :: hist)
  -- The simulator never sees a duplexing call, whose answer is a whole state.
  --
  -- So it can neither invert that answer nor extend a sponge path through it.
  --
  -- A permutation query after a duplexing call therefore breaks the discipline.
  --
  -- A non-interactive Fiat-Shamir verifier replays its transcript after the proof, so it complies.
  | .liftBind (.inl (.inl (.inr _))) _, _ :: _ => False
  | .liftBind _ k, hist => ∀ u, DuplexCalls ok (k u) hist

/-- A duplexing call at `x` absorbs a block of `blocks` into `iv` or into an earlier answer.

The list `hist` holds the answers of the earlier duplexing calls.

A state that only a permutation query reached does not start a duplexing call. -/
def IsDuplexCall [XorOp Dg] [XorOp E] (iv : SpongeState Dg E C) (blocks : Dg × E → Prop)
    (hist : List (SpongeState Dg E C)) (x : SpongeState Dg E C) : Prop :=
  ∃ y ∈ iv :: hist, ∃ B, blocks B ∧ x = absorb y B

/-- A duplexing call allowed by some answers stays allowed when more answers come. -/
theorem IsDuplexCall.of_subset [XorOp Dg] [XorOp E] {iv : SpongeState Dg E C}
    {blocks : Dg × E → Prop} {hist hist' : List (SpongeState Dg E C)} {x : SpongeState Dg E C}
    (hx : IsDuplexCall iv blocks hist x) (hs : hist ⊆ hist') : IsDuplexCall iv blocks hist' x := by
  obtain ⟨y, hy, B, hB, rfl⟩ := hx
  exact ⟨y, List.cons_subset_cons iv hs hy, B, hB, rfl⟩

/-- **A duplexing call starts from `iv` or an earlier answer with the same capacity.**

The block it absorbs is the one from that state to `x`, and it must be an allowed block. -/
theorem isDuplexCall_iff [XorOp Dg] [XorOp E] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    {iv : SpongeState Dg E C} {blocks : Dg × E → Prop} {hist : List (SpongeState Dg E C)}
    {x : SpongeState Dg E C} :
    IsDuplexCall iv blocks hist x ↔ ∃ y ∈ iv :: hist, y.2 = x.2 ∧ blocks (blockTo y x) := by
  constructor
  · rintro ⟨y, hy, B, hB, rfl⟩
    exact ⟨y, hy, rfl, by rwa [blockTo_absorb]⟩
  · rintro ⟨y, hy, hc, hB⟩
    exact ⟨y, hy, _, hB, (absorb_blockTo hc).symm⟩

/-- Whether a state is a duplexing call can be decided, when the allowed blocks can. -/
instance [XorOp Dg] [XorOp E] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [DecidableEq C]
    (iv : SpongeState Dg E C) (blocks : Dg × E → Prop) [DecidablePred blocks]
    (hist : List (SpongeState Dg E C)) (x : SpongeState Dg E C) :
    Decidable (IsDuplexCall iv blocks hist x) :=
  decidable_of_iff _ isDuplexCall_iff.symm

/-- **The duplex discipline with a postcondition**, for an honest part over the random oracles.

The list `hist` holds the answers of the duplexing calls so far, the most recent first.

On every run, each duplexing call `x` satisfies `ok hist x`.

Each outcome `a` satisfies `Q a h`, where `h` holds the answers at the end of its run. -/
def DuplexCallsRomP {A : Type} (ok : List A → A → Prop) {α : Type} :
    OracleComp (DuplexRomSpec Msg Dg A) α → List A → (α → List A → Prop) → Prop
  | .pure a, hist, Q => Q a hist
  | .liftBind (.inr (.inr x)) k, hist, Q =>
    ok hist x ∧ ∀ y, DuplexCallsRomP ok (k y) (y :: hist) Q
  | .liftBind _ k, hist, Q => ∀ u, DuplexCallsRomP ok (k u) hist Q

/-- The duplex discipline of an honest part over the random oracles, with no postcondition.

The list `hist` holds the answers of the duplexing calls so far, the most recent first. -/
abbrev DuplexCallsRom {A : Type} (ok : List A → A → Prop) {α : Type}
    (X : OracleComp (DuplexRomSpec Msg Dg A) α) (hist : List A) : Prop :=
  DuplexCallsRomP ok X hist fun _ _ => True

/-! ## The two worlds -/

/-- The real world of a game with duplexing calls, over a uniform permutation. -/
noncomputable def duplexRealRun {A : Type} [FinEnum A] (H : (A → A) → Msg → Dg) {α : Type}
    (game : OracleComp (DuplexGameSpec A Msg Dg) α) : ProbComp α := do
  let π ← $ᵗ (Equiv.Perm A)
  simulateQ (duplexRealImpl H π) game

/-- A run with both random oracles, which start with no answer. -/
noncomputable def duplexRomRun {A β : Type} [DecidableEq Msg] [DecidableEq A]
    [SampleableType Dg] [SampleableType A] (oa : OracleComp (DuplexRomSpec Msg Dg A) β) :
    ProbComp β :=
  (simulateQ (DuplexOracleSpec Msg Dg A).romImpl oa).run' ∅

/-- The ideal world of a game with duplexing calls, with the simulator `S` from the state `s₀`.

Both random oracles start with no answer. -/
noncomputable def duplexIdealRun {A σ : Type} [DecidableEq Msg] [DecidableEq A]
    [SampleableType Dg] [SampleableType A]
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {α : Type} (game : OracleComp (DuplexGameSpec A Msg Dg) α) : ProbComp α :=
  duplexRomRun ((simulateQ (duplexIdealImpl S) game).run' s₀)

/-- A query of the hash, in the ideal world. -/
abbrev duplexHashQuery {A : Type} (m : Msg) : OracleComp (DuplexRomSpec Msg Dg A) Dg :=
  liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inl m)))

/-- A duplexing call, in the ideal world. -/
abbrev duplexCallQuery {A : Type} (x : A) : OracleComp (DuplexRomSpec Msg Dg A) A :=
  liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inr x)))

/-- Whether a query of the ideal world is a duplexing call. -/
def isDuplexCallQuery {A : Type} : (DuplexRomSpec Msg Dg A).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

/-- Whether a query of the ideal world is a hash. -/
def isDuplexHashQuery {A : Type} : (DuplexRomSpec Msg Dg A).Domain → Bool
  | .inr (.inl _) => true
  | _ => false

/-! ## The simulator -/

variable [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- The answer at a new rooted state `x`, where `β` is the path of the answer.

When `β` pads a message `m`, the digest part is the hash of `m`, and the rest is uniform.

Otherwise it is the duplexing call at `x`. -/
noncomputable abbrev duplexRootedAnswer (P : Padding Msg (Dg × E)) (β : List (Dg × E))
    (x : SpongeState Dg E C) : OracleComp (DuplexRomSpec Msg Dg (SpongeState Dg E C))
      (SpongeState Dg E C) :=
  rootedAnswerWith P (duplexHashQuery (A := SpongeState Dg E C)) (duplexCallQuery (Msg := Msg) x) β

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- **The simulator of the sponge with duplexing calls.**

It is the simulator of the sponge, except at a new forward query.

There it gives the duplexing call at its input, unless its path pads a message.

Under the discipline, it agrees with each duplexing call until two states share a capacity. -/
noncomputable def duplexSimulator (P : Padding Msg (Dg × E)) :
    QueryImpl (PermSpec (SpongeState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (DuplexRomSpec Msg Dg (SpongeState Dg E C)))) :=
  simulatorWith (duplexRootedAnswer P) (duplexCallQuery (Msg := Msg) (Dg := Dg))

end EthLib.Cryptography.Sponge
