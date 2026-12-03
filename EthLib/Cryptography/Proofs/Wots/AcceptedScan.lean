module

public import EthLib.Cryptography.Wots
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan

/-!
# Proofs: the codeword search as an accepted scan

A search whose trials each read one answer is VCVio's scan for the first accepted answer.

The scan returns the counter and the whole answer.

So its law from any cache covers any event on the decoded result.
-/

@[expose] public section

namespace EthLib.Cryptography.Wots

open OracleSpec OracleComp

/-- **A search that reads one answer per trial decodes the first accepted answer of a scan.**

Trial `j` reads the answer at `key (trial j)` and decodes it.

The accepted answers are exactly those that decode, and the counters run from `c` for `fuel`.

The equation holds for any handler of the reads, in any lawful monad. -/
theorem findFirst_eq_scanWithAnswer {m : Type → Type} [Monad m] [LawfulMonad m]
    {A κ Y β : Type} [DecidableEq Y] (read : A → m Y) (trial : ℕ → κ) (key : κ → A)
    (decode : Y → Option β) (accepted : Finset Y)
    (haccepted : ∀ y, y ∈ accepted ↔ (decode y).isSome) (c fuel : ℕ) :
    findFirst trial (fun k => decode <$> read (key k)) c fuel =
      (fun z : Option (ℕ × Y) => z.bind fun p => (decode p.2).map fun b => (trial p.1, b)) <$>
        simulateQ (spec := A →ₒ Y) ⟨read⟩
          (AcceptedScan.scanWithAnswer accepted (fun j => key (trial j)) (List.range' c fuel)) := by
  induction fuel generalizing c with
  | zero => simp [findFirst, AcceptedScan.scanWithAnswer]
  | succ n ih =>
    simp only [findFirst, List.range'_succ, AcceptedScan.scanWithAnswer, simulateQ_bind,
      simulateQ_spec_query, bind_map_left, map_bind]
    refine bind_congr fun y => ?_
    cases hd : decode y with
    | none =>
      -- An answer that does not decode is rejected, and the scan goes on at the next counter.
      have hy : y ∉ accepted := fun h => by simpa [hd] using (haccepted y).mp h
      simpa [hy, hd] using ih (c + 1)
    | some b =>
      -- An answer that decodes is accepted, and both stop at this trial.
      have hy : y ∈ accepted := (haccepted y).mpr (by simp [hd])
      simp [hy, hd]

end EthLib.Cryptography.Wots
