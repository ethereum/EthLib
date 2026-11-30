module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Relabel
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Transfer

/-!
# Proofs: games over relabelled states and digests

A game over other states and digests keeps its chances in two random oracles.

So does a game in three parts, with its adversary in the random-oracle model.

That holds up to the bound of the sponge with duplexing calls, through the bijections.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

variable {Dg E C Msg : Type} [SampleableType Dg] [SampleableType E] [SampleableType C]
  [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [DecidableEq Msg] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C]
  [FinEnum (SpongeState Dg E C)] (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- **A game over relabelled states and digests: its two worlds are at most the bound apart.**

The states are read through `e`, and the digests through `g`.

The game costs at most `N`, and its calls read through `e` keep the duplex discipline. -/
theorem prEvent_duplexRun_relabel_le {A' Dg' : Type} [FinEnum A'] [DecidableEq A']
    [SampleableType A'] [SampleableType Dg'] (e : SpongeState Dg E C ≃ A') (g : Dg ≃ Dg')
    {blocks : Dg × E → Prop} (hblocks : P.LastBlockNotIn blocks) {ok' : List A' → A' → Prop}
    (hok : ∀ hist x, ok' hist x → IsDuplexCall iv blocks (hist.map e.symm) (e.symm x))
    {α : Type} {game : OracleComp (DuplexGameSpec A' Msg Dg') α} {N : ℕ}
    (hN : WithinDuplexCost (fun m => (P.pad m).length) game N)
    (hD : DuplexCalls ok' game []) (p : α → Prop) :
    Pr{let a ← (duplexRealRun (fun π m => g (spongeHash P iv (fun a => e.symm (π (e a))) m))
        game)}[p a] ≤
        Pr{let a ← (duplexIdealRun (duplexRelabelSim e g (duplexSimulator P)) (SimState.init iv)
          game)}[p a] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N ∧
      Pr{let a ← (duplexIdealRun (duplexRelabelSim e g (duplexSimulator P)) (SimState.init iv)
          game)}[p a] ≤
        Pr{let a ← (duplexRealRun (fun π m => g (spongeHash P iv (fun a => e.symm (π (e a))) m))
          game)}[p a] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N := by
  -- The relabelled game keeps the discipline and the cost.
  have hD' := duplexCalls_mapLens e g hok hD
  have hN' := withinDuplexCost_mapLens e g hN
  -- Both worlds of the game are those of the relabelled game.
  rw [(duplexRealRun_mapLens_evalDistEq e g (spongeHash P iv) game).prEvent_eq p,
    (duplexIdealRun_mapLens_evalDistEq e g (duplexSimulator P) (SimState.init iv)
      game).prEvent_eq p]
  exact ⟨prEvent_duplexRealRun_le P iv hblocks hN' hD' p,
    prEvent_duplexIdealRun_le P iv hblocks hN' hD' p⟩

/-- **A game in three parts over relabelled states and digests moves to two random oracles.**

The states are read through `e`, and the digests through `g`.

The calls of the last part read through `e` keep the duplex discipline.

Then each event has chances in the two models at most the bound apart. -/
theorem prEvent_duplexGame_relabel_le {A' Dg' : Type} [FinEnum A'] [DecidableEq A']
    [SampleableType A'] [SampleableType Dg'] (e : SpongeState Dg E C ≃ A') (g : Dg ≃ Dg')
    {blocks : Dg × E → Prop} (hblocks : P.LastBlockNotIn blocks) {ok' : List A' → A' → Prop}
    (hok : ∀ hist x, ok' hist x → IsDuplexCall iv blocks (hist.map e.symm) (e.symm x))
    {β γ δ : Type} (pre : OracleComp (RomSpec Msg Dg') β)
    (adv : β → OracleComp (GameSpec A' Msg Dg') γ)
    (post : β → γ → OracleComp (DuplexRomSpec Msg Dg' A') δ)
    (hpost : ∀ x a, DuplexCallsRom ok' (post x a) []) {N : ℕ}
    (hN : WithinDuplexCost (fun m => (P.pad m).length) (duplexGame pre adv post) N)
    (p : δ → Prop) :
    Pr{let a ← (duplexRealRun (fun π m => g (spongeHash P iv (fun a => e.symm (π (e a))) m))
        (duplexGame pre adv post))}[p a] ≤
        Pr{let a ← duplexRomRun (do
          let x ← simulateQ romToDuplexRom pre
          let a ← duplexAdversary (duplexRelabelSim e g (duplexSimulator P)) (SimState.init iv)
            (adv x)
          post x a)}[p a] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N ∧
      Pr{let a ← duplexRomRun (do
          let x ← simulateQ romToDuplexRom pre
          let a ← duplexAdversary (duplexRelabelSim e g (duplexSimulator P)) (SimState.init iv)
            (adv x)
          post x a)}[p a] ≤
        Pr{let a ← (duplexRealRun (fun π m => g (spongeHash P iv (fun a => e.symm (π (e a))) m))
          (duplexGame pre adv post))}[p a] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N := by
  rw [← duplexIdealRun_duplexGame]
  exact prEvent_duplexRun_relabel_le P iv e g hblocks hok hN
    (duplexCalls_duplexGame pre adv post hpost) p

end EthLib.Cryptography.Sponge
