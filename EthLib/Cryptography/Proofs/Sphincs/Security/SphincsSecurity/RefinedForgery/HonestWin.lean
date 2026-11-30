module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.HonestStopped
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.RefinedForgery.Win

/-!
# Proofs: the refined win implication against the honest signer

A finished stopped run of the honest rich program is one of the counted rich program.

The refined bad event ignores the recorded entries, so the counted win implication transfers.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open Concrete HiddenGraph HiddenCost GraphView Internalize

/-- The honest signer's wins yield the refined bad event.

It assumes a positive kept height of the top layer and a budget below `2^256`. -/
theorem win_implies_badA_honestSignCostSource (hb : 0 < keptHeight topLayer)
    (adversary : Adversary) (q : Nat) (hq : q < 2 ^ 256) :
    WinImpliesBadA honestSignCostSource adversary q := by
  intro parameterOutput fixed highs remaining steps prepared hprepared known hknownOf hknown
    table htable outcome reveals entries cacheF hstop hwin
  obtain ⟨budget, entries', hmarks, hstop'⟩ :=
    stopped_richProgramWith_honestSignCostSource _ table _ q _ _ _ _ outcome reveals entries
      cacheF hstop
  -- The bad event does not look at the entries, so the counted entries stand for the honest ones.
  exact (badA_congr_entries parameterOutput fixed highs remaining prepared.1 table _ _ _ entries'
    cacheF).2 (win_implies_badA_of_seedMarks hb adversary budget parameterOutput fixed highs
      remaining steps prepared hprepared known hknownOf hknown table htable outcome reveals entries'
      cacheF hstop' hwin (lt_of_le_of_lt hmarks hq))

end SphincsSecurity.Security.HiddenBridge
