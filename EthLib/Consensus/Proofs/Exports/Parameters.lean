module

public import EthLib.Consensus.Exports.Parameters
public import EthLib.Consensus.Proofs.ForkSchedule
import all EthLib.Consensus.Exports.Parameters
import all EthLib.Base.Exports.Result

/-!
# Proofs: the fork that the consensus exports read

The reader of a fork name returns the consensus fork in force at the fork of the name.

So no export that reads its fork with it runs at BPO1 to BPO5, which read as Fusaka.
-/

@[expose] public section

namespace EthLib.Consensus.Exports

open EthLib.Base
open EthLib.Exports (forkUpTo rejectArgument)

/-- The reader returns a consensus fork, so never one of BPO1 to BPO5. -/
theorem forkOf_consensus {name : ByteArray} {last fork : Fork}
    (read : forkOf name last = .ok fork) :
    fork.consensus = fork := by
  unfold forkOf at read
  cases named : forkUpTo last name with
  | error _ => simp [named, bind, Except.bind] at read
  | ok named' =>
    -- A name before Phase 0 is refused, and any other reads as its consensus fork.
    by_cases started : Fork.phase0 ≤ named' <;>
      simp [named, started, bind, Except.bind, pure, Except.pure, rejectArgument,
        EthLib.Exports.toResult, Except.mapError] at read
    subst read
    exact Fork.consensus_consensus named'

/-- From Phase 0, the reader returns the consensus fork in force at the fork of the name. -/
theorem forkOf_of_forkUpTo {name : ByteArray} {last fork : Fork}
    (named : forkUpTo last name = .ok fork) (started : .phase0 ≤ fork) :
    forkOf name last = .ok fork.consensus := by
  simp [forkOf, named, started, bind, Except.bind, pure, Except.pure]

/-- The reader reads each of Fusaka and BPO1 to BPO5 as Fusaka. -/
theorem forkOf_of_fusaka {name : ByteArray} {last fork : Fork}
    (named : forkUpTo last name = .ok fork) (fulu : .fusaka ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    forkOf name last = .ok .fusaka := by
  rw [forkOf_of_forkUpTo named (Nat.le_trans (by decide) fulu),
    (Fork.consensus_eq_fusaka_iff fork).mpr ⟨fulu, beforeGloas⟩]

end EthLib.Consensus.Exports
