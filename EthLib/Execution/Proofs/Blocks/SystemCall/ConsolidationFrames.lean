module

public import EthLib.Execution.Proofs.Blocks.SystemCall.QueueReader
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
-- The walk below needs the bodies of `walk`, `Marks` and the reader that `walk` runs.
import all EthLib.Execution.Proofs.Blocks.SystemCall.QueueReader

/-!
# Proofs: the frames of the consolidation request contract of EIP-7251 keep the waiting records

The reader of the request queues walks the 414 bytes of the code, and the kernel checks the walk.

So each call of the code keeps the waiting records first, for any gas and any meter.

It assumes that its frames have a caller other than the system address and a tail below `2^250`.

Source: [EIP-7251][eip-7251-contract].

[eip-7251-contract]: https://eips.ethereum.org/EIPS/eip-7251#consolidation-request-contract
-/

namespace EthLib.Execution.Blocks.ConsolidationRequests

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Blocks.RequestQueue

/-- The spots where the walk over the code stops at a JUMPDEST. -/
private def marks : Marks := .leaf [
  { pc := 77, stack := [.any, .any, .any, .any, .num 0x11] },
  { pc := 104, stack := [.any, .any, .any, .any, .num 0x11] },
  { pc := 136, stack := [.any] },
  { pc := 410, stack := [] },
  { pc := 410, stack := [.any] },
  { pc := 410, stack := [.any, .num 0x11] }]

-- The kernel runs the walk from the first byte and from each mark.
private theorem walk_marks : once (fun n =>
    (({ pc := 0, stack := [] } : Spot) :: marks.toList).all fun m =>
      walk 4 n 414 marks 400 m)
    CODE_NUMBER = true := by
  decide +kernel

/-- The hash of the code is not the hash of the empty code, and the code names no delegate. -/
public theorem codeHyp_CODE : CodeHyp CODE where
  -- The code hash and the empty code hash differ in their first byte, which the kernel computes.
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := delegatedAddress_CODE

/-- Each call of the code keeps the records `L` at the front, when its frames are ordinary. -/
public theorem framesKeep_recordsAtFront {fork : Fork} {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (address : Address) (L : List ByteArray) :
    FramesKeepCodeOn address CODE fork Meter (RecordsAtFront record L)
      (fun e => ¬Collides CODE e.output ∧ OrdinaryQueueFrame address e) :=
  have reads := List.all_eq_true.mp ((once_eq _ _).symm.trans walk_marks)
  framesKeep
    { few := by decide
      code := rfl
      all := fun m mem => ⟨400, reads m (List.mem_cons_of_mem _ mem)⟩
      first := ⟨400, reads _ List.mem_cons_self⟩ } reads_record L

end EthLib.Execution.Blocks.ConsolidationRequests
