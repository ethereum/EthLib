module

public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Blocks.Size

/-!
# Proofs: the size check of a block

From Fusaka, a block passes the size check exactly when its RLP form fits in the limit.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-- A block passes the size check exactly when its fork is before Fusaka, or its RLP form fits.

The RLP form fits when it has at most 8 MiB, that is 8,388,608 bytes. -/
theorem validateBlockSize_eq_ok_iff {fork : Fork} {Tx : Type} [Serialization.Rlp.Codec Tx]
    (block : Block fork Tx) :
    validateBlockSize block = .ok () ↔
      fork < .fusaka ∨ ∃ bytes, block.encode = .ok bytes ∧
        bytes.size ≤ MAX_RLP_BLOCK_SIZE := by
  unfold validateBlockSize
  by_cases hfork : fork ≥ .fusaka
  · have hnot : ¬ fork < .fusaka := fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hfork)
    simp only [hfork, ↓reduceIte, hnot, false_or]
    cases block.encode with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok bytes => simp [Except.mapError, bind, Except.bind, firstFailure_eq_ok_iff]
  · have hlt : fork < .fusaka := Nat.lt_of_not_le hfork
    simp [hfork, hlt]

end EthLib.Execution.Blocks
