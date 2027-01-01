module

public import EthLib.Execution.Evm.Environment

/-!
# Proofs: `Evm.Environment`

This file covers the hash that BLOCKHASH reads in the hashes before the current block.

It is 0 outside the window and when the list misses the block, and the parent has the last hash.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Hash32 U256)

/-- A hash is unknown exactly when its block is in the window and the list has no entry for it.

That entry is the one that BLOCKHASH reads, which gives 0 when it is missing. -/
theorem ancestorHashKnown_eq_false_iff {hashes : List Hash32} {current n : Nat} :
    ancestorHashKnown hashes current n = false ↔
      (n < current ∧ current ≤ n + 256) ∧ hashes.reverse[current - n - 1]? = none := by
  unfold ancestorHashKnown InAncestorWindow recentHash?
  by_cases h1 : n < current <;> by_cases h2 : current ≤ n + 256 <;>
    simp [h1, h2]

/-- A block out of the 256 blocks before the current one has hash 0. -/
theorem ancestorHash_of_not_mem {hashes : List Hash32} {current n : Nat}
    (h : ¬(n < current ∧ current ≤ n + 256)) : ancestorHash hashes current n = 0 := by
  simp [ancestorHash, InAncestorWindow, h]

/-- The block before the current one has the last hash of the list, the parent's. -/
theorem ancestorHash_parent {hashes : List Hash32} {current : Nat} (pos : 0 < current)
    (nonempty : hashes ≠ []) :
    ancestorHash hashes current (current - 1) = U256.fromBeBytes (hashes.getLast nonempty) := by
  have hlen : 0 < hashes.reverse.length := by simpa using List.length_pos_iff.mpr nonempty
  simp only [ancestorHash, InAncestorWindow, recentHash?,
    show current - 1 < current ∧ current ≤ current - 1 + 256 by omega,
    and_self, ite_true, show current - (current - 1) - 1 = 0 by omega,
    List.getElem?_eq_getElem hlen, List.getElem_zero, List.head_reverse]

/-- A list too short to reach block `n` gives 0, never the hash of another block. -/
theorem ancestorHash_of_length_lt {hashes : List Hash32} {current n : Nat}
    (h : hashes.length < current - n) : ancestorHash hashes current n = 0 := by
  unfold ancestorHash InAncestorWindow recentHash?
  split
  · rw [List.getElem?_eq_none (by simp; omega)]
  · rfl

end EthLib.Execution.Evm
