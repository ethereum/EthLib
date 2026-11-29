module

public import EthLib.Cryptography.Vrf.Types
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Proofs: the VRF hash as a random oracle

The oracle that answers each byte string with a 32-byte value, and how many such values exist.

One call to it makes at most one query.

Computations on the members of a list cost at most the sum of their bounds.
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open EthLib.Cryptography.Vrf.Constants
open OracleSpec OracleComp

/-- The hash as an oracle from byte strings to 32-byte values. -/
abbrev HashSpec := ByteArray →ₒ Digest

/-- One call to the hash oracle. -/
def oracleHash (x : ByteArray) : OracleComp HashSpec Digest :=
  liftM (HashSpec.query x)

/-- One call to the hash oracle makes at most one query. -/
theorem oracleHash_queryBound (x : ByteArray) :
    IsQueryBoundP (oracleHash x) (fun _ => True) 1 := by
  simp [oracleHash]

/-- Computations on the members of a list cost at most the sum of their bounds.

It holds when the computation on each member costs at most its bound. -/
theorem isQueryBound_mapM {α β : Type} (hashCost : ByteArray → ℕ) (l : List α)
    (f : α → OracleComp HashSpec β) (bound : α → ℕ)
    (each : ∀ a ∈ l, IsQueryBound (f a) (bound a) (fun x n => hashCost x ≤ n)
      fun x n => n - hashCost x) :
    IsQueryBound (l.mapM f) (l.map bound).sum (fun x n => hashCost x ≤ n)
      fun x n => n - hashCost x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    -- Adding a budget keeps each query allowed, and paying before or after the addition agrees.
    refine isQueryBound_bind (fun m n : ℕ => m + n) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)
      (fun _ _ _ _ _ => ⟨by omega, by omega⟩) (each a List.mem_cons_self) fun _ => ?_
    simpa only [bind_pure_comp, isQueryBound_map_iff] using
      ih fun b mem => each b (List.mem_cons_of_mem a mem)

/-- There are `2^256` values of 32 bytes. -/
theorem natCard_digest : Nat.card Digest = 2 ^ 256 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (arrayVectorEquivFin _ _), Fintype.card_fun,
    Fintype.card_fin, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, VRF_HASH_SIZE]
  norm_num

end EthLib.Cryptography.Vrf
