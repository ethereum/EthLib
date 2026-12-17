module

public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.View
import EthLib.Base.Proofs.Except

/-!
# Proofs: the capabilities agree with the blocks that the node serves

In a valid view, a number names a block exactly when it lies between the oldest block and the head.

A log range fails as pruned history exactly when it is in order, up to the head, and starts too low.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Serialization.JsonRpc (RpcError)

namespace ChainView

/-- An error of a bound is never that of pruned history. -/
private theorem boundNumber_error_code {v : ChainView} {p : Option BlockParam} {e : RpcError}
    (h : v.boundNumber p = .error e) : e.code ≠ 4444 := by
  match p with
  | none => simp [boundNumber] at h
  | some (.number n) => simp [boundNumber] at h
  | some (.tag t) =>
    simp only [boundNumber, resolve, bind, Except.bind] at h
    split at h <;> cases h
    decide
  | some (.hash hh c) =>
    simp only [boundNumber, resolve, bind, Except.bind] at h
    split at h
    · rename_i heq
      cases h
      cases hb : v.byHash hh with
      | none => simp only [hb] at heq; cases heq
      | some r =>
        simp only [hb] at heq
        split at heq <;> cases heq
        decide
    · rename_i o _
      cases o with
      | none => cases h; decide
      | some r => cases h

/-- A bound above the head resolves to a number above the head. -/
private theorem lt_of_aboveHead {v : ChainView} {p : Option BlockParam} {n : Nat}
    (hp : v.boundNumber p = .ok n) (ha : v.aboveHead p = true) :
    v.head.block.header.number < n := by
  match p with
  | some (.number m) =>
    simp only [boundNumber, Except.ok.injEq] at hp
    subst hp
    simpa [aboveHead] using ha
  | none | some (.tag _) | some (.hash _ _) => simp [aboveHead] at ha

/-- A valid view resolves a number to a block exactly between the oldest block and the head.

These are the oldest block and the head that `eth_capabilities` reports. -/
theorem Valid.resolve_number_iff {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {n : Nat} : (∃ r, v.resolve (.number n) = .ok (some r)) ↔
      v.capabilities.oldestBlock ≤ n ∧ n ≤ v.capabilities.headNumber := by
  simp only [capabilities]
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨hlow, hhigh⟩ => hv.resolve_number hlow hhigh⟩
  obtain ⟨hmem, rfl⟩ := ChainView.resolve_number hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hpos : 0 < v.canonical.length := List.length_pos_iff.mpr v.nonempty
  have hhead : v.head = v.canonical[v.canonical.length - 1] := by
    simp [ChainView.head, List.getLast_eq_getElem]
  rw [hhead, hv.number i hi, hv.number _ (by omega)]
  omega

/-- A range in order and up to the head fails as pruned history exactly when it starts too low.

Too low is below the oldest block that `eth_capabilities` reports, and the error is exactly `4444`.
-/
theorem filterBlocks_pruned_iff {v : ChainView} {fromBlock toBlock : Option BlockParam}
    {first last : Nat} (h1 : v.boundNumber fromBlock = .ok first)
    (h2 : v.boundNumber toBlock = .ok last) (hle : first ≤ last)
    (hh : last ≤ v.head.block.header.number) :
    v.filterBlocks (.range fromBlock toBlock) =
        .error (prunedHistoryUnavailable.toRpcError (some s!"block {first}")) ↔
      first < v.capabilities.oldestBlock := by
  have hA : (v.aboveHead fromBlock || v.aboveHead toBlock) = false := by
    cases ha : v.aboveHead fromBlock <;> cases hb : v.aboveHead toBlock <;> simp only [Bool.or_self,
      Bool.or_true, Bool.or_false]
    all_goals first
      | rfl
      | (have := lt_of_aboveHead h1 ha; omega)
      | (have := lt_of_aboveHead h2 hb; omega)
  have hh' : ¬v.head.block.header.number < last := Nat.not_lt.mpr hh
  have hle' : ¬last < first := Nat.not_lt.mpr hle
  unfold filterBlocks capabilities
  by_cases hp : first < v.lowest.block.header.number
  · simp [hA, h1, h2, hh', hle', hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [hA, h1, h2, hh', hle', hp, bind, Except.bind, pure, Except.pure]

/-- Only a range in order, up to the head and starting below the oldest block is pruned.

The oldest block is the one that `eth_capabilities` reports, and pruned means code `4444`. -/
theorem filterBlocks_pruned {v : ChainView} {fromBlock toBlock : Option BlockParam}
    {e : RpcError} (h : v.filterBlocks (.range fromBlock toBlock) = .error e)
    (hc : e.code = 4444) :
    ∃ first last, v.boundNumber fromBlock = .ok first ∧ v.boundNumber toBlock = .ok last ∧
      first ≤ last ∧ last ≤ v.head.block.header.number ∧ first < v.capabilities.oldestBlock := by
  unfold filterBlocks at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  split at h
  · cases h; exact absurd hc (by decide)
  · cases h1 : v.boundNumber fromBlock with
    | error e1 => rw [h1] at h; cases h; exact absurd hc (boundNumber_error_code h1)
    | ok first =>
      cases h2 : v.boundNumber toBlock with
      | error e2 => rw [h1, h2] at h; cases h; exact absurd hc (boundNumber_error_code h2)
      | ok last =>
        rw [h1, h2] at h
        simp only at h
        split at h
        · cases h; exact absurd hc (by decide)
        · split at h
          · cases h; exact absurd hc (by decide)
          · split at h
            · exact ⟨first, last, rfl, rfl, by omega, by omega, by simpa [capabilities]⟩
            · cases h

end ChainView

end EthLib.Execution.Rpc
