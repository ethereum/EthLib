module

public import Scheme.Spec
import VCVio.OracleComp.QueryTracking.Iter
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# The oracle queries of leanSPHINCS verification

For any input and any answers, the verifier queries only the forward permutation.

[EIP-8141, Protocol Verifiers][eip] takes the [verifier][spec] of lean-sphincs at 27c690a.

[eip]: https://github.com/ethereum/EIPs/blob/4cebdca7c381465dfe83f761be46786e8c63489c/EIPS/eip-8141.md#protocol-verifiers
[spec]: https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean#L280-L293
-/

@[expose] public section

namespace EthLib.Cryptography.LeanSphincs

open OracleComp leanSphincs leanSphincs.Model leanSphincs.Spec

private abbrev Forward {α : Type} (p : Spec.Perm α) : Prop :=
  AllQueriesSatisfy p fun q => ∃ x, q = .inr (.forward x)

/-! ## Maps and folds -/

private theorem forward_map {α β : Type} {p : Spec.Perm α} (f : α → β) (h : Forward p) :
    Forward (f <$> p) := by
  simpa only [Forward, allQueriesSatisfy_def, isQueryBound_map_iff] using h

private theorem forward_mapM {α β : Type} {f : α → Spec.Perm β} (xs : List α)
    (h : ∀ x, Forward (f x)) : Forward (xs.mapM f) := by
  classical
  -- Only forward queries means a budget of zero for every other query.
  rw [Forward, ← isQueryBoundP_zero_iff]
  simpa using isQueryBoundP_listMapM (k := fun _ => 0)
    (fun x => (isQueryBoundP_zero_iff _ _).mpr (h x)) xs

private theorem forward_foldlM {α β : Type} {f : β → α → Spec.Perm β} (xs : List α) (b : β)
    (h : ∀ acc x, Forward (f acc x)) : Forward (xs.foldlM f b) := by
  classical
  rw [Forward, ← isQueryBoundP_zero_iff]
  simpa using isQueryBoundP_listFoldlM (k := fun _ => 0)
    (fun acc x => (isQueryBoundP_zero_iff _ _).mpr (h acc x)) b xs

/-! ## Keccak-256 -/

private theorem forward_absorbBlock {state : KeccakState} {data : Bytes} :
    Forward (Keccak.absorbBlockWith queryPermutation state data) := by
  unfold Keccak.absorbBlockWith queryPermutation
  exact (allQueriesSatisfy_query_iff _ _).mpr ⟨_, rfl⟩

private theorem forward_absorb {n : Nat} {state : KeccakState} {data : Bytes} :
    Forward (Keccak.absorbWith queryPermutation Keccak.padFirst n state data) := by
  -- Each block calls the permutation once, including the final padded block.
  induction n generalizing state data with
  | zero => exact forward_absorbBlock
  | succ n ih =>
    rw [Keccak.absorbWith]
    exact allQueriesSatisfy_bind forward_absorbBlock fun _ => ih

private theorem forward_keccak256 {data : Bytes} : Forward (Spec.keccak256 data) := by
  unfold Spec.keccak256 Keccak.keccak256With
  exact forward_map _ (allQueriesSatisfy_bind forward_absorb fun _ => allQueriesSatisfy_pure _ _)

/-! ## Recovering the public key -/

private theorem forward_th {p address x : Bytes} : Forward (th p address x) :=
  forward_map _ forward_keccak256

private theorem forward_climb {node : Nat → Nat → Bytes → Spec.Perm Bytes}
    {value : Bytes} {index : Nat} {path : List Bytes} (h : ∀ z i x, Forward (node z i x)) :
    Forward (climb node value index path) := by
  unfold climb
  exact forward_foldlM _ _ fun _ _ => h _ _ _

private theorem forward_chain {p : Bytes} {layer tree leaf i : Nat} {value : Bytes}
    {start stop : Nat} : Forward (Spec.chain p layer tree leaf i value start stop) := by
  unfold Spec.chain
  exact forward_foldlM _ _ fun _ _ => forward_th

private theorem forward_digits {p : Bytes} {layer tree leaf : Nat} {m counter : Bytes} :
    Forward (digits p layer tree leaf m counter) := by
  unfold digits
  exact allQueriesSatisfy_bind (forward_map _ forward_keccak256)
    fun _ => allQueriesSatisfy_pure _ _

private theorem forward_wots {p : Bytes} {layer tree leaf : Nat} {m sig : Bytes} :
    Forward (wotsPkFromSig p layer tree leaf m sig) := by
  unfold wotsPkFromSig
  refine allQueriesSatisfy_bind forward_digits fun x => ?_
  -- The verifier checks the digit sum before it follows any WOTS+C chain.
  split
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (forward_mapM _ ?_) fun _ => forward_map _ forward_th
    rintro ⟨value, i⟩
    exact forward_chain

private theorem forward_fors {p : Bytes} {tree leaf : Nat} {indices : List Nat} {sig : Bytes} :
    Forward (forsPkFromSig p tree leaf indices sig) := by
  unfold forsPkFromSig
  refine allQueriesSatisfy_bind (forward_mapM _ ?_) fun _ => forward_th
  rintro ⟨⟨s, opening⟩, c⟩
  -- For each FORS opening, hash the secret and follow the path to its root.
  refine allQueriesSatisfy_bind forward_th fun _ => ?_
  exact forward_climb fun _ _ _ => forward_th

private theorem forward_layer {p : Bytes} {index layer : Nat} {m sig : Bytes} :
    Forward (verifyLayer p index layer m sig) := by
  unfold verifyLayer
  refine allQueriesSatisfy_bind forward_wots ?_
  rintro (_ | pk)
  · exact allQueriesSatisfy_pure _ _
  · exact forward_map _ (forward_climb fun _ _ _ => forward_th)

/-! ## Verification -/

private theorem forward_digest {r p root m : Bytes} : Forward (digest r p root m) := by
  unfold digest
  exact allQueriesSatisfy_bind forward_keccak256 fun _ => allQueriesSatisfy_pure _ _

/-- On all byte strings, the verifier makes neither random draws nor inverse queries. -/
theorem allQueriesSatisfy_verify (pk message sig : Bytes) :
    AllQueriesSatisfy (Spec.verify pk message sig) (fun q => ∃ x, q = .inr (.forward x)) := by
  unfold Spec.verify
  -- The verifier rejects inputs of the wrong length before any query.
  split
  · exact allQueriesSatisfy_pure _ _
  refine allQueriesSatisfy_bind forward_digest ?_
  rintro ⟨index, indices⟩
  refine allQueriesSatisfy_bind forward_fors fun _ => ?_
  -- Failure at any of the three layers ends verification.
  refine allQueriesSatisfy_bind forward_layer ?_
  rintro (_ | m0)
  · exact allQueriesSatisfy_pure _ _
  refine allQueriesSatisfy_bind forward_layer ?_
  rintro (_ | m1)
  · exact allQueriesSatisfy_pure _ _
  refine allQueriesSatisfy_bind forward_layer ?_
  rintro (_ | m2) <;> exact allQueriesSatisfy_pure _ _

/-- In a lawful monad, two oracles that agree on forward queries agree on verification. -/
theorem simulateQ_verify_eq_of_forward_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    {left right : QueryImpl RandomPermutationOracles m}
    (agree : ∀ x, left (.inr (.forward x)) = right (.inr (.forward x)))
    (pk message sig : Bytes) :
    simulateQ left (Spec.verify pk message sig) = simulateQ right (Spec.verify pk message sig) := by
  refine (allQueriesSatisfy_verify pk message sig).simulateQ_eq_of_query_eq ?_
  rintro _ ⟨x, rfl⟩
  exact agree x

end EthLib.Cryptography.LeanSphincs
