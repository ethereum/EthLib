module

public import EthLib.Cryptography.Proofs.Sphincs.Constants
public import EthLib.Cryptography.Proofs.HashSig
public import EthLib.Cryptography.Proofs.Merkle.QueryBound
public import EthLib.Cryptography.Proofs.Sphincs.Encoding
public import EthLib.Cryptography.Sphincs
public import EthLib.Cryptography.Proofs.HashSig.Bytes
public import EthLib.Cryptography.Proofs.Wots
public import EthLib.Cryptography.Proofs.HashSig.Calls
public import EthLib.Cryptography.Proofs.Sphincs.QueryBound

/-!
# Proofs: the hash calls of leanSPHINCS verification

Verification makes at most 491 hash calls, whatever the key, the message and the signature.

Verification also reads nothing but the answers to its own calls.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs.Unforgeability

open EthLib.Cryptography.Sphincs.Constants
open OracleSpec OracleComp
open EthLib.Cryptography.HashSig (queriesWith queriesWith_pure queriesWith_query_bind
  length_queriesWith_le evalWithAnswerFn_congr queriesWith_bind queriesWith_map
  length_queriesWith_ofFnInOrder length_queriesWith_chain length_queriesWith_climb)

/-! ## Verification under a map of monads

A map of monads that keeps `pure` and `bind` sends verification to verification.

The hash of the second is the mapped hash. -/

section Map

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {β : Type}, m β → n β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (H : ByteArray → m (Vector UInt8 32))

include map_pure map_bind

omit [LawfulMonad m] [LawfulMonad n] in
/-- A tweakable hash call commutes with the map. -/
theorem th_map_monad (pkSeed : PkSeed) (adrs : Adrs) (payload : ByteArray) :
    φ (th H pkSeed adrs payload) = th (fun x => φ (H x)) pkSeed adrs payload := by
  rw [th, th, map_bind]
  exact congrArg _ (funext fun _ => map_pure _)

omit [LawfulMonad m] [LawfulMonad n] in
/-- A FORS node hash commutes with the map. -/
theorem forsNodeHash_map_monad (pkSeed : PkSeed) (idx : Nat) (kappa : Fin FORS_TREES)
    (p : Merkle.Position) (left right : Digest) :
    φ (forsNodeHash H pkSeed idx kappa p left right)
      = forsNodeHash (fun x => φ (H x)) pkSeed idx kappa p left right :=
  th_map_monad φ map_pure map_bind H _ _ _

omit [LawfulMonad m] [LawfulMonad n] in
/-- The FORS public key from the roots commutes with the map. -/
theorem forsPkFromRoots_map_monad (pkSeed : PkSeed) (idx : Nat)
    (roots : Vector Digest FORS_TREES) :
    φ (forsPkFromRoots H pkSeed idx roots) = forsPkFromRoots (fun x => φ (H x)) pkSeed idx roots :=
  th_map_monad φ map_pure map_bind H _ _ _

omit [LawfulMonad m] [LawfulMonad n] in
/-- A hypertree node hash commutes with the map. -/
theorem nodeHash_map_monad (pkSeed : PkSeed) (layer : Layer) (tree : Nat) (p : Merkle.Position)
    (left right : Digest) :
    φ (nodeHash H pkSeed layer tree p left right)
      = nodeHash (fun x => φ (H x)) pkSeed layer tree p left right :=
  th_map_monad φ map_pure map_bind H _ _ _

omit [LawfulMonad m] [LawfulMonad n] in
/-- A chain step commutes with the map. -/
theorem chainStep_map_monad (pkSeed : PkSeed) (key : OtsKey) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    φ (chainStep H pkSeed key i mu value) = chainStep (fun x => φ (H x)) pkSeed key i mu value :=
  th_map_monad φ map_pure map_bind H _ _ _

omit [LawfulMonad m] [LawfulMonad n] in
/-- The message digest commutes with the map. -/
theorem hMsg_map_monad (rho : Randomizer) (pkSeed : PkSeed) (pkRoot : Digest) (msg : Message) :
    φ (hMsg H rho pkSeed pkRoot msg) = hMsg (fun x => φ (H x)) rho pkSeed pkRoot msg := by
  rw [hMsg, hMsg, hMsgCalls, hMsgCalls, map_bind, HashSig.ofFnInOrder_map_monad φ map_pure map_bind]
  exact congrArg _ (funext fun _ => map_pure _)

omit [LawfulMonad m] [LawfulMonad n] in
/-- Recovering one FORS tree's root commutes with the map. -/
theorem treeRecover_map_monad (pkSeed : PkSeed) (idx : Nat) (kappa : Fin FORS_TREES)
    (s : Fin (2 ^ FORS_HEIGHT)) (opening : TreeOpening) :
    φ (treeRecover H pkSeed idx kappa s opening)
      = treeRecover (fun x => φ (H x)) pkSeed idx kappa s opening := by
  rw [treeRecover, treeRecover, map_bind, forsLeafHash, forsLeafHash,
    th_map_monad φ map_pure map_bind]
  refine congrArg _ (funext fun leaf => ?_)
  rw [Merkle.climb_map_monad (φ := φ) (map_pure := map_pure) (map_bind := map_bind)]
  simp only [forsNodeHash_map_monad φ map_pure map_bind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- Recovering a FORS public key commutes with the map. -/
theorem forsRecover_map_monad (pkSeed : PkSeed) (idx : Nat)
    (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES)
    (openings : Vector TreeOpening FORS_TREES) :
    φ (forsRecover H pkSeed idx leaves openings)
      = forsRecover (fun x => φ (H x)) pkSeed idx leaves openings := by
  rw [forsRecover, forsRecover, map_bind, HashSig.ofFnInOrder_map_monad φ map_pure map_bind]
  simp only [treeRecover_map_monad φ map_pure map_bind,
    forsPkFromRoots_map_monad φ map_pure map_bind]

/-- Recovering a one-time leaf commutes with the map. -/
theorem otsLeaf_map_monad (pkSeed : PkSeed) (key : OtsKey) (msg : Digest) (counter : UInt32)
    (y : Vector Digest V) :
    φ (otsLeaf H pkSeed key msg counter y)
      = otsLeaf (fun x => φ (H x)) pkSeed key msg counter y := by
  rw [otsLeaf, otsLeaf, map_bind, encode, encode, HashSig.map_monad_map φ map_pure map_bind,
    th_map_monad φ map_pure map_bind]
  refine congrArg _ (funext fun x => ?_)
  cases x with
  | none => exact map_pure _
  | some x =>
    simp only [map_bind, map_pure, HashSig.ofFnInOrder_map_monad φ map_pure map_bind, chain,
      Wots.chain_map_monad φ map_pure map_bind, chainStep_map_monad φ map_pure map_bind,
      otsLeafHash, th_map_monad φ map_pure map_bind]

/-- A layer's root commutes with the map. -/
theorem layerRoot_map_monad (pkSeed : PkSeed) (layer : Layer) (idx : Nat) (msg : Digest)
    (sig : LayerSignature layer) :
    φ (layerRoot H pkSeed layer idx msg sig)
      = layerRoot (fun x => φ (H x)) pkSeed layer idx msg sig := by
  rw [layerRoot, layerRoot, map_bind, otsLeaf_map_monad φ map_pure map_bind]
  refine congrArg _ (funext fun leaf => ?_)
  cases leaf with
  | none => exact map_pure _
  | some leaf =>
    simp only [map_bind, map_pure, fold, Merkle.climb_map_monad (φ := φ) (map_pure := map_pure)
      (map_bind := map_bind), nodeHash_map_monad φ map_pure map_bind]

/-- Verification commutes with the map. -/
theorem verifyWith_map_monad (pk : PublicKey) (msg : Message) (sig : Signature) :
    φ (verifyWith H pk msg sig) = verifyWith (fun x => φ (H x)) pk msg sig := by
  rw [verifyWith, verifyWith, map_bind, hMsg_map_monad φ map_pure map_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [map_bind, forsRecover_map_monad φ map_pure map_bind]
  refine congrArg _ (funext fun key => ?_)
  rw [map_bind, layerRoot_map_monad φ map_pure map_bind]
  refine congrArg _ (funext fun r₀ => ?_)
  cases r₀ with
  | none => exact map_pure _
  | some r₀ =>
    rw [map_bind, layerRoot_map_monad φ map_pure map_bind]
    refine congrArg _ (funext fun r₁ => ?_)
    cases r₁ with
    | none => exact map_pure _
    | some r₁ =>
      rw [map_bind, layerRoot_map_monad φ map_pure map_bind]
      refine congrArg _ (funext fun r₂ => ?_)
      cases r₂ with
      | none => exact map_pure _
      | some r₂ => exact map_pure _

end Map

/-! ## Counting the calls of verification

This part holds for every hash that makes at most one oracle call. -/

section Count

variable {ι : Type} {spec : OracleSpec ι}

/-- The most hash calls verification makes: the digest, FORS, three layers and their paths.

- The digest: 2 calls.
- FORS: a leaf and 10 nodes in each of the 24 trees, then `T_k` over the roots, 265 calls.
- Each of the 3 layers: an encoding, 64 chain steps and a leaf, 66 calls.
- The paths: one call per height, `8 + 8 + 10 = 26` calls.

That is `2 + 265 + 3 * 66 + 26 = 491`. -/
def verifyCalls : Nat :=
  DIGEST_CALLS + (FORS_TREES * (1 + FORS_HEIGHT) + 1) + LAYERS * (CHAIN_HASHES + 2) + HEIGHT

variable (H : ByteArray → OracleComp spec (Vector UInt8 32))
  (hH : ∀ x, IsTotalQueryBound (H x) 1)

include hH

/-- Verification makes at most 491 hash calls, on every path.

The bound is the charge of verification with each call charged 1. -/
theorem verifyWith_isTotalQueryBound (pk : PublicKey) (msg : Message) (sig : Signature) :
    IsTotalQueryBound (verifyWith H pk msg sig) verifyCalls := by
  rw [← isQueryBoundP_true_iff, isQueryBoundP_iff_isChargeBound]
  refine (isChargeBound_verifyWith (w := fun _ => 1) (fun x => ?_) pk msg sig).mono ?_
  · rw [← isQueryBoundP_iff_isChargeBound, isQueryBoundP_true_iff]
    exact hH x
  · rw [verifyCalls, digest_calls_eq.1]
    decide

end Count

/-! ## The exact count when verification accepts

With a fixed function for the answers, a layer that accepts makes every call of its bound.

So verification makes exactly as many calls as its bound when it accepts. -/

section Exact

variable {ι : Type} {spec : OracleSpec ι} (F : QueryImpl spec Id)
  (H : ByteArray → OracleComp spec (Vector UInt8 32))
  (hH : ∀ x, (queriesWith F (H x)).length = 1)

include hH

/-- A tweakable hash call queries one input. -/
theorem length_queriesWith_th (pkSeed : PkSeed) (adrs : Adrs) (payload : ByteArray) :
    (queriesWith F (th H pkSeed adrs payload)).length = 1 := by
  rw [th, queriesWith_bind, List.length_append, hH]
  rfl

/-- The message digest queries one input per block of output. -/
theorem length_queriesWith_hMsg (rho : Randomizer) (pkSeed : PkSeed) (pkRoot : Digest)
    (msg : Message) : (queriesWith F (hMsg H rho pkSeed pkRoot msg)).length = DIGEST_CALLS := by
  rw [hMsg, hMsgCalls, queriesWith_bind, List.length_append, length_queriesWith_ofFnInOrder]
  simp [hH]

/-- Recovering one FORS tree's root queries the leaf, then one input per height. -/
theorem length_queriesWith_treeRecover (pkSeed : PkSeed) (idx : Nat) (kappa : Fin FORS_TREES)
    (s : Fin (2 ^ FORS_HEIGHT)) (opening : TreeOpening) :
    (queriesWith F (treeRecover H pkSeed idx kappa s opening)).length = 1 + FORS_HEIGHT := by
  rw [treeRecover, queriesWith_bind, List.length_append, forsLeafHash,
    length_queriesWith_th F H hH, length_queriesWith_climb F (forsNodeHash H pkSeed idx kappa)
      (fun _ _ _ => length_queriesWith_th F H hH _ _ _), Vector.length_toList]

/-- Recovering the FORS public key queries `24 * 11 + 1 = 265` inputs. -/
theorem length_queriesWith_forsRecover (pkSeed : PkSeed) (idx : Nat)
    (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES)
    (openings : Vector TreeOpening FORS_TREES) :
    (queriesWith F (forsRecover H pkSeed idx leaves openings)).length
      = FORS_TREES * (1 + FORS_HEIGHT) + 1 := by
  rw [forsRecover, queriesWith_bind, List.length_append, length_queriesWith_ofFnInOrder,
    forsPkFromRoots, length_queriesWith_th F H hH]
  simp [length_queriesWith_treeRecover F H hH]

/-- Recovering a one-time leaf queries an encoding, 64 chain steps and a leaf.

The encoding must be a codeword, so that the recovery returns a leaf. -/
theorem length_queriesWith_otsLeaf (pkSeed : PkSeed) (key : OtsKey) (msg : Digest)
    (counter : UInt32) (y : Vector Digest V)
    (h : (evalWithAnswerFn F (otsLeaf H pkSeed key msg counter y)).isSome) :
    (queriesWith F (otsLeaf H pkSeed key msg counter y)).length = 1 + (CHAIN_HASHES + 1) := by
  rw [otsLeaf, evalWithAnswerFn_bind] at h
  rw [otsLeaf, queriesWith_bind, List.length_append]
  rcases hx : evalWithAnswerFn F (encode H pkSeed key msg counter) with _ | x
  · rw [hx] at h
    exact absurd h (by simp)
  · -- The encoding is a codeword, so all chains are walked to their ends.
    rw [encode, evalWithAnswerFn_map] at hx
    rw [encode, queriesWith_map, length_queriesWith_th F H hH]
    dsimp only
    rw [queriesWith_bind, List.length_append, length_queriesWith_ofFnInOrder, queriesWith_bind,
      List.length_append, otsLeafHash, length_queriesWith_th F H hH]
    have hc : ∀ i : Fin V, (queriesWith F (chain H pkSeed key i x[i] (CHAIN_LENGTH - 1 - x[i])
        (by have := x[i].isLt; omega) y[i])).length = CHAIN_LENGTH - 1 - x[i] := fun i =>
      length_queriesWith_chain F _ (fun _ _ => length_queriesWith_th F H hH _ _ _) _ _ _ _
    rw [Finset.sum_congr rfl fun i _ => hc i, sum_steps_of_sum (sum_of_codeword hx),
      queriesWith_pure, List.length_nil]

/-- A layer's root queries its one-time leaf's inputs, then one per height of its path.

The layer must accept, so that it returns a root. -/
theorem length_queriesWith_layerRoot (pkSeed : PkSeed) (layer : Layer) (idx : Nat)
    (msg : Digest) (sig : LayerSignature layer)
    (h : (evalWithAnswerFn F (layerRoot H pkSeed layer idx msg sig)).isSome) :
    (queriesWith F (layerRoot H pkSeed layer idx msg sig)).length
      = 1 + (CHAIN_HASHES + 1) + layer.height := by
  rw [layerRoot, evalWithAnswerFn_bind] at h
  rw [layerRoot, queriesWith_bind, List.length_append]
  rcases hleaf : evalWithAnswerFn F (otsLeaf H pkSeed (OtsKey.ofIndex layer idx) msg sig.counter
    sig.chainValues) with _ | leaf
  · rw [hleaf] at h
    exact absurd h (by simp)
  · rw [length_queriesWith_otsLeaf F H hH _ _ _ _ _ (by rw [hleaf]; rfl)]
    dsimp only
    rw [queriesWith_bind, List.length_append, fold,
      length_queriesWith_climb F (nodeHash H pkSeed layer (OtsKey.ofIndex layer idx).tree)
        (fun _ _ _ => length_queriesWith_th F H hH _ _ _), Vector.length_toList]
    rfl

/-- **A signature that verifies takes exactly as many calls as the bound.**

Every layer accepted, so each made all its calls. -/
theorem length_queriesWith_verifyWith (pk : PublicKey) (msg : Message) (sig : Signature)
    (h : evalWithAnswerFn F (verifyWith H pk msg sig) = true) :
    (queriesWith F (verifyWith H pk msg sig)).length = verifyCalls := by
  rw [verifyWith] at h ⊢
  simp only [evalWithAnswerFn_bind, queriesWith_bind, List.length_append,
    length_queriesWith_hMsg F H hH, length_queriesWith_forsRecover F H hH] at h ⊢
  generalize evalWithAnswerFn F (hMsg H sig.randomizer pk.pkSeed pk.root msg) = d at h ⊢
  generalize evalWithAnswerFn F (forsRecover H pk.pkSeed (digestIndex d) (digestLeaves d)
    sig.fors) = forsPk at h ⊢
  -- Each layer accepted, since a rejection returns false at once.
  rcases h0 : evalWithAnswerFn F (layerRoot H pk.pkSeed .bottom (digestIndex d) forsPk
    sig.bottom) with _ | r₀ <;> rw [h0] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_layerRoot F H hH _ _ _ _ _ (by rw [h0]; rfl)]
  dsimp only at h ⊢
  simp only [evalWithAnswerFn_bind, queriesWith_bind, List.length_append] at h ⊢
  rcases h1 : evalWithAnswerFn F (layerRoot H pk.pkSeed .middle (digestIndex d) r₀
    sig.middle) with _ | r₁ <;> rw [h1] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_layerRoot F H hH _ _ _ _ _ (by rw [h1]; rfl)]
  dsimp only at h ⊢
  simp only [evalWithAnswerFn_bind, queriesWith_bind, List.length_append] at h ⊢
  rcases h2 : evalWithAnswerFn F (layerRoot H pk.pkSeed .top (digestIndex d) r₁
    sig.top) with _ | r₂ <;> rw [h2] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_layerRoot F H hH _ _ _ _ _ (by rw [h2]; rfl)]
  dsimp only
  rw [queriesWith_pure, List.length_nil]
  decide

end Exact

/-- Verification makes at most `2 + 265 + 3 * 66 + 26 = 491` calls. -/
theorem verifyCalls_eq : verifyCalls = 491 := by
  decide

/-! ## Verification in the game -/

/-- `H` in the game: a query to the random oracle, which answers every hash call. -/
abbrev H : ByteArray → OracleComp HashSig.OracleWorld (Vector UInt8 32) :=
  HashSig.queryH

/-- The game's `H` makes one oracle call. -/
theorem H_isTotalQueryBound (x : ByteArray) : IsTotalQueryBound (H x) 1 :=
  (isQueryBound_map_iff _ _ _ _ _).2 ((isQueryBound_query_iff _ _ _ _).2 Nat.one_pos)

/-- In the game, verification makes at most 491 hash calls, on every path. -/
theorem verifyWith_H_isTotalQueryBound (pk : PublicKey) (msg : Message) (sig : Signature) :
    IsTotalQueryBound (verifyWith H pk msg sig) 491 :=
  verifyCalls_eq ▸ verifyWith_isTotalQueryBound H H_isTotalQueryBound pk msg sig

/-- The inputs verification hashes in the game, when `F` answers every query. -/
def verifyQueries (F : QueryImpl HashSig.OracleWorld Id) (pk : PublicKey) (msg : Message)
    (sig : Signature) : List HashSig.OracleWorld.Domain :=
  queriesWith F (verifyWith H pk msg sig)

/-- Verification hashes at most 491 inputs. -/
theorem length_verifyQueries_le (F : QueryImpl HashSig.OracleWorld Id) (pk : PublicKey)
    (msg : Message) (sig : Signature) : (verifyQueries F pk msg sig).length ≤ 491 :=
  length_queriesWith_le F (verifyWith_H_isTotalQueryBound pk msg sig)

/-- In the game, one hash call queries one input. -/
theorem length_queriesWith_H (F : QueryImpl HashSig.OracleWorld Id) (x : ByteArray) :
    (queriesWith F (H x)).length = 1 :=
  rfl

/-- **In the game, a signature that verifies is checked with exactly 491 hash calls.**

The bound of 491 is then reached: no layer stopped verification early. -/
theorem length_verifyQueries_of_verify (F : QueryImpl HashSig.OracleWorld Id) (pk : PublicKey)
    (msg : Message) (sig : Signature) (h : evalWithAnswerFn F (verifyWith H pk msg sig) = true) :
    (verifyQueries F pk msg sig).length = 491 :=
  (length_queriesWith_verifyWith F H (length_queriesWith_H F) pk msg sig h).trans verifyCalls_eq

/-- When `F` answers every query, the game's verification is EthLib's verification.

Its hash is the one that `F` gives. -/
theorem evalWithAnswerFn_verifyWith (F : QueryImpl HashSig.OracleWorld Id) (pk : PublicKey)
    (msg : Message) (sig : Signature) :
    evalWithAnswerFn F (verifyWith H pk msg sig)
      = (verifyWith (pureHash fun x => evalWithAnswerFn F (H x)) pk msg sig : Id Bool) := by
  have hmap := verifyWith_map_monad (m := OracleComp HashSig.OracleWorld) (n := Id)
    (fun x => evalWithAnswerFn F x) (fun _ => rfl)
    (fun x f => by rw [evalWithAnswerFn_bind]; rfl) H pk msg sig
  -- The mapped hash is the pure hash of the answers, as a function.
  have hH : (fun x => (evalWithAnswerFn F (H x) : Id (Vector UInt8 32)))
      = pureHash fun x => evalWithAnswerFn F (H x) := rfl
  exact hmap.trans (congrArg (fun h => verifyWith h pk msg sig) hH)

/-- Verification reads only the answers at the inputs it hashes.

Two answer functions that agree there give the same verdict, after the same inputs. -/
theorem verifyWith_congr (F G : QueryImpl HashSig.OracleWorld Id) (pk : PublicKey)
    (msg : Message) (sig : Signature) (h : ∀ t ∈ verifyQueries F pk msg sig, F t = G t) :
    evalWithAnswerFn F (verifyWith H pk msg sig)
        = evalWithAnswerFn G (verifyWith H pk msg sig) ∧
      verifyQueries F pk msg sig = verifyQueries G pk msg sig :=
  evalWithAnswerFn_congr F G h

end EthLib.Cryptography.Sphincs.Unforgeability
