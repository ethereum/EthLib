module

public import EthLib.Cryptography.Sphincs.Verify
public import EthLib.Cryptography.Proofs.HashSig

/-!
# Proofs: leanSPHINCS verification

What verification checks, as one statement.

```text
    D   = H_msg(R, PK.seed, PK.root, M),  idx and the leaves read from D
    K   = Fors.recover(idx, leaves, fors)
    accept  iff  the three layers, from K up, lead to PK.root
```

Verification returns a yes or a no.

Here that answer is unfolded into the chain of checks behind it.

Each theorem holds for every hash function `f`, run in the identity monad.

`verify` is the case `f = hash`.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs

open EthLib.Cryptography.Sphincs.Constants

variable {f : ByteArray → Vector UInt8 32}

/-! ## The verifier as a value -/

/-- What the one-time leaf recovery computes.

Nothing unless the counter gives a codeword, else the leaf of the walked chains. -/
theorem otsLeaf_run {pkSeed : PkSeed} {key : OtsKey} {msg : Digest} {counter : UInt32}
    {y : Vector Digest V} :
    (otsLeaf (pureHash f) pkSeed key msg counter y).run
      = (encode (pureHash f) pkSeed key msg counter).run.map fun (x : Codeword) =>
          (otsLeafHash (pureHash f) pkSeed key (Vector.ofFn fun i =>
            (chain (pureHash f) pkSeed key i x[i] (CHAIN_LENGTH - 1 - x[i])
              (by have := x[i].isLt; omega) y[i]).run)).run := by
  rw [otsLeaf, Id.run_bind]
  cases (encode (pureHash f) pkSeed key msg counter).run with
  | none => rfl
  | some x =>
    -- The chains are walked in order, which is the vector of the walked chains.
    rw [Option.map_some, ← HashSig.ofFnInOrder_run]
    rfl

/-- `Ver(PK, M, sigma)` is the verifier over a hash, with Keccak-256 in the identity monad.

So every theorem proved for any hash applies to the deployed verifier. -/
theorem verify_eq_verifyWith (pk : PublicKey) (m : Message) (sig : Signature) :
    verify pk m sig = (verifyWith hashId pk m sig).run :=
  rfl

/-- What a layer's root computes: the recovered leaf, folded up the path. -/
theorem layerRoot_run {pkSeed : PkSeed} {layer : Layer} {idx : Nat} {msg : Digest}
    {sig : LayerSignature layer} :
    (layerRoot (pureHash f) pkSeed layer idx msg sig).run
      = (otsLeaf (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter
          sig.chainValues).run.map fun leaf =>
        (fold (pureHash f) pkSeed layer (OtsKey.ofIndex layer idx).tree
          (OtsKey.ofIndex layer idx).leaf leaf sig.path).run := by
  rw [layerRoot, Id.run_bind]
  cases (otsLeaf (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter
      sig.chainValues).run with
  | none => rfl
  | some leaf => rfl

/-- The root the three layers of a signature lead to, from the FORS public key its openings recover.

Nothing when a layer's counter does not encode its message as a codeword. -/
def signatureRoot (f : ByteArray → Vector UInt8 32) (pk : PublicKey) (m : Message)
    (sig : Signature) : Option Digest :=
  let d := (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run
  let idx := digestIndex d
  let key := (forsRecover (pureHash f) pk.pkSeed idx (digestLeaves d) sig.fors).run
  (layerRoot (pureHash f) pk.pkSeed .bottom idx key sig.bottom).run.bind
    fun bottomRoot =>
      (layerRoot (pureHash f) pk.pkSeed .middle idx bottomRoot sig.middle).run.bind
      fun middleRoot => (layerRoot (pureHash f) pk.pkSeed .top idx middleRoot sig.top).run

/-! ## Acceptance -/

/-- Verification accepts exactly when the layers lead to the public key's root. -/
theorem verify_iff (pk : PublicKey) (m : Message) (sig : Signature) :
    (verifyWith (pureHash f) pk m sig).run = true ↔ signatureRoot f pk m sig = some pk.root := by
  -- The verifier decides that equation, one layer at a time.
  rw [verifyWith, Id.run_bind, Id.run_bind, Id.run_bind, signatureRoot]
  cases (layerRoot (pureHash f) pk.pkSeed .bottom
      (digestIndex (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run)
      (forsRecover (pureHash f) pk.pkSeed
        (digestIndex (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run)
        (digestLeaves (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run)
        sig.fors).run sig.bottom).run with
  | none => simp
  | some bottomRoot =>
    rw [Id.run_bind, Option.bind_some]
    cases (layerRoot (pureHash f) pk.pkSeed .middle
        (digestIndex (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run)
        bottomRoot sig.middle).run with
    | none => simp
    | some middleRoot =>
      rw [Id.run_bind, Option.bind_some]
      cases (layerRoot (pureHash f) pk.pkSeed .top
          (digestIndex (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run)
          middleRoot sig.top).run with
      | none => simp
      -- The two sides decide the same equality, one inside `some`.
      | some root => simp

/-- A layer leads to a root exactly when its counter encodes the message as a codeword. -/
theorem layerRoot_isSome_iff (pkSeed : PkSeed) (layer : Layer) (idx : Nat) (msg : Digest)
    (sig : LayerSignature layer) :
    (layerRoot (pureHash f) pkSeed layer idx msg sig).run.isSome ↔
      (encode (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter).run.isSome := by
  rw [layerRoot_run, otsLeaf_run]
  cases (encode (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter).run <;> simp

/-- What the verifier computes: whether the layers, from the FORS key, reach the key's root. -/
theorem verifyWith_run {pk : PublicKey} {m : Message} {sig : Signature} :
    (verifyWith (pureHash f) pk m sig).run = decide (signatureRoot f pk m sig = some pk.root) :=
  Bool.eq_iff_iff.mpr (by rw [verify_iff, decide_eq_true_iff])

/-- Acceptance, unfolded, from the digest `D` of the message.

The bottom layer signs the FORS key the openings recover at the leaves `D` names.

Each layer above signs the root below, all at the index `D` names, and the top root is the key's. -/
theorem verify_iff_layerRoot {pk : PublicKey} {m : Message} {sig : Signature} {d : MessageDigest}
    (hd : (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run = d) :
    (verifyWith (pureHash f) pk m sig).run = true ↔
      ∃ bottomRoot middleRoot,
        (layerRoot (pureHash f) pk.pkSeed .bottom (digestIndex d)
          (forsRecover (pureHash f) pk.pkSeed (digestIndex d) (digestLeaves d) sig.fors).run
          sig.bottom).run = some bottomRoot ∧
        (layerRoot (pureHash f) pk.pkSeed .middle (digestIndex d) bottomRoot
          sig.middle).run = some middleRoot ∧
        (layerRoot (pureHash f) pk.pkSeed .top (digestIndex d) middleRoot sig.top).run
          = some pk.root := by
  subst hd
  rw [verify_iff, signatureRoot]
  simp only [Option.bind_eq_some_iff, exists_and_left]

/-- Acceptance, from the three layers' roots. -/
theorem verify_of_layerRoot {pk : PublicKey} {m : Message} {sig : Signature} {d : MessageDigest}
    {bottomRoot middleRoot : Digest}
    (hd : (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run = d)
    (hb : (layerRoot (pureHash f) pk.pkSeed .bottom (digestIndex d)
      (forsRecover (pureHash f) pk.pkSeed (digestIndex d) (digestLeaves d) sig.fors).run
      sig.bottom).run = some bottomRoot)
    (hm : (layerRoot (pureHash f) pk.pkSeed .middle (digestIndex d) bottomRoot sig.middle).run
      = some middleRoot)
    (ht : (layerRoot (pureHash f) pk.pkSeed .top (digestIndex d) middleRoot sig.top).run
      = some pk.root) :
    (verifyWith (pureHash f) pk m sig).run = true :=
  (verify_iff_layerRoot hd).mpr ⟨bottomRoot, middleRoot, hb, hm, ht⟩

/-- Rejection, when the top layer leads to some other root. -/
theorem verify_of_layerRoot_ne {pk : PublicKey} {m : Message} {sig : Signature}
    {d : MessageDigest} {bottomRoot middleRoot root : Digest}
    (hd : (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run = d)
    (hb : (layerRoot (pureHash f) pk.pkSeed .bottom (digestIndex d)
      (forsRecover (pureHash f) pk.pkSeed (digestIndex d) (digestLeaves d) sig.fors).run
      sig.bottom).run = some bottomRoot)
    (hm : (layerRoot (pureHash f) pk.pkSeed .middle (digestIndex d) bottomRoot sig.middle).run
      = some middleRoot)
    (ht : (layerRoot (pureHash f) pk.pkSeed .top (digestIndex d) middleRoot sig.top).run
      = some root)
    (hne : root ≠ pk.root) :
    (verifyWith (pureHash f) pk m sig).run = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff_layerRoot hd]
  rintro ⟨bottomRoot', middleRoot', hb', hm', ht'⟩
  -- Each layer's root is unique, so the top root would be the key's.
  rw [hb] at hb'
  cases hb'
  rw [hm] at hm'
  cases hm'
  rw [ht] at ht'
  exact hne (Option.some.inj ht')

/-- Rejection, when the bottom layer's counter does not encode the FORS key as a codeword. -/
theorem verify_of_layerRoot_none {pk : PublicKey} {m : Message} {sig : Signature}
    {d : MessageDigest} (hd : (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run = d)
    (hb : (layerRoot (pureHash f) pk.pkSeed .bottom (digestIndex d)
      (forsRecover (pureHash f) pk.pkSeed (digestIndex d) (digestLeaves d) sig.fors).run
      sig.bottom).run = none) :
    (verifyWith (pureHash f) pk m sig).run = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff_layerRoot hd]
  rintro ⟨bottomRoot, middleRoot, hb', -, -⟩
  rw [hb] at hb'
  cases hb'

/-- Rejection, when the middle layer's counter does not encode the bottom root as a codeword. -/
theorem verify_of_layerRoot_middle_none {pk : PublicKey} {m : Message} {sig : Signature}
    {d : MessageDigest} {bottomRoot : Digest}
    (hd : (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run = d)
    (hb : (layerRoot (pureHash f) pk.pkSeed .bottom (digestIndex d)
      (forsRecover (pureHash f) pk.pkSeed (digestIndex d) (digestLeaves d) sig.fors).run
      sig.bottom).run = some bottomRoot)
    (hm : (layerRoot (pureHash f) pk.pkSeed .middle (digestIndex d) bottomRoot sig.middle).run
      = none) :
    (verifyWith (pureHash f) pk m sig).run = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff_layerRoot hd]
  rintro ⟨bottomRoot', middleRoot, hb', hm', -⟩
  rw [hb] at hb'
  cases hb'
  rw [hm] at hm'
  cases hm'

/-- Rejection, when the top layer's counter does not encode the middle root as a codeword. -/
theorem verify_of_layerRoot_top_none {pk : PublicKey} {m : Message} {sig : Signature}
    {d : MessageDigest} {bottomRoot middleRoot : Digest}
    (hd : (hMsg (pureHash f) sig.randomizer pk.pkSeed pk.root m).run = d)
    (hb : (layerRoot (pureHash f) pk.pkSeed .bottom (digestIndex d)
      (forsRecover (pureHash f) pk.pkSeed (digestIndex d) (digestLeaves d) sig.fors).run
      sig.bottom).run = some bottomRoot)
    (hm : (layerRoot (pureHash f) pk.pkSeed .middle (digestIndex d) bottomRoot sig.middle).run
      = some middleRoot)
    (ht : (layerRoot (pureHash f) pk.pkSeed .top (digestIndex d) middleRoot sig.top).run
      = none) :
    (verifyWith (pureHash f) pk m sig).run = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff_layerRoot hd]
  rintro ⟨bottomRoot', middleRoot', hb', hm', ht'⟩
  rw [hb] at hb'
  cases hb'
  rw [hm] at hm'
  cases hm'
  rw [ht] at ht'
  cases ht'

/-! ## A layer in pieces

A layer's root is stated through its codeword, its chain ends, its leaf and its path.

So a proof that computes each piece, such as a circuit's, reaches the root by rewriting. -/

/-- Chain `i` walked from the position its digit names to position 3. -/
def chainEnd (f : ByteArray → Vector UInt8 32) (pkSeed : PkSeed) (key : OtsKey) (x : Codeword)
    (y : Vector Digest V) (i : Fin V) : Digest :=
  (chain (pureHash f) pkSeed key i x[i] (CHAIN_LENGTH - 1 - x[i]) (by have := x[i].isLt; omega)
    y[i]).run

/-- A chain end is the chain walked from its digit, for the step count that reaches position 3.

A circuit fixes the count from the digit: `3 - x_i` steps. -/
theorem chainEnd_eq_chain {pkSeed : PkSeed} {key : OtsKey} {x : Codeword} {y : Vector Digest V}
    {i : Fin V} {k : Nat} (hk : (x[i] : Nat) + k = CHAIN_LENGTH - 1) :
    chainEnd f pkSeed key x y i
      = (chain (pureHash f) pkSeed key i x[i] k (by simp only [CHAIN_LENGTH] at *; omega)
          y[i]).run := by
  -- Both walks start at the digit, and their step counts agree.
  unfold chainEnd
  congr 2
  omega

/-- A layer reaches a root exactly when its counter encodes the message as a codeword `x`.

Then the leaf hashes the chain ends of `x`, and the path leads that leaf to the root. -/
theorem layerRoot_eq_some_iff {pkSeed : PkSeed} {layer : Layer} {idx : Nat} {msg : Digest}
    {sig : LayerSignature layer} {root : Digest} :
    (layerRoot (pureHash f) pkSeed layer idx msg sig).run = some root ↔
      ∃ x, (encode (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter).run = some x ∧
        (fold (pureHash f) pkSeed layer (OtsKey.ofIndex layer idx).tree
          (OtsKey.ofIndex layer idx).leaf
          (otsLeafHash (pureHash f) pkSeed (OtsKey.ofIndex layer idx)
            (Vector.ofFn (chainEnd f pkSeed (OtsKey.ofIndex layer idx) x sig.chainValues))).run
          sig.path).run = root := by
  rw [layerRoot_run, otsLeaf_run, Option.map_map, Option.map_eq_some_iff]
  -- The walked chains are the chain ends, by their definition.
  exact Iff.rfl

/-- A layer reaches no root exactly when its counter does not encode the message as a codeword.

Climbing the path never fails, so only the encoding can. -/
theorem layerRoot_eq_none_iff {pkSeed : PkSeed} {layer : Layer} {idx : Nat} {msg : Digest}
    {sig : LayerSignature layer} :
    (layerRoot (pureHash f) pkSeed layer idx msg sig).run = none ↔
      (encode (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter).run = none := by
  rw [layerRoot_run, otsLeaf_run, Option.map_map, Option.map_eq_none_iff]

/-- A layer's root, from its codeword, its chain ends, its leaf and its path, each named. -/
theorem layerRoot_eq {pkSeed : PkSeed} {layer : Layer} {idx : Nat} {msg : Digest}
    {sig : LayerSignature layer} {x : Codeword} {ends : Vector Digest V} {leaf root : Digest}
    (hx : (encode (pureHash f) pkSeed (OtsKey.ofIndex layer idx) msg sig.counter).run = some x)
    (hends : ∀ i : Fin V,
      chainEnd f pkSeed (OtsKey.ofIndex layer idx) x sig.chainValues i = ends[i])
    (hleaf : (otsLeafHash (pureHash f) pkSeed (OtsKey.ofIndex layer idx) ends).run = leaf)
    (hroot : (fold (pureHash f) pkSeed layer (OtsKey.ofIndex layer idx).tree
      (OtsKey.ofIndex layer idx).leaf leaf sig.path).run = root) :
    (layerRoot (pureHash f) pkSeed layer idx msg sig).run = some root := by
  -- The recovered ends are the stated ones, chain by chain.
  have hv : Vector.ofFn (chainEnd f pkSeed (OtsKey.ofIndex layer idx) x sig.chainValues) = ends :=
    Vector.ext fun i hi => by simpa using hends ⟨i, hi⟩
  exact layerRoot_eq_some_iff.mpr ⟨x, hx, by rw [hv, hleaf, hroot]⟩

end EthLib.Cryptography.Sphincs
