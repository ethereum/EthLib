module

public import EthLib.Cryptography.Proofs.Wots
public import EthLib.Cryptography.Sphincs.Ots
public import EthLib.Cryptography.Proofs.HashSig

/-!
# Proofs: WOTS+C one-time signatures

Correctness of the one-time signature.

Each hash call of a one-time key is one tweakable hash, and a chain unfolds one step at a time.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs

open EthLib.Cryptography.Sphincs.Constants

-- Each theorem holds for every hash function `f`, run in the identity monad.
--
-- Keccak-256 is one such function, so the theorems cover the specification as it runs.
--
-- A variable `f` also keeps every proof from unfolding the hash on a concrete input.
variable {f : ByteArray → Vector UInt8 32} {pkSeed : PkSeed} {key : OtsKey} {i : Fin V}
  {start : Nat} {value : Digest}

/-! ## Chains -/

/-- Walking no steps leaves the value alone. -/
@[simp] theorem chain_zero (h : start + 0 < CHAIN_LENGTH) :
    (chain (pureHash f) pkSeed key i start 0 h value).run = value := rfl

/-- A walk of `s + 1` steps is a walk of `s` steps, then the step from position `start + s`. -/
theorem chain_succ {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32)) {s : Nat}
    (h : start + (s + 1) < CHAIN_LENGTH) :
    chain H pkSeed key i start (s + 1) h value = (do
      let previous ← chain H pkSeed key i start s (by omega) value
      chainStep H pkSeed key i ⟨start + s, by simp only [CHAIN_LENGTH] at *; omega⟩ previous) :=
  rfl

/-- With a pure hash, a walk of `s + 1` steps is the step from `start`, then a walk of `s` steps. -/
theorem chain_succ_run {s : Nat} (h : start + (s + 1) < CHAIN_LENGTH) :
    (chain (pureHash f) pkSeed key i start (s + 1) h value).run
      = (chain (pureHash f) pkSeed key i (start + 1) s (by omega)
          (chainStep (pureHash f) pkSeed key i
            ⟨start, by simp only [CHAIN_LENGTH] at *; omega⟩ value).run).run :=
  Wots.chain_succ_run _ start s _ value

/-! ## Each call is one tweakable hash

Each hash call of a one-time key is `Th(PK.seed, ADRS, M)` at its address, with its payload. -/

section Calls

variable {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32))

/-- A step of chain `i` from position `mu` hashes the value at `ADRS_chain(K, i, mu)`. -/
theorem chainStep_eq_th (pkSeed : PkSeed) (key : OtsKey) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    chainStep H pkSeed key i mu value = th H pkSeed (adrsChain key i mu) (packBytes value) :=
  rfl

/-- A key's leaf hashes the 64 chain ends, in chain order, at `ADRS_pk(K)`. -/
theorem otsLeafHash_eq_th (pkSeed : PkSeed) (key : OtsKey) (ends : Vector Digest V) :
    otsLeafHash H pkSeed key ends = th H pkSeed (adrsPk key) (packDigests ends) :=
  rfl

/-- The encoding hashes the message, then the counter on four big-endian bytes, at `ADRS_enc(K)`.

The result is the codeword the digest names, or nothing when its digits do not sum to 128. -/
theorem encode_eq_th (pkSeed : PkSeed) (key : OtsKey) (msg : Digest) (counter : UInt32) :
    encode H pkSeed key msg counter
      = codeword? <$> th H pkSeed (adrsEnc key)
          (packBytes msg ++ packBytes (toByte COUNTER_LEN counter.toNat)) :=
  rfl

end Calls

/-- With a pure hash, the encoding is the codeword of one tweakable hash. -/
theorem encode_run (msg : Digest) (counter : UInt32) :
    (encode (pureHash f) pkSeed key msg counter).run
      = codeword? (th (pureHash f) pkSeed (adrsEnc key)
          (packBytes msg ++ packBytes (toByte COUNTER_LEN counter.toNat))).run := by
  rw [encode, Id.run_map]

/-! ## The signer as a value -/

/-- What the one-time signer computes: the counter search, with each chain walked to its digit.

`rw` unfolds the signer, not `simp`.

`simp` rewrites with `rfl` lemmas, and checking those makes Lean unfold the counter search.

That search runs up to `2^32` trials. -/
theorem otsSign_run {prf : Prf Id} {msg : Digest} :
    (otsSign (pureHash f) pkSeed prf key msg).run =
      ((Internal.findCounter (pureHash f) pkSeed key msg 0 MAX_COUNTER_TRIALS).run).map
        fun found => (found.1, Vector.ofFn fun i => (chain (pureHash f) pkSeed key i 0
          (found.2[i]).val (by have := (found.2[i]).isLt; omega)
          (chainStarts prf key).run[i]).run) := by
  rw [otsSign, Id.run_bind]
  cases (Internal.findCounter (pureHash f) pkSeed key msg 0 MAX_COUNTER_TRIALS).run with
  | none => rfl
  | some found =>
    obtain ⟨counter, x⟩ := found
    -- The signer reveals the chains in order, which is the vector of the walked chains.
    rw [Option.map_some, ← HashSig.ofFnInOrder_run]
    rfl

/-! ## The counter search -/

/-- A one-time signature carries the least admissible counter below `2^32`.

Its encoding is a codeword, and the encoding of every smaller counter is not. -/
theorem otsSign_counter {prf : Prf Id} {msg : Digest} {counter : UInt32}
    {y : Vector Digest V}
    (h : (otsSign (pureHash f) pkSeed prf key msg).run = some (counter, y)) :
    (∃ x, (encode (pureHash f) pkSeed key msg counter).run = some x) ∧
      ∀ k < counter.toNat, (encode (pureHash f) pkSeed key msg (UInt32.ofNat k)).run = none := by
  rw [otsSign_run, Option.map_eq_some_iff] at h
  obtain ⟨⟨counter', x⟩, hfind, hxy⟩ := h
  dsimp only at hxy
  obtain ⟨rfl, -⟩ := Prod.mk.inj hxy
  rw [Internal.findCounter] at hfind
  obtain ⟨k, -, hk, rfl, hcw, hmin⟩ := Wots.findFirst_spec hfind
  -- The counter is `k < 2^32`, so it reads back as `k`.
  have hk' : (UInt32.ofNat k).toNat = k := by
    simp only [MAX_COUNTER_TRIALS] at hk
    exact UInt32.toNat_ofNat_of_lt' (by omega)
  exact ⟨⟨x, hcw⟩, fun k' hk'' => hmin k' (Nat.zero_le _) (by omega)⟩

/-! ## An honest signature leads to the key's leaf -/

/-- A one-time signature from a source of secrets recovers the leaf those secrets give the key.

The verifier walks each revealed value from position `x_i` to 3.

The signer walked it from 0 to `x_i`, so together they walk the whole chain. -/
theorem otsLeaf_otsSign {prf : Prf Id} {msg : Digest} {counter : UInt32}
    {y : Vector Digest V}
    (h : (otsSign (pureHash f) pkSeed prf key msg).run = some (counter, y)) :
    (otsLeaf (pureHash f) pkSeed key msg counter y).run
      = some (otsPublicLeaf (pureHash f) pkSeed prf key).run := by
  -- Name the search result: a counter and its codeword.
  rw [otsSign_run, Option.map_eq_some_iff] at h
  obtain ⟨⟨counter', x⟩, hfind, hxy⟩ := h
  dsimp only at hxy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  rw [Internal.findCounter] at hfind
  obtain ⟨-, -, -, -, hcw, -⟩ := Wots.findFirst_spec hfind
  -- The verifier recomputes the same codeword.
  simp only [otsLeaf, otsPublicLeaf, Id.run_bind, Id.run_pure, hcw, HashSig.ofFnInOrder_run]
  refine congrArg (fun ends => some (otsLeafHash (pureHash f) pkSeed key ends).run)
    (Vector.ext fun j hj => ?_)
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  -- Signer's steps plus verifier's steps make the whole chain.
  have hx := (x[j]'hj).isLt
  have hsplit := Wots.chain_add (m := Id) (step := chainStep (pureHash f) pkSeed key ⟨j, hj⟩)
    (start := 0) (s₁ := (x[j]'hj : Nat)) (s₂ := CHAIN_LENGTH - 1 - (x[j]'hj : Nat))
    (value := (chainStarts prf key).run[j]'hj) (Nat.zero_add _).symm
    (by simp only [CHAIN_LENGTH] at *; omega) (by simp only [CHAIN_LENGTH] at *; omega)
  -- Steps revealed plus steps walked is the whole chain.
  exact hsplit.trans (Wots.chain_steps_congr (by simp only [CHAIN_LENGTH] at *; omega) _ _)

end EthLib.Cryptography.Sphincs
