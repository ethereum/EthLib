module

public import EthLib.Cryptography.Proofs.HashSignatures

/-!
# leanSPHINCS: the Keccak-f[1600] permutations of a verification

Verification of leanSPHINCS calls Keccak-f[1600] at most 515 times, on every input.

It calls it exactly 515 times when it accepts.

The count follows [§ Serialization and cost][doc] of leanSPHINCS.

An input of `r` bytes costs `⌊r / 136⌋ + 1` permutations, and every hash input has a fixed length.

The sum is `2 + 264 + 4 + 3 + 216 + 26 = 515`:

- the two calls of the message digest;
- the 24 FORS trees, a leaf and 10 nodes each;
- the 432 bytes that hash the 24 FORS roots;
- one encoding per layer;
- per layer, 64 chain steps and the 1072 bytes of the leaf;
- the 26 nodes of the three paths.

A layer whose counter does not encode its message ends verification early, with fewer calls.

The verifier of the definition runs over any permutation in any monad.

So the count runs it over a monad that counts the calls of the permutation.

[doc]: https://github.com/leanEthereum/leanVM/blob/7784c66c30b7dd8e06423058190a7cb4f73511ef/doc/lean_sphincs/main.tex#L284-L306
-/

@[expose] public section

namespace EthLib.Cryptography.HashSignatures.Sphincs

open LeanVM.Semantics (KeccakState keccakF1600)

/-- A value with the number of permutations that computing it called. -/
structure Counted (α : Type) where
  /-- The number of permutations called. -/
  count : Nat
  /-- The value. -/
  value : α

/-- A bind adds the counts of its two steps. -/
instance : Monad Counted where
  pure a := ⟨0, a⟩
  bind x f := ⟨x.count + (f x.value).count, (f x.value).value⟩

/-- Keccak-f[1600], counted as one permutation. -/
def countedPermutation (state : KeccakState) : Counted KeccakState :=
  ⟨1, keccakF1600 state⟩

/-- The most permutations that a verification calls: 515. -/
def VERIFY_PERMUTATIONS : Nat := 515

/-- The permutations that the verification of a signature of a message under a key calls. -/
def verifyPermutations (publicKey : PublicKey) (message : Message) (signature : Signature) :
    Nat :=
  (_root_.Sphincs.Verification.verify countedPermutation publicKey message signature).count

section Helpers

open LeanVM.Protocol.KeccakHash HashSig HashSig.OverPermutation _root_.Sphincs
  _root_.Sphincs.Verification

variable {α β : Type}

/-- A pure value calls no permutation. -/
theorem Counted.count_pure (a : α) : (pure a : Counted α).count = 0 := rfl

/-- A pure value is its value. -/
theorem Counted.value_pure (a : α) : (pure a : Counted α).value = a := rfl

/-- A bind adds the counts of its steps. -/
theorem Counted.count_bind (x : Counted α) (f : α → Counted β) :
    (x >>= f).count = x.count + (f x.value).count := by
  cases x
  rfl

/-- A bind takes the value of its second step. -/
theorem Counted.value_bind (x : Counted α) (f : α → Counted β) :
    (x >>= f).value = (f x.value).value := by
  cases x
  rfl

/-- A map keeps the count. -/
theorem Counted.count_map (f : α → β) (x : Counted α) : (f <$> x).count = x.count := by
  cases x
  rfl

/-- A map applies the function to the value. -/
theorem Counted.value_map (f : α → β) (x : Counted α) : (f <$> x).value = f x.value := by
  cases x
  rfl

/-- Absorbing one block calls one permutation. -/
theorem count_absorbBlockWith (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (state : KeccakState) (block : List UInt8) :
    (absorbBlockWith π state block).count = 1 := hπ _

/-- Absorbing over a counted permutation gives the absorption over its values. -/
theorem value_absorbWith (π : KeccakState → Counted KeccakState) (n : Nat) (state : KeccakState)
    (data : List UInt8) :
    (absorbWith π n state data).value =
      absorbWith (m := Id) (fun s => (π s).value) n state data := by
  induction n generalizing state data with
  | zero => rfl
  | succ n ih => simp only [absorbWith, Counted.value_bind, ih]; rfl

/-- Absorbing `n` whole blocks then the padded one calls `n + 1` permutations. -/
theorem count_absorbWith (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (n : Nat) (state : KeccakState) (data : List UInt8) :
    (absorbWith π n state data).count = n + 1 := by
  induction n generalizing state data with
  | zero => exact hπ _
  | succ n ih =>
    simp only [absorbWith, Counted.count_bind, ih, count_absorbBlockWith π hπ]
    omega

/-- Keccak-256 over a counted permutation gives the hash over its values. -/
theorem value_keccak256With (π : KeccakState → Counted KeccakState) (data : List UInt8) :
    (keccak256With π data).value = keccak256With (m := Id) (fun s => (π s).value) data := by
  simp only [keccak256With, Counted.value_bind, Counted.value_pure, value_absorbWith]; rfl

/-- Keccak-256 of `r` bytes calls `⌊r / 136⌋ + 1` permutations. -/
theorem count_keccak256With (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (data : List UInt8) :
    (keccak256With π data).count = data.length / rate + 1 := by
  simp only [keccak256With, Counted.count_bind, Counted.count_pure, count_absorbWith π hπ]

/-- The hash over a counted permutation gives the hash over its values. -/
theorem value_keccakHash (π : KeccakState → Counted KeccakState) (input : HashInput) :
    (keccakHash π input).value = keccakHash (m := Id) (fun s => (π s).value) input := by
  simp only [keccakHash, Counted.value_map, value_keccak256With]; rfl

/-- The hash of `r` bytes calls `⌊r / 136⌋ + 1` permutations. -/
theorem count_keccakHash (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (input : HashInput) :
    (keccakHash π input).count = input.length / rate + 1 := by
  simp only [keccakHash, Counted.count_map, count_keccak256With π hπ]

/-- Sequencing counted computations gives the sequence of their values. -/
theorem value_sequenceFin {n : Nat} (computation : Fin n → Counted α) :
    (sequenceFin computation).value = sequenceFin (m := Id) fun i => (computation i).value := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sequenceFin, Counted.value_bind, Counted.value_pure, ih]; rfl

/-- Sequencing counted computations adds their counts. -/
theorem count_sequenceFin {n : Nat} (computation : Fin n → Counted α) :
    (sequenceFin computation).count = ∑ i, (computation i).count := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sequenceFin, Counted.count_bind, Counted.count_pure, ih, Fin.sum_univ_succ,
      Nat.add_zero]

/-- A walk over counted steps gives the walk over their values. -/
theorem value_walkChain {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → Counted Digest) (start steps : Nat) (value : Digest) :
    (walkChain step start steps value).value =
      walkChain (m := Id) (fun t v => (step t v).value) start steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [walkChain, Counted.value_bind, ih]
    split <;> rfl

/-- A walk inside the chain, of steps of one permutation each, calls one per step. -/
theorem count_walkChain {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → Counted Digest)
    (hstep : ∀ t v, (step t v).count = 1) (start steps : Nat) (value : Digest)
    (hsteps : start + steps ≤ stepFunctionCount) :
    (walkChain step start steps value).count = steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have inside : start + steps < stepFunctionCount := by omega
    simp only [walkChain, Counted.count_bind, ih (by omega), inside, ↓reduceDIte, hstep]

/-- A path folded over counted nodes gives the fold over their values. -/
theorem value_foldPath (node : Nat → Nat → HashInput → Counted Digest) (leafIndex : Nat)
    (siblingAtLevel : Nat → Digest) (levels : Nat) (value : Digest) :
    (foldPath node leafIndex siblingAtLevel levels value).value =
      foldPath (m := Id) (fun l i p => (node l i p).value) leafIndex siblingAtLevel levels
        value := by
  induction levels with
  | zero => rfl
  | succ levels ih => simp only [foldPath, Counted.value_bind, ih]; rfl

/-- A path of nodes of one permutation each calls one per level. -/
theorem count_foldPath (node : Nat → Nat → HashInput → Counted Digest)
    (hnode : ∀ l i left right, (node l i (nodePayload left right)).count = 1) (leafIndex : Nat)
    (siblingAtLevel : Nat → Digest) (levels : Nat) (value : Digest) :
    (foldPath node leafIndex siblingAtLevel levels value).count = levels := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
    simp only [foldPath, Counted.count_bind, ih]
    split <;> rw [hnode]

/-- The little-endian bytes of an `8 n`-bit vector are `n` bytes. -/
theorem length_littleEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (littleEndianBytes n value).length = n := by
  simp [littleEndianBytes]

/-- A digest has 16 little-endian bytes. -/
theorem length_littleEndianBytes_digest (digest : Digest) :
    (littleEndianBytes 16 digest).length = 16 :=
  length_littleEndianBytes 16 digest

/-- The big-endian bytes of an `8 n`-bit vector are `n` bytes. -/
theorem length_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (bigEndianBytes n value).length = n := by
  simp [bigEndianBytes]

/-- A counter has 4 big-endian bytes. -/
theorem length_bigEndianBytes_counter (counter : EncodingCounter) :
    (bigEndianBytes 4 counter).length = 4 :=
  length_bigEndianBytes 4 counter

/-- The payload of `n` digests has `16 n` bytes. -/
theorem length_digestsPayload {n : Nat} (digests : Fin n → Digest) :
    (digestsPayload digests).length = 16 * n := by
  have flat : digestsPayload digests =
      (List.ofFn fun i => littleEndianBytes 16 (digests i)).flatten :=
    congrArg List.flatten List.map_ofFn
  rw [flat, List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, length_littleEndianBytes_digest, List.ofFn_const,
    List.sum_replicate_nat, Nat.mul_comm]

/-- An address is 32 bytes. -/
theorem length_address_toBytes (address : Address) : address.toBytes.length = 32 := by
  simp [Address.toBytes, length_bigEndianBytes]

/-- An addressed hash over a counted permutation gives the hash over its values. -/
theorem value_addressedHash (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (address : Address) (payload : HashInput) :
    (addressedHash π publicSeed address payload).value =
      addressedHash (m := Id) (fun s => (π s).value) publicSeed address payload := by
  simp only [addressedHash, Counted.value_bind, Counted.value_pure, value_keccakHash]; rfl

/-- An addressed hash of a payload of `p` bytes calls `⌊(48 + p) / 136⌋ + 1` permutations. -/
theorem count_addressedHash (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (address : Address)
    (payload : HashInput) :
    (addressedHash π publicSeed address payload).count =
      (48 + payload.length) / 136 + 1 := by
  simp [addressedHash, Counted.count_bind, Counted.count_pure, count_keccakHash π hπ,
    addressedHashInput, hasherInput, rate, length_littleEndianBytes, length_address_toBytes]
  omega

/-- An encoding over a counted permutation gives the encoding over its values. -/
theorem value_encode (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (message : Digest)
    (counter : EncodingCounter) :
    (encode π publicSeed layer tree leaf message counter).value =
      encode (m := Id) (fun s => (π s).value) publicSeed layer tree leaf message counter := by
  simp only [encode, tweakableHash, Counted.value_bind, Counted.value_pure, value_addressedHash]
  rfl

/-- A chain over a counted permutation gives the chain over its values. -/
theorem value_recoverChain (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) :
    (recoverChain π publicSeed layer tree leaf chainIndex digit value).value =
      recoverChain (m := Id) (fun s => (π s).value) publicSeed layer tree leaf chainIndex digit
        value := by
  simp only [recoverChain, chainWalk, tweakableHash, value_walkChain, value_addressedHash]

/-- A one-time leaf over a counted permutation gives the leaf over its values. -/
theorem value_otsLeaf (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (message : Digest)
    (counter : EncodingCounter) (values : ChainIndex → Digest) :
    (otsLeaf π publicSeed layer tree leaf message counter values).value =
      Id.run (otsLeaf (m := Id) (fun s => (π s).value) publicSeed layer tree leaf message counter
        values) := by
  simp only [otsLeaf, Counted.value_bind, Id.run_bind, value_encode]
  cases encode (m := Id) (fun s => (π s).value) publicSeed layer tree leaf message counter with
  | none => rfl
  | some e =>
    simp only [Counted.value_bind, Counted.value_pure, value_sequenceFin, value_recoverChain,
      leafHash, tweakableHash, value_addressedHash]
    rfl

/-- A tree fold over a counted permutation gives the fold over its values. -/
theorem value_treeFold (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (path : Nat → Digest)
    (levels : Nat) (value : Digest) :
    (treeFold π publicSeed layer tree leaf path levels value).value =
      treeFold (m := Id) (fun s => (π s).value) publicSeed layer tree leaf path levels value := by
  simp only [treeFold, tweakableHash, value_foldPath, value_addressedHash]

/-- FORS over a counted permutation gives FORS over its values. -/
theorem value_forsRecover (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (index : Index) (leaves : ForsTreeIndex → ForsLeafIndex)
    (opening : ForsTreeIndex → ForsTreeOpening) :
    (forsRecover π publicSeed index leaves opening).value =
      forsRecover (m := Id) (fun s => (π s).value) publicSeed index leaves opening := by
  simp only [forsRecover, forsTreeRecover, forsLeafHash, forsPublicKey, tweakableHash,
    Counted.value_bind, value_sequenceFin, value_foldPath, value_addressedHash]
  rfl

/-- The message digest over a counted permutation gives the digest over its values. -/
theorem value_messageDigest (π : KeccakState → Counted KeccakState) (publicKey : PublicKeyFields)
    (randomizer : Randomizer) (message : Message) :
    (messageDigest π publicKey randomizer message).value =
      messageDigest (m := Id) (fun s => (π s).value) publicKey randomizer message := by
  simp only [messageDigest, messageDigestCall, Counted.value_bind, Counted.value_pure,
    value_sequenceFin, value_keccakHash]
  rfl

/-- The walk up the layers over a counted permutation gives the walk over its values. -/
theorem value_verifyLayers (π : KeccakState → Counted KeccakState) (publicSeed : PublicParameter)
    (index : Index) (signature : SignatureFields) (layersLeft : Nat) (message : Digest) :
    (verifyLayers π publicSeed index signature layersLeft message).value =
      Id.run (verifyLayers (m := Id) (fun s => (π s).value) publicSeed index signature layersLeft
        message) := by
  induction layersLeft generalizing message with
  | zero => rfl
  | succ layersLeft ih =>
    by_cases hlayer : layersLeft < layerCount
    · simp only [verifyLayers, hlayer, ↓reduceDIte, Counted.value_bind, Id.run_bind,
        value_otsLeaf]
      cases otsLeaf (m := Id) (fun s => (π s).value) publicSeed
          ⟨layerCount - 1 - layersLeft, by omega⟩
          (treeOfIndex ⟨layerCount - 1 - layersLeft, by omega⟩ index)
          (leafOfIndex ⟨layerCount - 1 - layersLeft, by omega⟩ index) message
          (signature.layers ⟨layerCount - 1 - layersLeft, by omega⟩).counter
          (signature.layers ⟨layerCount - 1 - layersLeft, by omega⟩).chainValues with
      | none => rfl
      | some v =>
        rw [show Id.run (some v) = some v from rfl]
        simp only [Counted.value_bind, Id.run_bind, value_treeFold]
        split_ifs
        · rfl
        · exact ih _
    · simp only [verifyLayers, hlayer, ↓reduceDIte]
      rfl

/-- The verification over a counted permutation gives the verification over its values. -/
theorem value_verifyFields (π : KeccakState → Counted KeccakState) (publicKey : PublicKeyFields)
    (message : Message) (signature : SignatureFields) :
    (verifyFields π publicKey message signature).value =
      Id.run (verifyFields (m := Id) (fun s => (π s).value) publicKey message signature) := by
  simp only [verifyFields, Counted.value_bind, Id.run_bind,
    value_messageDigest, value_forsRecover, value_verifyLayers]
  simp only [Id.run]
  cases verifyLayers (m := Id) (fun s => (π s).value) publicKey.publicSeed
      (digestIndex (messageDigest (m := Id) (fun s => (π s).value) publicKey signature.randomizer
        message))
      signature layerCount
      (forsRecover (m := Id) (fun s => (π s).value) publicKey.publicSeed
        (digestIndex (messageDigest (m := Id) (fun s => (π s).value) publicKey
          signature.randomizer message))
        (digestForsLeaves (messageDigest (m := Id) (fun s => (π s).value) publicKey
          signature.randomizer message))
        signature.forsOpening) <;> rfl

/-- The verification over a counted permutation gives the verification over its values. -/
theorem value_verify (π : KeccakState → Counted KeccakState) (publicKey : PublicKey)
    (message : Message) (signature : Signature) :
    (_root_.Sphincs.Verification.verify π publicKey message signature).value =
      Id.run (_root_.Sphincs.Verification.verify (m := Id) (fun s => (π s).value) publicKey
        message signature) :=
  value_verifyFields π publicKey.fields message signature.fields

/-- An addressed hash of one digest calls one permutation. -/
theorem count_addressedHash_digest (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (address : Address)
    (value : Digest) :
    (addressedHash π publicSeed address (littleEndianBytes 16 value)).count = 1 := by
  rw [count_addressedHash π hπ, length_littleEndianBytes_digest]

/-- An addressed hash of a node calls one permutation. -/
theorem count_addressedHash_nodePayload (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (address : Address)
    (left right : Digest) :
    (addressedHash π publicSeed address (nodePayload left right)).count = 1 := by
  rw [count_addressedHash π hπ, nodePayload, List.length_append, length_littleEndianBytes_digest,
    length_littleEndianBytes_digest]

/-- A chain walks its `3 - x` remaining steps, one permutation each. -/
theorem count_recoverChain (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (layer : Layer)
    (tree : TreeIndex)
    (leaf : TreeLeafIndex) (chainIndex : ChainIndex) (digit : WinternitzDigit) (value : Digest) :
    (recoverChain π publicSeed layer tree leaf chainIndex digit value).count =
      chainLength - 1 - digit.val := by
  unfold recoverChain chainWalk
  rw [count_walkChain]
  · intro t v
    exact count_addressedHash_digest π hπ _ _ _
  · have := digit.isLt
    omega

/-- A decoded encoding has the target digit sum. -/
theorem digitSum_of_decodeDigest {digest : Digest} {encoding : Encoding}
    (h : TargetSum.decodeDigest digest = some encoding) : digitSum encoding = targetSum := by
  unfold TargetSum.decodeDigest at h
  split_ifs at h with valid
  cases h
  exact valid

/-- The chains of an encoding of the target sum walk 64 steps in all. -/
theorem sum_remainingSteps (encoding : Encoding) (h : digitSum encoding = targetSum) :
    ∑ i, (chainLength - 1 - (encoding i).val) = 64 := by
  have key : ∑ i, (chainLength - 1 - (encoding i).val) + ∑ i, (encoding i).val =
      ∑ _i : ChainIndex, (chainLength - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (encoding i).isLt
    omega
  unfold digitSum at h
  rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at key
  have total : chainCount * (chainLength - 1) = 192 := rfl
  have target : targetSum = 128 := rfl
  omega

/-- An encoding calls one permutation. -/
theorem count_encode (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (layer : Layer)
    (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter) :
    (encode π publicSeed layer tree leaf message counter).count = 1 := by
  simp only [encode, tweakableHash, Counted.count_bind, Counted.count_pure,
    count_addressedHash π hπ,
    List.length_append, length_littleEndianBytes_digest, length_bigEndianBytes_counter]

/-- A one-time leaf hashes 1072 bytes: eight permutations. -/
theorem count_leafHash (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (layer : Layer)
    (tree : TreeIndex)
    (leaf : TreeLeafIndex) (endpoints : ChainIndex → Digest) :
    (leafHash π publicSeed layer tree leaf endpoints).count = 8 := by
  rw [leafHash, count_addressedHash π hπ, length_digestsPayload]
  rfl

/-- A one-time leaf calls at most 73 permutations, and exactly 73 when it decodes. -/
theorem count_otsLeaf (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (layer : Layer)
    (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter)
    (values : ChainIndex → Digest) :
    (otsLeaf π publicSeed layer tree leaf message counter values).count ≤ 73 ∧
      ((otsLeaf π publicSeed layer tree leaf message counter values).value.isSome →
        (otsLeaf π publicSeed layer tree leaf message counter values).count =
          73) := by
  have decoded : ∀ e, (encode π publicSeed layer tree leaf message counter).value
      = some e → digitSum e = targetSum := by
    intro e h
    simp only [encode, Counted.value_bind, Counted.value_pure] at h
    exact digitSum_of_decodeDigest h
  simp only [otsLeaf, Counted.count_bind, Counted.value_bind, count_encode π hπ]
  split
  · next e heq =>
    simp only [Counted.count_bind, Counted.count_pure, Counted.value_bind, Counted.value_pure,
      count_sequenceFin, count_recoverChain π hπ, count_leafHash π hπ,
      sum_remainingSteps e (decoded e heq)]
    simp
  · simp [Counted.count_pure, Counted.value_pure]

/-- A tree fold of `h` levels calls `h` permutations. -/
theorem count_treeFold (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (layer : Layer)
    (tree : TreeIndex)
    (leaf : TreeLeafIndex) (path : Nat → Digest) (levels : Nat) (value : Digest) :
    (treeFold π publicSeed layer tree leaf path levels value).count = levels := by
  unfold treeFold
  rw [count_foldPath]
  intro l i a b
  exact count_addressedHash_nodePayload π hπ _ _ _ _

/-- A FORS tree calls 11 permutations: its leaf and 10 nodes. -/
theorem count_forsTreeRecover (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (index : Index)
    (forsTree : ForsTreeIndex) (leaf : ForsLeafIndex) (opening : ForsTreeOpening) :
    (forsTreeRecover π publicSeed index forsTree leaf opening).count = 11 := by
  simp only [forsTreeRecover, forsLeafHash, tweakableHash, Counted.count_bind,
    count_addressedHash_digest π hπ]
  rw [count_foldPath]
  · rfl
  · intro l i a b
    exact count_addressedHash_nodePayload π hπ _ _ _ _

/-- FORS calls 268 permutations: 24 trees of 11, then 4 for the 432 bytes of the roots. -/
theorem count_forsRecover (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (index : Index)
    (leaves : ForsTreeIndex → ForsLeafIndex) (opening : ForsTreeIndex → ForsTreeOpening) :
    (forsRecover π publicSeed index leaves opening).count = 268 := by
  simp only [forsRecover, forsPublicKey, tweakableHash, Counted.count_bind, count_sequenceFin,
    count_forsTreeRecover π hπ, count_addressedHash π hπ, length_digestsPayload, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- The message digest calls two permutations, one per call. -/
theorem count_messageDigest (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicKey : PublicKeyFields) (randomizer : Randomizer)
    (message : Message) :
    (messageDigest π publicKey randomizer message).count = 2 := by
  simp only [messageDigest, messageDigestCall, Counted.count_bind, Counted.count_pure,
    count_sequenceFin, count_keccakHash π hπ, List.length_append, length_littleEndianBytes_digest,
    length_littleEndianBytes, length_bigEndianBytes, Vector.length_toList, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rfl

/-- A walk up the layers calls at most their cost, and exactly their cost when it ends. -/
theorem count_verifyLayers (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicSeed : PublicParameter) (index : Index)
    (signature : SignatureFields)
    (layersLeft : Nat) (hleft : layersLeft ≤ layerCount) (message : Digest) :
    (verifyLayers π publicSeed index signature layersLeft message).count ≤
        ∑ j ∈ Finset.range layersLeft, (73 + if j = 0 then 10 else 8) ∧
      ((verifyLayers π publicSeed index signature layersLeft message).value.isSome
        → (verifyLayers π publicSeed index signature layersLeft message).count =
          ∑ j ∈ Finset.range layersLeft, (73 + if j = 0 then 10 else 8)) := by
  induction layersLeft generalizing message with
  | zero => simp [verifyLayers, Counted.count_pure, Counted.value_pure]
  | succ j ih =>
    have hlayer : j < layerCount := by omega
    have rest := ih (by omega)
    rw [Finset.sum_range_succ]
    simp only [verifyLayers, hlayer, ↓reduceDIte, Counted.count_bind, Counted.value_bind]
    split
    · next v heq =>
      have ots := (count_otsLeaf π hπ _ _ _ _ _ _ _).2 (by rw [heq]; rfl)
      rw [ots]
      simp only [Counted.count_bind, Counted.value_bind, count_treeFold π hπ]
      have height : layerHeight ⟨layerCount - 1 - j, by omega⟩ = if j = 0 then 10 else 8 := by
        simp only [layerHeight, layerCount] at hlayer ⊢
        by_cases hj : j = 0
        · subst hj
          rfl
        · have h2 : 3 - 1 - j ≠ 2 := by omega
          simp [hj, h2]
      rw [height]
      by_cases hj : j = 0
      · subst hj
        simp [Counted.count_pure, Counted.value_pure]
      · simp only [hj, ↓reduceIte]
        have step : ∀ (c : Nat) (p : Prop),
            c ≤ ∑ x ∈ Finset.range j, (73 + if x = 0 then 10 else 8) ∧
              (p → c = ∑ x ∈ Finset.range j, (73 + if x = 0 then 10 else 8)) →
            73 + (8 + c) ≤ ∑ x ∈ Finset.range j, (73 + if x = 0 then 10 else 8) + (73 + 8) ∧
              (p → 73 + (8 + c) =
                ∑ x ∈ Finset.range j, (73 + if x = 0 then 10 else 8) + (73 + 8)) := by
          intro c p bound
          exact ⟨by omega, fun hp => by have := bound.2 hp; omega⟩
        refine step _ _ ?_
        apply rest
    · refine ⟨Nat.le_trans (Nat.add_le_add_right (count_otsLeaf π hπ _ _ _ _ _ _ _).1 _) ?_,
        fun hs => absurd hs (by simp [Counted.value_pure])⟩
      simp only [Counted.count_pure]
      split_ifs <;> omega

/-- The three layers cost 245 permutations. -/
theorem layers_cost : ∑ j ∈ Finset.range layerCount, (73 + if j = 0 then 10 else 8) = 245 := by
  simp [Finset.sum_range_succ, layerCount]

/-- A verification calls at most 515 permutations, and exactly 515 when it accepts. -/
theorem count_verifyFields (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    (verifyFields π publicKey message signature).count ≤
        515 ∧
      ((verifyFields π publicKey message signature).value =
          true →
        (verifyFields π publicKey message signature).count =
          515) := by
  simp only [verifyFields, Counted.count_bind, Counted.value_bind,
    count_messageDigest π hπ, count_forsRecover π hπ]
  generalize (messageDigest π publicKey signature.randomizer message).value =
    digest
  generalize (forsRecover π publicKey.publicSeed (digestIndex digest)
    (digestForsLeaves digest) signature.forsOpening).value = forsKey
  have layers := count_verifyLayers π hπ publicKey.publicSeed (digestIndex digest) signature
    layerCount le_rfl forsKey
  rw [layers_cost] at layers
  generalize verifyLayers π publicKey.publicSeed (digestIndex digest) signature
    layerCount forsKey = walk at layers ⊢
  obtain ⟨count, result⟩ := walk
  cases result with
  | none =>
    have bound : count ≤ 245 := layers.1
    simp only [Counted.count_pure, Counted.value_pure, Bool.false_eq_true, false_implies,
      and_true]
    omega
  | some root =>
    have exact : count = 245 := layers.2 rfl
    simp only [Counted.count_pure, Counted.value_pure]
    omega

/-- A verification calls at most 515 permutations, and exactly 515 when it accepts. -/
theorem count_verify (π : KeccakState → Counted KeccakState)
    (hπ : ∀ state, (π state).count = 1) (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    (_root_.Sphincs.Verification.verify π publicKey message signature).count ≤ 515 ∧
      ((_root_.Sphincs.Verification.verify π publicKey message signature).value = true →
        (_root_.Sphincs.Verification.verify π publicKey message signature).count = 515) :=
  count_verifyFields π hπ publicKey.fields message signature.fields

end Helpers

/-- The counted verification gives the verdict of the verification as deployed. -/
theorem value_verify_countedPermutation (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    (_root_.Sphincs.Verification.verify countedPermutation publicKey message signature).value =
      verify publicKey message signature :=
  value_verify countedPermutation publicKey message signature

/-- A verification calls at most 515 permutations, on every input. -/
theorem verifyPermutations_le (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    verifyPermutations publicKey message signature ≤ VERIFY_PERMUTATIONS :=
  (count_verify countedPermutation (fun _ => rfl) publicKey message signature).1

/-- A verification that accepts calls exactly 515 permutations. -/
theorem verifyPermutations_of_verify {publicKey : PublicKey} {message : Message}
    {signature : Signature} (h : verify publicKey message signature = true) :
    verifyPermutations publicKey message signature = VERIFY_PERMUTATIONS :=
  (count_verify countedPermutation (fun _ => rfl) publicKey message signature).2
    ((value_verify_countedPermutation _ _ _).trans h)

end EthLib.Cryptography.HashSignatures.Sphincs
