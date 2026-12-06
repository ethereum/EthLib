module

public import EthLib.Cryptography.Proofs.HashSignatures

/-!
# leanSPHINCS: the bytes of a public key and of a signature

A public key is 32 bytes: `PK.seed`, then `PK.root`.

A signature is 7740 bytes, laid out in [§ Serialization and cost][doc] of leanSPHINCS:

- the randomizer `R`, 16 bytes;
- the FORS opening tree by tree, each tree's secret, then its path from the leaf up;
- the layers from the bottom up, each in three parts:
  - its counter `BE_32(c_l)`;
  - its 64 chain values, in chain order;
  - its path, from the leaf up.

The scheme's package defines no byte codecs at its pinned commit, so this module defines them.

[doc]: https://github.com/leanEthereum/leanVM/blob/a40855fdad6122155d200b776e59119016c0d8a8/doc/lean_sphincs/main.tex#L284-L294
-/

@[expose] public section

namespace EthLib.Cryptography.HashSignatures

open HashSig

/-! ## Bytes and bit vectors -/

/-- The bit vector of `byteCount` bytes whose little-endian bytes are `bytes`.

Bytes past `byteCount` are dropped, and missing bytes read as zero. -/
def ofLittleEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  BitVec.ofNat (8 * byteCount) (bytes.foldr (fun byte acc => byte.toNat + 256 * acc) 0)

/-- The bit vector of `byteCount` bytes whose big-endian bytes are `bytes`. -/
def ofBigEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  ofLittleEndianBytes byteCount bytes.reverse

/-- The `n` digests of 16 bytes each that a payload lays out, digest `i` at byte `16 i`. -/
def digestsOfPayload (n : Nat) (bytes : List UInt8) : Fin n → Digest :=
  fun i => ofLittleEndianBytes 16 ((bytes.drop (16 * i.val)).take 16)

/-- The number whose little-endian bytes are `bytes`. -/
private def leNat (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte acc => byte.toNat + 256 * acc) 0

private theorem leNat_cons (byte : UInt8) (bytes : List UInt8) :
    leNat (byte :: bytes) = byte.toNat + 256 * leNat bytes := rfl

/-- The `n` low little-endian bytes of `x`. -/
private def digits (n x : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => UInt8.ofNat (x / 256 ^ i.val)

private theorem digits_succ (n x : Nat) :
    digits (n + 1) x = UInt8.ofNat x :: digits n (x / 256) := by
  simp only [digits, List.ofFn_succ, Fin.val_zero, Nat.pow_zero, Nat.div_one, Fin.val_succ,
    Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem leNat_digits (n x : Nat) : leNat (digits n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [leNat, digits, Nat.mod_one]
  | succ n ih =>
    rw [digits_succ, leNat_cons, ih, UInt8.toNat_ofNat', show 2 ^ 8 = 256 from rfl,
      show 256 ^ (n + 1) = 256 * 256 ^ n from Nat.pow_succ', Nat.mod_mul]

private theorem leNat_lt (bytes : List UInt8) : leNat bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [leNat]
  | cons byte bytes ih =>
    rw [leNat_cons, List.length_cons, Nat.pow_succ']
    have := byte.toNat_lt
    omega

private theorem digits_leNat (bytes : List UInt8) : digits bytes.length (leNat bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
    have hb := byte.toNat_lt
    have hdiv : (byte.toNat + 256 * leNat bytes) / 256 = leNat bytes := by omega
    rw [List.length_cons, digits_succ, leNat_cons, hdiv, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega

private theorem littleEndianBytes_eq_digits (n : Nat) (value : BitVec (8 * n)) :
    littleEndianBytes n value = digits n value.toNat := by
  unfold littleEndianBytes digits
  congr 1
  funext i
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofBitVec, UInt8.toNat_ofNat', BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The little-endian bytes of an `8 n`-bit vector are `n` bytes. -/
theorem length_littleEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (littleEndianBytes n value).length = n := by
  simp [littleEndianBytes]

/-- Decoding the little-endian bytes of a bit vector gives it back. -/
theorem ofLittleEndianBytes_littleEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    ofLittleEndianBytes n (littleEndianBytes n value) = value := by
  apply BitVec.eq_of_toNat_eq
  have hlt : value.toNat < 256 ^ n := by
    have := value.isLt
    rwa [Nat.pow_mul] at this
  change (BitVec.ofNat (8 * n) (leNat (littleEndianBytes n value))).toNat = value.toNat
  rw [BitVec.toNat_ofNat, littleEndianBytes_eq_digits, leNat_digits, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt value.isLt]

/-- Encoding the bit vector that `n` bytes decode to gives the bytes back. -/
theorem littleEndianBytes_ofLittleEndianBytes {n : Nat} {bytes : List UInt8}
    (h : bytes.length = n) : littleEndianBytes n (ofLittleEndianBytes n bytes) = bytes := by
  subst h
  have hlt : leNat bytes < 2 ^ (8 * bytes.length) := by
    rw [Nat.pow_mul]
    exact leNat_lt bytes
  change littleEndianBytes _ (BitVec.ofNat _ (leNat bytes)) = bytes
  rw [littleEndianBytes_eq_digits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, digits_leNat]

/-- A digest has 16 little-endian bytes. -/
theorem length_littleEndianBytes_digest (digest : Digest) :
    (littleEndianBytes 16 digest).length = 16 :=
  length_littleEndianBytes 16 digest

/-- Decoding the 16 bytes of a digest gives it back. -/
theorem ofLittleEndianBytes_littleEndianBytes_digest (digest : Digest) :
    ofLittleEndianBytes 16 (littleEndianBytes 16 digest) = digest :=
  ofLittleEndianBytes_littleEndianBytes 16 digest

/-- The big-endian bytes of a bit vector are its little-endian bytes reversed. -/
theorem bigEndianBytes_eq_reverse (n : Nat) (value : BitVec (8 * n)) :
    Sphincs.bigEndianBytes n value = (littleEndianBytes n value).reverse := by
  apply List.ext_getElem (by simp [Sphincs.bigEndianBytes, littleEndianBytes])
  intro i h₁ h₂
  simp only [Sphincs.bigEndianBytes, littleEndianBytes, List.getElem_ofFn,
    List.getElem_reverse, List.length_ofFn]

/-- The big-endian bytes of an `8 n`-bit vector are `n` bytes. -/
theorem length_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    (Sphincs.bigEndianBytes n value).length = n := by
  simp [Sphincs.bigEndianBytes]

/-- Decoding the big-endian bytes of a bit vector gives it back. -/
theorem ofBigEndianBytes_bigEndianBytes (n : Nat) (value : BitVec (8 * n)) :
    ofBigEndianBytes n (Sphincs.bigEndianBytes n value) = value := by
  rw [ofBigEndianBytes, bigEndianBytes_eq_reverse, List.reverse_reverse,
    ofLittleEndianBytes_littleEndianBytes]

/-- Encoding the bit vector that `n` bytes decode to, big endian, gives the bytes back. -/
theorem bigEndianBytes_ofBigEndianBytes {n : Nat} {bytes : List UInt8}
    (h : bytes.length = n) :
    Sphincs.bigEndianBytes n (ofBigEndianBytes n bytes) = bytes := by
  rw [ofBigEndianBytes, bigEndianBytes_eq_reverse,
    littleEndianBytes_ofLittleEndianBytes (by simpa using h), List.reverse_reverse]

/-! ## Chunks -/

/-- Chunk `i` of a concatenation of chunks of lengths `len j` is the chunk `i`. -/
theorem chunk_flatten_ofFn {α : Type} {n : Nat} (chunks : Fin n → List α)
    (len : Fin n → Nat) (h : ∀ i, (chunks i).length = len i) (i : Fin n) :
    ((List.ofFn chunks).flatten.drop ((List.ofFn len).take i.val).sum).take (len i) =
      chunks i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ (f := chunks), List.flatten_cons, List.ofFn_succ (f := len)]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, List.take_zero, List.sum_nil, List.drop_zero,
        List.take_append_of_le_length (h 0).ge, List.take_of_length_le (h 0).le]
    | succ j =>
      rw [Fin.val_succ, List.take_succ_cons, List.sum_cons, ← h 0, ← List.drop_drop,
        List.drop_left' rfl]
      exact ih (fun j => chunks j.succ) (fun j => len j.succ) (fun j => h j.succ) j

/-- Bytes cut into chunks of lengths `len i` concatenate back to the bytes. -/
theorem flatten_ofFn_chunk {α : Type} {n : Nat} (len : Fin n → Nat) (bytes : List α)
    (h : bytes.length = (List.ofFn len).sum) :
    (List.ofFn fun i : Fin n =>
      (bytes.drop ((List.ofFn len).take i.val).sum).take (len i)).flatten = bytes := by
  induction n generalizing bytes with
  | zero => simpa using h
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    rw [List.ofFn_succ (f := len), List.sum_cons] at h
    have hrest := ih (fun j => len j.succ) (bytes.drop (len 0)) (by simp [h])
    simp only [List.ofFn_succ (f := len), Fin.val_zero, Fin.val_succ, List.take_zero,
      List.sum_nil, List.drop_zero, List.take_succ_cons, List.sum_cons, ← List.drop_drop]
    rw [hrest, List.take_append_drop]

private theorem sum_take_const (c n i : Nat) (hi : i ≤ n) :
    ((List.ofFn fun _ : Fin n => c).take i).sum = c * i := by
  rw [List.ofFn_const, List.take_replicate, List.sum_replicate_nat, Nat.min_eq_left hi,
    Nat.mul_comm]

private theorem sum_const (c n : Nat) : (List.ofFn fun _ : Fin n => c).sum = c * n := by
  rw [List.ofFn_const, List.sum_replicate_nat, Nat.mul_comm]

/-- A concatenation of chunks of lengths `len i` has their sum as its length. -/
theorem length_flatten_ofFn {α : Type} {n : Nat} (chunks : Fin n → List α)
    (len : Fin n → Nat) (h : ∀ i, (chunks i).length = len i) :
    (List.ofFn chunks).flatten.length = (List.ofFn len).sum := by
  rw [List.length_flatten, List.map_ofFn]
  exact congrArg List.sum (congrArg List.ofFn (funext h))

/-- A concatenation of `n` chunks of `c` elements has `c n` elements. -/
theorem length_flatten_ofFn_const {α : Type} {n c : Nat} (chunks : Fin n → List α)
    (h : ∀ i, (chunks i).length = c) : (List.ofFn chunks).flatten.length = c * n := by
  rw [length_flatten_ofFn chunks (fun _ => c) h, sum_const]

/-- Chunk `i` of a concatenation of chunks of `c` elements each is the chunk `i`. -/
theorem chunk_flatten_ofFn_const {α : Type} {n c : Nat} (chunks : Fin n → List α)
    (h : ∀ i, (chunks i).length = c) (i : Fin n) :
    ((List.ofFn chunks).flatten.drop (c * i.val)).take c = chunks i := by
  have := chunk_flatten_ofFn chunks (fun _ => c) h i
  rwa [sum_take_const c n i.val i.isLt.le] at this

/-- `c n` elements cut into `n` chunks of `c` concatenate back to them. -/
theorem flatten_ofFn_chunk_const {α : Type} {n : Nat} (c : Nat) (bytes : List α)
    (h : bytes.length = c * n) :
    (List.ofFn fun i : Fin n => (bytes.drop (c * i.val)).take c).flatten = bytes := by
  have := flatten_ofFn_chunk (fun _ : Fin n => c) bytes (by rw [h, sum_const])
  simpa only [sum_take_const c n _ (Fin.isLt _).le] using this

private theorem digestsPayload_eq_flatten {n : Nat} (digests : Fin n → Digest) :
    digestsPayload digests = (List.ofFn fun i => littleEndianBytes 16 (digests i)).flatten := by
  exact congrArg List.flatten List.map_ofFn

/-- The payload of `n` digests has `16 n` bytes. -/
theorem length_digestsPayload {n : Nat} (digests : Fin n → Digest) :
    (digestsPayload digests).length = 16 * n := by
  rw [digestsPayload_eq_flatten, List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def]
  exact sum_const 16 n

/-- Decoding the payload of `n` digests gives the digests back. -/
theorem digestsOfPayload_digestsPayload {n : Nat} (digests : Fin n → Digest) :
    digestsOfPayload n (digestsPayload digests) = digests := by
  funext i
  have h := chunk_flatten_ofFn_const (c := 16) (fun i => littleEndianBytes 16 (digests i))
    (fun _ => length_littleEndianBytes _ _) i
  rw [digestsOfPayload, digestsPayload_eq_flatten, h]
  exact ofLittleEndianBytes_littleEndianBytes 16 _

/-- Encoding the `n` digests that `16 n` bytes decode to gives the bytes back. -/
theorem digestsPayload_digestsOfPayload {n : Nat} {bytes : List UInt8}
    (h : bytes.length = 16 * n) : digestsPayload (digestsOfPayload n bytes) = bytes := by
  rw [digestsPayload_eq_flatten]
  conv => rhs; rw [← flatten_ofFn_chunk_const (n := n) 16 bytes h]
  congr 2
  funext i
  apply littleEndianBytes_ofLittleEndianBytes
  have hi := i.isLt
  simp only [List.length_take, List.length_drop, h]
  omega

end EthLib.Cryptography.HashSignatures

namespace EthLib.Cryptography.HashSignatures.Sphincs

open HashSig
open _root_.Sphincs (ForsTreeOpening LayerSignature Layer ForsTreeIndex EncodingCounter
  chainCount forsTreeHeight forsTreeCount layerHeight bigEndianBytes)

/-! ## The layout -/

/-- The bytes of a public key: `PK.seed`, then `PK.root`. -/
def PUBLIC_KEY_BYTES : Nat := 32

/-- The bytes of one FORS tree's opening: its secret and its 10 path nodes, `176`. -/
def forsTreeOpeningByteCount : Nat := 16 * (1 + forsTreeHeight)

/-- The bytes of layer `l`'s signature: its counter, chain values and path, `4 + 16 (64 + h_l)`. -/
def layerSignatureByteCount (layer : Layer) : Nat := 4 + 16 * (chainCount + layerHeight layer)

/-- Where layer `l`'s signature starts among the layers' bytes: after the layers below it. -/
def layerSignatureOffset (layer : Layer) : Nat :=
  ((List.ofFn layerSignatureByteCount).take layer.val).sum

/-- The bytes of the FORS opening: 24 trees of 176 bytes, `4224`. -/
def forsOpeningByteCount : Nat := forsTreeCount * forsTreeOpeningByteCount

/-- The bytes of a signature: `R`, the FORS opening and the layers, `16 + 4224 + 3500`. -/
def SIGNATURE_BYTES : Nat :=
  16 + forsOpeningByteCount + (List.ofFn layerSignatureByteCount).sum

/-- A signature has 7740 bytes. -/
theorem SIGNATURE_BYTES_eq : SIGNATURE_BYTES = 7740 := by decide

/-- A counter has 4 big-endian bytes. -/
theorem length_bigEndianBytes_counter (counter : EncodingCounter) :
    (bigEndianBytes 4 counter).length = 4 :=
  length_bigEndianBytes 4 counter

/-- Decoding the 4 bytes of a counter gives it back. -/
theorem ofBigEndianBytes_bigEndianBytes_counter (counter : EncodingCounter) :
    ofBigEndianBytes 4 (bigEndianBytes 4 counter) = counter :=
  ofBigEndianBytes_bigEndianBytes 4 counter

/-! ## Encoders and decoders -/

/-- The bytes of a public key, 16 bytes of `PK.seed`, then 16 of `PK.root`. -/
abbrev encodePublicKey (publicKey : PublicKey) : List UInt8 := publicKey.toBytes

/-- The public key of 32 bytes, or none for another length. -/
def decodePublicKey (bytes : List UInt8) : Option PublicKey :=
  -- `PK.seed` at byte 0, then `PK.root` at byte 16.
  if bytes.length = PUBLIC_KEY_BYTES then
    some ⟨ofLittleEndianBytes 16 (bytes.take 16), ofLittleEndianBytes 16 (bytes.drop 16)⟩
  else none

/-- The bytes of a FORS tree's opening: its secret, then its path from the leaf up. -/
def encodeForsTreeOpening (opening : ForsTreeOpening) : List UInt8 :=
  -- The secret, 16 bytes, then the 10 path nodes from the leaf up, 160 bytes.
  littleEndianBytes 16 opening.secret ++ digestsPayload opening.path

/-- The FORS tree's opening that 176 bytes lay out. -/
def decodeForsTreeOpening (bytes : List UInt8) : ForsTreeOpening :=
  -- The secret at byte 0, then the path nodes at byte 16.
  ⟨ofLittleEndianBytes 16 (bytes.take 16), digestsOfPayload forsTreeHeight (bytes.drop 16)⟩

/-- The bytes of layer `l`'s signature: `BE_32(c_l)`, its chain values, then its path. -/
def encodeLayerSignature {layer : Layer} (signature : LayerSignature layer) : List UInt8 :=
  -- The counter `BE_32(c_l)`, 4 bytes, then the 64 chain values in chain order, 1024 bytes.
  bigEndianBytes 4 signature.counter ++ digestsPayload signature.chainValues ++
    -- The `h_l` path nodes, from the leaf up, `16 h_l` bytes.
    digestsPayload signature.authenticationPath

/-- Layer `l`'s signature that its bytes lay out. -/
def decodeLayerSignature (layer : Layer) (bytes : List UInt8) : LayerSignature layer :=
  -- The counter at byte 0.
  ⟨ofBigEndianBytes 4 (bytes.take 4),
    -- The chain values at byte 4.
    digestsOfPayload chainCount ((bytes.drop 4).take (16 * chainCount)),
    -- The path nodes at byte 1028.
    digestsOfPayload (layerHeight layer) (bytes.drop (4 + 16 * chainCount))⟩

/-- The bytes of a signature: `R`, the FORS opening tree by tree, then the layers bottom up. -/
def encodeSignature (signature : Signature) : List UInt8 :=
  -- `R`, 16 bytes.
  littleEndianBytes 16 signature.randomizer ++
    -- The 24 FORS openings, 4224 bytes.
    (List.ofFn fun tree => encodeForsTreeOpening (signature.forsOpening tree)).flatten ++
    -- The 3 layers, bottom up, 3500 bytes.
    (List.ofFn fun layer => encodeLayerSignature (signature.layers layer)).flatten

/-- The signature of 7740 bytes, or none for another length. -/
def decodeSignature (bytes : List UInt8) : Option Signature :=
  -- Every field has a fixed size, so the total length is the only check.
  if bytes.length = SIGNATURE_BYTES then
    -- The FORS opening: 24 trees of 176 bytes, after the 16 bytes of `R`.
    let fors := (bytes.drop 16).take forsOpeningByteCount
    -- The layers, bottom up, after the FORS opening.
    let layers := bytes.drop (16 + forsOpeningByteCount)
    -- The randomizer `R`: 16 bytes.
    some ⟨ofLittleEndianBytes 16 (bytes.take 16),
      -- Tree `i` at byte `176 i` of the FORS opening.
      fun tree => decodeForsTreeOpening
        ((fors.drop (forsTreeOpeningByteCount * tree.val)).take forsTreeOpeningByteCount),
      -- Layer `l` after the layers below it: 1156 bytes, or 1188 for the top layer.
      fun layer => decodeLayerSignature layer
        ((layers.drop (layerSignatureOffset layer)).take (layerSignatureByteCount layer))⟩
  else none

/-! ## Public keys -/

/-- A public key has 32 bytes. -/
theorem length_encodePublicKey (publicKey : PublicKey) :
    (encodePublicKey publicKey).length = PUBLIC_KEY_BYTES := by
  simp [encodePublicKey, _root_.Sphincs.PublicKey.toBytes, length_littleEndianBytes_digest,
    length_littleEndianBytes, PUBLIC_KEY_BYTES]

/-- Decoding the bytes of a public key gives it back. -/
theorem decodePublicKey_encodePublicKey (publicKey : PublicKey) :
    decodePublicKey (encodePublicKey publicKey) = some publicKey := by
  have h := length_littleEndianBytes 16 publicKey.publicSeed
  simp only [decodePublicKey, encodePublicKey, _root_.Sphincs.PublicKey.toBytes,
    List.length_append, h, length_littleEndianBytes_digest, List.take_left' h, List.drop_left' h,
    ofLittleEndianBytes_littleEndianBytes_digest, ofLittleEndianBytes_littleEndianBytes,
    PUBLIC_KEY_BYTES, Nat.reduceAdd, ↓reduceIte]

/-- A public key decoded from bytes encodes back to them. -/
theorem encodePublicKey_of_decodePublicKey {bytes : List UInt8} {publicKey : PublicKey}
    (h : decodePublicKey bytes = some publicKey) : encodePublicKey publicKey = bytes := by
  unfold decodePublicKey at h
  split at h
  · next hlen =>
    cases h
    simp only [PUBLIC_KEY_BYTES] at hlen
    rw [encodePublicKey, _root_.Sphincs.PublicKey.toBytes,
      littleEndianBytes_ofLittleEndianBytes (by simp; omega),
      littleEndianBytes_ofLittleEndianBytes (by simp; omega), List.take_append_drop]
  · cases h

/-- Bytes decode to a public key exactly when they are its encoding. -/
theorem decodePublicKey_eq_some_iff {bytes : List UInt8} {publicKey : PublicKey} :
    decodePublicKey bytes = some publicKey ↔ encodePublicKey publicKey = bytes :=
  ⟨encodePublicKey_of_decodePublicKey, fun h => h ▸ decodePublicKey_encodePublicKey publicKey⟩

/-- Bytes decode to no public key exactly when they are not 32. -/
theorem decodePublicKey_eq_none_iff {bytes : List UInt8} :
    decodePublicKey bytes = none ↔ bytes.length ≠ PUBLIC_KEY_BYTES := by
  unfold decodePublicKey
  split <;> simp_all

/-! ## The pieces of a signature -/

/-- A FORS tree's opening has 176 bytes. -/
theorem length_encodeForsTreeOpening (opening : ForsTreeOpening) :
    (encodeForsTreeOpening opening).length = forsTreeOpeningByteCount := by
  simp only [encodeForsTreeOpening, forsTreeOpeningByteCount, List.length_append,
    length_littleEndianBytes_digest, length_digestsPayload]
  omega

/-- Decoding a FORS tree's opening gives it back. -/
theorem decodeForsTreeOpening_encodeForsTreeOpening (opening : ForsTreeOpening) :
    decodeForsTreeOpening (encodeForsTreeOpening opening) = opening := by
  have h := length_littleEndianBytes_digest opening.secret
  simp only [decodeForsTreeOpening, encodeForsTreeOpening, List.take_left' h,
    List.drop_left' h, ofLittleEndianBytes_littleEndianBytes_digest,
    digestsOfPayload_digestsPayload]

/-- The opening decoded from 176 bytes encodes back to them. -/
theorem encodeForsTreeOpening_decodeForsTreeOpening {bytes : List UInt8}
    (h : bytes.length = forsTreeOpeningByteCount) :
    encodeForsTreeOpening (decodeForsTreeOpening bytes) = bytes := by
  simp only [forsTreeOpeningByteCount, forsTreeHeight] at h
  simp only [encodeForsTreeOpening, decodeForsTreeOpening]
  rw [littleEndianBytes_ofLittleEndianBytes (by simp; omega),
    digestsPayload_digestsOfPayload (by simp [forsTreeHeight]; omega), List.take_append_drop]

/-- Layer `l`'s signature has `4 + 16 (64 + h_l)` bytes. -/
theorem length_encodeLayerSignature {layer : Layer} (signature : LayerSignature layer) :
    (encodeLayerSignature signature).length = layerSignatureByteCount layer := by
  simp only [encodeLayerSignature, layerSignatureByteCount, List.length_append,
    length_bigEndianBytes_counter, length_digestsPayload]
  omega

/-- Decoding a layer's signature gives it back. -/
theorem decodeLayerSignature_encodeLayerSignature {layer : Layer}
    (signature : LayerSignature layer) :
    decodeLayerSignature layer (encodeLayerSignature signature) = signature := by
  have hc := length_bigEndianBytes_counter signature.counter
  have hv : (digestsPayload signature.chainValues).length = 16 * chainCount :=
    length_digestsPayload _
  simp only [decodeLayerSignature, encodeLayerSignature, List.append_assoc,
    List.take_left' hc, List.drop_left' hc, ← List.drop_drop, List.take_left' hv,
    List.drop_left' hv, ofBigEndianBytes_bigEndianBytes_counter, digestsOfPayload_digestsPayload]

/-- The layer signature decoded from its number of bytes encodes back to them. -/
theorem encodeLayerSignature_decodeLayerSignature {layer : Layer} {bytes : List UInt8}
    (h : bytes.length = layerSignatureByteCount layer) :
    encodeLayerSignature (decodeLayerSignature layer bytes) = bytes := by
  simp only [layerSignatureByteCount] at h
  simp only [encodeLayerSignature, decodeLayerSignature]
  rw [bigEndianBytes_ofBigEndianBytes (by simp; omega),
    digestsPayload_digestsOfPayload (by simp; omega),
    digestsPayload_digestsOfPayload (by simp; omega), List.append_assoc,
    ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ## Signatures -/

private theorem length_fors_flatten (signature : Signature) :
    (List.ofFn fun tree => encodeForsTreeOpening (signature.forsOpening tree)).flatten.length =
      forsOpeningByteCount := by
  rw [length_flatten_ofFn_const _ (fun _ => length_encodeForsTreeOpening _),
    forsOpeningByteCount, Nat.mul_comm]

private theorem length_layers_flatten (signature : Signature) :
    (List.ofFn fun layer => encodeLayerSignature (signature.layers layer)).flatten.length =
      (List.ofFn layerSignatureByteCount).sum :=
  length_flatten_ofFn _ _ fun _ => length_encodeLayerSignature _

/-- A signature has 7740 bytes. -/
theorem length_encodeSignature (signature : Signature) :
    (encodeSignature signature).length = SIGNATURE_BYTES := by
  rw [encodeSignature, List.length_append, List.length_append,
    length_littleEndianBytes_digest, length_fors_flatten, length_layers_flatten,
    SIGNATURE_BYTES]

/-- Decoding the bytes of a signature gives it back. -/
theorem decodeSignature_encodeSignature (signature : Signature) :
    decodeSignature (encodeSignature signature) = some signature := by
  obtain ⟨randomizer, fors, layers⟩ := signature
  have hr := length_littleEndianBytes_digest randomizer
  have hf := length_fors_flatten ⟨randomizer, fors, layers⟩
  unfold decodeSignature
  simp only [length_encodeSignature, ↓reduceIte]
  simp only [encodeSignature, List.append_assoc] at hf ⊢
  rw [List.take_left' hr, List.drop_left' hr, List.take_left' hf, ← List.drop_drop,
    List.drop_left' hr, List.drop_left' hf, ofLittleEndianBytes_littleEndianBytes_digest]
  congr
  · funext tree
    rw [chunk_flatten_ofFn_const _ (fun _ => length_encodeForsTreeOpening _),
      decodeForsTreeOpening_encodeForsTreeOpening]
  · funext layer
    rw [layerSignatureOffset, chunk_flatten_ofFn (fun layer => encodeLayerSignature (layers layer))
      layerSignatureByteCount (fun _ => length_encodeLayerSignature _),
      decodeLayerSignature_encodeLayerSignature]

/-- A signature decoded from bytes encodes back to them. -/
theorem encodeSignature_of_decodeSignature {bytes : List UInt8} {signature : Signature}
    (h : decodeSignature bytes = some signature) : encodeSignature signature = bytes := by
  unfold decodeSignature at h
  split at h
  · next hlen =>
    cases h
    simp only [SIGNATURE_BYTES] at hlen
    simp only [encodeSignature]
    have hfors : ((bytes.drop 16).take forsOpeningByteCount).length =
        forsTreeOpeningByteCount * forsTreeCount := by
      have hlen' : ((bytes.drop 16).take forsOpeningByteCount).length = forsOpeningByteCount := by
        rw [List.length_take, List.length_drop]
        omega
      rw [hlen', forsOpeningByteCount, Nat.mul_comm]
    have hlayers : (bytes.drop (16 + forsOpeningByteCount)).length =
        (List.ofFn layerSignatureByteCount).sum := by
      simp; omega
    rw [littleEndianBytes_ofLittleEndianBytes (by simp; omega)]
    have ef : (List.ofFn fun tree : ForsTreeIndex => encodeForsTreeOpening (decodeForsTreeOpening
        ((((bytes.drop 16).take forsOpeningByteCount).drop
          (forsTreeOpeningByteCount * tree.val)).take forsTreeOpeningByteCount))).flatten =
        (bytes.drop 16).take forsOpeningByteCount := by
      conv => rhs; rw [← flatten_ofFn_chunk_const forsTreeOpeningByteCount _ hfors]
      congr 1
      apply List.ofFn_inj.mpr
      funext tree
      apply encodeForsTreeOpening_decodeForsTreeOpening
      have := tree.isLt
      rw [List.length_take, List.length_drop, hfors]
      simp only [forsTreeOpeningByteCount, forsTreeHeight, forsTreeCount] at this ⊢
      omega
    have el : (List.ofFn fun layer : Layer => encodeLayerSignature (decodeLayerSignature layer
        (((bytes.drop (16 + forsOpeningByteCount)).drop (layerSignatureOffset layer)).take
          (layerSignatureByteCount layer)))).flatten =
        bytes.drop (16 + forsOpeningByteCount) := by
      conv => rhs; rw [← flatten_ofFn_chunk layerSignatureByteCount _ hlayers]
      congr 1
      apply List.ofFn_inj.mpr
      funext layer
      apply encodeLayerSignature_decodeLayerSignature
      rw [List.length_take, List.length_drop, hlayers, layerSignatureOffset]
      revert layer
      decide
    rw [ef, el, ← List.drop_drop, List.append_assoc, List.take_append_drop,
      List.take_append_drop]
  · cases h

/-- Bytes decode to a signature exactly when they are its encoding. -/
theorem decodeSignature_eq_some_iff {bytes : List UInt8} {signature : Signature} :
    decodeSignature bytes = some signature ↔ encodeSignature signature = bytes :=
  ⟨encodeSignature_of_decodeSignature, fun h => h ▸ decodeSignature_encodeSignature signature⟩

/-- Bytes decode to no signature exactly when they are not 7740. -/
theorem decodeSignature_eq_none_iff {bytes : List UInt8} :
    decodeSignature bytes = none ↔ bytes.length ≠ SIGNATURE_BYTES := by
  unfold decodeSignature
  split <;> simp_all

/-! ## Verification from bytes -/

/-- The bytes of a message: 32. -/
def MESSAGE_BYTES : Nat := 32

/-- The message whose 32 little-endian bytes are `bytes`, or none for another length. -/
def decodeMessage (bytes : List UInt8) : Option Message :=
  if bytes.length = MESSAGE_BYTES then some (ofLittleEndianBytes 32 bytes) else none

/-- Whether the bytes of a signature verify the bytes of a message under the bytes of a key.

Bytes of a wrong length fail, and the scheme's verifier checks every other input. -/
def verifyBytes (publicKey message signature : List UInt8) : Bool :=
  match decodePublicKey publicKey, decodeMessage message, decodeSignature signature with
  | some publicKey, some message, some signature => verify publicKey message signature
  | _, _, _ => false

/-- Decoding the 32 bytes of a message gives it back. -/
theorem decodeMessage_littleEndianBytes (message : Message) :
    decodeMessage (littleEndianBytes 32 message) = some message := by
  simp [decodeMessage, length_littleEndianBytes, ofLittleEndianBytes_littleEndianBytes,
    MESSAGE_BYTES]

/-- Bytes decode to a message exactly when they are its 32 bytes. -/
theorem decodeMessage_eq_some_iff {bytes : List UInt8} {message : Message} :
    decodeMessage bytes = some message ↔ littleEndianBytes 32 message = bytes := by
  refine ⟨fun h => ?_, fun h => h ▸ decodeMessage_littleEndianBytes message⟩
  unfold decodeMessage at h
  split at h
  · next hlen =>
    cases h
    exact littleEndianBytes_ofLittleEndianBytes hlen
  · cases h

/-- The bytes of a key, a message and a signature verify as the three values do. -/
theorem verifyBytes_encode (publicKey : PublicKey) (message : Message) (signature : Signature) :
    verifyBytes (encodePublicKey publicKey) (littleEndianBytes 32 message)
        (encodeSignature signature) = verify publicKey message signature := by
  simp [verifyBytes, decodePublicKey_encodePublicKey, decodeMessage_littleEndianBytes,
    decodeSignature_encodeSignature]

/-- Bytes verify exactly when they encode a key, a message and a signature that verify.

So bytes of a wrong length never verify. -/
theorem verifyBytes_eq_true_iff {publicKey message signature : List UInt8} :
    verifyBytes publicKey message signature = true ↔
      ∃ key value sig, encodePublicKey key = publicKey ∧ littleEndianBytes 32 value = message ∧
        encodeSignature sig = signature ∧ verify key value sig = true := by
  constructor
  · intro h
    unfold verifyBytes at h
    split at h
    · next key value sig hk hm hs =>
      exact ⟨key, value, sig, decodePublicKey_eq_some_iff.mp hk, decodeMessage_eq_some_iff.mp hm,
        decodeSignature_eq_some_iff.mp hs, h⟩
    · cases h
  · rintro ⟨key, value, sig, rfl, rfl, rfl, h⟩
    rw [verifyBytes_encode, h]

end EthLib.Cryptography.HashSignatures.Sphincs
