module

public import EthLib.Networking.Enr.V4
public import EthLib.Base.Proofs.Uint64
public import EthLib.Cryptography.Proofs.Secp256k1.Sign
public import EthLib.Cryptography.Proofs.Secp256k1.Encoding
public import EthLib.Networking.Proofs.Enr.Record
public import EthLib.Cryptography.Proofs.Ecdsa.Encoding

/-!
# Proofs: the "v4" identity scheme

The "v4" identity scheme of EIP-778, from its section of that name.

A record verifies exactly when ECDSA accepts its 64-byte signature, read as `r` then `s`.

These are correctness statements.

They also state that the signer emits a low `s`, by the rule of EIP-2, which EIP-778 does not ask.

A separate module states forgery and malleability.
-/

@[expose] public section

namespace EthLib.Networking.Enr

open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1
open EthLib.Serialization.Rlp

/-- The public key of a record is the point that its `secp256k1` value encodes.

It holds when the `id` is `v4` and the value compresses a curve point other than infinity. -/
theorem publicKeyV4_of_get {r : Enr} {q : Point} (hq : q.isOnCurve = true) (hinf : q ≠ .infinity)
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    (hkey : r.get KEY_SECP256K1 = some (.bytes q.encodeCompressed)) :
    r.publicKeyV4 = .ok q := by
  cases q with
  | infinity => exact absurd rfl hinf
  | affine x y =>
    have hsize := Point.size_encodeCompressed x y
    have hdec := Point.decode_encodeCompressed hq hinf
    simp only [Enr.publicKeyV4, hid, hkey, ↓reduceIte, hsize, hdec, Except.mapError]

/-- The scalar `r` of a record's signature: its first 32 bytes, big-endian. -/
def sigR (rec : Enr) : Nat := Base.ByteOrder.ofBE (rec.signature.data.toList.take 32)

/-- The scalar `s` of a record's signature: the bytes after the first 32, big-endian. -/
def sigS (rec : Enr) : Nat := Base.ByteOrder.ofBE (rec.signature.data.toList.drop 32)

/-- A record verifies exactly when ECDSA accepts its signature under its public key.

The signature has 64 bytes: `r` then `s`, big-endian.

ECDSA signs the Keccak-256 hash of the RLP encoding of the content. -/
theorem verifyV4_eq_true_iff {r : Enr} :
    verifyV4 r = true ↔ ∃ q content, r.publicKeyV4 = .ok q ∧
      Serialization.Rlp.encode r.content = .ok content ∧ r.signature.size = 64 ∧
      Ecdsa.verify q (Hash.Keccak.keccak256 content)
        (Base.ByteOrder.ofBE (r.signature.data.toList.take 32))
        (Base.ByteOrder.ofBE (r.signature.data.toList.drop 32)) = true := by
  unfold verifyV4
  rw [Cryptography.Ecdsa.read?_eq, Cryptography.Ecdsa.SIGNATURE_LEN]
  constructor
  · intro h
    split at h
    · rename_i q content hq hc
      by_cases hsz : r.signature.size = 64
      · simp only [hsz, ↓reduceIte] at h
        exact ⟨q, content, hq, hc, hsz, h⟩
      · simp only [hsz, ↓reduceIte] at h
        cases h
    · cases h
  · rintro ⟨q, content, hq, hc, hsz, hv⟩
    rw [hq, hc]
    simp only [hsz, ↓reduceIte]
    exact hv

/-- A record that verifies has a public key. -/
theorem publicKeyV4_ok_of_verifyV4 {r : Enr} (h : verifyV4 r = true) :
    ∃ q, r.publicKeyV4 = .ok q := by
  obtain ⟨q, _, hq, -⟩ := verifyV4_eq_true_iff.mp h
  exact ⟨q, hq⟩

/-- Any ECDSA signature of the content hash, under the key of its pair, makes a record verify. -/
theorem verifyV4_of_verify
    -- The record, the public key `q`, the signature `(rr, ss)` and the encoded content.
    {r : Enr} {q : Point} {rr ss : Fn} {content : ByteArray}
    -- The record names the "v4" identity scheme.
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    -- Its `secp256k1` pair holds the compressed form of `q`.
    (hkey : r.get KEY_SECP256K1 = some (.bytes q.encodeCompressed))
    -- The RLP encoding of its content is `content`.
    (hc : Serialization.Rlp.encode r.content = .ok content)
    -- The signature is `rr` then `ss`, 32 big-endian bytes each, as the EIP-778 "v4" scheme says.
    (hsig : r.signature
      = ⟨((Base.ByteOrder.toBE 32 rr.val).toList
        ++ (Base.ByteOrder.toBE 32 ss.val).toList).toArray⟩)
    -- ECDSA accepts `(rr, ss)` under `q` on the Keccak-256 hash of `content`, even for a high `ss`.
    (hv : Ecdsa.verify q (Hash.Keccak.keccak256 content) rr.val ss.val = true) :
    -- The record verifies.
    verifyV4 r = true := by
  -- ECDSA rejects the point at infinity and points off the curve, so the key decodes.
  have hinf : q ≠ .infinity := fun h => by
    have h0 : Ecdsa.verify .infinity (Hash.Keccak.keccak256 content) rr.val ss.val = false :=
      Ecdsa.verify_infinity _ _ _
    rw [h, h0] at hv
    cases hv
  have hcurve : q.isOnCurve = true := by
    cases hq : q.isOnCurve
    · have h0 : Ecdsa.verify q (Hash.Keccak.keccak256 content) rr.val ss.val = false :=
        Ecdsa.verify_of_not_isOnCurve hq _ _ _
      rw [h0] at hv
      cases hv
    · rfl
  have hmod (x : Fn) : x.val % 256 ^ 32 = x.val :=
    Nat.mod_eq_of_lt (lt_trans x.isLt (by decide : Fn.modulus < 256 ^ 32))
  -- The signature is the written form of `(r, s)`, so it reads back as `(r, s)`.
  have hsig' : r.signature = Base.bytesOfVector (Cryptography.Ecdsa.toBytes rr.val ss.val) := hsig
  unfold verifyV4
  simp only [publicKeyV4_of_get hcurve hinf hid hkey, hc, hsig',
      Cryptography.Ecdsa.read?_bytesOfVector,
    Cryptography.Ecdsa.toNats_toBytes, hmod]
  exact hv

/-- A record verifies when its signature is the deterministic one from its private key `sk`. -/
theorem verifyV4_of_sign
    -- The record, the private key, the signature, its recovery bit and the encoded content.
    {r : Enr} {sk rr ss : Fn} {odd : Bool} {content : ByteArray}
    -- The record names the "v4" identity scheme.
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    -- Its `secp256k1` pair holds the compressed form of `sk G`.
    (hkey : r.get KEY_SECP256K1 = some (.bytes (Point.mul sk Point.generator).encodeCompressed))
    -- The RLP encoding of its content is `content`.
    (hc : Serialization.Rlp.encode r.content = .ok content)
    -- The key signs the Keccak-256 hash of `content`, with the RFC 6979 nonce and a low `ss`.
    (hsign : Ecdsa.sign sk (Hash.Keccak.keccak256 content) = .ok (rr, ss, odd))
    -- The signature is `rr` then `ss`, each in 32 big-endian bytes, without the recovery ID.
    (hsig : r.signature
      = ⟨((Base.ByteOrder.toBE 32 rr.val).toList
        ++ (Base.ByteOrder.toBE 32 ss.val).toList).toArray⟩) :
    -- The record verifies.
    verifyV4 r = true :=
  -- The deterministic signer is one case of an ECDSA signature that the verifier accepts.
  verifyV4_of_verify hid hkey hc hsig (Ecdsa.verify_sign_rfc6979 hsign)

/-! ## Node ID -/

/-- The public key of a record is the point that the decoder returns for its `secp256k1` value.

That value is 33 bytes. -/
theorem decode_of_publicKeyV4 {r : Enr} {q : Point} (h : r.publicKeyV4 = .ok q) :
    ∃ key, r.get KEY_SECP256K1 = some (.bytes key) ∧ key.size = 33 ∧ Point.decode key = .ok q := by
  unfold Enr.publicKeyV4 at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i key hk
        split at h
        · rename_i hsz
          refine ⟨key, hk, hsz, ?_⟩
          cases hd : Point.decode key with
          | error e => simp [hd, Except.mapError] at h
          | ok p => simp [hd, Except.mapError] at h; rw [h]
        · cases h
      · cases h
    · cases h

/-- The public key of a record lies on the curve. -/
theorem publicKeyV4_isOnCurve {r : Enr} {q : Point} (h : r.publicKeyV4 = .ok q) :
    q.isOnCurve = true := by
  obtain ⟨key, -, -, hdec⟩ := decode_of_publicKeyV4 h
  exact ((Point.decode_eq_ok_iff key q).mp hdec).1

/-- The public key of a record is never the point at infinity.

The decoder never returns that point. -/
theorem publicKeyV4_ne_infinity {r : Enr} {q : Point} (h : r.publicKeyV4 = .ok q) :
    q ≠ .infinity := by
  obtain ⟨key, -, -, hdec⟩ := decode_of_publicKeyV4 h
  exact ((Point.decode_eq_ok_iff key q).mp hdec).2.1

/-- Let the public key of a record be the point `(x, y)`.

Its node ID is the Keccak-256 hash of the 64 bytes of `x` then `y`. -/
theorem nodeId_of_publicKeyV4 {r : Enr} {x y : Fp} (h : r.publicKeyV4 = .ok (.affine x y)) :
    nodeId r = .ok (Hash.Keccak.keccak256 (publicKeyBytes x y)) := by
  rw [nodeId, h]
  rfl

/-- When the public key of a record cannot be read, the node ID fails with the same error.

The read fails without an `id`, for another scheme, or for a missing or invalid key. -/
theorem nodeId_of_publicKeyV4_error {r : Enr} {e : EnrError} (h : r.publicKeyV4 = .error e) :
    nodeId r = .error e := by
  simp [nodeId, h, bind, Except.bind]

/-- The node ID of a record is `id` exactly when its public key is a point `(x, y)`.

Then `id` is the Keccak-256 hash of the 64 bytes of `x` then `y`. -/
theorem nodeId_eq_ok_iff {r : Enr} {id : Vector UInt8 32} :
    nodeId r = .ok id ↔ ∃ x y, r.publicKeyV4 = .ok (.affine x y) ∧
      id = Hash.Keccak.keccak256 (publicKeyBytes x y) := by
  constructor
  · intro h
    cases hq : r.publicKeyV4 with
    | error e => rw [nodeId_of_publicKeyV4_error hq] at h; cases h
    | ok q =>
      cases q with
      | infinity => exact absurd rfl (publicKeyV4_ne_infinity hq)
      | affine x y =>
        rw [nodeId_of_publicKeyV4 hq] at h
        exact ⟨x, y, rfl, (Except.ok.inj h).symm⟩
  · rintro ⟨x, y, hq, rfl⟩
    exact nodeId_of_publicKeyV4 hq

/-- Let the `secp256k1` value of a "v4" record compress the curve point `(x, y)`.

Its node ID is the Keccak-256 hash of the 64 bytes of `x` then `y`. -/
theorem nodeId_of_get {r : Enr} {x y : Fp} (hq : (Point.affine x y).isOnCurve = true)
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    (hkey : r.get KEY_SECP256K1 = some (.bytes (Point.affine x y).encodeCompressed)) :
    nodeId r = .ok (Hash.Keccak.keccak256 (publicKeyBytes x y)) :=
  nodeId_of_publicKeyV4 (publicKeyV4_of_get hq nofun hid hkey)

/-- The public key of a record depends only on its `id` and `secp256k1` values. -/
theorem publicKeyV4_congr {r r' : Enr} (hid : r.get KEY_ID = r'.get KEY_ID)
    (hkey : r.get KEY_SECP256K1 = r'.get KEY_SECP256K1) : r.publicKeyV4 = r'.publicKeyV4 := by
  unfold Enr.publicKeyV4
  rw [hid, hkey]

/-- The node ID of a record depends only on its `id` and `secp256k1` values.

So the sequence number, the signature and the pairs under other keys do not change it. -/
theorem nodeId_congr {r r' : Enr} (hid : r.get KEY_ID = r'.get KEY_ID)
    (hkey : r.get KEY_SECP256K1 = r'.get KEY_SECP256K1) : nodeId r = nodeId r' := by
  unfold nodeId
  rw [publicKeyV4_congr hid hkey]

/-- A record that verifies has a node ID. -/
theorem nodeId_ok_of_verifyV4 {r : Enr} (h : verifyV4 r = true) : ∃ id, nodeId r = .ok id := by
  obtain ⟨q, hq⟩ := publicKeyV4_ok_of_verifyV4 h
  cases q with
  | infinity => exact absurd rfl (publicKeyV4_ne_infinity hq)
  | affine x y => exact ⟨_, nodeId_of_publicKeyV4 hq⟩

/-! ## Signing -/

/-- A signed record is the record with the deterministic signature of its content. -/
theorem signV4_eq_ok {sk : Fn} {r r' : Enr} (h : signV4 sk r = .ok r') :
    ∃ content rr ss odd, Serialization.Rlp.encode r.content = .ok content ∧
      Ecdsa.sign sk (Hash.Keccak.keccak256 content) = .ok (rr, ss, odd) ∧
      r' = { r with signature :=
        ⟨((Base.ByteOrder.toBE 32 rr.val).toList
          ++ (Base.ByteOrder.toBE 32 ss.val).toList).toArray⟩ } := by
  unfold signV4 at h
  cases hc : Serialization.Rlp.encode r.content with
  | error e => simp [hc, Except.mapError, bind, Except.bind] at h
  | ok content =>
    cases hs : Ecdsa.sign sk (Hash.Keccak.keccak256 content) with
    | error e => simp [hc, hs, Except.mapError, bind, Except.bind] at h
    | ok sig =>
      obtain ⟨rr, ss, odd⟩ := sig
      simp only [hc, hs, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at h
      exact ⟨content, rr, ss, odd, rfl, hs, h.symm⟩

/-- Signing keeps the sequence number and the pairs. -/
theorem seq_pairs_signV4 {sk : Fn} {r r' : Enr} (h : signV4 sk r = .ok r') :
    r'.seq = r.seq ∧ r'.pairs = r.pairs := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := signV4_eq_ok h
  exact ⟨rfl, rfl⟩

/-- A record signed by the v4 scheme has a low `s`, by the rule of EIP-2.

EIP-778 does not ask for it, so this is a property of EthLib's signer. -/
theorem isLowS_of_signV4 {sk : Fn} {r r' : Enr}
    -- Signing succeeds.
    (h : signV4 sk r = .ok r') :
    -- The `s` of the signature is at most half the group order.
    Ecdsa.isLowS (sigS r') = true := by
  obtain ⟨_, rr, ss, _, -, hs, rfl⟩ := signV4_eq_ok h
  have hl := Base.ByteOrder.length_toList_toBE 32 rr.val
  simp only [sigS, List.drop_left' hl]
  rw [Base.ByteOrder.ofBE_toBE_of_lt (lt_of_lt_of_le ss.isLt (by decide))]
  exact Ecdsa.isLowS_sign hs

/-- A record signed with `sk` verifies, when its `id` is `v4` and its key pair holds `sk G`. -/
theorem verifyV4_signV4 {sk : Fn} {r r' : Enr} (h : signV4 sk r = .ok r')
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    (hkey : r.get KEY_SECP256K1 = some (.bytes (Point.mul sk Point.generator).encodeCompressed)) :
    verifyV4 r' = true := by
  obtain ⟨content, rr, ss, odd, hc, hs, rfl⟩ := signV4_eq_ok h
  exact verifyV4_of_sign hid hkey hc hs rfl

/-- A signed record reads back from its bytes, and it verifies.

Its encoding must fit in 300 bytes, and its keys must strictly increase.

Its `id` is `v4`, and its `secp256k1` pair holds `sk G`. -/
theorem decode_encode_signV4 {sk : Fn} {r r' : Enr} {bytes : ByteArray}
    (h : signV4 sk r = .ok r') (he : r'.encode = .ok bytes)
    (hs : bytes.size ≤ MAX_RECORD_SIZE) (hk : r.pairs.Pairwise (fun p q => keyLt p.1 q.1))
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    (hkey : r.get KEY_SECP256K1 = some (.bytes (Point.mul sk Point.generator).encodeCompressed)) :
    decode bytes = .ok r' ∧ verifyV4 r' = true := by
  have hpairs := (seq_pairs_signV4 h).2
  -- The pair `id` is among the pairs, since the record has a value for it.
  have hmem : ∃ value, (KEY_ID, value) ∈ r'.pairs := by
    rw [hpairs]
    unfold Enr.get at hid
    obtain ⟨⟨key, value⟩, hfind, -⟩ := Option.map_eq_some_iff.mp hid
    have hkey' := List.find?_some hfind
    simp only [decide_eq_true_eq] at hkey'
    exact ⟨value, hkey' ▸ List.mem_of_find?_eq_some hfind⟩
  exact ⟨decode_encode r' bytes he hs (hpairs ▸ hk) hmem, verifyV4_signV4 h hid hkey⟩

/-- Signing keeps the node ID, which depends only on the pairs. -/
theorem nodeId_signV4 {sk : Fn} {r r' : Enr} (h : signV4 sk r = .ok r') :
    nodeId r' = nodeId r := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := signV4_eq_ok h
  rfl

/-! ## Building a record -/

/-- The pairs after an insertion are the inserted pair and the pairs before. -/
theorem mem_insertPair {p x : ByteArray × Item} :
    (pairs : List (ByteArray × Item)) → (x ∈ insertPair p pairs ↔ x = p ∨ x ∈ pairs)
  | [] => by simp [insertPair]
  | q :: rest => by
    unfold insertPair
    split
    · simp
    · simp only [List.mem_cons, mem_insertPair rest]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

/-- An insertion leaves the first pair of every other key in place. -/
theorem find?_insertPair {p : ByteArray × Item} {key : ByteArray} (hp : p.1 ≠ key) :
    (pairs : List (ByteArray × Item)) →
      (insertPair p pairs).find? (·.1 = key) = pairs.find? (·.1 = key)
  | [] => by simp [insertPair, hp]
  | q :: rest => by
    unfold insertPair
    split
    · simp [hp]
    · by_cases hq : q.1 = key
      · simp [hq]
      · simp [hq, find?_insertPair hp rest]

/-- In pairs whose keys strictly increase, the value of a key is that of its one pair. -/
theorem get_of_mem {r : Enr} {key : ByteArray} {value : Item}
    (hk : r.pairs.Pairwise (fun p q => keyLt p.1 q.1)) (hmem : (key, value) ∈ r.pairs) :
    r.get key = some value := by
  unfold Enr.get
  obtain ⟨_, _, pairs⟩ := r
  simp only at hk hmem ⊢
  induction pairs with
  | nil => cases hmem
  | cons q rest ih =>
    rw [List.pairwise_cons] at hk
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · -- The key of `q` comes before the key, so it is another key.
      have hlt := hk.1 _ hrest
      have hne : q.1 ≠ key := fun h => by
        rw [h] at hlt
        exact List.lt_irrefl _ hlt
      simp [hne, ih hk.2 hrest]

/-- A record that the builder makes passes the key check, signing, encoding and the size bound. -/
private theorem steps_of_makeRecordV4 {sk : Fn} {seq : UInt64} {pairs : List (ByteArray × Item)}
    {r : Enr} (h : makeRecordV4 sk seq pairs = .ok r) :
    ∃ all u bytes, insertPair (KEY_ID, .bytes SCHEME_V4)
        (insertPair (KEY_SECP256K1, .bytes (Point.mul sk Point.generator).encodeCompressed)
          pairs) = all ∧ checkKeys all = .ok u ∧
      signV4 sk { signature := .empty, seq, pairs := all } = .ok r ∧
      r.encode = .ok bytes ∧ bytes.size ≤ MAX_RECORD_SIZE := by
  unfold makeRecordV4 at h
  dsimp only at h
  generalize insertPair (KEY_ID, .bytes SCHEME_V4)
    (insertPair (KEY_SECP256K1, .bytes (Point.mul sk Point.generator).encodeCompressed) pairs)
    = all at h
  cases hc : checkKeys all with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    cases hs : signV4 sk ⟨.empty, seq, all⟩ with
    | error e => simp [hc, hs, bind, Except.bind] at h
    | ok signed =>
      cases he : signed.encode with
      | error e => simp [hc, hs, he, Except.mapError, bind, Except.bind] at h
      | ok bytes =>
        by_cases hsize : MAX_RECORD_SIZE < bytes.size
        · simp [hc, hs, he, hsize, Except.mapError, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at h
        simp only [hc, hs, he, hsize, Except.mapError, bind, Except.bind, ↓reduceIte, pure,
          Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨all, u, bytes, rfl, hc, hs, he, Nat.le_of_not_lt hsize⟩

/-- A record that the builder makes reads back from its bytes and verifies.

It has the sequence number, the pair `id` with `v4`, and the pair `secp256k1` of `sk G`. -/
theorem makeRecordV4_eq_ok {sk : Fn} {seq : UInt64} {pairs : List (ByteArray × Item)} {r : Enr}
    (h : makeRecordV4 sk seq pairs = .ok r) :
    ∃ bytes, r.encode = .ok bytes ∧ decode bytes = .ok r ∧ verifyV4 r = true ∧ r.seq = seq ∧
      r.get KEY_ID = some (.bytes SCHEME_V4) ∧
      r.get KEY_SECP256K1 = some (.bytes (Point.mul sk Point.generator).encodeCompressed) := by
  obtain ⟨all, _, bytes, hall, hc, hs, he, hsize⟩ := steps_of_makeRecordV4 h
  -- The keys strictly increase, and both key pairs are among the pairs.
  have hk := pairwise_of_checkKeys all hc
  have hid : (KEY_ID, Item.bytes SCHEME_V4) ∈ all := by
    rw [← hall, mem_insertPair]
    exact Or.inl rfl
  have hkey :
      (KEY_SECP256K1, Item.bytes (Point.mul sk Point.generator).encodeCompressed) ∈ all := by
    rw [← hall, mem_insertPair, mem_insertPair]
    exact Or.inr (Or.inl rfl)
  have gid : (⟨.empty, seq, all⟩ : Enr).get KEY_ID = some (.bytes SCHEME_V4) :=
    get_of_mem hk hid
  have gkey : (⟨.empty, seq, all⟩ : Enr).get KEY_SECP256K1 =
      some (.bytes (Point.mul sk Point.generator).encodeCompressed) :=
    get_of_mem hk hkey
  obtain ⟨hseq, hpairs⟩ := seq_pairs_signV4 hs
  obtain ⟨hdec, hver⟩ := decode_encode_signV4 hs he hsize hk gid gkey
  refine ⟨bytes, he, hdec, hver, hseq, ?_, ?_⟩
  · unfold Enr.get at gid ⊢
    rw [hpairs]
    exact gid
  · unfold Enr.get at gkey ⊢
    rw [hpairs]
    exact gkey

/-- A record that the builder makes has a low `s`, by the rule of EIP-2. -/
theorem isLowS_of_makeRecordV4 {sk : Fn} {seq : UInt64} {pairs : List (ByteArray × Item)} {r : Enr}
    -- The builder succeeds.
    (h : makeRecordV4 sk seq pairs = .ok r) :
    -- The `s` of the signature is at most half the group order.
    Ecdsa.isLowS (sigS r) = true := by
  obtain ⟨_, _, _, -, -, hs, -, -⟩ := steps_of_makeRecordV4 h
  exact isLowS_of_signV4 hs

/-- A record that the builder makes holds the given value of every key other than its own two. -/
theorem get_of_makeRecordV4 {sk : Fn} {seq : UInt64} {pairs : List (ByteArray × Item)} {r : Enr}
    {key : ByteArray} (h : makeRecordV4 sk seq pairs = .ok r) (hid : KEY_ID ≠ key)
    (hsk : KEY_SECP256K1 ≠ key) : r.get key = (pairs.find? (·.1 = key)).map (·.2) := by
  obtain ⟨all, -, -, hall, -, hs, -, -⟩ := steps_of_makeRecordV4 h
  -- Signing keeps the pairs, and neither inserted pair has the key.
  unfold Enr.get
  rw [(seq_pairs_signV4 hs).2, ← hall, find?_insertPair hid, find?_insertPair hsk]

/-! ## Updating a record -/

/-- An update of a record whose sequence number is `2^64 - 1` fails, and never wraps to zero. -/
theorem updateV4_of_seq_max {sk : Fn} {r : Enr} {pairs : List (ByteArray × Item)}
    -- The sequence number of the record is the largest 64-bit integer.
    (h : r.seq.toNat = 2 ^ 64 - 1) :
    updateV4 sk r pairs = .error .seqExhausted := by
  have hadd : Base.Uint64.addChecked r.seq 1 = .error .overflow :=
    Base.Uint64.addChecked_error_iff.mpr ⟨rfl, by simp only [UInt64.toNat_one]; omega⟩
  simp [updateV4, hadd, Except.mapError, bind, Except.bind]

/-- Below `2^64 - 1`, an update is the builder at the next sequence number. -/
theorem updateV4_eq_makeRecordV4 {sk : Fn} {r : Enr} {pairs : List (ByteArray × Item)}
    -- The sequence number is below the largest 64-bit integer.
    (h : r.seq.toNat < 2 ^ 64 - 1) :
    -- The update builds the record of the next sequence number.
    updateV4 sk r pairs = makeRecordV4 sk (r.seq + 1) pairs := by
  have hadd : Base.Uint64.addChecked r.seq 1 = .ok (r.seq + 1) :=
    Base.Uint64.addChecked_of_lt (by simp only [UInt64.toNat_one]; omega)
  simp [updateV4, hadd, Except.mapError, bind, Except.bind]

/-- A successful update builds the record of the next sequence number, below `2^64`. -/
private theorem steps_of_updateV4 {sk : Fn} {r r' : Enr} {pairs : List (ByteArray × Item)}
    (h : updateV4 sk r pairs = .ok r') :
    ∃ seq, seq.toNat = r.seq.toNat + 1 ∧ makeRecordV4 sk seq pairs = .ok r' := by
  unfold updateV4 at h
  cases hadd : Base.Uint64.addChecked r.seq 1 with
  | error e => simp [hadd, Except.mapError, bind, Except.bind] at h
  | ok seq =>
    simp only [hadd, Except.mapError, bind, Except.bind] at h
    obtain ⟨-, hseq⟩ := Base.Uint64.addChecked_ok_iff.mp hadd
    exact ⟨seq, by simpa using hseq, h⟩

/-- An updated record has the next sequence number, verifies, and reads back from its bytes.

Its `id` is `v4`, and its `secp256k1` pair holds `sk G`. -/
theorem updateV4_eq_ok {sk : Fn} {r r' : Enr} {pairs : List (ByteArray × Item)}
    -- The update succeeds.
    (h : updateV4 sk r pairs = .ok r') :
    -- The sequence number is one more than that of the old record.
    r'.seq.toNat = r.seq.toNat + 1 ∧
    -- The signature verifies under the public key of the record.
    verifyV4 r' = true ∧
    -- The identity scheme is v4.
    r'.get KEY_ID = some (.bytes SCHEME_V4) ∧
    -- The public key is that of `sk`.
    r'.get KEY_SECP256K1 = some (.bytes (Point.mul sk Point.generator).encodeCompressed) ∧
    -- The encoding has at most 300 bytes, and the decoder reads the record back from it.
    ∃ bytes, r'.encode = .ok bytes ∧ bytes.size ≤ MAX_RECORD_SIZE ∧ decode bytes = .ok r' := by
  obtain ⟨seq, hseq, hmake⟩ := steps_of_updateV4 h
  obtain ⟨bytes, he, hdec, hver, hseq', hid, hkey⟩ := makeRecordV4_eq_ok hmake
  exact ⟨hseq' ▸ hseq, hver, hid, hkey, bytes, he, size_le_of_decode hdec, hdec⟩

/-- An updated record holds each new pair. -/
theorem get_of_updateV4 {sk : Fn} {r r' : Enr} {pairs : List (ByteArray × Item)}
    {key : ByteArray} {value : Item}
    -- The update succeeds.
    (h : updateV4 sk r pairs = .ok r')
    -- The new pairs hold the key with the value.
    (hmem : (key, value) ∈ pairs) :
    r'.get key = some value := by
  obtain ⟨seq, -, hmake⟩ := steps_of_updateV4 h
  obtain ⟨all, _, _, hall, hc, hs, -, -⟩ := steps_of_makeRecordV4 hmake
  -- Signing keeps the pairs, whose keys strictly increase, and the new pair is among them.
  have hpairs := (seq_pairs_signV4 hs).2
  have hk : r'.pairs.Pairwise (fun p q => keyLt p.1 q.1) := hpairs ▸ pairwise_of_checkKeys all hc
  apply get_of_mem hk
  rw [hpairs, ← hall, mem_insertPair, mem_insertPair]
  exact Or.inr (Or.inr hmem)

/-- An updated record is newer than the record it updates. -/
theorem newerThan_of_updateV4 {sk : Fn} {r r' : Enr} {pairs : List (ByteArray × Item)}
    -- The update succeeds.
    (h : updateV4 sk r pairs = .ok r') :
    r'.newerThan r := by
  unfold Enr.newerThan
  rw [UInt64.lt_iff_toNat_lt, (updateV4_eq_ok h).1]
  omega

/-- An update signed with the key of the old record keeps its node ID. -/
theorem nodeId_of_updateV4 {sk : Fn} {r r' : Enr} {pairs : List (ByteArray × Item)}
    -- The update succeeds.
    (h : updateV4 sk r pairs = .ok r')
    -- The old record names the v4 scheme.
    (hid : r.get KEY_ID = some (.bytes SCHEME_V4))
    -- The public key of the old record is that of `sk`.
    (hkey : r.get KEY_SECP256K1 = some (.bytes (Point.mul sk Point.generator).encodeCompressed)) :
    -- The new record has the node ID of the old one.
    nodeId r' = nodeId r := by
  obtain ⟨-, -, hid', hkey', -⟩ := updateV4_eq_ok h
  exact nodeId_congr (hid'.trans hid.symm) (hkey'.trans hkey.symm)

/-- An updated record has a low `s`, by the rule of EIP-2. -/
theorem isLowS_of_updateV4 {sk : Fn} {r r' : Enr} {pairs : List (ByteArray × Item)}
    -- The update succeeds.
    (h : updateV4 sk r pairs = .ok r') :
    -- The `s` of the signature is at most half the group order.
    Ecdsa.isLowS (sigS r') = true := by
  obtain ⟨_, -, hmake⟩ := steps_of_updateV4 h
  exact isLowS_of_makeRecordV4 hmake

end EthLib.Networking.Enr
