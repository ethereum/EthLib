module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Serialization.Proofs.Der
public import EthLib.Networking.Libp2p.PeerId
public import EthLib.Networking.Proofs.Encoding.Multibase
public import EthLib.Networking.Proofs.Encoding.Multihash
public import EthLib.Networking.Proofs.Encoding.Uvarint
public import EthLib.Cryptography.Proofs.Secp256k1.Encoding
public import EthLib.Cryptography.Proofs.Secp256k1.Sign
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: libp2p secp256k1 public keys, peer IDs and DER signatures

The key protobuf and the peer ID of a secp256k1 key decode back, and so does a DER signature.

The text parser reads back both text forms of a peer ID, and a CID in each base it writes.

A text names a key exactly when it holds the peer ID of the key, and its legacy text is unique.

A multihash read has at most 44 bytes, and the bound on the length of a text refuses no peer ID.

The multihash reader accepts each peer ID that it gives, that a text names or that a key has.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.PeerId

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Networking.Encoding
open EthLib.Networking.Libp2p
open EthLib.Serialization.Der
open EthLib.Serialization.Proofs.Der

/-- A point of the curve, other than infinity, encodes to a key protobuf that decodes back to it. -/
theorem decodePublicKey_encodePublicKey {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePublicKey (encodePublicKey point) = .ok point := by
  cases point with
  | infinity => exact absurd rfl hinf
  | affine x y =>
    have hsize : (encodePublicKey (.affine x y)).size = 37 := by
      simp [encodePublicKey, ByteArray.size_append, Point.size_encodeCompressed]
    have hext :
        (encodePublicKey (.affine x y)).extract 4 37 = (Point.affine x y).encodeCompressed :=
      ByteArray.extract_append_eq_right (by rfl) (by rw [← hsize]; rfl)
    simp [decodePublicKey, hsize, hext, Point.decode_encodeCompressed hcurve hinf,
      Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A decoded key protobuf is the encoding of the point it decodes to. -/
theorem encodePublicKey_of_decodePublicKey {key : ByteArray} {point : Point}
    (h : decodePublicKey key = .ok point) : encodePublicKey point = key := by
  unfold decodePublicKey at h
  by_cases hs : (key.size != 37) = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases hd : Point.decode (key.extract 4 37) with
    | error e => simp [hs, hd, Except.mapError, bind, Except.bind] at h
    | ok q =>
      by_cases he : encodePublicKey q = key
      · simp [hs, hd, he, Except.mapError, bind, Except.bind, pure, Except.pure] at h
        subst h; exact he
      · simp [hs, hd, he, Except.mapError, bind, Except.bind] at h

/-- The peer ID of a point of the curve, other than infinity, decodes back to that point. -/
theorem decodePeerId_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerId (peerId point) = .ok point := by
  simp [peerId, decodePeerId, ByteArray.data_append, Array.toList_append,
    decodePublicKey_encodePublicKey hcurve hinf]

/-- A peer ID that decodes is the peer ID of the point it decodes to. -/
theorem peerId_of_decodePeerId {id : ByteArray} {point : Point}
    (h : decodePeerId id = .ok point) : peerId point = id := by
  unfold decodePeerId at h
  split at h
  · rename_i key hl
    have hk := encodePublicKey_of_decodePublicKey h
    rw [peerId, hk]
    apply ByteArray.ext
    simp
    apply Array.ext'
    simp [hl]
  · simp at h

/-- Two points of the curve with one peer ID are one point.

Infinity has a shorter peer ID than any other point, and the others decode back. -/
theorem peerId_injective {p q : Point} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : peerId p = peerId q) : p = q := by
  rcases p with _ | ⟨x, y⟩ <;> rcases q with _ | ⟨x', y'⟩
  · rfl
  · have := congrArg ByteArray.size h
    simp [peerId, encodePublicKey, ByteArray.size_append, Point.size_encodeCompressed] at this
    exact absurd this (by decide)
  · have := congrArg ByteArray.size h
    simp [peerId, encodePublicKey, ByteArray.size_append, Point.size_encodeCompressed] at this
    exact absurd this (by decide)
  · have hd := decodePeerId_peerId hp (by simp)
    rw [h, decodePeerId_peerId hq (by simp)] at hd
    exact (Except.ok.inj hd).symm

/-- The peer ID of a decoded key is the two bytes `00 25`, then the key protobuf. -/
theorem peerId_of_decodePublicKey {key : ByteArray} {point : Point}
    (h : decodePublicKey key = .ok point) : peerId point = ⟨#[0x00, 0x25]⟩ ++ key := by
  rw [peerId, encodePublicKey_of_decodePublicKey h]

/-- The decoder accepts exactly the encodings of r in [1, N) and s in [1, N/2], BIP 62.

Here N is the order of the secp256k1 group, and N/2 rounds down.

The decoder returns those r and s, so each accepted pair has exactly one byte encoding. -/
theorem decodeSignature_eq_ok_iff {signature : ByteArray} {r s : Nat} :
    decodeSignature signature = .ok (r, s) ↔
      0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ s ≤ Fn.modulus / 2 ∧
        encodeEcdsaSignature r s = signature := by
  have hN : Fn.modulus < 2 ^ 256 := by decide
  unfold decodeSignature
  constructor
  · intro h
    split at h
    · rename_i r' s' hd
      obtain ⟨hr, -, hs, -, he⟩ := decodeEcdsaScalars_eq_some_iff.mp hd
      split at h
      · rename_i hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hr, hc.1, hs, hc.2, he⟩
      · simp at h
    · simp at h
  · rintro ⟨hr, hrn, hs, hsn, he⟩
    have hd := decodeEcdsaScalars_eq_some_iff.mpr ⟨hr, by omega, hs, by omega, he⟩
    simp [hd, hrn, hsn]

/-- A signature that a secret makes verifies under the key protobuf of that secret.

Signing returns a low s, so the strict DER decoder accepts the signature it encodes. -/
theorem verify_sign {k : Fn} {message signature : ByteArray} (h : sign k message = .ok signature) :
    verify (encodePublicKey (Point.mul k .generator)) message signature = true := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp [sign, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  unfold sign at h
  simp only [hk, ite_false] at h
  generalize hs : Ecdsa.sign k (EthLib.Cryptography.Hash.Sha256.hash32 message) = w at h
  match w, h with
  | .ok (r, s, odd), h =>
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at h
    subst h
    have hv := Ecdsa.verify_sign_rfc6979 hs
    obtain ⟨-, hr, hs0⟩ := Ecdsa.sign_ne_zero hs
    have hlow := Ecdsa.isLowS_sign hs
    have hcurve := Point.isOnCurve_mul k Point.isOnCurve_generator
    have hdec := decodeSignature_eq_ok_iff (signature := encodeEcdsaSignature r.val s.val)
      (r := r.val) (s := s.val)
    have hr0 : 0 < r.val := Nat.pos_of_ne_zero fun h0 => hr (Fin.ext h0)
    have hs00 : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs0 (Fin.ext h0)
    have hlow' : s.val ≤ Fn.modulus / 2 := by
      simpa [Ecdsa.isLowS] using hlow
    have hd := hdec.mpr ⟨hr0, r.isLt, hs00, hlow', rfl⟩
    simp [verify, decodePublicKey_encodePublicKey hcurve (Ecdsa.mul_generator_ne_infinity hk),
      hd, hv]

/-! ## Text forms -/

/-- Two identity errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Libp2p.IdentityError.code_injective
    (e₁ e₂ : IdentityError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective IdentityError.code

/-- Two errors of a peer ID text with one code come from one constructor.

An error of the peer ID itself has the code of an identity error, below every other code. -/
theorem _root_.EthLib.Networking.Libp2p.PeerIdTextError.code_injective
    (e₁ e₂ : PeerIdTextError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  cases e₁ <;> cases e₂ <;> (try cases ‹IdentityError›) <;> (try cases ‹IdentityError›) <;>
    first
      | rfl
      | (simp only [PeerIdTextError.code, IdentityError.code] at h; exact absurd h (by decide))

/-- The CID of any bytes, in any base that EthLib writes, reads back as those bytes. -/
theorem multihashOfCidText_encode (base : Multibase.Base) (id : List UInt8) :
    multihashOfCidText
      (Multibase.encode base (Uvarint.encode 1 ++ Uvarint.encode libp2pKeyCodec ++ id)) =
        .ok id := by
  have h1 : 1 < Uvarint.bound := by decide
  have hcodec : libp2pKeyCodec < Uvarint.bound := by decide
  simp [multihashOfCidText, Multibase.decode_encode, List.append_assoc,
    Proofs.Encoding.Uvarint.decode_encode h1, Proofs.Encoding.Uvarint.decode_encode hcodec,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A multihash that a peer ID can be has at most 44 bytes: two header bytes and 42 more. -/
private theorem length_le_of_read {bytes digest : List UInt8} {code : Nat}
    (hread : Multihash.read bytes = .ok (code, digest))
    (hvalid : isPeerIdMultihash code digest = true) : bytes.length ≤ 44 := by
  obtain ⟨-, -, rfl⟩ := Multihash.read_eq_ok_iff.mp hread
  have hsmall : ∀ n ≤ 42, (Uvarint.encode n).length = 1 := by decide
  simp only [isPeerIdMultihash, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨rfl, hle⟩ | ⟨rfl, hlen⟩
  · simp only [List.length_append, hsmall 0 (by omega), hsmall _ hle]
    omega
  · simp only [List.length_append, hsmall 0x12 (by omega), hlen]
    decide

/-- A multihash that a peer ID can be is accepted as itself. -/
private theorem peerIdOfMultihash_of_read {bytes digest : List UInt8} {code : Nat}
    (hread : Multihash.read bytes = .ok (code, digest))
    (hvalid : isPeerIdMultihash code digest = true) :
    peerIdOfMultihash bytes = .ok ⟨bytes.toArray⟩ := by
  simp [peerIdOfMultihash, hread, hvalid, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- An accepted multihash is the bytes themselves, and has at most 44 of them. -/
theorem of_peerIdOfMultihash {bytes : List UInt8} {id : ByteArray}
    (h : peerIdOfMultihash bytes = .ok id) : ⟨bytes.toArray⟩ = id ∧ bytes.length ≤ 44 := by
  unfold peerIdOfMultihash at h
  cases hr : Multihash.read bytes with
  | error e => simp [hr, Except.mapError, bind, Except.bind] at h
  | ok v =>
    obtain ⟨code, digest⟩ := v
    cases hv : isPeerIdMultihash code digest
    · simp [hr, hv, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    · simp only [hr, hv, Except.mapError, bind, Except.bind, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨h, length_le_of_read hr hv⟩

/-- A peer ID that the multihash reader gives is accepted again as itself. -/
theorem peerIdOfMultihash_self {bytes : List UInt8} {id : ByteArray}
    (h : peerIdOfMultihash bytes = .ok id) : peerIdOfMultihash id.data.toList = .ok id := by
  obtain ⟨rfl, -⟩ := of_peerIdOfMultihash h
  simpa using h

/-- The legacy text of at most 44 bytes, the longest peer ID, is within the bound of a text. -/
private theorem length_peerIdText_le {id : ByteArray} (hsize : id.size ≤ 44) :
    (peerIdText id).length ≤ maxTextLength := by
  have hk : 256 ^ id.data.toList.length ≤ Base58.alphabet.radix ^ 61 :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by simpa using hsize)) (by decide)
  have := BaseX.length_encodeList_le hk
  simp only [peerIdText, Base58.encode, String.length_ofList, Array.length_toList,
    ByteArray.size_data] at this ⊢
  simp only [maxTextLength]
  omega

/-- The CID text of at most 44 bytes, the longest peer ID, is within the bound of a text. -/
private theorem length_peerIdCidText_le {id : ByteArray} (hsize : id.size ≤ 44) :
    (peerIdCidText id).length ≤ maxTextLength := by
  simp only [peerIdCidText, Multibase.encode, Multibase.encodeData, String.length_ofList,
    List.length_cons, List.length_map, Base32.length_encodeList, List.length_append,
    Array.length_toList, ByteArray.size_data, Base32.charCount, maxTextLength]
  have h1 : (Uvarint.encode 1).length = 1 := by decide
  have h2 : (Uvarint.encode libp2pKeyCodec).length = 1 := by decide
  omega

/-- A peer ID multihash that starts with the byte 0 reads back from its legacy text. -/
theorem multihashOfText_peerIdText {id : ByteArray} {code : Nat} {digest : List UInt8}
    (hzero : id.data[0]? = some 0) (hread : Multihash.read id.data.toList = .ok (code, digest))
    (hvalid : isPeerIdMultihash code digest = true) :
    multihashOfText (peerIdText id) = .ok id := by
  have hlength := length_peerIdText_le (by simpa using length_le_of_read hread hvalid)
  obtain ⟨rest, hrest⟩ : ∃ rest, id.data.toList = 0 :: rest := by
    cases hl : id.data.toList with
    | nil => simp [← Array.getElem?_toList, hl] at hzero
    | cons b rest =>
      rw [← Array.getElem?_toList, hl] at hzero
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hzero
      exact ⟨rest, by rw [hzero]⟩
  -- The leading zero byte is a leading `1`, so the text is read as base58btc.
  have htext : (peerIdText id).toList = '1' :: BaseX.encodeList Base58.alphabet rest := by
    simp [peerIdText, Base58.encode, hrest, BaseX.encodeList_cons_zero, Base58.alphabet,
      Base58.encodeDigit]
  have hlist : BaseX.decodeList Base58.alphabet 0 (peerIdText id).toList = .ok id.data.toList := by
    simp only [peerIdText, Base58.encode, String.toList_ofList,
      BaseX.decodeList_encodeList Base58.alphabet_lawful]
  unfold multihashOfText
  simp only [Nat.not_lt.mpr hlength, ↓reduceIte]
  rw [htext] at hlist ⊢
  simp [hlist, peerIdOfMultihash_of_read hread hvalid, Except.mapError, bind, Except.bind]

/-- Every peer ID multihash reads back from its CID text. -/
theorem multihashOfText_peerIdCidText {id : ByteArray} {code : Nat} {digest : List UInt8}
    (hread : Multihash.read id.data.toList = .ok (code, digest))
    (hvalid : isPeerIdMultihash code digest = true) :
    multihashOfText (peerIdCidText id) = .ok id := by
  have hlength := length_peerIdCidText_le (by simpa using length_le_of_read hread hvalid)
  have htext : (peerIdCidText id).toList = 'b' :: Multibase.encodeData .base32
      (Uvarint.encode 1 ++ Uvarint.encode libp2pKeyCodec ++ id.data.toList) := by
    simp [peerIdCidText, Multibase.encode, Multibase.Base.prefixChar]
  have hcid := multihashOfCidText_encode .base32 id.data.toList
  simp only [Multibase.encode, Multibase.Base.prefixChar, List.append_assoc] at hcid
  unfold multihashOfText
  simp only [Nat.not_lt.mpr hlength, ↓reduceIte]
  rw [htext]
  simp [hcid, peerIdOfMultihash_of_read hread hvalid, bind, Except.bind]

/-- A value that a bind computes comes from a value of the first step. -/
private theorem exists_of_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A value that survives a change of error is the value before it. -/
private theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok b => simpa [Except.mapError] using h

/-- A multihash that a text names has at most 44 bytes. -/
theorem size_le_of_multihashOfText {text : String} {id : ByteArray}
    (h : multihashOfText text = .ok id) : id.size ≤ 44 := by
  unfold multihashOfText at h
  by_cases hlong : maxTextLength < text.length
  · simp [hlong, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hlong, ↓reduceIte] at h
    split at h <;>
    · obtain ⟨bytes, -, hp⟩ := exists_of_bind_eq_ok h
      obtain ⟨rfl, hlen⟩ := of_peerIdOfMultihash hp
      simpa using hlen

/-- A multihash that a text names is accepted by the multihash reader as itself. -/
theorem peerIdOfMultihash_of_multihashOfText {text : String} {id : ByteArray}
    (h : multihashOfText text = .ok id) : peerIdOfMultihash id.data.toList = .ok id := by
  unfold multihashOfText at h
  by_cases hlong : maxTextLength < text.length
  · simp [hlong, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hlong, ↓reduceIte] at h
    split at h <;>
    · obtain ⟨bytes, -, hp⟩ := exists_of_bind_eq_ok h
      exact peerIdOfMultihash_self hp

/-- The text of at most 46 bytes in any base that EthLib reads is within the bound of a text. -/
private theorem length_encode_le (base : Multibase.Base) {bytes : List UInt8}
    (hsize : bytes.length ≤ 46) : (Multibase.encode base bytes).length ≤ maxTextLength := by
  -- In base16, each byte takes two digits.
  have hhex : ∀ l : List UInt8, (l.flatMap byteHexDigits).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.flatMap_cons, List.length_append, byteHexDigits, List.length_cons,
        List.length_nil, ih]
      omega
  have hpow : 256 ^ bytes.length ≤ 256 ^ 46 := Nat.pow_le_pow_right (by omega) hsize
  -- In base36 and base58btc, 46 bytes take at most 72 and 63 digits.
  have h36 := BaseX.length_encodeList_le (A := Base36.alphabet) (bytes := bytes) (k := 72)
    (Nat.le_trans hpow (by decide))
  have h58 := BaseX.length_encodeList_le (A := Base58.alphabet) (bytes := bytes) (k := 63)
    (Nat.le_trans hpow (by decide))
  cases base <;>
    simp only [Multibase.encode, Multibase.encodeData, List.length_cons, List.length_map, hhex,
      Base32.length_encodeList, Base32.charCount, maxTextLength] <;> omega

/-- The bound on a text refuses no text whose multihash a peer ID can be, in either form. -/
theorem length_le_of_peerIdOfMultihash {text : String} {bytes : List UInt8} {id : ByteArray}
    (hbytes : BaseX.decodeList Base58.alphabet 0 text.toList = .ok bytes ∨
      multihashOfCidText text.toList = .ok bytes)
    (h : peerIdOfMultihash bytes = .ok id) : text.length ≤ maxTextLength := by
  have hlen := (of_peerIdOfMultihash h).2
  rcases hbytes with hb | hb
  -- A legacy text is the base58btc of its bytes.
  · have htext := BaseX.encodeList_of_decodeList Base58.alphabet_lawful hb
    have := length_peerIdText_le (id := ⟨bytes.toArray⟩) (by simpa using hlen)
    simpa [peerIdText, Base58.encode, htext, String.length_toList] using this
  -- A CID text is the multibase text of the version 1, the codec and the bytes.
  · unfold multihashOfCidText at hb
    obtain ⟨cid, hd, hb⟩ := exists_of_bind_eq_ok hb
    obtain ⟨⟨version, rest⟩, hv, hb⟩ := exists_of_bind_eq_ok hb
    by_cases hver : version = 1
    · simp only [hver, ne_eq, not_true_eq_false, ↓reduceIte] at hb
      obtain ⟨⟨codec, mh⟩, hc, hb⟩ := exists_of_bind_eq_ok hb
      by_cases hcodec : codec = libp2pKeyCodec
      · simp only [hcodec, not_true_eq_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hb
        subst hb
        -- The CID is two varints of one byte each, then the bytes.
        have hcidlen : cid.length ≤ 46 := by
          rw [← (Proofs.Encoding.Uvarint.encode_decode (mapError_eq_ok hv)).2,
            ← (Proofs.Encoding.Uvarint.encode_decode (mapError_eq_ok hc)).2, hver, hcodec]
          have h1 : (Uvarint.encode 1).length = 1 := by decide
          have h2 : (Uvarint.encode libp2pKeyCodec).length = 1 := by decide
          simp only [List.length_append, h1, h2]
          omega
        rcases Multibase.encode_of_decode (mapError_eq_ok hd) with henc | ⟨base, -, henc⟩
        · rw [← String.length_toList, henc]
          exact length_encode_le _ hcidlen
        · rw [← String.length_toList, ← List.length_map (f := Char.toLower), henc]
          exact length_encode_le _ hcidlen
      · simp [hcodec, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
    · simp [hver, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb

/-- The base58btc text of a SHA-256 multihash starts with `Qm`. -/
private theorem peerIdText_sha256 {digest : List UInt8} (h : digest.length = 32) :
    (peerIdText ⟨#[0x12, 0x20] ++ digest.toArray⟩).toList =
      'Q' :: 'm' :: (peerIdText ⟨#[0x12, 0x20] ++ digest.toArray⟩).toList.drop 2 := by
  have hd := ByteOrder.ofBE_lt digest
  rw [h] at hd
  -- The multihash is a number from 0x1220 times 2^256, below 0x1221 times 2^256.
  --
  -- Its quotient by 58^44 is 1378, which is 23 times 58 plus 44: the digits `Q` and `m`.
  have hq : ByteOrder.ofBE (0x12 :: 0x20 :: digest) / Base58.alphabet.radix ^ 44 = 1378 := by
    simp only [ByteOrder.ofBE_cons, h, List.length_cons]
    apply Nat.div_eq_of_lt_le
    · show 1378 * 58 ^ 44 ≤ _
      simp only [Nat.reducePow, Nat.reduceMul, UInt8.reduceToNat] at hd ⊢
      omega
    · show _ < (1378 + 1) * 58 ^ 44
      simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, UInt8.reduceToNat] at hd ⊢
      omega
  have h1378 : BaseX.digits Base58.alphabet 1378 = ['Q', 'm'] := by
    rw [BaseX.digits_of_ne_zero (by decide), BaseX.digits_of_ne_zero (by decide)]
    show BaseX.digits Base58.alphabet (1378 / 58 / 58) ++ _ ++ _ = _
    rw [show 1378 / 58 / 58 = 0 by decide, BaseX.digits_zero]
    decide
  have hprefix := BaseX.digits_div_pow_prefix (A := Base58.alphabet)
    (ByteOrder.ofBE (0x12 :: 0x20 :: digest)) 44
  rw [hq, h1378] at hprefix
  obtain ⟨tail, htail⟩ := hprefix
  have htext : (peerIdText ⟨#[0x12, 0x20] ++ digest.toArray⟩).toList =
      BaseX.digits Base58.alphabet (ByteOrder.ofBE (0x12 :: 0x20 :: digest)) := by
    simp [peerIdText, Base58.encode, BaseX.encodeList]
  rw [htext, ← htail]
  rfl

/-- A SHA-256 multihash, the code 0x12 and the size 32, reads back from its legacy text `Qm`. -/
theorem multihashOfText_peerIdText_sha256 {digest : List UInt8} (h : digest.length = 32) :
    multihashOfText (peerIdText ⟨#[0x12, 0x20] ++ digest.toArray⟩) =
      .ok ⟨#[0x12, 0x20] ++ digest.toArray⟩ := by
  have hread : Multihash.read (0x12 :: 0x20 :: digest) = .ok (0x12, digest) :=
    Multihash.read_eq_ok_iff.mpr ⟨by decide, by rw [h]; decide, by rw [h]; rfl⟩
  have hvalid : isPeerIdMultihash 0x12 digest = true := by
    simp [isPeerIdMultihash, h]
  have hlength := length_peerIdText_le (id := ⟨#[0x12, 0x20] ++ digest.toArray⟩)
    (by simp [h])
  obtain ⟨tail, htext⟩ : ∃ tail, (peerIdText ⟨#[0x12, 0x20] ++ digest.toArray⟩).toList =
      'Q' :: 'm' :: tail := ⟨_, peerIdText_sha256 h⟩
  -- The text starts with `Qm`, so it is read as base58btc, which gives back the bytes.
  have hlist : BaseX.decodeList Base58.alphabet 0 ('Q' :: 'm' :: tail) =
      .ok (0x12 :: 0x20 :: digest) := by
    rw [← htext]
    simp [peerIdText, Base58.encode, BaseX.decodeList_encodeList Base58.alphabet_lawful]
  have hpeer : peerIdOfMultihash (0x12 :: 0x20 :: digest) =
      .ok ⟨#[0x12, 0x20] ++ digest.toArray⟩ := by
    rw [peerIdOfMultihash_of_read hread hvalid]
    simp
  unfold multihashOfText
  simp only [Nat.not_lt.mpr hlength, ↓reduceIte]
  rw [htext]
  simp [hlist, hpeer, Except.mapError, bind, Except.bind]

/-- Every multihash that a peer ID can be reads back from its legacy text. -/
theorem multihashOfText_peerIdText_of_peerIdOfMultihash {bytes : List UInt8} {id : ByteArray}
    (h : peerIdOfMultihash bytes = .ok id) : multihashOfText (peerIdText id) = .ok id := by
  unfold peerIdOfMultihash at h
  cases hr : Multihash.read bytes with
  | error e => simp [hr, Except.mapError, bind, Except.bind] at h
  | ok v =>
    obtain ⟨code, digest⟩ := v
    by_cases hv : isPeerIdMultihash code digest = true
    · simp [hr, hv, Except.mapError, bind, Except.bind, pure, Except.pure] at h
      subst h
      obtain ⟨-, -, hbytes⟩ := Multihash.read_eq_ok_iff.mp hr
      have hv' := hv
      simp only [isPeerIdMultihash, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hv'
      rcases hv' with ⟨rfl, -⟩ | ⟨rfl, hlen⟩
      · refine multihashOfText_peerIdText ?_ (by simpa using hr) hv
        rw [← hbytes]
        simp [show Uvarint.encode 0 = [0] by decide]
      · have hb : bytes = 0x12 :: 0x20 :: digest := by
          rw [← hbytes, hlen]
          rfl
        subst hb
        have := multihashOfText_peerIdText_sha256 hlen
        simpa using this
    · simp [hr, hv, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- The peer ID of a point other than infinity is the identity multihash of its key protobuf. -/
private theorem read_peerId {point : Point} (hinf : point ≠ .infinity) :
    Multihash.read (peerId point).data.toList = .ok (0, (encodePublicKey point).data.toList) := by
  cases point with
  | infinity => exact absurd rfl hinf
  | affine x y =>
    have hsize : (encodePublicKey (.affine x y)).data.toList.length = 37 := by
      simp [encodePublicKey, Point.size_encodeCompressed, ByteArray.data_append]
    refine Multihash.read_eq_ok_iff.mpr ⟨by decide, by rw [hsize]; decide, ?_⟩
    rw [hsize]
    simp [peerId, ByteArray.data_append]
    rfl

/-- The key protobuf of a point other than infinity has 37 bytes, at most the 42 of a peer ID. -/
private theorem isPeerIdMultihash_encodePublicKey {point : Point} (hinf : point ≠ .infinity) :
    isPeerIdMultihash 0 (encodePublicKey point).data.toList = true := by
  cases point with
  | infinity => exact absurd rfl hinf
  | affine x y =>
    simp [isPeerIdMultihash, encodePublicKey, Point.size_encodeCompressed, ByteArray.data_append]

/-- The legacy text of the peer ID of a point of the curve, not infinity, names that point. -/
theorem decodePeerIdText_peerIdText_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerIdText (peerIdText (peerId point)) = .ok point := by
  have hzero : (peerId point).data[0]? = some 0 := by
    simp [peerId, ByteArray.data_append]
  simp [decodePeerIdText,
    multihashOfText_peerIdText hzero (read_peerId hinf) (isPeerIdMultihash_encodePublicKey hinf),
    decodePeerId_peerId hcurve hinf, bind, Except.bind, Except.mapError]

/-- The CID text of the peer ID of a point of the curve, other than infinity, names that point. -/
theorem decodePeerIdText_peerIdCidText_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerIdText (peerIdCidText (peerId point)) = .ok point := by
  simp [decodePeerIdText,
    multihashOfText_peerIdCidText (read_peerId hinf) (isPeerIdMultihash_encodePublicKey hinf),
    decodePeerId_peerId hcurve hinf, bind, Except.bind, Except.mapError]

/-- A decoded key protobuf names a point of the curve other than infinity. -/
theorem isOnCurve_of_decodePublicKey {key : ByteArray} {point : Point}
    (h : decodePublicKey key = .ok point) : point.isOnCurve = true ∧ point ≠ .infinity := by
  unfold decodePublicKey at h
  by_cases hs : (key.size != 37) = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases hd : Point.decode (key.extract 4 37) with
    | error e => simp [hs, hd, Except.mapError, bind, Except.bind] at h
    | ok q =>
      obtain ⟨hcurve, hinf, -⟩ := (Point.decode_eq_ok_iff _ q).mp hd
      by_cases he : encodePublicKey q = key
      · simp [hs, hd, he, Except.mapError, bind, Except.bind, pure, Except.pure] at h
        subst h
        exact ⟨hcurve, hinf⟩
      · simp [hs, hd, he, Except.mapError, bind, Except.bind] at h

/-- A decoded peer ID names a point of the curve other than infinity. -/
theorem isOnCurve_of_decodePeerId {id : ByteArray} {point : Point}
    (h : decodePeerId id = .ok point) : point.isOnCurve = true ∧ point ≠ .infinity := by
  unfold decodePeerId at h
  split at h
  · exact isOnCurve_of_decodePublicKey h
  · simp at h

/-- A text names a point exactly when its multihash is the peer ID of a point of the curve. -/
theorem decodePeerIdText_eq_ok_iff {text : String} {point : Point} :
    decodePeerIdText text = .ok point ↔
      multihashOfText text = .ok (peerId point) ∧ point.isOnCurve = true ∧
        point ≠ .infinity := by
  constructor
  · intro h
    unfold decodePeerIdText at h
    cases hm : multihashOfText text with
    | error e => simp [hm, bind, Except.bind] at h
    | ok id =>
      cases hd : decodePeerId id with
      | error e => simp [hm, hd, bind, Except.bind, Except.mapError] at h
      | ok q =>
        simp [hm, hd, bind, Except.bind, Except.mapError] at h
        subst h
        exact ⟨by rw [peerId_of_decodePeerId hd], isOnCurve_of_decodePeerId hd⟩
  · rintro ⟨hm, hcurve, hinf⟩
    simp [decodePeerIdText, hm, decodePeerId_peerId hcurve hinf, bind, Except.bind,
      Except.mapError]

/-- A legacy text that names a multihash is the legacy text of that multihash. -/
theorem peerIdText_of_multihashOfText {text : String} {id : ByteArray} {rest : List Char}
    (hlegacy : text.toList = '1' :: rest ∨ text.toList = 'Q' :: 'm' :: rest)
    (h : multihashOfText text = .ok id) : peerIdText id = text := by
  unfold multihashOfText at h
  by_cases hlong : maxTextLength < text.length
  · simp [hlong, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · -- The legacy text decodes to bytes, which the encoder writes back.
    have hbase : ∀ bytes, BaseX.decodeList Base58.alphabet 0 text.toList = .ok bytes →
        ⟨bytes.toArray⟩ = id → peerIdText id = text := by
      intro bytes hb hid
      subst hid
      have := BaseX.encodeList_of_decodeList Base58.alphabet_lawful hb
      simp [peerIdText, Base58.encode, this]
    generalize hcs : text.toList = cs at h hbase hlegacy
    rcases hlegacy with rfl | rfl
    · cases hb : BaseX.decodeList Base58.alphabet 0 ('1' :: rest) with
      | error e => simp [hlong, hb, Except.mapError, bind, Except.bind] at h
      | ok bytes =>
        refine hbase bytes hb (of_peerIdOfMultihash ?_).1
        simpa [hlong, hb, Except.mapError, bind, Except.bind] using h
    · cases hb : BaseX.decodeList Base58.alphabet 0 ('Q' :: 'm' :: rest) with
      | error e => simp [hlong, hb, Except.mapError, bind, Except.bind] at h
      | ok bytes =>
        refine hbase bytes hb (of_peerIdOfMultihash ?_).1
        simpa [hlong, hb, Except.mapError, bind, Except.bind] using h

/-- A text that starts with `1` and names a point is the legacy text of the peer ID of the point. -/
theorem eq_peerIdText_of_decodePeerIdText {text : String} {point : Point} {rest : List Char}
    (hone : text.toList = '1' :: rest) (h : decodePeerIdText text = .ok point) :
    text = peerIdText (peerId point) :=
  (peerIdText_of_multihashOfText (.inl hone) (decodePeerIdText_eq_ok_iff.mp h).1).symm

/-- The peer ID of a point other than infinity is accepted by the multihash reader as itself. -/
theorem peerIdOfMultihash_peerId {point : Point} (hinf : point ≠ .infinity) :
    peerIdOfMultihash (peerId point).data.toList = .ok (peerId point) := by
  rw [peerIdOfMultihash_of_read (read_peerId hinf) (isPeerIdMultihash_encodePublicKey hinf)]

end EthLib.Networking.Proofs.Libp2p.PeerId
