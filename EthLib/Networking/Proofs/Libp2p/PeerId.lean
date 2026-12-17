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

/-- The CID of a multihash, in any base that EthLib writes, reads back as that multihash. -/
theorem multihashOfCidText_encode (base : Multibase.Base) (id : List UInt8) :
    multihashOfCidText
      (Multibase.encode base (Uvarint.encode 1 ++ Uvarint.encode libp2pKeyCodec ++ id)) =
        .ok id := by
  have h1 : 1 < Uvarint.bound := by decide
  have hcodec : libp2pKeyCodec < Uvarint.bound := by decide
  simp [multihashOfCidText, Multibase.decode_encode, List.append_assoc,
    Proofs.Encoding.Uvarint.decode_encode h1, Proofs.Encoding.Uvarint.decode_encode hcodec,
    Except.mapError, bind, Except.bind, pure, Except.pure]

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

/-- A multihash of at most 44 bytes that starts with the byte 0 reads back from its legacy text. -/
theorem multihashOfText_peerIdText {id : ByteArray} {code : Nat} {digest : List UInt8}
    (hsize : id.size ≤ 44) (hzero : id.data[0]? = some 0)
    (hread : Multihash.read id.data.toList = .ok (code, digest)) :
    multihashOfText (peerIdText id) = .ok id := by
  have hlength := length_peerIdText_le hsize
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
  simp [hlist, hread, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Every multihash of at most 44 bytes reads back from its CID text. -/
theorem multihashOfText_peerIdCidText {id : ByteArray} {code : Nat} {digest : List UInt8}
    (hsize : id.size ≤ 44) (hread : Multihash.read id.data.toList = .ok (code, digest)) :
    multihashOfText (peerIdCidText id) = .ok id := by
  have hlength := length_peerIdCidText_le hsize
  have htext : (peerIdCidText id).toList = 'b' :: Multibase.encodeData .base32
      (Uvarint.encode 1 ++ Uvarint.encode libp2pKeyCodec ++ id.data.toList) := by
    simp [peerIdCidText, Multibase.encode, Multibase.Base.prefixChar]
  have hcid := multihashOfCidText_encode .base32 id.data.toList
  simp only [Multibase.encode, Multibase.Base.prefixChar, List.append_assoc] at hcid
  unfold multihashOfText
  simp only [Nat.not_lt.mpr hlength, ↓reduceIte]
  rw [htext]
  simp [hcid, hread, Except.mapError, bind, Except.bind, pure, Except.pure]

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

/-- The peer ID of a point other than infinity has 39 bytes, within the 44 of a peer ID. -/
private theorem size_peerId_le {point : Point} (hinf : point ≠ .infinity) :
    (peerId point).size ≤ 44 := by
  cases point with
  | infinity => exact absurd rfl hinf
  | affine x y =>
    simp [peerId, encodePublicKey, ByteArray.size_append, Point.size_encodeCompressed]

/-- The legacy text of the peer ID of a point of the curve, not infinity, names that point. -/
theorem decodePeerIdText_peerIdText_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerIdText (peerIdText (peerId point)) = .ok point := by
  have hzero : (peerId point).data[0]? = some 0 := by
    simp [peerId, ByteArray.data_append]
  simp [decodePeerIdText,
    multihashOfText_peerIdText (size_peerId_le hinf) hzero (read_peerId hinf),
    decodePeerId_peerId hcurve hinf, bind, Except.bind, Except.mapError]

/-- The CID text of the peer ID of a point of the curve, other than infinity, names that point. -/
theorem decodePeerIdText_peerIdCidText_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerIdText (peerIdCidText (peerId point)) = .ok point := by
  simp [decodePeerIdText, multihashOfText_peerIdCidText (size_peerId_le hinf) (read_peerId hinf),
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
        refine hbase bytes hb ?_
        cases hr : Multihash.read bytes with
        | error e => simp [hlong, hb, hr, Except.mapError, bind, Except.bind] at h
        | ok v =>
          simpa [hlong, hb, hr, Except.mapError, bind, Except.bind, pure, Except.pure] using h
    · cases hb : BaseX.decodeList Base58.alphabet 0 ('Q' :: 'm' :: rest) with
      | error e => simp [hlong, hb, Except.mapError, bind, Except.bind] at h
      | ok bytes =>
        refine hbase bytes hb ?_
        cases hr : Multihash.read bytes with
        | error e => simp [hlong, hb, hr, Except.mapError, bind, Except.bind] at h
        | ok v =>
          simpa [hlong, hb, hr, Except.mapError, bind, Except.bind, pure, Except.pure] using h

/-- A text that starts with `1` and names a point is the legacy text of the peer ID of the point. -/
theorem eq_peerIdText_of_decodePeerIdText {text : String} {point : Point} {rest : List Char}
    (hone : text.toList = '1' :: rest) (h : decodePeerIdText text = .ok point) :
    text = peerIdText (peerId point) :=
  (peerIdText_of_multihashOfText (.inl hone) (decodePeerIdText_eq_ok_iff.mp h).1).symm

end EthLib.Networking.Proofs.Libp2p.PeerId
