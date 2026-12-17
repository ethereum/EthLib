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

/-- Two errors of a text peer ID with one code come from one constructor.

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

/-- A multihash whose first byte is 0, as an identity multihash, reads back from its legacy text. -/
theorem multihashOfText_peerIdText {id : ByteArray} {code : Nat} {digest : List UInt8}
    (hzero : id.data[0]? = some 0) (hread : Multihash.read id.data.toList = .ok (code, digest)) :
    multihashOfText (peerIdText id) = .ok id := by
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
  rw [htext] at hlist ⊢
  simp [hlist, hread, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Every multihash reads back from its CID text. -/
theorem multihashOfText_peerIdCidText {id : ByteArray} {code : Nat} {digest : List UInt8}
    (hread : Multihash.read id.data.toList = .ok (code, digest)) :
    multihashOfText (peerIdCidText id) = .ok id := by
  have htext : (peerIdCidText id).toList = 'b' :: Multibase.encodeData .base32
      (Uvarint.encode 1 ++ Uvarint.encode libp2pKeyCodec ++ id.data.toList) := by
    simp [peerIdCidText, Multibase.encode, Multibase.Base.prefixChar]
  have hcid := multihashOfCidText_encode .base32 id.data.toList
  simp only [Multibase.encode, Multibase.Base.prefixChar, List.append_assoc] at hcid
  unfold multihashOfText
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

/-- The legacy text of the peer ID of a point of the curve, not infinity, names that point. -/
theorem decodePeerIdText_peerIdText_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerIdText (peerIdText (peerId point)) = .ok point := by
  have hzero : (peerId point).data[0]? = some 0 := by
    simp [peerId, ByteArray.data_append]
  simp [decodePeerIdText, multihashOfText_peerIdText hzero (read_peerId hinf),
    decodePeerId_peerId hcurve hinf, bind, Except.bind, Except.mapError]

/-- The CID text of the peer ID of a point of the curve, other than infinity, names that point. -/
theorem decodePeerIdText_peerIdCidText_peerId {point : Point} (hcurve : point.isOnCurve = true)
    (hinf : point ≠ .infinity) : decodePeerIdText (peerIdCidText (peerId point)) = .ok point := by
  simp [decodePeerIdText, multihashOfText_peerIdCidText (read_peerId hinf),
    decodePeerId_peerId hcurve hinf, bind, Except.bind, Except.mapError]

end EthLib.Networking.Proofs.Libp2p.PeerId
