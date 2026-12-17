module

public import EthLib.Networking.Encoding.Multibase
public import EthLib.Base.Proofs.Hex
public import EthLib.Networking.Proofs.Encoding.Base32
public import EthLib.Networking.Proofs.Encoding.Base36
public import EthLib.Networking.Proofs.Encoding.Base58

/-!
# Proofs: each base that EthLib writes reads back

The decoder reads every multibase text that the encoder writes, in each of its bases.

A text that the decoder reads is the encoding of its bytes, up to the case of its letters.

Only base58btc fixes the case, so after `z` the text is exactly the encoding.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Multibase

open EthLib.Base

/-- A map that fixes every element of a list fixes the list. -/
private theorem map_eq_self {f : Char → Char} {l : List Char} (h : ∀ c ∈ l, f c = c) :
    l.map f = l := by
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left h

/-- The decoder reads back the bytes of every text that the encoder writes, in each base. -/
theorem decode_encode (base : Base) (bytes : List UInt8) :
    decode (encode base bytes) = .ok bytes := by
  cases base with
  | base16 => simp [encode, encodeData, Base.prefixChar, decode, hexBytes?_flatMap]
  | base16upper =>
    simp [encode, encodeData, Base.prefixChar, decode, hexBytes?, hexBytesFrom?_map_toUpper,
      hexBytesFrom?_flatMap]
  | base32 =>
    have h : ((Base32.encodeList bytes).map Char.toLower).map Char.toUpper =
        Base32.encodeList bytes := by
      rw [List.map_map]
      exact map_eq_self fun c hc => (Base32.toUpper_of_mem_encodeList hc).2
    simp [encode, encodeData, Base.prefixChar, decode, h, Base32.decodeList_encodeList,
      Except.mapError]
  | base32upper =>
    have h : (Base32.encodeList bytes).map Char.toUpper = Base32.encodeList bytes :=
      map_eq_self fun c hc => (Base32.toUpper_of_mem_encodeList hc).1
    simp [encode, encodeData, Base.prefixChar, decode, h, Base32.decodeList_encodeList,
      Except.mapError]
  | base36 =>
    have h : (BaseX.encodeList Base36.alphabet bytes).map Char.toLower =
        BaseX.encodeList Base36.alphabet bytes :=
      map_eq_self fun c hc => (Base36.toLower_of_mem_encodeList hc).1
    simp [encode, encodeData, Base.prefixChar, decode, h,
      BaseX.decodeList_encodeList Base36.alphabet_lawful, Except.mapError]
  | base36upper =>
    have h : ((BaseX.encodeList Base36.alphabet bytes).map Char.toUpper).map Char.toLower =
        BaseX.encodeList Base36.alphabet bytes := by
      rw [List.map_map]
      exact map_eq_self fun c hc => (Base36.toLower_of_mem_encodeList hc).2
    simp [encode, encodeData, Base.prefixChar, decode, h,
      BaseX.decodeList_encodeList Base36.alphabet_lawful, Except.mapError]
  | base58btc =>
    simp [encode, encodeData, Base.prefixChar, decode,
      BaseX.decodeList_encodeList Base58.alphabet_lawful, Except.mapError]

/-- Hex digits that read as bytes, lowered, are the lowercase digits of those bytes. -/
private theorem hex_of_decode {data : List Char} {bytes : List UInt8}
    (h : (match hexBytes? data with
      | some bytes => Except.ok bytes.data.toList
      | none => Except.error MultibaseError.base16) = .ok bytes) :
    data.map Char.toLower = bytes.flatMap byteHexDigits := by
  split at h
  · rename_i out hout
    obtain ⟨xs, hr, hmap⟩ := map_toLower_of_hexBytesFrom? hout
    simp only [Except.ok.injEq] at h
    subst h hr
    simpa using hmap
  · cases h

/-- Base32 that reads as bytes, lowered, is the lowercase base32 of those bytes. -/
private theorem base32_of_decode {data : List Char} {bytes : List UInt8}
    (h : Except.mapError MultibaseError.base32 (Base32.decodeList 1 (data.map Char.toUpper)) =
      .ok bytes) :
    data.map Char.toLower = (Base32.encodeList bytes).map Char.toLower := by
  cases hd : Base32.decodeList 1 (data.map Char.toUpper) with
  | error e => simp [hd, Except.mapError] at h
  | ok b =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    rw [Base32.encodeList_of_decodeList hd, List.map_map]
    exact List.map_congr_left fun c _ => (toLower_toUpper c).symm

/-- Base36 that reads as bytes, lowered, is the base36 of those bytes. -/
private theorem base36_of_decode {data : List Char} {bytes : List UInt8}
    (h : Except.mapError MultibaseError.base36
      (BaseX.decodeList Base36.alphabet 1 (data.map Char.toLower)) = .ok bytes) :
    data.map Char.toLower = BaseX.encodeList Base36.alphabet bytes := by
  cases hd : BaseX.decodeList Base36.alphabet 1 (data.map Char.toLower) with
  | error e => simp [hd, Except.mapError] at h
  | ok b =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    exact (BaseX.encodeList_of_decodeList Base36.alphabet_lawful hd).symm

/-- Base58btc that reads as bytes is the base58btc of those bytes. -/
private theorem base58_of_decode {data : List Char} {bytes : List UInt8}
    (h : Except.mapError MultibaseError.base58 (BaseX.decodeList Base58.alphabet 1 data) =
      .ok bytes) :
    BaseX.encodeList Base58.alphabet bytes = data := by
  cases hd : BaseX.decodeList Base58.alphabet 1 data with
  | error e => simp [hd, Except.mapError] at h
  | ok b =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    exact BaseX.encodeList_of_decodeList Base58.alphabet_lawful hd

/-- A decoded text is the encoding of its bytes in base58btc, or, lowered, in base16, 32 or 36. -/
theorem encode_of_decode {chars : List Char} {bytes : List UInt8} (h : decode chars = .ok bytes) :
    chars = encode .base58btc bytes ∨
      ∃ base ∈ [Base.base16, .base32, .base36], chars.map Char.toLower = encode base bytes := by
  unfold decode at h
  split at h
  -- After `f` or `F`, base16.
  iterate 2
    exact .inr ⟨.base16, by simp, by
      simp [encode, encodeData, Base.prefixChar, hex_of_decode h]⟩
  -- After `b` or `B`, base32.
  iterate 2
    exact .inr ⟨.base32, by simp, by
      simp [encode, encodeData, Base.prefixChar, base32_of_decode h]⟩
  -- After `k` or `K`, base36.
  iterate 2
    exact .inr ⟨.base36, by simp, by
      simp [encode, encodeData, Base.prefixChar, base36_of_decode h]⟩
  -- After `z`, base58btc, whose case is part of the encoding.
  · exact .inl (by simp [encode, encodeData, Base.prefixChar, base58_of_decode h])
  -- Any other text is refused.
  · cases h
  · cases h

end EthLib.Networking.Encoding.Multibase
