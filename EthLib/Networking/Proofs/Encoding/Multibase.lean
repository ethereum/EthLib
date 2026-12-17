module

public import EthLib.Networking.Encoding.Multibase
public import EthLib.Base.Proofs.Hex
public import EthLib.Networking.Proofs.Encoding.Base32
public import EthLib.Networking.Proofs.Encoding.Base36
public import EthLib.Networking.Proofs.Encoding.Base58

/-!
# Proofs: each base that EthLib writes reads back

The decoder reads every multibase text that the encoder writes, in each of its bases.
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

end EthLib.Networking.Encoding.Multibase
