module

public import EthLib.Base.Address
public import EthLib.Base.Proofs.U256

/-!
# Proofs: `Address`

An address and its number below 2^160 determine each other, and order each other alike.

An address survives the trip through a word.

A word read as an address keeps its value modulo 2^160.

The order on addresses is lawful, as an ordered map needs.
-/

@[expose] public section

namespace EthLib.Base

namespace Address

/-! ## The number of an address -/

/-- The number of an address is below 2^160. -/
theorem toNat_lt (a : Address) : a.toNat < 2 ^ 160 := by
  have h := ByteOrder.ofBE_lt a.toList
  rwa [Vector.length_toList] at h

/-- The address of a number encodes the number modulo 2^160. -/
theorem toNat_ofNat (n : Nat) : (Address.ofNat n).toNat = n % 2 ^ 160 :=
  ByteOrder.ofBE_toBE 20 n

/-- The address of a number below 2^160 encodes that number. -/
theorem toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 160) : (Address.ofNat n).toNat = n :=
  ByteOrder.ofBE_toBE_of_lt h

/-- The address of the number of an address is that address. -/
@[simp] theorem ofNat_toNat (a : Address) : Address.ofNat a.toNat = a :=
  ByteOrder.toBE_ofBE a

/-- Two addresses with one number are equal. -/
theorem toNat_injective : Function.Injective Address.toNat := fun a b h => by
  rw [← ofNat_toNat a, ← ofNat_toNat b, h]

/-- Two addresses have one number exactly when they are equal. -/
@[simp] theorem toNat_inj {a b : Address} : a.toNat = b.toNat ↔ a = b :=
  toNat_injective.eq_iff

/-- Numbers order addresses as Lean core does: byte by byte, from the first byte. -/
theorem compare_toNat (a b : Address) : compare a.toNat b.toNat = compare a b := by
  show _ = Vector.compareLex compare a b
  rw [Vector.compareLex_eq_compareLex_toList]
  exact (ByteOrder.compare_eq_compare_ofBE (by simp)).symm

/-- One address has a smaller number than another exactly when it comes first byte by byte. -/
theorem toNat_lt_toNat {a b : Address} : a.toNat < b.toNat ↔ a < b := by
  rw [← Nat.compare_eq_lt, compare_toNat]
  exact Std.compare_eq_lt

/-! ## The word of an address -/

/-- The word of an address has the number of the address as its value. -/
theorem toNat_toU256 (a : Address) : a.toU256.toNat = a.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans (toNat_lt a) (by decide))

/-- The word of an address is below `2^160`. -/
theorem toNat_toU256_lt (a : Address) : a.toU256.toNat < 2 ^ 160 := by
  rw [toNat_toU256]
  exact toNat_lt a

/-- The word of the address of a number is the number modulo 2^160. -/
theorem toNat_toU256_ofNat (n : Nat) : (Address.ofNat n).toU256.toNat = n % 2 ^ 160 := by
  rw [toNat_toU256, toNat_ofNat]

end Address

/-- The masked address is the word written on 20 bytes. -/
theorem toList_toAddressMasked (w : U256) :
    (toAddressMasked w).toList = (ByteOrder.toBE 20 w.toNat).toList := by
  rw [toAddressMasked, Vector.toList_drop, U256.toList_toBeBytes]
  -- The 32 bytes are 12 high bytes, then the word written on 20 bytes.
  rw [show 32 = 12 + 20 from rfl, ByteOrder.toList_toBE_add]
  exact List.drop_left' (ByteOrder.length_toList_toBE _ _)

/-- Masking the word of an address gives the address back. -/
theorem toAddressMasked_toU256 (a : Address) : toAddressMasked a.toU256 = a := by
  apply Vector.toList_inj.mp
  have h := ByteOrder.toList_toBE_ofBE a.toList
  rw [Vector.length_toList] at h
  rw [toList_toAddressMasked, Address.toNat_toU256, Address.toNat, h]

/-- The word of a masked address is the word modulo 2^160. -/
theorem toNat_toU256_toAddressMasked (w : U256) :
    (toAddressMasked w).toU256.toNat = w.toNat % 2 ^ 160 := by
  rw [Address.toNat_toU256, Address.toNat, toList_toAddressMasked, ByteOrder.ofBE_toBE]

/-- Two addresses with the same word are equal. -/
theorem Address.toU256_injective : Function.Injective Address.toU256 := by
  intro a b h
  rw [← toAddressMasked_toU256 a, ← toAddressMasked_toU256 b, h]

/-! ## The order

Lean core compares two addresses byte by byte, from the first byte.

These checks fail if core stops giving that order the laws an ordered map needs. -/

example : Std.TransOrd Address := inferInstance

example : Std.LawfulEqOrd Address := inferInstance

end EthLib.Base
