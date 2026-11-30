module

public import EthLib.Cryptography.Sphincs.TweakableHash
public import EthLib.Cryptography.Proofs.HashSig

/-!
# Proofs: the leanSPHINCS tweakable hash

A hash input determines its `PK.seed`, its address and its payload.

So two calls hash the same bytes only when they are the same call.

With the address proofs, distinct call sites of one key never hash the same input.

With a hash `f`, a call is the first `n` bytes of `f` on the bytes of `PK.seed | ADRS | M`.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs

open EthLib.Cryptography.Sphincs.Constants

/-- `PK.seed | ADRS | M` determines `PK.seed`, `ADRS` and `M`. -/
theorem thInput_inj {pkSeed pkSeed' : PkSeed} {a a' : Adrs} {m m' : ByteArray}
    (h : thInput pkSeed a m = thInput pkSeed' a' m') : pkSeed = pkSeed' ∧ a = a' ∧ m = m' := by
  -- The first 48 bytes are the two fixed-size prefixes, the rest is the payload.
  obtain ⟨hpre, hm⟩ := HashSig.byteArray_append_inj h (by simp)
  obtain ⟨hseed, ha⟩ := HashSig.byteArray_append_inj hpre (by simp)
  exact ⟨Base.packBytes_injective hseed, Base.packBytes_injective ha, hm⟩

/-- A hash input has the 48 bytes of `PK.seed | ADRS`, then the payload. -/
@[simp] theorem size_thInput (pkSeed : PkSeed) (a : Adrs) (m : ByteArray) :
    (thInput pkSeed a m).size = PREFIX_LEN + m.size := by
  simp only [thInput, ByteArray.size_append, Base.size_packBytes, PREFIX_LEN]

/-- A `PRF` input is `PK.seed | ADRS | SK.seed`, 80 bytes. -/
theorem size_thInput_seed (pkSeed : PkSeed) (a : Adrs) (skSeed : Seed) :
    (thInput pkSeed a (packBytes skSeed)).size = 80 := by
  rw [size_thInput, Base.size_packBytes]
  rfl

/-- Byte `i` of `Trunc_r(x)` is byte `i` of `x`. -/
@[simp] theorem getElem_trunc {k r : Nat} (x : Vector UInt8 k) (h : r ≤ k) (i : Nat) (hi : i < r) :
    (trunc r x h)[i] = x[i] := by
  simp [trunc]

/-- `Trunc_r(x)` is the first `r` bytes of `x`. -/
theorem toList_trunc {k r : Nat} (x : Vector UInt8 k) (h : r ≤ k) :
    (trunc r x h).toList = x.toList.take r := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi _
    simp

/-! ## The hash of a call -/

/-- The scheme's `H` is Keccak-256 over Keccak-f[1600], in the identity monad.

With another permutation in place of Keccak-f[1600], the same sponge gives the hash of a model. -/
theorem hashId_eq_keccak256With :
    hashId = Hash.Keccak.keccak256With (fun S => pure (Hash.Keccak.keccakF S)) :=
  rfl

/-- A hash input is `PK.seed`, then the address, then the payload. -/
theorem thInput_eq_append (pkSeed : PkSeed) (adrs : Adrs) (payload : ByteArray) :
    thInput pkSeed adrs payload = packBytes pkSeed ++ packBytes adrs ++ payload :=
  rfl

/-- The bytes of `PK.seed | ADRS | M`: the 16 of `PK.seed`, the 32 of `ADRS`, then those of `M`. -/
theorem toList_data_thInput (pkSeed : PkSeed) (adrs : Adrs) (payload : ByteArray) :
    (thInput pkSeed adrs payload).data.toList
      = pkSeed.toList ++ adrs.toList ++ payload.data.toList := by
  simp only [thInput, ByteArray.data_append, Array.toList_append]
  rfl

/-- The bytes of `n` digests, joined in order. -/
theorem toList_data_packDigests {n : Nat} (ds : Vector Digest n) :
    (packDigests ds).data.toList = ds.toList.flatMap Vector.toList := by
  rcases ds with ⟨arr, h⟩
  simp only [packDigests, packBytes, Vector.flatten, Vector.toList, Array.toList_flatten,
    Array.toList_map, List.flatMap, List.map_map, Function.comp_def]
  rfl

/-- `Th(PK.seed, ADRS, M)` with a hash `f` is the first 16 bytes of `f` on `PK.seed | ADRS | M`. -/
theorem th_run (f : ByteArray → Vector UInt8 32) (pkSeed : PkSeed) (adrs : Adrs)
    (payload : ByteArray) :
    (th (pureHash f) pkSeed adrs payload).run = trunc N (f (thInput pkSeed adrs payload)) :=
  rfl

/-- `PRF(PK.seed, SK.seed, ADRS)` is the tweakable hash of `SK.seed` at `ADRS`. -/
theorem prf_eq_th {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32))
    (pkSeed : PkSeed) (skSeed : Seed) (adrs : Adrs) :
    prf H pkSeed skSeed adrs = th H pkSeed adrs (packBytes skSeed) :=
  rfl

end EthLib.Cryptography.Sphincs
