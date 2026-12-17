module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue
import EthLib.Execution.Proofs.Blocks.SystemCall.AddPath

/-!
# Proofs: the little-endian write of an amount in the system call of a request contract

The records of EIP-7002 and EIP-8282 hold an amount in gwei as 8 bytes, little-endian.

The queue holds it big-endian, inside a word, so the system call writes its bytes one by one.

The codes of both contracts write them with the same 64 bytes.

The theorem here runs those bytes once, for every code that holds them, at any offset.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.RequestQueue

open EthLib.Base (Fork U256 byteAtOrZero_extract)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The 64 bytes that write the low 8 bytes of a word little-endian, the first byte highest.

From the offset `p` and the word `x` on the stack, each of 7 runs of 9 bytes shifts `x` right.

It writes the low byte of the result at an offset from `p`, from 7 down to 1.

The last byte writes the low byte of `x` itself at `p`. -/
def AMOUNT_BYTES_NUMBER : Nat :=
  0x8160381c81600701538160301c81600601538160281c81600501538160201c81600401538160181c816003015381 *
    256 ^ 18 + 0x60101c81600201538160081c816001015353

/-- A code holds the 64 bytes of the little-endian write from the offset `o`. -/
structure AmountBytesCode (code : ByteArray) (o : Nat) : Prop where
  -- The bytes lie inside the code.
  size_le : o + 64 ≤ code.size
  -- Each of them is the byte of the write.
  byte : ∀ i (h : o + i < code.size), i < 64 →
    code[o + i] = NatCode.natByte AMOUNT_BYTES_NUMBER 64 i

namespace AmountBytesCode

/-- A code stored as a number holds the bytes of the write, by a check of its bytes. -/
theorem byte_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len o AMOUNT_BYTES_NUMBER 64 [] = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), i < 64 →
      (NatCode.ofNat n len)[o + i] = NatCode.natByte AMOUNT_BYTES_NUMBER 64 i :=
  fun _ h hi => getElem_of_holdsExcept hcheck h hi (by simp)

end AmountBytesCode

/-- Bytes 16 to 23 of a word, as the word over powers of 256, modulo 256. -/
theorem extract_amount (v : U256) : (wordBytes v).extract 16 24 =
    ⟨[UInt8.ofNat (v.toNat / 256 ^ 15), UInt8.ofNat (v.toNat / 256 ^ 14),
      UInt8.ofNat (v.toNat / 256 ^ 13), UInt8.ofNat (v.toNat / 256 ^ 12),
      UInt8.ofNat (v.toNat / 256 ^ 11), UInt8.ofNat (v.toNat / 256 ^ 10),
      UInt8.ofNat (v.toNat / 256 ^ 9), UInt8.ofNat (v.toNat / 256 ^ 8)].toArray⟩ := by
  refine EthLib.Base.eq_of_byteAtOrZero (by rw [ByteArray.size_extract, size_wordBytes]; rfl)
    fun j => ?_
  rw [byteAtOrZero_extract, size_wordBytes]
  by_cases hj : j < 8
  · rw [ite_eq_left (by omega), byteAtOrZero_wordBytes _ (by omega)]
    obtain _ | _ | _ | _ | _ | _ | _ | _ | j := j
    all_goals first | rfl | omega
  · rw [ite_eq_right (by omega), EthLib.Base.byteAtOrZero_of_size_le (by
      show 8 ≤ j
      omega)]

/-- Bytes 24 to 31 of a word, its low 8 bytes, as the word over powers of 256, modulo 256. -/
theorem extract_wordBytes_low (x : U256) : (wordBytes x).extract 24 32 =
    ⟨[UInt8.ofNat (x.toNat / 256 ^ 7), UInt8.ofNat (x.toNat / 256 ^ 6),
      UInt8.ofNat (x.toNat / 256 ^ 5), UInt8.ofNat (x.toNat / 256 ^ 4),
      UInt8.ofNat (x.toNat / 256 ^ 3), UInt8.ofNat (x.toNat / 256 ^ 2),
      UInt8.ofNat (x.toNat / 256 ^ 1), UInt8.ofNat (x.toNat / 256 ^ 0)].toArray⟩ := by
  refine EthLib.Base.eq_of_byteAtOrZero (by rw [ByteArray.size_extract, size_wordBytes]; rfl)
    fun j => ?_
  rw [byteAtOrZero_extract, size_wordBytes]
  by_cases hj : j < 8
  · rw [ite_eq_left (by omega), byteAtOrZero_wordBytes _ (by omega)]
    obtain _ | _ | _ | _ | _ | _ | _ | _ | j := j
    all_goals first | rfl | omega
  · rw [ite_eq_right (by omega), EthLib.Base.byteAtOrZero_of_size_le (by
      show 8 ≤ j
      omega)]

/-- The low 8 bytes of a word shifted right by 64 bits are its bytes 16 to 23. -/
theorem extract_wordBytes_shr (v : U256) :
    (wordBytes (bitwiseShr 64#256 v)).extract 24 32 = (wordBytes v).extract 16 24 := by
  rw [extract_wordBytes_low, extract_amount]
  simp only [toNat_bitwiseShr, BitVec.reduceToNat, Nat.div_div_eq_div_mul]

/-- The bytes of the shifts of a word by 0 to 56 bits are its low 8 bytes, in reverse order. -/
private theorem bytes_shr (x : U256) (b : ByteArray) :
    (⟨(UInt8.ofNat x.toNat :: UInt8.ofNat (bitwiseShr 8#256 x).toNat ::
      UInt8.ofNat (bitwiseShr 16#256 x).toNat :: UInt8.ofNat (bitwiseShr 24#256 x).toNat ::
      UInt8.ofNat (bitwiseShr 32#256 x).toNat :: UInt8.ofNat (bitwiseShr 40#256 x).toNat ::
      UInt8.ofNat (bitwiseShr 48#256 x).toNat :: UInt8.ofNat (bitwiseShr 56#256 x).toNat ::
      b.data.toList).toArray⟩ : ByteArray) =
      ⟨((wordBytes x).extract 24 32).data.reverse⟩ ++ b := by
  rw [extract_wordBytes_low]
  apply ByteArray.ext
  simp [toNat_bitwiseShr]

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

set_option hygiene false in
/-- Runs one step of the write, from the facts of the code. -/
local macro "amount_step" : tactic => `(tactic| evm_step [hc.byte, hl, hpush, Nat.add_assoc,
  AMOUNT_BYTES_NUMBER])

set_option hygiene false in
/-- Proves a fact about a byte of the write, from the facts of the code. -/
local macro "amount_code" : tactic => `(tactic| evm_code [hc.byte, hl, Nat.add_assoc,
  AMOUNT_BYTES_NUMBER])

/-- From `o`, the code writes the low 8 bytes of a word `x`, little-endian, from offset `t`. -/
theorem AmountBytesCode.spec {code : ByteArray} {o t : Nat} {p x : U256} {rest : List U256}
    {M R D : ByteArray} {gas : Nat} {S : TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    -- The fork is Constantinople or later, which has SHR.
    (hfork : .constantinople ≤ fork)
    -- The code holds the write from `o`.
    (hc : AmountBytesCode code o)
    -- The word `p` is the offset `t`.
    (hp : p.toNat = t)
    -- The 8 bytes from `t` lie below `2^256`, so no offset of the write wraps.
    (ht : t + 8 < 2 ^ 256)
    -- Memory holds `R` from offset 0.
    (hR : Holds M 0 R)
    -- The bytes `R` number `t`, so the 8 bytes go right after them.
    (hRs : R.size = t)
    -- Memory already covers the 8 bytes, and holds `D` right after them.
    (hD : Holds M (t + 8) D)
    -- The stack has room for 3 words more.
    (hrest : rest.length + 5 ≤ 1024)
    -- The frame has at least 150 gas.
    (hgas : 150 ≤ gas)
    -- When memory `M'` of the same size holds `R`, the 8 bytes and `D`, the code goes on.
    (next : ∀ M', Holds M' 0 (R ++ ⟨((wordBytes x).extract 24 32).data.reverse⟩ ++ D) →
      M'.size = M.size →
      Spec fork (At code message (o + 64) rest M' (gas - 150) S ss returnData) Q) :
    -- Then the code from `o`, with `p` and `x` above `rest` on the stack, ends in `Q`.
    Spec fork (At code message o (p :: x :: rest) M gas S ss returnData) Q := by
  have hl : ∀ i, i < 64 → o + i < code.size := fun _ h => by have := hc.size_le; omega
  -- The data of each PUSH1 of the write is the byte after it.
  have hpush : ∀ k, k < 63 → pushData code (o + k) 1 =
      BitVec.ofNat 256 (NatCode.natByte AMOUNT_BYTES_NUMBER 64 (k + 1)).toNat := fun k hk => by
    have h1 : o + k + 1 < code.size := by have := hl (k + 1) (by omega); omega
    rw [AddPathCode.pushData_one h1]
    simp only [Nat.add_assoc]
    rw [hc.byte (k + 1) _ (by omega)]
  have hD0 : Holds M (t + 7 + 1) ⟨D.data.toList.toArray⟩ := by
    simpa only [Array.toArray_toList] using hD
  rw [show o = o + 0 from rfl]
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR
    (by omega) hD0 (by omega) (by omega) fun M1 hR1 hD1 hs1 => ?_
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR1
    (by omega) hD1 (by omega) (by omega) fun M2 hR2 hD2 hs2 => ?_
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR2
    (by omega) hD2 (by omega) (by omega) fun M3 hR3 hD3 hs3 => ?_
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR3
    (by omega) hD3 (by omega) (by omega) fun M4 hR4 hD4 hs4 => ?_
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR4
    (by omega) hD4 (by omega) (by omega) fun M5 hR5 hD5 hs5 => ?_
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR5
    (by omega) hD5 (by omega) (by omega) fun M6 hR6 hD6 hs6 => ?_
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  amount_step
  refine mstore8_step (by amount_code) (by amount_code) (toNat_add_ofNat_of_lt hp (by omega)) hR6
    (by omega) hD6 (by omega) (by omega) fun M7 hR7 hD7 hs7 => ?_
  refine mstore8_step (by amount_code) (by amount_code) hp hR7 (by omega) hD7 (by omega) (by omega)
    fun M8 hR8 hD8 hs8 => ?_
  -- The eight bytes are the low 8 bytes of `x`, in reverse order.
  rw [bytes_shr] at hD8
  rw [show o + 62 + 1 + 1 = o + 64 by omega, show gas - 144 - 3 - 3 = gas - 150 by omega]
  refine next M8 ?_ (by omega)
  have h := hR8.append (by rw [Nat.zero_add, hRs]; exact hD8)
  simpa only [ByteArray.append_assoc] using h

end EthLib.Execution.Blocks.RequestQueue
