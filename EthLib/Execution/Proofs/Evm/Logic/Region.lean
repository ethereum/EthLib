module

public import EthLib.Execution.Proofs.Evm.Logic.Copy

/-!
# Proofs: ranges of memory that hold known bytes

A specification often cares about a few ranges of memory, not about every byte of it.

A range holds known bytes when memory covers the whole range and the range reads as those bytes.

So a specification can track only the size of memory and the ranges it cares about.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (U256 byteAtOrZero byteAtOrZero_of_size_le eq_of_byteAtOrZero)

/-- Memory covers the range of `bytes` from `start`, and the range reads as `bytes`. -/
def Holds (memory : ByteArray) (start : Nat) (bytes : ByteArray) : Prop :=
  start + bytes.size ≤ memory.size ∧ memoryReadBytes memory start bytes.size = bytes

/-- A whole memory holds itself from offset 0. -/
theorem holds_self (memory : ByteArray) : Holds memory 0 memory :=
  ⟨by omega, memoryReadBytes_whole⟩

/-- Memory holds no bytes from an offset within it. -/
theorem holds_empty {memory : ByteArray} {start : Nat} (h : start ≤ memory.size) :
    Holds memory start .empty :=
  ⟨by simpa using h, by simp [memoryReadBytes]⟩

/-- A write within memory holds the written bytes. -/
theorem holds_memoryWrite {memory value : ByteArray} {start : Nat}
    (h : start + value.size ≤ memory.size) : Holds (memoryWrite memory start value) start value :=
  ⟨by rw [size_memoryWrite h]; exact h, memoryReadBytes_memoryWrite h⟩

namespace Holds

variable {memory bytes : ByteArray} {start : Nat}

/-- A write within memory keeps a range that it does not touch. -/
theorem memoryWrite_of_disjoint (h : Holds memory start bytes) {value : ByteArray} {s : Nat}
    (hw : s + value.size ≤ memory.size)
    (hd : start + bytes.size ≤ s ∨ s + value.size ≤ start) :
    Holds (memoryWrite memory s value) start bytes :=
  ⟨by rw [size_memoryWrite hw]; exact h.1, by
    rw [memoryReadBytes_memoryWrite_of_disjoint hw hd]; exact h.2⟩

/-- Each byte of the range is the byte of `bytes`. -/
theorem byteAtOrZero_eq (h : Holds memory start bytes) {i : Nat} (hi : i < bytes.size) :
    byteAtOrZero memory (start + i) = byteAtOrZero bytes i := by
  have := byteAtOrZero_memoryReadBytes h.1 i
  rw [h.2, ite_eq_left hi] at this
  exact this.symm

/-- A range holds bytes when each of its bytes in memory is the byte of `bytes`. -/
theorem of_byteAtOrZero (fit : start + bytes.size ≤ memory.size)
    (h : ∀ i < bytes.size, byteAtOrZero memory (start + i) = byteAtOrZero bytes i) :
    Holds memory start bytes := by
  refine ⟨fit, eq_of_byteAtOrZero (size_memoryReadBytes fit) fun i => ?_⟩
  rw [byteAtOrZero_memoryReadBytes fit]
  split
  · exact h i ‹_›
  · exact (byteAtOrZero_of_size_le (by omega)).symm

/-- Growth keeps every range. -/
theorem memoryExtend (h : Holds memory start bytes) (n : Nat) :
    Holds (memoryExtend memory n) start bytes :=
  of_byteAtOrZero (by rw [size_memoryExtend]; have := h.1; omega) fun i hi => by
    rw [byteAtOrZero_memoryExtend]
    exact h.byteAtOrZero_eq hi

/-- Two adjacent ranges that hold bytes hold their concatenation, in order. -/
theorem append (h₁ : Holds memory start bytes) {more : ByteArray}
    (h₂ : Holds memory (start + bytes.size) more) : Holds memory start (bytes ++ more) := by
  refine of_byteAtOrZero (by rw [ByteArray.size_append]; have := h₂.1; omega) fun i hi => ?_
  rw [EthLib.Base.byteAtOrZero_append]
  split
  · exact h₁.byteAtOrZero_eq ‹_›
  · rw [ByteArray.size_append] at hi
    have := h₂.byteAtOrZero_eq (i := i - bytes.size) (by omega)
    rwa [show start + bytes.size + (i - bytes.size) = start + i by omega] at this

/-- A range that holds two blocks of bytes holds the first one from its start. -/
theorem left {more : ByteArray} (h : Holds memory start (bytes ++ more)) :
    Holds memory start bytes := by
  have fit := h.1
  rw [ByteArray.size_append] at fit
  refine of_byteAtOrZero (by omega) fun i hi => ?_
  rw [h.byteAtOrZero_eq (by rw [ByteArray.size_append]; omega), EthLib.Base.byteAtOrZero_append, ite_eq_left hi]

/-- A range that holds two blocks of bytes holds the second one after the first. -/
theorem right {more : ByteArray} (h : Holds memory start (bytes ++ more)) :
    Holds memory (start + bytes.size) more := by
  have fit := h.1
  rw [ByteArray.size_append] at fit
  refine of_byteAtOrZero (by omega) fun i hi => ?_
  have := h.byteAtOrZero_eq (i := bytes.size + i) (by rw [ByteArray.size_append]; omega)
  rw [EthLib.Base.byteAtOrZero_append, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this
  rwa [Nat.add_assoc]

/-- A part of a range that holds bytes holds the same part of the bytes. -/
theorem read (h : Holds memory start bytes) {offset length : Nat}
    (hfit : offset + length ≤ bytes.size) :
    Holds memory (start + offset) (memoryReadBytes bytes offset length) := by
  have hsize := size_memoryReadBytes hfit
  refine of_byteAtOrZero (by rw [hsize]; have := h.1; omega) fun i hi => ?_
  rw [hsize] at hi
  rw [byteAtOrZero_memoryReadBytes hfit, ite_eq_left hi, Nat.add_assoc]
  exact h.byteAtOrZero_eq (by omega)

/-- A write within a range that holds bytes makes the range hold those bytes with the same write.

The write may cover any part of the range, from none of it to all of it. -/
theorem memoryWrite_within (h : Holds memory start bytes) {value : ByteArray} {s : Nat}
    (hs : start ≤ s) (hw : s + value.size ≤ start + bytes.size) :
    Holds (memoryWrite memory s value) start (memoryWrite bytes (s - start) value) := by
  have fit := h.1
  have hb : s - start + value.size ≤ bytes.size := by omega
  have hm : s + value.size ≤ memory.size := by omega
  refine of_byteAtOrZero (by rw [size_memoryWrite hb, size_memoryWrite hm]; exact fit)
    fun i hi => ?_
  rw [size_memoryWrite hb] at hi
  rw [byteAtOrZero_memoryWrite hm, byteAtOrZero_memoryWrite hb]
  by_cases hin : s ≤ start + i ∧ start + i < s + value.size
  · rw [ite_eq_left hin, ite_eq_left (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hin, ite_eq_right (by omega)]
    exact h.byteAtOrZero_eq hi

/-- A range that holds the bytes of a word reads as that word. -/
theorem loadWord {word : U256} (h : Holds memory start (wordBytes word)) :
    loadWord (memoryReadBytes memory start 32) 0 32 = word := by
  have hsize := size_wordBytes word
  have h2 := h.2
  rw [hsize] at h2
  have hw := loadWord_memoryWrite_wordBytes (memory := wordBytes word) (start := 0) word
    (by simp [size_wordBytes])
  rwa [memoryWrite_whole rfl, ← hsize, memoryReadBytes_whole, hsize, ← h2] at hw

end Holds

/-! ## The growth of memory

Memory grows in whole words, up to the greatest end of a range that an instruction touches.
-/

/-- A range of no bytes grows nothing and costs nothing. -/
theorem extendMemory_of_length_eq_zero (size : Nat) (start : U256) :
    extendMemory size [(start, 0)] = { cost := 0, expandBy := 0 } :=
  extendMemory_cons_zero size start []

/-- A range of some bytes past memory grows it to the rounded end of the range.

The size of memory must be a multiple of 32.

The growth costs the price of the new size minus the price of the old size. -/
theorem extendMemory_of_lt {size : Nat} {start length : U256} (hmod : size % 32 = 0)
    (hz : length ≠ 0) (h : size < start.toNat + length.toNat) :
    extendMemory size [(start, length)] =
      { cost := memoryGasCost (ceil32 (start.toNat + length.toNat)) - memoryGasCost size
        expandBy := ceil32 (start.toNat + length.toNat) - size } := by
  have hup := le_ceil32 (start.toNat + length.toNat)
  have hz' : ¬length = 0#256 := hz
  have grows : ¬ceil32 (start.toNat + length.toNat) ≤ size := by omega
  simp [extendMemory, hz', ceil32_of_mod hmod, grows]

/-- The size of memory after the growth for a range, from a size that is a multiple of 32.

It is the greater of the old size and the rounded end of a range that is not empty. -/
theorem size_memoryExtend_extendMemory {memory : ByteArray} {start length : U256}
    (hmod : memory.size % 32 = 0) (hz : length ≠ 0) :
    (memoryExtend memory (extendMemory memory.size [(start, length)]).expandBy).size =
      max memory.size (ceil32 (start.toNat + length.toNat)) := by
  rw [size_memoryExtend]
  by_cases h : memory.size < start.toNat + length.toNat
  · rw [extendMemory_of_lt hmod hz h]
    have := le_ceil32 (start.toNat + length.toNat)
    simp only
    omega
  · rw [extendMemory_of_le (by omega)]
    have := ceil32_le hmod (Nat.le_of_not_lt h)
    simp only
    omega

/-- Growth then a write past a range keeps the bytes of the range. -/
theorem Holds.extend_write {M bytes value : ByteArray} {s t e : Nat} (h : Holds M s bytes)
    (hfit : t + value.size ≤ M.size + e) (hd : s + bytes.size ≤ t) :
    Holds (memoryWrite (EthLib.Execution.Evm.memoryExtend M e) t value) s bytes :=
  (h.memoryExtend e).memoryWrite_of_disjoint (by rw [size_memoryExtend]; exact hfit) (.inl hd)

/-- Growth then a write holds the written bytes. -/
theorem holds_extend_write {M value : ByteArray} {t e : Nat} (hfit : t + value.size ≤ M.size + e) :
    Holds (memoryWrite (memoryExtend M e) t value) t value :=
  holds_memoryWrite (by rw [size_memoryExtend]; exact hfit)

section Mstore8

open EthLib.Execution.State (TransactionState)

variable {fork : EthLib.Base.Fork} {message : Message fork} {returnData : ByteArray}

/-- MSTORE8 within memory, followed by a specification from the frame after it, for 3 gas. -/
theorem mstore8_within {code : ByteArray} {pc t : Nat} {start value : U256}
    {rest : List U256} {M : ByteArray} {gas : Nat} {S : TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop} (hlt : pc < code.size) (hbyte : code[pc] = 0x53)
    (ht : start.toNat = t) (hfit : t + 1 ≤ M.size) (hgas : 3 ≤ gas)
    (next : Spec fork (At code message (pc + 1) rest (memoryWrite M t ⟨#[UInt8.ofNat value.toNat]⟩)
      (gas - 3) S ss returnData) Q) :
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have hle : extendMemory M.size [(start, 1)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [ht]; exact hfit)
  refine Triple.seq (mstore8 hlt hbyte (by rw [hle]; omega)) ?_
  rw [hle]
  dsimp only
  rw [memoryExtend_zero, ht, Nat.add_zero]
  exact next

/-- MSTORE8 of a byte just before the bytes `l`, followed by a specification after it. -/
theorem mstore8_step {code : ByteArray} {pc t s : Nat} {start value : U256}
    -- Take the rest of the stack, memory, the bytes `R` and `l`, the gas and the state.
    {rest : List U256} {M R : ByteArray} {l : List UInt8} {gas : Nat} {S : TransactionState}
    -- Take the substate and the postcondition.
    {ss : Substate} {Q : Evm fork Nat → Prop}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is MSTORE8.
    (hbyte : code[pc] = 0x53)
    -- The offset on the stack is `t`.
    (ht : start.toNat = t)
    -- Memory holds `R` from offset 0.
    (hR : Holds M 0 R)
    -- The bytes `R` end before the byte at `t`.
    (hRs : R.size ≤ t)
    -- Memory holds `l` from `s`.
    (hD : Holds M s ⟨l.toArray⟩)
    -- The bytes `l` start at the byte after `t`.
    (hs : t + 1 = s)
    -- The frame has at least 3 gas.
    (hgas : 3 ≤ gas)
    -- After the step, `Q` holds from each memory of that size with `R`, and the byte then `l`.
    (next : ∀ M', Holds M' 0 R → Holds M' t ⟨(UInt8.ofNat value.toNat :: l).toArray⟩ →
      M'.size = M.size → Spec fork (At code message (pc + 1) rest M' (gas - 3) S ss returnData) Q) :
    -- The specification holds from the frame before the step.
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  subst hs
  have h1 : (⟨#[UInt8.ofNat value.toNat]⟩ : ByteArray).size = 1 := rfl
  have hw : t + (⟨#[UInt8.ofNat value.toNat]⟩ : ByteArray).size ≤ M.size := by
    have := hD.1
    omega
  refine mstore8_within hlt hbyte ht (by omega) hgas
    (next _ (hR.memoryWrite_of_disjoint hw (.inl (by omega))) ?_ (size_memoryWrite hw))
  have h := (holds_memoryWrite hw).append (hD.memoryWrite_of_disjoint hw (.inr (by omega)))
  have e : (⟨#[UInt8.ofNat value.toNat]⟩ : ByteArray) ++ ⟨l.toArray⟩ =
      ⟨(UInt8.ofNat value.toNat :: l).toArray⟩ := by
    apply ByteArray.ext
    simp
  rw [e] at h
  exact h

end Mstore8

end EthLib.Execution.Evm.Logic
