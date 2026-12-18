module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.U256
public import EthLib.Execution.Evm.Instructions.MemoryData
public import EthLib.Execution.Proofs.Evm.Instructions.StackOnly
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Instructions.MemoryData`

This file covers the instructions that move bytes to and from memory.

The bytes come from or go to the stack, call data, code, return data or memory itself.

None of them changes the message, the state or the substate of the frame.

MSTORE, MSTORE8, MCOPY, CALLDATACOPY, CODECOPY and RETURNDATACOPY set each byte of their range.

They keep every other byte of memory.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 ByteOrder.ofBE ByteOrder.toBE byteAtOrZero byteAtOrZero_append_zeros
  byteAtOrZero_eq_getD byteAtOrZero_mk ByteOrder.ofBE_lt ByteOrder.toList_toBE_add
  ByteOrder.toList_toBE_ofBE_of_length)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A word has 32 bytes. -/
theorem size_wordBytes (word : U256) : (wordBytes word).size = 32 := by
  simp [wordBytes, ← ByteArray.size_data]

/-- The 32 bytes of a word: its high part on `a` bytes, then its low part on `b` bytes. -/
theorem wordBytes_eq_append (w : U256) {a b : Nat} (h : a + b = 32) :
    wordBytes w = ⟨(ByteOrder.toBE a (w.toNat / 256 ^ b)).toArray⟩ ++
      ⟨(ByteOrder.toBE b w.toNat).toArray⟩ := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  show (ByteOrder.toBE 32 w.toNat).toArray = _
  rw [← h]
  apply Array.toList_inj.mp
  rw [Array.toList_append]
  exact ByteOrder.toList_toBE_add a b w.toNat

/-- Byte `i` of a word is the word over `256 ^ (31 - i)`, modulo 256. -/
theorem byteAtOrZero_wordBytes (w : U256) {i : Nat} (hi : i < 32) :
    EthLib.Base.byteAtOrZero (wordBytes w) i = UInt8.ofNat (w.toNat / 256 ^ (31 - i)) := by
  rw [wordBytes_eq_append w (a := i + 1) (b := 31 - i) (by omega), EthLib.Base.byteAtOrZero_append]
  generalize w.toNat / 256 ^ (31 - i) = n
  have hs : (⟨(EthLib.Base.ByteOrder.toBE (i + 1) n).toArray⟩ : ByteArray).size = i + 1 := by
    simp [ByteArray.size]
  rw [hs, ite_eq_left (by omega), EthLib.Base.byteAtOrZero_eq_getD]
  -- The last of the `i + 1` bytes is the low byte of `n`.
  show (EthLib.Base.ByteOrder.toBE (i + 1) n).toArray.getD i 0 = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Option.getD_some,
    Vector.getElem_toArray, EthLib.Base.ByteOrder.getElem_toBE (by omega)]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  exact UInt8.ofNat_mod_size

/-- The word of 32 bytes that a write of a word puts in memory is that word.

So a word that MSTORE writes reads back whole with MLOAD at the same offset. -/
theorem loadWord_memoryWrite_wordBytes {memory : ByteArray} {start : Nat} (word : U256)
    (h : start + 32 ≤ memory.size) :
    loadWord (memoryReadBytes (memoryWrite memory start (wordBytes word)) start 32) 0 32 =
      word := by
  have hsize := size_wordBytes word
  rw [← hsize, memoryReadBytes_memoryWrite (by omega), loadWord, bufferRead_zero_size]
  have bytes : (wordBytes word).data.toList = (ByteOrder.toBE 32 word.toNat).toList :=
    EthLib.Base.U256.toList_toBeBytes word
  have small : word.toNat < 256 ^ 32 := by
    have := word.isLt
    rwa [show (2 : Nat) ^ 256 = 256 ^ 32 by decide] at this
  rw [bytes, EthLib.Base.ByteOrder.ofBE_toBE_of_lt small]
  apply BitVec.eq_of_toNat_eq
  simp

/-- MCOPY reads its source before it writes, so overlapping ranges copy the old bytes. -/
theorem memoryReadBytes_memoryWrite_memoryReadBytes {memory : ByteArray}
    {source destination length : Nat} (hs : source + length ≤ memory.size)
    (hd : destination + length ≤ memory.size) :
    memoryReadBytes (memoryWrite memory destination (memoryReadBytes memory source length))
        destination length =
      memoryReadBytes memory source length := by
  have hsize := size_memoryReadBytes hs
  have := memoryReadBytes_memoryWrite (memory := memory) (start := destination)
    (value := memoryReadBytes memory source length) (by omega)
  rwa [hsize] at this

/-- CALLDATALOAD reads the call data past its end as zeros. -/
theorem loadWord_append_zeros (data : ByteArray) (start size k : Nat) :
    loadWord (data ++ ByteArray.mk (Array.replicate k 0)) start size =
      loadWord data start size := by
  simp only [loadWord, bufferRead_eq, byteAtOrZero_append_zeros]

/-- RETURNDATACOPY that pays fails exactly when its range ends past the return data. -/
theorem returndatacopyStep_eq_error_iff {evm : Evm fork Meter} {start offset size : U256}
    {rest : List U256} {gas : Meter}
    -- The stack holds the start, the offset and the size of the copy, on top of `rest`.
    (h : evm.stack.val = start :: offset :: size :: rest)
    -- The frame pays the base price, the price per word and the growth of memory, and keeps `gas`.
    (paid : GasMeter.charge evm.gas
      (OPCODE_RETURNDATACOPY_BASE + OPCODE_RETURNDATACOPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost) = .ok gas) :
    -- The step fails with an out-of-bounds read of the return data, under the next condition.
    returndatacopyStep evm =
      .error (.outOfBoundsRead offset.toNat size.toNat evm.returnData.size) ↔
      -- This holds exactly when the size of the return data is less than the offset plus the size.
      evm.returnData.size < offset.toNat + size.toNat := by
  have hstack : evm.stack = ⟨start :: offset :: size :: rest, h ▸ evm.stack.property⟩ :=
    Subtype.ext h
  simp only [returndatacopyStep, popWord, chargeGas, hstack, Stack.pop]
  by_cases past : evm.returnData.size < offset.toNat + size.toNat <;>
    simp [paid, past, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Each instruction that moves bytes keeps the message, the state, the substate and the code. -/
theorem memoryDataStep_sameContext {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : memoryDataStep op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : SameContext evm after := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep
  case msize | calldatasize | codesize | returndatasize => exact readFrame_sameContext h
  case mload =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (((popWord_sameContext h1).trans (chargeGasAndMemory_sameContext h2)).trans
      (pushWord_sameContext h3)).advance
  case mstore | mstore8 =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have := ((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
      (chargeGasAndMemory_sameContext h3)
    exact ⟨this.message, this.state, this.substate, this.code⟩
  case calldataload =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (((popWord_sameContext h1).trans (chargeGas_sameContext h2)).trans
      (pushWord_sameContext h3)).advance
  case mcopy | calldatacopy | codecopy =>
    first
      | simp only [mcopyStep] at h
      | simp only [copyToMemory] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
      (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
    exact ⟨this.message, this.state, this.substate, this.code⟩
  case returndatacopy =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    simp only [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    · cases h
      have := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
        (popWord_sameContext h3)).trans (chargeGas_sameContext h4)
      exact ⟨this.message, this.state, this.substate, this.code⟩

/-! ## The bytes that each instruction leaves in memory -/

/-- MSTORE sets the 32 bytes from its start to the bytes of the word, and keeps every other byte.

Memory must start at a size that is a multiple of 32. -/
theorem byteAtOrZero_mstoreStep {evm after : Evm fork Meter} {start value : U256} {rest : List U256}
    (hstack : evm.stack.val = start :: value :: rest) (hmod : evm.memory.size % 32 = 0)
    (h : mstoreStep evm = .ok after) (i : Nat) :
    byteAtOrZero after.memory i =
      if start.toNat ≤ i ∧ i < start.toNat + 32 then
        byteAtOrZero (wordBytes value) (i - start.toNat)
      else byteAtOrZero evm.memory i := by
  unfold mstoreStep at h
  obtain ⟨⟨x, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨rfl, s1, m1, -⟩ := popWord_of_stack hstack h1
  obtain ⟨rfl, -, m2, -⟩ := popWord_of_stack s1 h2
  have hmod2 : e2.memory.size % 32 = 0 := by rw [m2, m1]; exact hmod
  have fit := le_size_chargeGasAndMemory hmod2 h3 (start, 32) (List.mem_singleton_self _) (by simp)
  simp only [advance]
  rw [byteAtOrZero_memoryWrite (by rw [size_wordBytes]; exact fit), size_wordBytes]
  split
  · rfl
  · rw [byteAtOrZero_chargeGasAndMemory h3, m2, m1]

/-- MSTORE8 sets the byte at its start to the lowest byte of the word, and keeps every other byte.

Memory must start at a size that is a multiple of 32. -/
theorem byteAtOrZero_mstore8Step {evm after : Evm fork Meter} {start value : U256}
    {rest : List U256}
    (hstack : evm.stack.val = start :: value :: rest) (hmod : evm.memory.size % 32 = 0)
    (h : mstore8Step evm = .ok after) (i : Nat) :
    byteAtOrZero after.memory i =
      if i = start.toNat then UInt8.ofNat value.toNat else byteAtOrZero evm.memory i := by
  unfold mstore8Step at h
  obtain ⟨⟨x, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨rfl, s1, m1, -⟩ := popWord_of_stack hstack h1
  obtain ⟨rfl, -, m2, -⟩ := popWord_of_stack s1 h2
  have hmod2 : e2.memory.size % 32 = 0 := by rw [m2, m1]; exact hmod
  have fit := le_size_chargeGasAndMemory hmod2 h3 (start, 1) (List.mem_singleton_self _) (by simp)
  have hone : ({ data := #[UInt8.ofNat value.toNat] } : ByteArray).size = 1 := rfl
  simp only [advance]
  rw [byteAtOrZero_memoryWrite (by rw [hone]; exact fit), hone]
  by_cases hi : i = start.toNat
  · subst hi
    simp [byteAtOrZero, hone, ByteArray.getElem_eq_getElem_data]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd (by omega) hi),
      ite_eq_right_iff.mpr (fun hc => absurd hc hi), byteAtOrZero_chargeGasAndMemory h3, m2, m1]

/-- MCOPY sets each byte of its destination range to the byte of the source range before the copy.

It keeps every other byte.

So an overlap of the two ranges copies the old bytes.

Memory must start at a size that is a multiple of 32. -/
theorem byteAtOrZero_mcopyStep {evm after : Evm fork Meter} {destination source length : U256}
    {rest : List U256} (hstack : evm.stack.val = destination :: source :: length :: rest)
    (hmod : evm.memory.size % 32 = 0) (h : mcopyStep evm = .ok after) (i : Nat) :
    byteAtOrZero after.memory i =
      if destination.toNat ≤ i ∧ i < destination.toNat + length.toNat then
        byteAtOrZero evm.memory (source.toNat + (i - destination.toNat))
      else byteAtOrZero evm.memory i := by
  unfold mcopyStep at h
  obtain ⟨⟨x, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨z, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨rfl, s1, m1, -⟩ := popWord_of_stack hstack h1
  obtain ⟨rfl, s2, m2, -⟩ := popWord_of_stack s1 h2
  obtain ⟨rfl, -, m3, -⟩ := popWord_of_stack s2 h3
  have hmem : ∀ j, byteAtOrZero e4.memory j = byteAtOrZero evm.memory j := fun j => by
    rw [byteAtOrZero_chargeGasAndMemory h4, m3, m2, m1]
  simp only [advance]
  by_cases hz : length = 0
  · subst hz
    simp [memoryReadBytes, memoryWrite, hmem]
    intro h1 h2
    omega
  · have hmod3 : e3.memory.size % 32 = 0 := by rw [m3, m2, m1]; exact hmod
    have fitSource := le_size_chargeGasAndMemory hmod3 h4 (source, length) (by simp) hz
    have fitDest := le_size_chargeGasAndMemory hmod3 h4 (destination, length) (by simp) hz
    simp only at fitSource fitDest
    have hsize := size_memoryReadBytes fitSource
    rw [byteAtOrZero_memoryWrite (by rw [hsize]; exact fitDest), hsize]
    split
    · rw [byteAtOrZero_memoryReadBytes fitSource,
        ite_eq_left_iff.mpr (fun hc => absurd (by omega) hc),
        hmem]
    · exact hmem i

/-- A copy to memory, as CALLDATACOPY and CODECOPY run, sets each byte of its range. -/
theorem byteAtOrZero_copyToMemory {base : Nat} {data : ByteArray} {evm after : Evm fork Meter}
    {start offset size : U256} {rest : List U256}
    -- The stack holds the start, the offset and the size of the copy, on top of `rest`.
    (hstack : evm.stack.val = start :: offset :: size :: rest)
    -- Memory starts at a size that is a multiple of 32.
    (hmod : evm.memory.size % 32 = 0)
    -- The copy succeeds with the frame `after`.
    (h : copyToMemory base data evm = .ok after) (i : Nat) :
    -- Byte `i` of memory after the copy is given by the two cases below.
    byteAtOrZero after.memory i =
      -- The first case is that byte `i` lies in the `size` bytes from `start`.
      if start.toNat ≤ i ∧ i < start.toNat + size.toNat then
        -- It is the byte of the source as far from the offset, or zero past the end of the source.
        byteAtOrZero data (offset.toNat + (i - start.toNat))
      -- The copy keeps every other byte.
      else byteAtOrZero evm.memory i := by
  unfold copyToMemory at h
  obtain ⟨⟨x, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨z, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨rfl, s1, m1, -⟩ := popWord_of_stack hstack h1
  obtain ⟨rfl, s2, m2, -⟩ := popWord_of_stack s1 h2
  obtain ⟨rfl, -, m3, -⟩ := popWord_of_stack s2 h3
  have hmem : ∀ j, byteAtOrZero e4.memory j = byteAtOrZero evm.memory j := fun j => by
    rw [byteAtOrZero_chargeGasAndMemory h4, m3, m2, m1]
  have hlen : ({ data := (bufferRead data offset.toNat size.toNat).toArray } : ByteArray).size =
      size.toNat := by simp [ByteArray.size, bufferRead_length]
  simp only [advance, bufferBytes_eq]
  by_cases hz : size = 0
  · subst hz
    have hw : memoryWrite e4.memory start.toNat
        ⟨(bufferRead data offset.toNat (0 : U256).toNat).toArray⟩ = e4.memory := by
      unfold memoryWrite
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hlen]; rfl))]
    rw [hw, hmem, ite_eq_right_iff.mpr (fun hc => absurd hc.2 (by have := hc.1; simp; omega))]
  · have hmod3 : e3.memory.size % 32 = 0 := by rw [m3, m2, m1]; exact hmod
    have fit := le_size_chargeGasAndMemory hmod3 h4 (start, size) (by simp) hz
    simp only at fit
    rw [byteAtOrZero_memoryWrite (by rw [hlen]; exact fit), hlen]
    split
    · rw [byteAtOrZero_bufferRead, ite_eq_left_iff.mpr (fun hc => absurd (by omega) hc)]
    · exact hmem i

/-- RETURNDATACOPY sets each byte of its range to the byte of the return data from the offset.

It keeps every other byte.

The range of the return data must fit, or the copy fails.

Memory must start at a size that is a multiple of 32. -/
theorem byteAtOrZero_returndatacopyStep {evm after : Evm fork Meter} {start offset size : U256}
    {rest : List U256} (hstack : evm.stack.val = start :: offset :: size :: rest)
    (hmod : evm.memory.size % 32 = 0) (h : returndatacopyStep evm = .ok after) (i : Nat) :
    byteAtOrZero after.memory i =
      if start.toNat ≤ i ∧ i < start.toNat + size.toNat then
        byteAtOrZero evm.returnData (offset.toNat + (i - start.toNat))
      else byteAtOrZero evm.memory i := by
  unfold returndatacopyStep at h
  obtain ⟨⟨x, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨z, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨rfl, s1, m1, d1⟩ := popWord_of_stack hstack h1
  obtain ⟨rfl, s2, m2, d2⟩ := popWord_of_stack s1 h2
  obtain ⟨rfl, -, m3, d3⟩ := popWord_of_stack s2 h3
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h4
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rename_i inside
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [advance]
    have hdata : e3.returnData = evm.returnData := by rw [d3, d2, d1]
    have hmem : e3.memory = evm.memory := by rw [m3, m2, m1]
    by_cases hz : size = 0
    · subst hz
      have hz0 : (0 : U256).toNat = 0 := rfl
      rw [show memoryReadBytes e3.returnData offset.toNat (0 : U256).toNat = .empty by
          simp [memoryReadBytes],
        show ∀ m : ByteArray, memoryWrite m start.toNat .empty = m from
          fun m => by simp [memoryWrite]]
      rw [byteAtOrZero_memoryExtend, hmem,
        ite_eq_right_iff.mpr (fun hc => absurd hc.2 (by have := hc.1; omega))]
    · have hcover := le_ceil32_add_expandBy e3.memory.size [(start, size)] (start, size)
        (List.mem_singleton_self _) hz
      rw [hmem, ceil32_of_mod hmod] at hcover
      have fitData : offset.toNat + size.toNat ≤ e3.returnData.size := Nat.le_of_not_gt inside
      have hsize := size_memoryReadBytes fitData
      rw [byteAtOrZero_memoryWrite (by rw [hsize, size_memoryExtend, hmem]; exact hcover), hsize]
      split
      · rw [byteAtOrZero_memoryReadBytes fitData,
          ite_eq_left_iff.mpr (fun hc => absurd (by omega) hc),
          hdata]
      · rw [byteAtOrZero_memoryExtend, hmem]

/-! ## Aligned word reads -/

/-- Encoding a 32-byte load gives exactly the bytes read from the buffer. -/
theorem toList_toBeBytes_loadWord (data : ByteArray) (start : Nat) :
    (U256.toBeBytes (loadWord data start 32)).toList = bufferRead data start 32 := by
  have hlen : (bufferRead data start 32).length = 32 := bufferRead_length data start 32
  have hlt : ByteOrder.ofBE (bufferRead data start 32) < 2 ^ 256 := by
    simpa [hlen] using ByteOrder.ofBE_lt (bufferRead data start 32)
  rw [U256.toList_toBeBytes, loadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ByteOrder.toList_toBE_ofBE_of_length hlen

private theorem loadWord_aligned_eq_bufferRead (data : ByteArray) (m : Nat) :
    ((List.range m).map fun i => loadWord data (32 * i) 32).flatMap
        (fun w => (U256.toBeBytes w).toList) = bufferRead data 0 (32 * m) := by
  induction m with
  | zero => simp [bufferRead_eq]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, Nat.mul_succ,
      bufferRead_add]
    simp [toList_toBeBytes_loadWord]

/-- Let the 32-byte reads at offsets `32 * i`, for `i < m`, cover the buffer.

Their big-endian bytes, joined, are then the buffer followed by zero padding. -/
theorem loadWord_aligned_eq_append_zeros (data : ByteArray) {m : Nat} (h : data.size ≤ 32 * m) :
    ((List.range m).map fun i => loadWord data (32 * i) 32).flatMap
        (fun w => (U256.toBeBytes w).toList) =
      data.data.toList ++ List.replicate (32 * m - data.size) 0 := by
  rw [loadWord_aligned_eq_bufferRead, bufferRead_eq_append_zeros h]

private theorem eq_of_loadWord_aligned_eq {n m : Nat} (hm : n ≤ 32 * m) (data data' : ByteArray)
    (hd : data.size = n) (hd' : data'.size = n)
    (hw : ∀ i, i < m → loadWord data (32 * i) 32 = loadWord data' (32 * i) 32) :
    data = data' := by
  have e1 := loadWord_aligned_eq_append_zeros data (m := m) (by omega)
  have e2 := loadWord_aligned_eq_append_zeros data' (m := m) (by omega)
  have hmap : ((List.range m).map fun i => loadWord data (32 * i) 32) =
      ((List.range m).map fun i => loadWord data' (32 * i) 32) :=
    List.map_congr_left fun i hi => hw i (List.mem_range.mp hi)
  rw [hmap, e2, hd, ← hd'] at e1
  exact ByteArray.ext (Array.toList_inj.mp (List.append_cancel_right e1).symm)

private theorem getD_replicate_zero (n k : Nat) :
    (List.replicate n (0 : UInt8))[k]?.getD 0 = 0 := by
  rw [List.getElem?_replicate]
  split <;> rfl

private theorem exists_ne_of_loadWord_aligned_short {n m : Nat} (hm : 32 * m < n) :
    ∃ data data' : ByteArray, data.size = n ∧ data'.size = n ∧ data ≠ data' ∧
      ∀ i, i < m → loadWord data (32 * i) 32 = loadWord data' (32 * i) 32 := by
  -- All zeros, against all zeros but a last byte of one: only that last byte differs.
  refine ⟨⟨(List.replicate n (0 : UInt8)).toArray⟩,
    ⟨(List.replicate (n - 1) (0 : UInt8) ++ [1]).toArray⟩, ?_, ?_, ?_, ?_⟩
  · simp [ByteArray.size]
  · simp [ByteArray.size]; omega
  · intro h
    have h2 := congrArg (fun d : ByteArray => byteAtOrZero d (n - 1)) h
    simp only [byteAtOrZero_mk] at h2
    have hl : (List.replicate n (0 : UInt8)).getD (n - 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]; exact getD_replicate_zero n (n - 1)
    have hr : (List.replicate (n - 1) (0 : UInt8) ++ [1]).getD (n - 1) 0 = 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    rw [hl, hr] at h2
    exact absurd h2 (by decide)
  · intro i hi
    unfold loadWord
    congr 2
    rw [bufferRead_eq, bufferRead_eq]
    apply List.map_congr_left
    intro j hj
    have hj' : j < 32 := List.mem_range.mp hj
    have hlt : 32 * i + j < n - 1 := by omega
    simp only [byteAtOrZero_mk]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), getD_replicate_zero, getD_replicate_zero]

/-- The 32-byte reads at offsets `32 * i`, for `i < m`, fix an `n`-byte buffer iff they cover it. -/
theorem loadWord_aligned_determine_iff (n m : Nat) :
    (∀ data data' : ByteArray, data.size = n → data'.size = n →
        (∀ i, i < m → loadWord data (32 * i) 32 = loadWord data' (32 * i) 32) →
        data = data') ↔
      wordCount n ≤ m := by
  constructor
  · intro h
    refine wordCount_le (Nat.le_of_not_lt fun hc => ?_)
    obtain ⟨d, d', hd, hd', hne, hw⟩ := exists_ne_of_loadWord_aligned_short hc
    exact hne (h d d' hd hd' hw)
  · intro hm data data' hd hd' hw
    have := le_wordCount n
    exact eq_of_loadWord_aligned_eq (by omega) data data' hd hd' hw

/-! ## CALLDATALOAD -/

/-- CALLDATALOAD on an offset: pay, then put the word of call data at the offset in its place. -/
theorem calldataloadStep_cons {evm : Evm fork Meter} {start : U256} {rest : List U256}
    (h : evm.stack.val = start :: rest) :
    calldataloadStep evm = (GasMeter.charge evm.gas OPCODE_CALLDATALOAD).map fun gas =>
      { evm with
        stack := ⟨loadWord evm.message.calldata start.toNat 32 :: rest,
          length_cons_le (dropped := [start]) h (by simp)⟩,
        gas, pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨start :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := start) (dropped := [start]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [calldataloadStep, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas OPCODE_CALLDATALOAD with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- With one counter of gas, CALLDATALOAD runs out of gas or replaces its offset with a word. -/
theorem calldataloadStep_cons_nat {evm : Evm fork Nat} {start : U256} {rest : List U256}
    -- The stack holds the offset on top of `rest`.
    (h : evm.stack.val = start :: rest) :
    -- CALLDATALOAD runs as below.
    calldataloadStep evm =
      -- With less gas than the price of the opcode, it runs out of gas.
      if evm.gas < OPCODE_CALLDATALOAD then .error .outOfGas
      -- Otherwise it succeeds with the frame below.
      else .ok { evm with
        -- The offset is replaced by the word of the 32 bytes of call data from the offset.
        stack := ⟨loadWord evm.message.calldata start.toNat 32 :: rest,
          length_cons_le (dropped := [start]) h (by simp)⟩
        -- It charges the price of the opcode.
        gas := evm.gas - OPCODE_CALLDATALOAD
        -- The program counter moves to the next opcode.
        pc := evm.pc + 1 } := by
  rw [calldataloadStep_cons h]
  by_cases short : evm.gas < OPCODE_CALLDATALOAD <;>
    simp [GasMeter.charge, short, Except.map]

/-! ## The size of memory -/

/-- MLOAD on an offset: pay, grow memory, then replace the offset with the word of memory there. -/
theorem mloadStep_cons {evm : Evm fork Meter} {start : U256} {rest : List U256}
    -- The stack holds the offset on top of `rest`.
    (h : evm.stack.val = start :: rest) :
    -- MLOAD runs as below.
    mloadStep evm =
      -- `growth` is the growth of memory that covers the 32 bytes from the offset.
      let growth := extendMemory evm.memory.size [(start, 32)]
      -- `memory` is the grown memory.
      let memory := memoryExtend evm.memory growth.expandBy
      -- The step charges its base price and the growth, and on success gives the frame below.
      (GasMeter.charge evm.gas (OPCODE_MLOAD_BASE + growth.cost)).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The offset is replaced by the word read at the offset from grown memory.
          stack := ⟨loadWord (memoryReadBytes memory start.toNat 32) 0 32 :: rest,
            length_cons_le (dropped := [start]) h (by simp)⟩,
          -- The gas left is what remains after the charge.
          gas,
          -- Memory is the grown memory.
          memory,
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨start :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := start) (dropped := [start]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [mloadStep, popWord, chargeGasAndMemory, chargeGas, pushWord, advance, hstack,
    Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas
      (OPCODE_MLOAD_BASE + (extendMemory evm.memory.size [(start, 32#256)]).cost) with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- MSTORE on an offset and a value: pay and grow memory, then write the value there. -/
theorem mstoreStep_cons {evm : Evm fork Meter} {start value : U256} {rest : List U256}
    -- The stack holds the offset, then the value, on top of `rest`.
    (h : evm.stack.val = start :: value :: rest) :
    -- MSTORE runs as below.
    mstoreStep evm =
      -- `growth` is the growth of memory that covers the 32 bytes from the offset.
      let growth := extendMemory evm.memory.size [(start, 32)]
      -- `memory` is the grown memory.
      let memory := memoryExtend evm.memory growth.expandBy
      -- The step charges its base price and the growth, and on success gives the frame below.
      (GasMeter.charge evm.gas (OPCODE_MSTORE_BASE + growth.cost)).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The operands leave the stack.
          stack := ⟨rest, by
            -- The new stack is shorter than the old one, so it stays within the limit.
            have := evm.stack.property
            rw [h, List.length_cons, List.length_cons] at this
            omega⟩,
          -- The gas left is what remains after the charge.
          gas,
          -- The 32 bytes of the value, big-endian, are written at the offset of grown memory.
          memory := memoryWrite memory start.toNat (wordBytes value),
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨start :: value :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [mstoreStep, popWord, chargeGasAndMemory, chargeGas, advance, hstack, Stack.pop]
  rcases hc : GasMeter.charge evm.gas
      (OPCODE_MSTORE_BASE + (extendMemory evm.memory.size [(start, 32#256)]).cost) with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map]

/-- MSTORE8 on an offset and a value: pay and grow memory, then write the lowest byte. -/
theorem mstore8Step_cons {evm : Evm fork Meter} {start value : U256} {rest : List U256}
    -- The stack holds the offset, then the value, on top of `rest`.
    (h : evm.stack.val = start :: value :: rest) :
    -- MSTORE8 runs as below.
    mstore8Step evm =
      -- `growth` is the growth of memory that covers the byte at the offset.
      let growth := extendMemory evm.memory.size [(start, 1)]
      -- `memory` is the grown memory.
      let memory := memoryExtend evm.memory growth.expandBy
      -- The step charges its base price and the growth, and on success gives the frame below.
      (GasMeter.charge evm.gas (OPCODE_MSTORE8_BASE + growth.cost)).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The operands leave the stack.
          stack := ⟨rest, by
            -- The new stack is shorter than the old one, so it stays within the limit.
            have := evm.stack.property
            rw [h, List.length_cons, List.length_cons] at this
            omega⟩,
          -- The gas left is what remains after the charge.
          gas,
          -- The lowest byte of the value is written at the offset of grown memory.
          memory := memoryWrite memory start.toNat ⟨#[UInt8.ofNat value.toNat]⟩,
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨start :: value :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [mstore8Step, popWord, chargeGasAndMemory, chargeGas, advance, hstack, Stack.pop]
  rcases hc : GasMeter.charge evm.gas
      (OPCODE_MSTORE8_BASE + (extendMemory evm.memory.size [(start, 1#256)]).cost) with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map]

/-- MCOPY pays and grows memory, then copies the source range to the destination. -/
theorem mcopyStep_cons {evm : Evm fork Meter} {destination source length : U256}
    {rest : List U256}
    -- The stack holds the destination, the source and the length, on top of `rest`.
    (h : evm.stack.val = destination :: source :: length :: rest) :
    -- MCOPY runs as below.
    mcopyStep evm =
      -- `growth` is the growth of memory that covers both the source and the destination ranges.
      let growth := extendMemory evm.memory.size [(source, length), (destination, length)]
      -- `memory` is the grown memory.
      let memory := memoryExtend evm.memory growth.expandBy
      -- The step pays its price, a price for each word copied and the growth of memory.
      (GasMeter.charge evm.gas
          (OPCODE_MCOPY_BASE + OPCODE_COPY_PER_WORD * wordCount length.toNat + growth.cost)).map
        fun gas =>
          -- Every other field of the frame stays.
          { evm with
            -- The operands leave the stack.
            stack := ⟨rest, by
              -- The new stack is shorter than the old one, so it stays within the limit.
              have := evm.stack.property
              rw [h, List.length_cons, List.length_cons, List.length_cons] at this
              omega⟩,
            -- The gas left is what remains after the charge.
            gas,
            -- Grown memory takes, at the destination, the bytes below.
            memory := memoryWrite memory destination.toNat
              -- Grown memory is read before the write, so overlapping ranges copy the old bytes.
              (memoryReadBytes memory source.toNat length.toNat),
            -- The program counter moves to the next opcode.
            pc := evm.pc + 1 } := by
  have hstack : evm.stack =
      ⟨destination :: source :: length :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [mcopyStep, popWord, chargeGasAndMemory, chargeGas, advance, hstack, Stack.pop]
  rcases hc : GasMeter.charge evm.gas
      (OPCODE_MCOPY_BASE + OPCODE_COPY_PER_WORD * wordCount length.toNat +
        (extendMemory evm.memory.size [(source, length), (destination, length)]).cost)
      with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map]

/-- A copy of a source to memory on a start, an offset and a size: pay, grow memory, write. -/
theorem copyToMemory_cons {base : Nat} {data : ByteArray} {evm : Evm fork Meter}
    {start offset size : U256} {rest : List U256}
    -- The stack holds the start, the offset and the size of the copy, on top of `rest`.
    (h : evm.stack.val = start :: offset :: size :: rest) :
    -- The copy runs as below.
    copyToMemory base data evm =
      -- `growth` is the growth of memory that covers the `size` bytes from the start.
      let growth := extendMemory evm.memory.size [(start, size)]
      -- `memory` is the grown memory.
      let memory := memoryExtend evm.memory growth.expandBy
      -- It charges its base, 3 gas a word and the growth, and on success gives the frame below.
      (GasMeter.charge evm.gas
          (base + OPCODE_COPY_PER_WORD * wordCount size.toNat + growth.cost)).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The operands leave the stack.
          stack := ⟨rest, by
            -- The new stack is shorter than the old one, so it stays within the limit.
            have := evm.stack.property
            rw [h, List.length_cons, List.length_cons, List.length_cons] at this
            omega⟩,
          -- The gas left is what remains after the charge.
          gas,
          -- Grown memory takes, at the start, the `size` bytes of the source from the offset.
          memory := memoryWrite memory start.toNat
            -- The source reads as zeros past its end.
            ⟨(bufferRead data offset.toNat size.toNat).toArray⟩,
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack =
      ⟨start :: offset :: size :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [copyToMemory, popWord, chargeGasAndMemory, chargeGas, advance, hstack, Stack.pop,
    bufferBytes_eq]
  rcases hc : GasMeter.charge evm.gas
      (base + OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost) with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map]

/-- RETURNDATACOPY on a range that fits in the return data: pay, grow memory, write the bytes. -/
theorem returndatacopyStep_cons {evm : Evm fork Meter} {start offset size : U256}
    {rest : List U256}
    -- The stack holds the start, the offset and the size of the copy, on top of `rest`.
    (h : evm.stack.val = start :: offset :: size :: rest)
    -- The offset plus the size is at most the size of the return data.
    (fit : offset.toNat + size.toNat ≤ evm.returnData.size) :
    -- RETURNDATACOPY runs as below.
    returndatacopyStep evm =
      -- `growth` is the growth of memory that covers the `size` bytes from the start.
      let growth := extendMemory evm.memory.size [(start, size)]
      -- `memory` is the grown memory.
      let memory := memoryExtend evm.memory growth.expandBy
      -- It charges 3, 3 gas a word and the growth, and on success gives the frame below.
      (GasMeter.charge evm.gas (OPCODE_RETURNDATACOPY_BASE +
          OPCODE_RETURNDATACOPY_PER_WORD * wordCount size.toNat + growth.cost)).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The operands leave the stack.
          stack := ⟨rest, by
            -- The new stack is shorter than the old one, so it stays within the limit.
            have := evm.stack.property
            rw [h, List.length_cons, List.length_cons, List.length_cons] at this
            omega⟩,
          -- The gas left is what remains after the charge.
          gas,
          -- Grown memory takes, at the start, the `size` bytes of the return data from the offset.
          memory := memoryWrite memory start.toNat
            (memoryReadBytes evm.returnData offset.toNat size.toNat),
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack =
      ⟨start :: offset :: size :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have inside : ¬evm.returnData.size < offset.toNat + size.toNat := Nat.not_lt.mpr fit
  simp only [returndatacopyStep, popWord, chargeGas, advance, hstack, Stack.pop]
  rcases hc : GasMeter.charge evm.gas
      (OPCODE_RETURNDATACOPY_BASE + OPCODE_RETURNDATACOPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost) with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, inside]

/-- The copy of MCOPY within the memory of its charge keeps the size of memory.

The charge must leave the size a multiple of 32. -/
theorem size_memoryWrite_mcopy {evm after : Evm fork Meter} {cost : Nat}
    {src dst length : U256} (hmod : after.memory.size % 32 = 0)
    (h : chargeGasAndMemory evm cost [(src, length), (dst, length)] = .ok after) :
    (memoryWrite after.memory dst.toNat
      (memoryReadBytes after.memory src.toNat length.toNat)).size = after.memory.size := by
  refine size_memoryWrite_of_fit fun hz => ?_
  -- Both ranges fit in memory after the charge, so the copy writes within memory.
  have hnz : length ≠ 0 := by
    rintro rfl
    exact hz (by simp [memoryReadBytes])
  have fs := le_size_chargeGasAndMemory_of_mod hmod h (src, length) (by simp) hnz
  have fd := le_size_chargeGasAndMemory_of_mod hmod h (dst, length)
    (List.mem_cons_of_mem _ (by simp)) hnz
  simp only at fs fd
  rw [size_memoryReadBytes fs]
  exact fd

/-- Each instruction that moves bytes keeps the size of memory a multiple of 32. -/
theorem size_memoryDataStep_mod {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : memoryDataStep op = some step) {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : step evm = .ok after) :
    after.memory.size % 32 = 0 := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep
  case msize | calldatasize | codesize | returndatasize => rwa [memory_readFrame h]
  case mload =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_pushWord h3]
    exact size_chargeGasAndMemory_mod (by rw [(popWord_eq_ok h1).2.1]; exact hmod) h2
  case calldataload =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_pushWord h3, memory_chargeGas h2, (popWord_eq_ok h1).2.1]
    exact hmod
  case mstore =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have m2 : e2.memory.size % 32 = 0 := by
      rw [(popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]; exact hmod
    simp only [advance]
    refine size_memoryWrite_chargeGasAndMemory_mod m2 h3 ?_
    exact size_wordBytes _
  case mstore8 =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have m2 : e2.memory.size % 32 = 0 := by
      rw [(popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]; exact hmod
    simp only [advance]
    refine size_memoryWrite_chargeGasAndMemory_mod m2 h3 ?_
    rfl
  case calldatacopy | codecopy =>
    simp only [copyToMemory] at h
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have m3 : e3.memory.size % 32 = 0 := by
      rw [(popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]; exact hmod
    simp only [advance]
    refine size_memoryWrite_chargeGasAndMemory_mod m3 h4 ?_
    simp [size_bufferBytes]
  case mcopy =>
    obtain ⟨⟨dst, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨src, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨length, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have m3 : e3.memory.size % 32 = 0 := by
      rw [(popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]; exact hmod
    have m4 := size_chargeGasAndMemory_mod m3 h4
    simp only [advance]
    rw [size_memoryWrite_mcopy m4 h4]
    exact m4
  case returndatacopy =>
    obtain ⟨⟨start, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨offset, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨size, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    have m3 : e3.memory.size % 32 = 0 := by
      rw [(popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]; exact hmod
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rename_i inside
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have grow := chargeGasAndMemory_of_chargeGas h4
      have m4 := size_chargeGasAndMemory_mod m3 grow
      simp only [advance]
      rw [size_memoryWrite_chargeGasAndMemory m4 grow
        (size_memoryReadBytes (Nat.le_of_not_gt inside))]
      exact m4

/-! ## Hashing a copied range -/

/-- A copy writes the window of the source over memory that holds its range, if not empty. -/
private theorem copyToMemory_eq_memoryWrite {base : Nat} {data : ByteArray}
    {evm after : Evm fork Meter} {start offset size : U256} {rest : List U256}
    (hstack : evm.stack.val = start :: offset :: size :: rest) (hmod : evm.memory.size % 32 = 0)
    (h : copyToMemory base data evm = .ok after) :
    ∃ memory : ByteArray,
      (size ≠ 0 → start.toNat + size.toNat ≤ memory.size) ∧
      after.memory = memoryWrite memory start.toNat (bufferBytes data offset.toNat size.toNat) := by
  unfold copyToMemory at h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨rfl, s1, m1, -⟩ := popWord_of_stack hstack h1
  obtain ⟨rfl, s2, m2, -⟩ := popWord_of_stack s1 h2
  obtain ⟨rfl, -, m3, -⟩ := popWord_of_stack s2 h3
  -- The charge grows memory to hold the range of the copy.
  have hmod3 : e3.memory.size % 32 = 0 := by rw [m3, m2, m1]; exact hmod
  exact ⟨e4.memory, le_size_chargeGasAndMemory hmod3 h4 (start, size) (by simp), rfl⟩

/-- After a copy to memory, its range reads as the bytes of the source from the offset.

The source reads as zeros past its end.

Memory must start at a size that is a multiple of 32, as every frame keeps it. -/
theorem memoryReadBytes_copyToMemory {base : Nat} {data : ByteArray}
    {evm after : Evm fork Meter} {start offset size : U256} {rest : List U256}
    (hstack : evm.stack.val = start :: offset :: size :: rest) (hmod : evm.memory.size % 32 = 0)
    (h : copyToMemory base data evm = .ok after) :
    memoryReadBytes after.memory start.toNat size.toNat =
      bufferBytes data offset.toNat size.toNat := by
  obtain ⟨memory, fit, written⟩ := copyToMemory_eq_memoryWrite hstack hmod h
  by_cases empty : size = 0
  · -- A read of no bytes and a window of no bytes are both empty.
    subst empty
    rw [memoryReadBytes, ite_eq_left (by simp)]
    exact (ByteArray.ext (Array.eq_empty_of_size_eq_zero (size_bufferBytes _ _ 0))).symm
  · have read := memoryReadBytes_memoryWrite (memory := memory) (start := start.toNat)
      (value := bufferBytes data offset.toNat size.toNat)
      (by rw [size_bufferBytes]; exact fit empty)
    rwa [size_bufferBytes, ← written] at read

/-- After a copy to memory, memory holds its range, so a read of it right then grows nothing. -/
theorem extendMemory_copyToMemory {base : Nat} {data : ByteArray}
    {evm after : Evm fork Meter} {start offset size : U256} {rest : List U256}
    (hstack : evm.stack.val = start :: offset :: size :: rest)
    (h : copyToMemory base data evm = .ok after) :
    extendMemory after.memory.size [(start, size)] = ⟨0, 0⟩ := by
  rw [copyToMemory_cons hstack] at h
  dsimp only at h
  -- The charge grows memory past the rounded end of the range, onto a multiple of 32.
  have cover := le_ceil32_add_expandBy evm.memory.size [(start, size)] (start, size) (by simp)
  have rounded := ceil32_add_expandBy_mod evm.memory.size [(start, size)]
  have whole := ceil32_mod evm.memory.size
  generalize (extendMemory evm.memory.size [(start, size)]).expandBy = grown at h cover rounded
  cases charged : GasMeter.charge evm.gas
      (base + OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost) with
  | error err => simp only [charged, Except.map, reduceCtorEq] at h
  | ok gas =>
    simp only [charged, Except.map, Except.ok.injEq] at h
    subst after
    apply extendMemory_eq_zero
    intro range member
    rw [List.mem_singleton.mp member]
    by_cases empty : size = 0
    · exact .inl empty
    · refine .inr (ceil32_le (ceil32_mod _) (Nat.le_trans (cover empty) ?_))
      -- The growth is whole words, so rounding the grown memory keeps it above the range.
      have words : ceil32 evm.memory.size + grown ≤ ceil32 (evm.memory.size + grown) := by
        have multiple : grown % 32 = 0 := by omega
        clear cover rounded whole charged
        unfold ceil32 WORD_BYTES
        split <;> split <;> omega
      -- A write never shrinks memory.
      refine Nat.le_trans words (ceil32_mono ?_)
      rw [← size_memoryExtend, memoryWrite_eq]
      split
      · exact Nat.le_refl _
      · simp only [ByteArray.size_append, ByteArray.size_extract]
        omega

/-- KECCAK256 on the memory a copy left hashes the zero-padded source window of the copy. -/
theorem keccak256Step_of_copyToMemory
    -- Let `data` be the source, such as the call data or the code, and `base` its base price.
    {base : Nat} {data : ByteArray}
    {evm copied hashInput : Evm fork Meter} {start offset size : U256}
    {copyRest hashRest : List U256}
    -- Before the copy, the stack holds its start, offset and size, on top of `copyRest`.
    (copyStack : evm.stack.val = start :: offset :: size :: copyRest)
    -- Memory must start at a size that is a multiple of 32, as every frame keeps it.
    (hmod : evm.memory.size % 32 = 0)
    -- The copy succeeds with the frame `copied`.
    (copiedOk : copyToMemory base data evm = .ok copied)
    -- The stack of KECCAK256 holds the same start and size, on top of any words `hashRest`.
    (hashStack : hashInput.stack.val = start :: size :: hashRest)
    -- The frame of KECCAK256 has the memory the copy left.
    (sameMemory : hashInput.memory = copied.memory) :
    -- KECCAK256 runs as below.
    keccak256Step hashInput =
      -- It charges only its price, with no growth of memory, and on success gives the frame below.
      (GasMeter.charge hashInput.gas (keccak256Cost size)).map fun gas =>
        -- Memory and every field not listed stay.
        { hashInput with
          -- The start and the size are replaced by the hash of the zero-padded source window.
          stack := ⟨keccak (bufferBytes data offset.toNat size.toNat) :: hashRest,
            length_cons_le (dropped := [start, size]) hashStack (by simp)⟩,
          -- The gas left is what remains after the charge.
          gas,
          -- The program counter moves to the next opcode.
          pc := hashInput.pc + 1 } := by
  have noGrowth := extendMemory_copyToMemory copyStack copiedOk
  have read := memoryReadBytes_copyToMemory copyStack hmod copiedOk
  rw [← sameMemory] at noGrowth read
  rw [keccak256Step_of_extendMemory_eq_zero hashStack noGrowth]
  simp only [read]

end EthLib.Execution.Evm
