module

public import EthLib.Serialization.Proofs.Ssz.Codec.Loops
public import EthLib.Serialization.Proofs.Ssz.Codec.Uint
public import EthLib.Serialization.Proofs.Ssz.Codec.StructBodies
public import EthLib.Serialization.Ssz.Codec.Deserialize

/-! Reading back the offset table a struct or a sequence was laid out with. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- A read past a prefix gives the same integer at the corresponding position in the suffix. -/
theorem readUint_append (front back : Bytes) (start width : Nat)
    (room : width ≤ back.size - start) :
    readUint (front ++ back) (front.size + start) width
      (by simpa [Nat.add_sub_add_left] using room) =
      readUint back start width room := by
  -- Each byte of the read is in the suffix.
  apply congrArg Base.ByteOrder.ofLE
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Nat.add_assoc]
  rw [ByteArray.getElem_append_right (Nat.le_add_right ..)]
  simp only [Nat.add_sub_cancel_left]

/-- Reading past a byte put on the front is reading the rest from one place earlier. -/
theorem readUint_shift (data : Bytes) (byte : UInt8) (start width : Nat)
    (room : width ≤ data.size - start) :
    readUint (⟨#[byte]⟩ ++ data) (start + 1) width (by simp; omega) =
      readUint data start width room := by
  simpa [Nat.add_comm 1] using readUint_append ⟨#[byte]⟩ data start width room

/--
An integer written and read back at the same width is the integer written.

Stated with bytes allowed to follow, since an offset is read out of a longer encoding.
-/
theorem readUint_uintBytes_prefix (back : Bytes) (width value : Nat)
    (bound : value < 2 ^ (8 * width)) :
    readUint (uintBytes width value ++ back) 0 width (by simp [uintBytes_size]) = value := by
  -- The read covers exactly the bytes written, so the little-endian round trip applies.
  calc
    _ = Base.ByteOrder.ofLE (Base.ByteOrder.toLE width value) := by
      apply congrArg Base.ByteOrder.ofLE
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_ofFn, Nat.zero_add]
      rw [ByteArray.getElem_append_left (by simpa [uintBytes_size] using hi)]
      rfl
    _ = value := by
      rw [Nat.pow_mul] at bound
      rw [Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt bound]

/--
An integer written and read back at the same width is the integer written.

The bound is the type's own.
An integer at or above what its width holds is no value of that type.
-/
theorem readUint_uintBytes (width value : Nat) (bound : value < 2 ^ (8 * width)) :
    readUint (uintBytes width value) 0 width (by simp [uintBytes_size]) = value := by
  -- This is the round trip with nothing following the integer.
  simpa using readUint_uintBytes_prefix .empty width value bound

/-- The slots a struct's fields and parts stand for. -/
def slotsOf (fields : List Desc) (parts : List Bytes) : List (Bool × Bytes) :=
  (fields.map Desc.isFixed).zip parts

/-- What reading the fixed part is meant to answer with. -/
def expectedSlots (bodyStart : Nat) : List Desc → List Bytes → List FixedPartSlot
  | [], _ => []
  | _ :: _, [] => []
  | field :: fields, part :: parts =>
    -- Fixed fields retain their bytes, while variable fields record the next free body position.
    if field.isFixed then .inline part :: expectedSlots bodyStart fields parts
    else .offset bodyStart :: expectedSlots (bodyStart + part.size) fields parts

/-- One field and its part put one slot on the front of both. -/
theorem slotsOf_cons (field : Desc) (fields : List Desc) (part : Bytes) (parts : List Bytes) :
    slotsOf (field :: fields) (part :: parts)
      = (field.isFixed, part) :: slotsOf fields parts := rfl

/-- An offset written at the front of what follows is read back where it was written. -/
private theorem readUint_offset (front rest : Bytes) {start : Nat}
    (bound : start < 2 ^ (8 * bytesPerOffset)) :
    readUint (front ++ (uintBytes bytesPerOffset start ++ rest)) front.size bytesPerOffset
      (by simp [uintBytes_size]) = start := by
  -- Skip the front, then read the integer back at its own width.
  have read := readUint_append front (uintBytes bytesPerOffset start ++ rest) 0 bytesPerOffset
    (by simp [uintBytes_size])
  simpa using read.trans (readUint_uintBytes_prefix rest _ _ bound)

/-- The fixed part reads back the slots that wrote it. -/
theorem readSlots_headOf :
    -- Take any field types and parts, the bytes before and after the fixed part, and a body start.
    ∀ (fields : List Desc) (parts : List Bytes) (front bodies : Bytes) (bodyStart : Nat),
      -- There are as many parts as fields.
      fields.length = parts.length →
      -- Each part of a fixed-size field is as long as that size.
      (∀ pair ∈ fields.zip parts, ∀ width, pair.1.fixedSize = some width → pair.2.size = width) →
      -- The body start plus the length of the bodies is less than 2^32.
      bodyStart + bodyWidth (slotsOf fields parts) < 2 ^ (8 * bytesPerOffset) →
      -- The fields are read from the end of `front`, over the fixed part and then `bodies`.
      readSlots fields (front ++ (headOf bodyStart (slotsOf fields parts) ++ bodies))
          front.size
        -- The read gives the expected slots and stops at the end of the fixed part.
        = .ok (expectedSlots bodyStart fields parts,
            front.size + headWidth (slotsOf fields parts)) := by
  intro fields
  -- The front is what already lies behind the read, so the bounds the read checks never change.
  induction fields with
  | nil =>
    intro parts front bodies bodyStart _ _ _
    simp [readSlots, slotsOf, expectedSlots, headWidth_nil]
  | cons field fields ih =>
    intro parts front bodies bodyStart paired widths nameable
    cases parts with
    | nil => simp at paired
    | cons part parts =>
      rw [slotsOf_cons] at nameable ⊢
      have narrowed : ∀ pair ∈ fields.zip parts, ∀ w, pair.1.fixedSize = some w →
          pair.2.size = w := fun pair member => widths pair (List.mem_cons_of_mem _ member)
      -- Either the field is written in place, or an offset stands for it.
      cases fixed : field.fixedSize with
      | some width =>
        obtain rfl : part.size = width := widths (field, part) (by simp) width fixed
        simp only [headOf_cons_inline, bodyWidth_cons_inline, headWidth_cons, ite_eq_left,
            expectedSlots,
          Desc.isFixed, fixed, Option.isSome_some] at nameable ⊢
        -- The rest of the read is the same claim with this field behind it.
        have inner := ih parts (front ++ part) bodies bodyStart
          (by simpa using paired) narrowed nameable
        simp only [ByteArray.size_append, ByteArray.append_assoc] at inner
        -- What was cut out is the whole of this field's own bytes.
        simp [readSlots, fixed, inner, ByteArray.append_assoc, Nat.add_assoc, Bind.bind,
          Except.bind, pure, Except.pure]
      | none =>
        simp only [headOf_cons_variable, bodyWidth_cons_variable, headWidth_cons, expectedSlots,
            Desc.isFixed, fixed,
          Option.isSome_none, Bool.false_eq_true, ite_false] at nameable ⊢
        -- The offset stands in for the body, and the body follows the fixed part.
        have inner := ih parts (front ++ uintBytes bytesPerOffset bodyStart) bodies
          (bodyStart + part.size) (by simpa using paired) narrowed (by omega)
        simp only [ByteArray.size_append, ByteArray.append_assoc, uintBytes_size] at inner
        -- The offset written here is the one read back.
        simp [readSlots, fixed, inner, ByteArray.append_assoc, uintBytes_size, Nat.add_assoc,
          readUint_offset _ _ (show bodyStart < _ by omega), Bind.bind, Except.bind, pure,
          Except.pure]

/-- Where each body begins, in the order the table names them. -/
def bodyOffsets (bodyStart : Nat) : List Desc → List Bytes → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | field :: fields, part :: parts =>
    -- Only variable fields advance the body cursor and contribute an offset.
    if field.isFixed then bodyOffsets bodyStart fields parts
    else bodyStart :: bodyOffsets (bodyStart + part.size) fields parts

/-- How wide each body is, in the same order. -/
def bodySizes : List Desc → List Bytes → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | field :: fields, part :: parts =>
    if field.isFixed then bodySizes fields parts else part.size :: bodySizes fields parts

/-- The offsets read out of the slots are the offsets the layout named. -/
theorem bodyStarts_expectedSlots :
    ∀ (fields : List Desc) (parts : List Bytes) (bodyStart : Nat),
      bodyStarts (expectedSlots bodyStart fields parts) = bodyOffsets bodyStart fields parts := by
  -- A field written in place names no offset, and any other names exactly one.
  intro fields parts bodyStart
  fun_induction expectedSlots bodyStart fields parts <;> simp_all [bodyStarts, bodyOffsets]

/-- The first body a layout names begins where the layout says the bodies begin. -/
theorem bodyOffsets_head :
    ∀ (fields : List Desc) (parts : List Bytes) (bodyStart next : Nat) (rest : List Nat),
      bodyOffsets bodyStart fields parts = next :: rest → next = bodyStart := by
  -- A field written in place names nothing, so the first name comes from later.
  intro fields parts bodyStart next rest named
  fun_induction bodyOffsets bodyStart fields parts <;> simp_all

/-- A layout that names no more bodies has no more body bytes, and no more widths. -/
theorem bodySizes_of_no_offsets :
    ∀ (fields : List Desc) (parts : List Bytes) (bodyStart : Nat),
      bodyOffsets bodyStart fields parts = [] →
        bodySizes fields parts = [] ∧ bodyWidth (slotsOf fields parts) = 0 := by
  -- Without any body offsets, every paired field must be stored inline.
  intro fields parts bodyStart named
  fun_induction bodyOffsets bodyStart fields parts <;> simp_all [bodySizes, slotsOf, bodyWidth_nil,
      bodyWidth_cons_inline]

/--
The spans between consecutive offsets are the widths of the bodies.

The last body is closed by the budget, which is where the whole encoding ends.
-/
theorem offsetSpans_bodyOffsets :
    ∀ (fields : List Desc) (parts : List Bytes) (bodyStart : Nat),
      offsetSpans (bodyOffsets bodyStart fields parts)
          (bodyStart + bodyWidth (slotsOf fields parts))
        = .ok (bodySizes fields parts) := by
  intro fields
  induction fields with
  | nil => intro parts _; simp [bodyOffsets, bodySizes, offsetSpans_nil]
  | cons field fields ih =>
    intro parts bodyStart
    cases parts with
    | nil => simp [bodyOffsets, bodySizes, offsetSpans_nil]
    | cons part parts =>
      rw [slotsOf_cons]
      by_cases fixed : field.isFixed
      · -- A field written in place opens no body, so nothing between offsets changes.
        simpa [bodyOffsets, bodySizes, fixed, bodyWidth_nil, bodyWidth_cons_inline,
            bodyWidth_cons_variable] using ih parts bodyStart
      · -- This field opens a body, which ends where the next one begins.
        have onward := ih parts (bodyStart + part.size)
        cases later : bodyOffsets (bodyStart + part.size) fields parts with
        | nil =>
          -- Nothing follows, so the budget closes this body.
          obtain ⟨noSizes, noWidth⟩ := bodySizes_of_no_offsets fields parts _ later
          simp [bodyOffsets, bodySizes, fixed, bodyWidth_cons_variable, later, noSizes, noWidth,
              offsetSpans_single]
        | cons next others =>
          cases bodyOffsets_head fields parts _ next others later
          simp_all [bodyOffsets, bodySizes, bodyWidth_cons_variable, offsetSpans_cons_cons,
              Nat.add_assoc,
            Bind.bind, Except.bind, pure, Except.pure]

/--
The parts come back out of the bodies the layout put them in.

The front is the fixed part, so its width is where the first body begins.
-/
theorem takeSlots_expectedSlots :
    ∀ (fields : List Desc) (parts : List Bytes) (front : Bytes),
      fields.length = parts.length →
      takeSlots (front ++ bodiesOf (slotsOf fields parts))
          (expectedSlots front.size fields parts) (bodySizes fields parts)
        = .ok parts := by
  intro fields
  induction fields with
  | nil =>
    intro parts _ paired
    cases parts <;> simp_all [slotsOf, expectedSlots, takeSlots, bodySizes, bodiesOf_nil]
  | cons field fields ih =>
    intro parts front paired
    cases parts with
    | nil => simp at paired
    | cons part parts =>
      -- This field's body is the run the offset opened, and the rest follow it.
      have onward := ih parts (front ++ part) (by simpa using paired)
      by_cases fixed : field.isFixed <;>
        simp_all [expectedSlots, bodySizes, bodiesOf_cons_inline, bodiesOf_cons_variable, takeSlots,
            slotsOf_cons, ByteArray.append_assoc, Bind.bind,
          Except.bind, pure, Except.pure]

/-- The fixed part is as wide as the slots say it is. -/
theorem headOf_size : ∀ (slots : List (Bool × Bytes)) (start : Nat),
    (headOf start slots).size = headWidth slots := by
  -- Sum full payload widths for inline fields and four-byte widths for body references.
  intro slots
  induction slots with
  | nil => intro start; simp [headOf_nil, headWidth_nil]
  | cons slot rest ih =>
    intro start
    obtain ⟨inline, part⟩ := slot
    cases inline <;>
      simp [headOf_cons_inline, headOf_cons_variable, headWidth_cons, uintBytes_size, ih]

/-- The bodies are as wide as the slots say they are. -/
theorem bodiesOf_size : ∀ (slots : List (Bool × Bytes)),
    (bodiesOf slots).size = bodyWidth slots := by
  -- Only variable-field payloads contribute bytes after the header.
  intro slots
  induction slots with
  | nil => simp [bodiesOf_nil, bodyWidth_nil]
  | cons slot rest ih =>
    obtain ⟨inline, part⟩ := slot
    cases inline <;>
      simp [bodiesOf_cons_inline, bodiesOf_cons_variable, bodyWidth_cons_inline,
        bodyWidth_cons_variable, ih]

/-- With no bodies, the slots hold every part in place. -/
theorem map_expectedSlots_of_no_offsets :
    ∀ (fields : List Desc) (parts : List Bytes) (bodyStart : Nat),
      fields.length = parts.length →
      bodyOffsets bodyStart fields parts = [] →
      (expectedSlots bodyStart fields parts).map FixedPartSlot.held = parts := by
  -- Every surviving slot must hold its field bytes directly.
  intro fields parts bodyStart paired named
  fun_induction expectedSlots bodyStart fields parts <;> simp_all [bodyOffsets, FixedPartSlot.held]
  exact List.eq_nil_of_length_eq_zero paired.symm

/-- A struct whose fields all have a width is that wide, and opens no body. -/
theorem fieldsFixedSize_headWidth :
    ∀ (fields : List Desc) (parts : List Bytes) (width : Nat),
      fields.length = parts.length →
      (∀ pair ∈ fields.zip parts, ∀ w, pair.1.fixedSize = some w → pair.2.size = w) →
      Desc.fieldsFixedSize fields = some width →
      headWidth (slotsOf fields parts) = width ∧ bodyWidth (slotsOf fields parts) = 0 := by
  intro fields
  induction fields with
  | nil =>
    intro parts width paired _ fixed
    cases parts <;> simp_all [slotsOf, headWidth_nil, bodyWidth_nil, Desc.fieldsFixedSize]
  | cons field fields ih =>
    intro parts width paired widths fixed
    cases parts with
    | nil => simp at paired
    | cons part parts =>
      -- A struct is fixed only when every field is, so this one is too.
      simp only [Desc.fieldsFixedSize] at fixed
      split at fixed <;> simp only [Option.some.injEq, reduceCtorEq] at fixed
      rename_i fieldWidth remaining fieldIs restIs
      have onward := ih parts remaining (by simpa using paired)
        (fun pair member => widths pair (List.mem_cons_of_mem _ member)) restIs
      simp_all [slotsOf_cons, headWidth_cons, bodyWidth_cons_inline, Desc.isFixed,
        widths (field, part) (by simp) fieldWidth fieldIs]

/-- The fixed part the slots write is as wide as the declaration says it is. -/
theorem leadingWidth_headWidth :
    ∀ (fields : List Desc) (parts : List Bytes),
      fields.length = parts.length →
      (∀ pair ∈ fields.zip parts, ∀ w, pair.1.fixedSize = some w → pair.2.size = w) →
      headWidth (slotsOf fields parts) = Desc.leadingWidth fields := by
  intro fields
  induction fields with
  | nil => intro parts _ _; simp [slotsOf, headWidth_nil, Desc.leadingWidth]
  | cons field fields ih =>
    intro parts paired widths
    cases parts with
    | nil => simp at paired
    | cons part parts =>
      -- A fixed field writes its own bytes, and a variable one writes a four-byte offset.
      have rest := ih parts (by simpa using paired)
        (fun pair member w fixed => widths pair (by simp [member]) w fixed)
      cases fixed : field.fixedSize <;>
        simp_all [slotsOf_cons, headWidth_cons, Desc.isFixed, Desc.leadingWidth]

/-- The budget an encoder wrote is one the decoder settles before it reads a field. -/
theorem structBudget_of_written :
    ∀ (fields : List Desc) (parts : List Bytes),
      fields.length = parts.length →
      (∀ pair ∈ fields.zip parts, ∀ w, pair.1.fixedSize = some w → pair.2.size = w) →
      structBudget fields
        (headWidth (slotsOf fields parts) + bodyWidth (slotsOf fields parts)) = .ok () := by
  intro fields parts paired widths
  simp only [structBudget]
  cases fixed : Desc.fieldsFixedSize fields with
  -- A variable struct only needs the budget to cover the fixed part, which it does exactly.
  | none => simp [leadingWidth_headWidth fields parts paired widths]
  -- A fixed struct writes no bodies, so what was written is the declared width.
  | some width =>
    obtain ⟨front, empty⟩ := fieldsFixedSize_headWidth fields parts width paired widths fixed
    simp [front, empty]

/--
A struct's parts are cut back out of the encoding they were laid into.

This is the offset table read back: what the encoder wrote, the decoder finds.
-/
theorem structSlices_assemble :
    ∀ (fields : List Desc) (parts : List Bytes),
      fields.length = parts.length →
      (∀ pair ∈ fields.zip parts, ∀ width, pair.1.fixedSize = some width → pair.2.size = width) →
      headWidth (slotsOf fields parts) + bodyWidth (slotsOf fields parts)
        < 2 ^ (8 * bytesPerOffset) →
      assemble (fields.map Desc.isFixed) parts >>= structSlices fields = .ok parts := by
  intro fields parts paired widths nameable
  have shape : (fields.map Desc.isFixed).zip parts = slotsOf fields parts := rfl
  -- The encoder writes the fixed part and then the bodies, and refuses neither.
  simp only [assemble_eq, shape]
  rw [ite_eq_right (by omega)]
  show structSlices fields (headOf (headWidth (slotsOf fields parts)) (slotsOf fields parts)
    ++ bodiesOf (slotsOf fields parts)) = .ok parts
  -- The fixed part reads back the slots that wrote it.
  have read := readSlots_headOf fields parts .empty (bodiesOf (slotsOf fields parts))
    (headWidth (slotsOf fields parts)) paired widths (by omega)
  simp only [ByteArray.size_empty, ByteArray.empty_append, Nat.zero_add] at read
  have widthIs : (headOf (headWidth (slotsOf fields parts)) (slotsOf fields parts)
      ++ bodiesOf (slotsOf fields parts)).size
      = headWidth (slotsOf fields parts) + bodyWidth (slotsOf fields parts) := by
    simp [headOf_size, bodiesOf_size]
  have settled := structBudget_of_written fields parts paired widths
  simp only [structSlices, structSlots, structBodies_eq_takeSlots, read, bodyStarts_expectedSlots,
    widthIs, settled, ite_eq_right (Nat.not_le.mpr nameable), Bind.bind, Except.bind]
  -- Either the layout opened no body at all, or the first one starts where the slots end.
  cases named : bodyOffsets (headWidth (slotsOf fields parts)) fields parts with
  | nil =>
    obtain ⟨_, noWidth⟩ := bodySizes_of_no_offsets fields parts _ named
    simp [noWidth, map_expectedSlots_of_no_offsets fields parts _ paired named, pure, Except.pure]
  | cons next others =>
    -- The first body begins exactly where the fixed part ends.
    cases bodyOffsets_head fields parts _ next others named
    have spans := offsetSpans_bodyOffsets fields parts (headWidth (slotsOf fields parts))
    rw [named] at spans
    have taken := takeSlots_expectedSlots fields parts
      (headOf (headWidth (slotsOf fields parts)) (slotsOf fields parts)) paired
    rw [headOf_size] at taken
    simp [spans, taken]

/-- An encoding that was written is one whose offsets four bytes can name. -/
theorem assemble_nameable (inline : List Bool) (parts : List Bytes) (bytes : Bytes)
    (wrote : assemble inline parts = .ok bytes) :
    headWidth (inline.zip parts) + bodyWidth (inline.zip parts)
      < 2 ^ (8 * bytesPerOffset) := by
  -- The encoder refuses anything wider, so what it wrote is inside the bound.
  simp only [assemble_eq] at wrote
  split at wrote
  · simp [Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at wrote
  · omega

/-- What was written is as wide as the fixed part and the bodies together. -/
theorem assemble_size (inline : List Bool) (parts : List Bytes) (bytes : Bytes)
    (wrote : assemble inline parts = .ok bytes) :
    bytes.size = headWidth (inline.zip parts) + bodyWidth (inline.zip parts) := by
  -- Successful assembly has already established that its total width is representable.
  have nameable := assemble_nameable inline parts bytes wrote
  simp only [assemble_eq, ite_eq_right (show ¬ headWidth (inline.zip parts)
    + bodyWidth (inline.zip parts) ≥ 2 ^ (8 * bytesPerOffset) by omega),
    Pure.pure, Except.pure] at wrote
  -- Identify the returned bytes as the header followed by the bodies, then add their widths.
  rw [← Except.ok.inj wrote]
  simp [headOf_size, bodiesOf_size]

/-- Parts laid end to end, which is what a sequence of fixed elements encodes to. -/
def concatParts : List Bytes → Bytes
  | [] => .empty
  | part :: rest => part ++ concatParts rest

/-- Concatenating two lists of parts concatenates their byte representations. -/
theorem concatParts_append (left right : List Bytes) :
    concatParts (left ++ right) = concatParts left ++ concatParts right := by
  -- Byte concatenation associates in the same way as concatenating the lists of parts.
  induction left with
  | nil => simp [concatParts]
  | cons head tail ih => simp [concatParts, ih, ByteArray.append_assoc]

/-- Extracting past a run on the front is extracting from what follows it. -/
theorem extract_append_shift (front back : Bytes) (start stop : Nat) :
    (front ++ back).extract (front.size + start) (front.size + stop)
      = back.extract start stop := by
  -- Subtracting the common prefix translates both extraction boundaries into the suffix.
  exact ByteArray.extract_append_size_add

/-- Every element of a sequence of fixed elements sits in its own window. -/
theorem extract_concatParts (width : Nat) :
    ∀ (parts : List Bytes), (∀ part ∈ parts, part.size = width) →
      ∀ index, index < parts.length →
        (concatParts parts).extract (index * width) ((index + 1) * width)
          = parts[index]?.getD .empty := by
  intro parts
  induction parts with
  | nil => intro _ _ inside; simp at inside
  | cons part rest ih =>
    intro widths index inside
    obtain rfl : part.size = width := widths part (by simp)
    match index with
    -- The first element begins where the whole run does.
    | 0 => simp [concatParts]
    | index + 1 =>
      -- Every later one lies past the first, at the same offset one element in.
      have onward := ih (fun p member => widths p (List.mem_cons_of_mem _ member)) index
        (by simpa using inside)
      rw [concatParts, Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ part.size,
        Nat.add_comm _ part.size, extract_append_shift]
      simpa using onward

/-- Slots for a sequence of fixed elements, which are all written in place. -/
abbrev inlineSlots (parts : List Bytes) : List (Bool × Bytes) :=
  (parts.map fun _ => true).zip parts

/-- Every such element sits in the fixed part, one after another. -/
theorem headOf_inline : ∀ (parts : List Bytes) (start : Nat),
    headOf start (inlineSlots parts) = concatParts parts := by
  -- Every payload is included in the header in its original order.
  intro parts
  induction parts <;> simp_all [inlineSlots, headOf_nil, headOf_cons_inline, concatParts]

/-- The bodies of such a sequence are empty. -/
theorem bodiesOf_inline : ∀ (parts : List Bytes), bodiesOf (inlineSlots parts) = .empty := by
  -- Skipping every inline payload leaves an empty body byte string.
  intro parts
  induction parts <;> simp_all [inlineSlots, bodiesOf_nil, bodiesOf_cons_inline]

/-- A sequence of fixed elements encodes to its elements laid end to end. -/
theorem assemble_inline (parts : List Bytes) (bytes : Bytes)
    (wrote : assemble (parts.map fun _ => true) parts = .ok bytes) :
    bytes = concatParts parts := by
  -- Successful assembly passes the composite size bound even when no offsets are stored.
  have nameable := assemble_nameable (parts.map fun _ => true) parts bytes wrote
  simp only [assemble_eq, ite_eq_right (show ¬ headWidth ((parts.map fun _ => true).zip parts)
    + bodyWidth ((parts.map fun _ => true).zip parts) ≥ 2 ^ (8 * bytesPerOffset) by omega),
    Pure.pure, Except.pure] at wrote
  rw [← Except.ok.inj wrote]
  show headOf _ (inlineSlots parts) ++ bodiesOf (inlineSlots parts) = _
  -- The header is the concatenated payload and the separate body is empty.
  rw [headOf_inline, bodiesOf_inline]
  simp

/-- The fixed part of parts all written in place is as wide as the parts laid end to end. -/
theorem headWidth_inlineSlots (parts : List Bytes) :
    headWidth (inlineSlots parts) = (concatParts parts).size := by
  rw [← headOf_size _ 0, headOf_inline]

/-- Parts all written in place leave no bodies. -/
theorem bodyWidth_inlineSlots (parts : List Bytes) : bodyWidth (inlineSlots parts) = 0 := by
  rw [← bodiesOf_size, bodiesOf_inline]
  rfl

/-- Parts all written in place are laid end to end, unless four bytes cannot name their size. -/
theorem assemble_inline_eq (parts : List Bytes) :
    assemble (parts.map fun _ => true) parts =
      if (concatParts parts).size ≥ 2 ^ (8 * bytesPerOffset) then
        .error (.offsetOverflow (concatParts parts).size)
      else .ok (concatParts parts) := by
  have head := headWidth_inlineSlots parts
  have body := bodyWidth_inlineSlots parts
  simp only [inlineSlots] at head body
  rw [assemble_eq]
  simp only [head, body, Nat.add_zero]
  split
  · rfl
  · show Except.ok (headOf _ (inlineSlots parts) ++ bodiesOf (inlineSlots parts)) = _
    rw [headOf_inline, bodiesOf_inline, ByteArray.append_empty]

/-- A run of equal-width elements is as wide as their count says. -/
theorem concatParts_size (width : Nat) : ∀ (parts : List Bytes),
    (∀ part ∈ parts, part.size = width) →
      (concatParts parts).size = parts.length * width := by
  -- Each appended element adds exactly one common element width.
  intro parts widths
  induction parts <;> simp_all [concatParts, Nat.succ_mul]
  omega

/-- Cutting a run of equal-width elements into windows gives the elements back. -/
theorem map_extract_concatParts (width : Nat) (parts : List Bytes)
    (widths : ∀ part ∈ parts, part.size = width) :
    (List.range parts.length).map
        (fun index => (concatParts parts).extract (index * width) ((index + 1) * width))
      = parts := by
  -- Recover one interval per element and compare each recovered interval with its original payload.
  apply List.ext_getElem
  · simp
  · intro index inRange inParts
    simp only [List.getElem_map, List.getElem_range]
    rw [extract_concatParts width parts widths index inParts]
    simp [inParts]

/-- Slots for a sequence of variable elements, each reached through an offset. -/
abbrev offsetSlots (parts : List Bytes) : List (Bool × Bytes) :=
  (parts.map fun _ => false).zip parts

/-- One element puts one offset slot on the front of both. -/
theorem offsetSlots_cons (part : Bytes) (rest : List Bytes) :
    offsetSlots (part :: rest) = (false, part) :: offsetSlots rest := rfl

/-- Two runs of elements put their offset slots one after the other. -/
theorem offsetSlots_append (front back : List Bytes) :
    offsetSlots (front ++ back) = offsetSlots front ++ offsetSlots back := by
  induction front with
  | nil => rfl
  | cons part front ih => simp [offsetSlots_cons, ih]

/-- Where each body of such a sequence begins. -/
def runningOffsets (start : Nat) : List Bytes → List Nat
  | [] => []
  -- A body starts at the current cursor, and its byte length determines the next cursor.
  | part :: rest => start :: runningOffsets (start + part.size) rest

/-- The table is four bytes per element, and nothing else. -/
theorem headWidth_offset : ∀ (parts : List Bytes),
    headWidth (offsetSlots parts) = parts.length * bytesPerOffset := by
  -- Each variable-size element contributes exactly four header bytes, independently of payload length.
  intro parts
  induction parts <;> simp_all [offsetSlots_cons, headWidth_nil, headWidth_cons, Nat.succ_mul]
  omega

/-- The bodies of such a sequence are its elements laid end to end. -/
theorem bodiesOf_offset : ∀ (parts : List Bytes),
    bodiesOf (offsetSlots parts) = concatParts parts := by
  -- Every variable-size payload belongs to the body region in element order.
  intro parts
  induction parts <;> simp_all [offsetSlots_cons, bodiesOf_nil, bodiesOf_cons_variable, concatParts]

/-- One offset per element. -/
theorem runningOffsets_length : ∀ (parts : List Bytes) (start : Nat),
    (runningOffsets start parts).length = parts.length := by
  -- Advancing the byte cursor does not change the one-offset-per-element correspondence.
  intro parts start
  fun_induction runningOffsets start parts <;> simp_all

/-- Each offset in the table names where its own body begins. -/
theorem readUint_headOf_offset :
    -- Take a sequence, the start of its bodies and the bytes around its offset table.
    ∀ (parts : List Bytes) (start : Nat) (front bodies : Bytes)
    -- The index selects one of the parts.
    (index : Nat) (inside : index < parts.length),
    -- All the bodies fit in the four-byte offset range.
    start + bodyWidth (offsetSlots parts) < 2 ^ (8 * bytesPerOffset) →
    -- The four bytes at this index hold the start of the corresponding body.
    readUint (front ++ (headOf start (offsetSlots parts) ++ bodies))
        (front.size + index * bytesPerOffset) bytesPerOffset (by
          simp only [ByteArray.size_append, headOf_size, headWidth_offset, bytesPerOffset]
          omega) =
      (runningOffsets start parts)[index]'(by rw [runningOffsets_length]; exact inside) := by
  intro parts
  induction parts with
  | nil => intro _ _ _ index inside _; simp at inside
  | cons part rest ih =>
    intro start front bodies index inside nameable
    simp only [offsetSlots_cons, headOf_cons_variable, bodyWidth_cons_variable] at nameable ⊢
    match index with
    | 0 =>
      -- The first offset sits at the front of the table.
      simpa [runningOffsets, ByteArray.append_assoc] using
        readUint_offset front _ (show start < _ by omega)
    | index + 1 =>
      -- Every later one lies four bytes further along, which is the next element's.
      have onward := ih (start + part.size) (front ++ uintBytes bytesPerOffset start) bodies
        index (by simpa using inside) (by omega)
      simp only [ByteArray.size_append, ByteArray.append_assoc, uintBytes_size] at onward
      simpa [runningOffsets, ByteArray.append_assoc, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
        using onward

/-- The offsets of two runs: the second run starts past the bodies of the first. -/
theorem runningOffsets_append
    -- Two runs of variable-size elements and where the first body begins.
    (front back : List Bytes) (start : Nat) :
    -- The offsets of the second run start after the body bytes of the first run.
    runningOffsets start (front ++ back) =
      runningOffsets start front ++
        runningOffsets (start + bodyWidth (offsetSlots front)) back := by
  induction front generalizing start with
  | nil => simp [runningOffsets, offsetSlots, bodyWidth_nil]
  | cons part front ih =>
    simp [runningOffsets, ih, offsetSlots_cons, bodyWidth_cons_variable, Nat.add_assoc]

/-- Moving where the first body begins moves every offset by as much. -/
theorem runningOffsets_add
    -- A run of variable-size elements, where its first body begins, and a shift.
    (parts : List Bytes) (start shift : Nat) :
    -- Every offset in the table grows by the shift.
    runningOffsets (start + shift) parts = (runningOffsets start parts).map (· + shift) := by
  induction parts generalizing start with
  | nil => rfl
  | cons part rest ih =>
    simp only [runningOffsets, List.map_cons, List.cons.injEq, true_and]
    -- Move the shift past the element's size, so the rest is the same table shifted.
    rw [show start + shift + part.size = start + part.size + shift by omega, ih]

/-- The table reads back the offsets the layout named. -/
theorem readOffsets_headOf (parts : List Bytes) (start : Nat) (bodies : Bytes)
    (nameable : start + bodyWidth (offsetSlots parts) < 2 ^ (8 * bytesPerOffset)) :
    readOffsets (headOf start (offsetSlots parts) ++ bodies) parts.length
      (by simp [headOf_size, headWidth_offset]) = runningOffsets start parts := by
  -- Both tables have one entry per body, so compare their offsets position by position.
  apply List.ext_getElem
  · simp [readOffsets, runningOffsets_length]
  · intro index inRead _
    simp only [readOffsets, List.getElem_ofFn]
    have inParts : index < parts.length := by simpa [readOffsets] using inRead
    -- Read the selected four-byte header entry using the bounded integer round-trip theorem.
    have read := readUint_headOf_offset parts start .empty bodies index inParts nameable
    simpa only [ByteArray.size_empty, ByteArray.empty_append, Nat.zero_add] using read

/-- The spans between those offsets are the widths of the elements. -/
theorem offsetSpans_runningOffsets : ∀ (parts : List Bytes) (start : Nat),
    offsetSpans (runningOffsets start parts) (start + bodyWidth (offsetSlots parts))
      = .ok (parts.map ByteArray.size) := by
  intro parts
  induction parts with
  | nil => intro _; simp [runningOffsets, offsetSpans_nil]
  | cons part rest ih =>
    intro start
    -- Either this is the last element, closed by the budget, or the next one closes it.
    have onward := ih (start + part.size)
    cases rest <;> simp_all [runningOffsets, offsetSpans_nil, offsetSpans_single,
        offsetSpans_cons_cons, offsetSlots_cons, bodyWidth_nil,
        bodyWidth_cons_variable,
      Nat.add_assoc, Bind.bind, Except.bind, pure, Except.pure]

/-- Each body is cut back out of where its offset put it. -/
theorem map_extract_offsets : ∀ (parts : List Bytes) (front : Bytes),
    ((runningOffsets front.size parts).zip (parts.map ByteArray.size)).map
        (fun pair => (front ++ concatParts parts).extract pair.1 (pair.1 + pair.2))
      = parts := by
  intro parts
  -- Remove the first recovered body, then treat its bytes as part of the prefix for the suffix.
  induction parts with
  | nil => intro _; simp [runningOffsets]
  | cons part rest ih =>
    intro front
    have onward := ih (front ++ part)
    simp_all [runningOffsets, concatParts, ByteArray.append_assoc]

/-- A sequence of variable elements encodes to its table and then its bodies. -/
theorem assemble_offset (parts : List Bytes) (bytes : Bytes)
    (wrote : assemble (parts.map fun _ => false) parts = .ok bytes) :
    bytes = headOf (parts.length * bytesPerOffset) (offsetSlots parts) ++ concatParts parts := by
  -- Successful assembly guarantees that the entire table and payload fit the offset range.
  have nameable := assemble_nameable (parts.map fun _ => false) parts bytes wrote
  simp only [assemble_eq, ite_eq_right (show ¬ headWidth ((parts.map fun _ => false).zip parts)
    + bodyWidth ((parts.map fun _ => false).zip parts) ≥ 2 ^ (8 * bytesPerOffset) by omega),
    Pure.pure, Except.pure] at wrote
  rw [← Except.ok.inj wrote]
  show headOf (headWidth (offsetSlots parts)) (offsetSlots parts)
    ++ bodiesOf (offsetSlots parts) = _
  -- Replace the measured header by four bytes per element and the bodies by their concatenation.
  rw [headWidth_offset, bodiesOf_offset]

/-- The whole encoding is the table and the bodies together. -/
theorem offset_encoding_size (parts : List Bytes) :
    (headOf (parts.length * bytesPerOffset) (offsetSlots parts) ++ concatParts parts).size
      = parts.length * bytesPerOffset + bodyWidth (offsetSlots parts) := by
  -- Count the four-byte entries separately from the total payload bytes.
  rw [ByteArray.size_append, headOf_size, headWidth_offset, ← bodiesOf_size, bodiesOf_offset]

/-- Variable elements encode to their table and bodies, unless four bytes cannot name the size. -/
theorem assemble_offset_eq (parts : List Bytes) :
    assemble (parts.map fun _ => false) parts =
      if parts.length * bytesPerOffset + bodyWidth (offsetSlots parts) ≥ 2 ^ (8 * bytesPerOffset)
      then .error (.offsetOverflow (parts.length * bytesPerOffset + bodyWidth (offsetSlots parts)))
      else .ok (headOf (parts.length * bytesPerOffset) (offsetSlots parts) ++
        concatParts parts) := by
  have head := headWidth_offset parts
  simp only [offsetSlots] at head
  rw [assemble_eq]
  -- The table is four bytes per element, so the guard and the first offset agree.
  simp only [head]
  split
  · rfl
  -- The bodies are the elements laid end to end.
  · show Except.ok (headOf _ (offsetSlots parts) ++ bodiesOf (offsetSlots parts)) = _
    rw [bodiesOf_offset]

/-- The table of a written sequence of variable elements fits in the encoding. -/
theorem tableWidth_le_of_assemble_offset {parts : List Bytes} {bytes : Bytes}
    (wrote : assemble (parts.map fun _ => false) parts = .ok bytes) :
    parts.length * bytesPerOffset ≤ bytes.size := by
  rw [assemble_offset parts bytes wrote, offset_encoding_size]
  exact Nat.le_add_right ..

/-- A written sequence of variable elements has its exact size and reads back its offsets. -/
private theorem written_offsets (parts : List Bytes) (bytes : Bytes)
    (wrote : assemble (parts.map fun _ => false) parts = .ok bytes) :
    bytes.size = parts.length * bytesPerOffset + bodyWidth (offsetSlots parts) ∧
    readOffsets bytes parts.length (tableWidth_le_of_assemble_offset wrote) =
      runningOffsets (parts.length * bytesPerOffset) parts := by
  have named := assemble_nameable (parts.map fun _ => false) parts bytes wrote
  obtain rfl := assemble_offset parts bytes wrote
  refine ⟨offset_encoding_size parts, readOffsets_headOf parts _ _ ?_⟩
  simpa only [← headWidth_offset parts, offsetSlots] using named

/-- The bytes past the table of a written sequence are its elements laid end to end. -/
private theorem written_body (parts : List Bytes) (bytes : Bytes)
    (wrote : assemble (parts.map fun _ => false) parts = .ok bytes) :
    bytes.extract (parts.length * bytesPerOffset) bytes.size = concatParts parts := by
  rw [assemble_offset parts bytes wrote]
  apply ByteArray.extract_append_eq_right
  · rw [headOf_size, headWidth_offset]
  · exact ByteArray.size_append

/-- The table and bodies of two joined runs are as wide as their two encodings together. -/
private theorem joined_width_eq (left right : List Bytes) (leftBytes rightBytes : Bytes)
    (leftWrote : assemble (left.map fun _ => false) left = .ok leftBytes)
    (rightWrote : assemble (right.map fun _ => false) right = .ok rightBytes) :
    (left ++ right).length * bytesPerOffset + bodyWidth (offsetSlots (left ++ right)) =
      leftBytes.size + rightBytes.size := by
  obtain ⟨leftSize, -⟩ := written_offsets left leftBytes leftWrote
  obtain ⟨rightSize, -⟩ := written_offsets right rightBytes rightWrote
  rw [offsetSlots_append, bodyWidth_append, List.length_append, Nat.add_mul, leftSize, rightSize]
  omega

/-- Two joined runs overflow exactly when their two encodings together reach `2^32` bytes. -/
theorem assemble_offset_append
    -- Two runs of variable-size elements.
    (left right : List Bytes) (leftBytes rightBytes : Bytes)
    -- The left run encodes to `leftBytes`.
    (leftWrote : assemble (left.map fun _ => false) left = .ok leftBytes)
    -- The right run encodes to `rightBytes`.
    (rightWrote : assemble (right.map fun _ => false) right = .ok rightBytes) :
    -- The joined run fails at the total size of both encodings, if four bytes cannot name it.
    assemble ((left ++ right).map fun _ => false) (left ++ right) =
      if leftBytes.size + rightBytes.size ≥ 2 ^ (8 * bytesPerOffset)
      then .error (.offsetOverflow (leftBytes.size + rightBytes.size))
      -- Otherwise it encodes to its table and its bodies.
      else .ok (headOf ((left ++ right).length * bytesPerOffset) (offsetSlots (left ++ right)) ++
        concatParts (left ++ right)) := by
  rw [assemble_offset_eq, joined_width_eq left right leftBytes rightBytes leftWrote rightWrote]

/-- The encoding of two joined runs is as long as their two encodings together. -/
theorem assemble_offset_append_size
    -- Two runs of variable-size elements, their encodings, and the encoding of the joined run.
    (left right : List Bytes) (leftBytes rightBytes joined : Bytes)
    -- The left run encodes to `leftBytes`.
    (leftWrote : assemble (left.map fun _ => false) left = .ok leftBytes)
    -- The right run encodes to `rightBytes`.
    (rightWrote : assemble (right.map fun _ => false) right = .ok rightBytes)
    -- The joined run encodes to `joined`.
    (joinedWrote : assemble ((left ++ right).map fun _ => false) (left ++ right) = .ok joined) :
    -- The joined encoding is as long as the two encodings together.
    joined.size = leftBytes.size + rightBytes.size := by
  obtain ⟨joinedSize, -⟩ := written_offsets (left ++ right) joined joinedWrote
  rw [joinedSize, joined_width_eq left right leftBytes rightBytes leftWrote rightWrote]

/-- Joining two runs of variable-size elements shifts the offsets of both tables. -/
theorem readOffsets_assemble_offset_append
    -- Two runs of variable-size elements, their encodings, and the encoding of the joined run.
    (left right : List Bytes) (leftBytes rightBytes joined : Bytes)
    -- The left run encodes to `leftBytes`.
    (leftWrote : assemble (left.map fun _ => false) left = .ok leftBytes)
    -- The right run encodes to `rightBytes`.
    (rightWrote : assemble (right.map fun _ => false) right = .ok rightBytes)
    -- The joined run encodes to `joined`.
    (joinedWrote : assemble ((left ++ right).map fun _ => false) (left ++ right) = .ok joined) :
    -- Left offsets grow by the right table width, right offsets by the whole left encoding.
    readOffsets joined (left.length + right.length)
        (by simpa only [List.length_append] using tableWidth_le_of_assemble_offset joinedWrote) =
      (readOffsets leftBytes left.length (tableWidth_le_of_assemble_offset leftWrote)).map
        (· + right.length * bytesPerOffset) ++
      (readOffsets rightBytes right.length (tableWidth_le_of_assemble_offset rightWrote)).map
        (· + leftBytes.size) := by
  obtain ⟨leftSize, leftOffsets⟩ := written_offsets left leftBytes leftWrote
  obtain ⟨-, rightOffsets⟩ := written_offsets right rightBytes rightWrote
  obtain ⟨-, joinedOffsets⟩ := written_offsets (left ++ right) joined joinedWrote
  -- Each run's offsets come from where its first body begins in the joined encoding.
  simp only [← List.length_append, joinedOffsets]
  rw [runningOffsets_append, leftOffsets, rightOffsets,
    List.length_append, Nat.add_mul, runningOffsets_add,
    show left.length * bytesPerOffset + right.length * bytesPerOffset +
      bodyWidth (offsetSlots left) = right.length * bytesPerOffset + leftBytes.size by omega,
    runningOffsets_add]

/-- The bodies of two joined runs are the bodies of the left run, then those of the right. -/
theorem extract_assemble_offset_append
    -- Two runs of variable-size elements, their encodings, and the encoding of the joined run.
    (left right : List Bytes) (leftBytes rightBytes joined : Bytes)
    -- The left run encodes to `leftBytes`.
    (leftWrote : assemble (left.map fun _ => false) left = .ok leftBytes)
    -- The right run encodes to `rightBytes`.
    (rightWrote : assemble (right.map fun _ => false) right = .ok rightBytes)
    -- The joined run encodes to `joined`.
    (joinedWrote : assemble ((left ++ right).map fun _ => false) (left ++ right) = .ok joined) :
    -- Past the joined table come the bytes past each table, left first.
    joined.extract ((left.length + right.length) * bytesPerOffset) joined.size =
      leftBytes.extract (left.length * bytesPerOffset) leftBytes.size ++
        rightBytes.extract (right.length * bytesPerOffset) rightBytes.size := by
  rw [← List.length_append, written_body (left ++ right) joined joinedWrote,
    written_body left leftBytes leftWrote, written_body right rightBytes rightWrote,
    concatParts_append]

/-- The first offset names where the bodies begin. -/
theorem runningOffsets_head (start : Nat) (part : Bytes) (rest : List Bytes) :
    (runningOffsets start (part :: rest)).headD 0 = start := by
  -- The first body begins at the initial cursor before any payload length is added.
  simp [runningOffsets]

/-- A struct of fields that each take a byte takes one itself. -/
theorem fieldsFixedSize_pos : ∀ (fields : List Desc) (width : Nat),
    ¬ fields.isEmpty = true →
    (∀ field ∈ fields, ∀ w, field.fixedSize = some w → 0 < w) →
    Desc.fieldsFixedSize fields = some width → 0 < width := by
  intro fields width notEmpty widths fixed
  cases fields with
  | nil => simp at notEmpty
  | cons field rest =>
    -- The first field alone already takes a byte, whatever the rest take.
    simp only [Desc.fieldsFixedSize] at fixed
    split at fixed <;> simp_all
    omega

end EthLib.Serialization.Ssz
