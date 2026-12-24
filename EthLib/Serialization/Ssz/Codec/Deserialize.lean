module

public import EthLib.Serialization.Ssz.Codec.Serialize

/-!
Turning bytes back into a value, refusing anything a value would not have produced.

Serialization is injective, so an input encodes at most one value.

An input that encodes none is refused.

The core rules are stated in EthLib's own terms, one step per comment.

[EIP-7495][eip7495] and [EIP-7916][eip7916] deserialize the progressive types as the core ones.

[EIP-8016][eip8016] adds the compatible union.

[eip7495]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7495.md#deserialization
[eip7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#serialization
[eip8016]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8016.md#deserialization
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- What one slot of a struct's fixed part holds. -/
inductive FixedPartSlot where
  /-- The field itself, written in place. -/
  | inline (bytes : Bytes)
  /-- Where the field's body begins, the body following the fixed part. -/
  | offset (start : Nat)

/-- The bytes a slot holds in place, a body having none of its own here. -/
def FixedPartSlot.held : FixedPartSlot → Bytes
  | .inline bytes => bytes
  | .offset _ => .empty


/-- Little-endian bytes read back as an unsigned integer.

The read takes `width` bytes from `start`, and the data must hold all of them.

A width of zero needs no bytes, wherever the read starts. -/
def readUint (data : Bytes) (start width : Nat) (room : width ≤ data.size - start) : Nat :=
  Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin width => data[start + i.val]'(by omega))

/-- The offset table at the front of an encoding, one entry per variable-size part. -/
def readOffsets (data : Bytes) (count : Nat) (room : count * bytesPerOffset ≤ data.size) :
    List Nat :=
  -- Offset `i` is the little-endian uint32 at bytes `4i` to `4i + 4`.
  --
  -- The spans between offsets are checked later, as a whole.
  List.ofFn fun i : Fin count =>
    readUint data (i.val * bytesPerOffset) bytesPerOffset (by unfold bytesPerOffset at *; omega)

/-- Bits recovered from packed bytes, the first bit lowest in the first byte. -/
def unpackBits (data : Bytes) (count : Nat) : Array Bool :=
  -- Bit `i` is bit `i mod 8` of byte `floor(i / 8)`, as the packing put it.
  (Array.range count).map fun i => (data[i / 8]?.getD 0 >>> UInt8.ofNat (i % 8)) &&& 1 == 1

/--
Position of the highest set bit of a byte, counted from the low end.

Zero is returned for an all-zero byte.

The bitlist decoder rejects that case before it looks for a delimiter.
-/
def highestBit (byte : UInt8) : Nat :=
  if (byte >>> UInt8.ofNat 7) &&& 1 == 1 then 7
  else if (byte >>> UInt8.ofNat 6) &&& 1 == 1 then 6
  else if (byte >>> UInt8.ofNat 5) &&& 1 == 1 then 5
  else if (byte >>> UInt8.ofNat 4) &&& 1 == 1 then 4
  else if (byte >>> UInt8.ofNat 3) &&& 1 == 1 then 3
  else if (byte >>> UInt8.ofNat 2) &&& 1 == 1 then 2
  else if (byte >>> UInt8.ofNat 1) &&& 1 == 1 then 1
  else 0

/-- The spans so far, in reverse order, then the spans of `offsets`.

The loop runs in constant stack for any number of offsets. -/
def offsetSpansFrom : List Nat → Nat → List Nat → Except Err (List Nat)
  | [], _, done => .ok done.reverse
  -- The last body runs from its offset to the end of the scope, so its offset is at most the scope.
  | [start], scope, done =>
      if scope < start then .error (.offsetPastScope start scope)
      else .ok ((scope - start) :: done).reverse
  -- Every other body ends where the next one begins, so offsets never decrease.
  | start :: next :: rest, scope, done =>
      if next < start then .error (.offsetUnordered start next)
      else offsetSpansFrom (next :: rest) scope ((next - start) :: done)

/--
Width of each body, from the table and the budget it closes over.

For example, offsets 12, 17 and 20 in 27 bytes give the spans `12..17`, `17..20` and `20..27`.

The whole table is settled before any body is read.

A corrupt one is then refused as a table, not as whatever a bad span made of it.
-/
def offsetSpans (offsets : List Nat) (scope : Nat) : Except Err (List Nat) :=
  offsetSpansFrom offsets scope []

/-- Where each field's bytes sit inside a struct's encoding. -/
def readSlots : List Desc → Bytes → Nat → Except Err (List FixedPartSlot × Nat)
  | [], _, position => .ok ([], position)
  | field :: fields, data, position =>
    match field.fixedSize with
    -- A fixed-size field sits in place, over its own width.
    | some width => do
      if position + width > data.size then throw (.truncated (position + width) data.size)
      let (rest, ending) ← readSlots fields data (position + width)
      return (.inline (data.extract position (position + width)) :: rest, ending)
    -- A variable-size field leaves its four-byte offset in place.
    | none => do
      if short : position + bytesPerOffset > data.size then
        throw (.truncated (position + bytesPerOffset) data.size)
      else
        let (rest, ending) ← readSlots fields data (position + bytesPerOffset)
        return (.offset (readUint data position bytesPerOffset (by omega)) :: rest, ending)

/-- Where each body begins, in the order the table names them. -/
def bodyStarts : List FixedPartSlot → List Nat
  | [] => []
  -- Inline fields have no body reference, so only variable-field offsets enter the span table.
  | .inline _ :: rest => bodyStarts rest
  | .offset start :: rest => start :: bodyStarts rest

/--
The bytes of each field of a struct, in order.

A slot written in place gives its own bytes, and a slot behind an offset takes the next body.
-/
def fillSlots : List FixedPartSlot → List Bytes → List Bytes
  | [], _ => []
  | .inline bytes :: slots, bodies => bytes :: fillSlots slots bodies
  | .offset _ :: slots, body :: bodies => body :: fillSlots slots bodies
  -- The bodies are cut one per offset, so a slot behind an offset never runs out of them.
  | .offset _ :: slots, [] => fillSlots slots []

/--
The budget a struct encoding has to give, settled before any of its fields is read.

Checking it here is what makes a refusal name the input rather than whichever field ran out.
-/
def structBudget (fields : List Desc) (scope : Nat) : Except Err Unit :=
  match Desc.fieldsFixedSize fields with
  -- A struct of fixed width encodes to that width exactly, at every value it holds.
  | some width => if scope != width then .error (.scope width scope) else .ok ()
  -- A fixed part wider than the budget would read bytes belonging to something else.
  | none =>
    let front := Desc.leadingWidth fields
    if scope < front then .error (.scopeTooSmall front scope) else .ok ()

/--
The slots of a struct's fixed part, and where that part ends.

The budget is settled first, so no slot is read past the input.
-/
def structSlots (fields : List Desc) (data : Bytes) : Except Err (List FixedPartSlot × Nat) := do
  -- [The reference][decode] refuses an input of `2^32` bytes or more.
  --
  -- [decode]: https://github.com/ethereum/ssz-specs/blob/ce349963b90f029d510a28279b5042ed199c3bc6/src/ssz/container.py#L195-L198
  --
  -- Serialization never writes one, since four-byte offsets could not address it.
  if data.size ≥ 2 ^ (8 * bytesPerOffset) then throw (.offsetOverflow data.size)
  structBudget fields data.size
  readSlots fields data 0

/-- The body of each field behind an offset, once the offsets are checked against the input. -/
def offsetBodies (data : Bytes) (slots : List FixedPartSlot) (leading : Nat) : Except Err
    (List Bytes) := do
  let offsets := bodyStarts slots
  -- With no bodies, the slots just read are the whole encoding, and no unused byte follows.
  if offsets.isEmpty then
    if data.size != leading then throw (.scope leading data.size)
    return []
  -- The first body starts where the slots end; anything else leaves a gap or an overlap.
  if offsets.headD 0 != leading then throw (.firstOffset leading (offsets.headD 0))
  -- Validate the complete offset order before extracting any variable payload.
  let spans ← offsetSpans offsets data.size
  -- Each body runs from its offset over its span.
  return List.zipWith (fun start span => data.extract start (start + span)) offsets spans

/-- Each field's own bytes, once the offsets in the fixed part are checked against the input. -/
def structBodies (data : Bytes) (slots : List FixedPartSlot) (leading : Nat) : Except Err
    (List Bytes) :=
  -- The fields written in place keep their bytes, and the others take the bodies in order.
  fillSlots slots <$> offsetBodies data slots leading

/--
Each field's own bytes, cut out of a struct encoding.

Fixed fields are read in place, and each variable one is reached through its offset.
-/
def structSlices (fields : List Desc) (data : Bytes) : Except Err (List Bytes) := do
  let (slots, leading) ← structSlots fields data
  structBodies data slots leading

/-- Byte ranges of a fixed-count sequence, with offsets only for variable-size elements. -/
def vectorSlices (element : Desc) (length : Nat) (data : Bytes) :
    Except Err (List Bytes) := do
  -- The reference refuses an input of `2^32` bytes or more, as for a struct.
  if data.size ≥ 2 ^ (8 * bytesPerOffset) then throw (.offsetOverflow data.size)
  match element.fixedSize with
  -- Fixed-size elements of width `w`: `N * w` bytes, element `i` at bytes `i * w` to `(i + 1) * w`.
  | some width =>
    let expected := width * length
    if data.size != expected then throw (.scope expected data.size)
    return (List.range length).map fun i => data.extract (i * width) ((i + 1) * width)
  | none =>
    -- The count is declared, so the table's own width is known before it is read.
    --
    -- The table of `N` offsets takes `4N` bytes, which the scope must hold.
    let expectedFirst := length * bytesPerOffset
    if short : data.size < expectedFirst then throw (.scopeTooSmall expectedFirst data.size)
    else
      if length == 0 then return []
      let offsets := readOffsets data length (Nat.le_of_not_lt short)
      -- The first body starts right after the table, so the first offset is `4N`.
      if offsets.headD 0 != expectedFirst then
        throw (.firstOffset expectedFirst (offsets.headD 0))
      let spans ← offsetSpans offsets data.size
      -- Each offset is paired with its span, in a loop of constant stack.
      return List.zipWith (fun start span => data.extract start (start + span)) offsets spans

/-- Where each element's bytes sit, for a sequence whose count the encoding carries. -/
def listSlices (element : Desc) (limit : Option Nat) (data : Bytes) :
    Except Err (List Bytes) := do
  -- The reference refuses an input of `2^32` bytes or more, as for a struct.
  if data.size ≥ 2 ^ (8 * bytesPerOffset) then throw (.offsetOverflow data.size)
  let scope := data.size
  -- An empty scope holds the empty list.
  if scope == 0 then return []
  match element.fixedSize with
  | some width =>
    -- Elements of no width pack to nothing, so no count of them spends a byte.
    if width == 0 then throw .scopeWidthless
    -- Fixed-size elements: the scope is a multiple of the width `w`, and the count is `scope / w`.
    if scope % width != 0 then throw (.scopeUndivided scope width)
    let count := scope / width
    -- The count is at most the limit, where the type has one.
    if let some cap := limit then
      if count > cap then throw (.overLimit cap count)
    return (List.range count).map fun i => data.extract (i * width) ((i + 1) * width)
  | none =>
    -- The first offset is the table's own width, so it gives the count as well as the start.
    --
    -- So it is at least 4, a multiple of 4 and at most the scope, and the count is `first / 4`.
    if short : scope < bytesPerOffset then throw (.scopeTooSmall bytesPerOffset scope)
    else
      let first := readUint data 0 bytesPerOffset (by omega)
      if first < bytesPerOffset then throw (.offsetBelowTable first)
      if first % bytesPerOffset != 0 then throw (.offsetUnaligned first)
      if past : first > scope then throw (.offsetPastScope first scope)
      else
        let count := first / bytesPerOffset
        -- The count is at most the limit, where the type has one.
        if let some cap := limit then
          if count > cap then throw (.overLimit cap count)
        let offsets := readOffsets data count (Nat.le_trans (Nat.div_mul_le_self _ _)
          (Nat.le_of_not_lt past))
        let spans ← offsetSpans offsets scope
        -- Each offset is paired with its span, in a loop of constant stack.
        return List.zipWith (fun start span => data.extract start (start + span)) offsets spans

/--
Bits recovered from a delimited encoding.

The highest set bit closes the sequence, and everything below it is data.

For example, the byte `0000_1101` has its closing bit at position 3, and it holds the bits 1, 0, 1.
-/
def unpackDelimited (limit : Option Nat) (data : Bytes) : Except Err (Array Bool) := do
  -- Even an empty value carries its closing bit, so no encoding is empty.
  if data.size == 0 then throw .emptyEncoding
  let final := data[data.size - 1]?.getD 0
  -- Trailing zero bytes would give one value a second encoding.
  if final == 0 then
    if data.data.all (· == 0) then throw .noDelimiter else throw .trailingZeros
  -- Inside the final byte, the closing bit is the highest one set.
  --
  -- So the count is `8 * (n - 1) + h`, for `n` bytes and that bit at position `h`.
  let count := 8 * (data.size - 1) + highestBit final
  -- The count is at most the limit, where the type has one.
  if let some cap := limit then
    if count > cap then throw (.overLimit cap count)
  return unpackBits data count

mutual

/-- The value an encoding holds, read against the type it is meant to fit. -/
def deserialize : Desc → Bytes → Except Err Value
  -- boolean: exactly one byte, `0x00` for false or `0x01` for true; any other byte is refused.
  | .bool, data => do
    if data.size != 1 then throw (.scope 1 data.size)
    match data[0]?.getD 0 with
    | 0 => return .bool false
    | 1 => return .bool true
    | byte => throw (.notABit byte.toNat)
  -- uintN: exactly `N / 8` bytes, read little-endian; the type holds the byte width `N / 8`.
  | .uint width, data => do
    if wrong : data.size ≠ width then throw (.scope width data.size)
    else return .uint (readUint data 0 width (by omega))
  -- A byte array is read as a sequence of bytes would be, the size bound first.
  --
  -- ByteVector[N]: exactly `N` bytes.
  | .byteVector length, data => do
    if data.size ≥ 2 ^ (8 * bytesPerOffset) then throw (.offsetOverflow data.size)
    if data.size != length then throw (.scope length data.size)
    return .bytes data
  -- ByteList[N]: at most `N` bytes, the size bound first.
  | .byteList limit, data => do
    if data.size ≥ 2 ^ (8 * bytesPerOffset) then throw (.offsetOverflow data.size)
    if data.size > limit then throw (.overLimit limit data.size)
    return .bytes data
  -- Bitvector[N]: exactly `ceil(N / 8)` bytes.
  | .bitVector length, data => do
    let expected := length.ceilDiv 8
    if data.size != expected then throw (.scope expected data.size)
    -- Bits above the last declared one are padding, and a set one is not canonical.
    if length % 8 != 0 && data.size > 0 then
      let last := data[data.size - 1]?.getD 0
      if last >>> UInt8.ofNat (length % 8) != 0 then throw (.paddingBits last)
    return .bits (unpackBits data length)
  -- Bitlist[N]: the closing bit gives the count, at most `N`.
  | .bitList limit, data => return .bits (← unpackDelimited (some limit) data)
  -- EIP-7916: a ProgressiveBitlist reads as a Bitlist[N], bounded only where a shape declares it.
  | .progressiveBitList limit, data => return .bits (← unpackDelimited limit data)
  -- Vector[type, N]: `N` elements, each read against the element type.
  | .vector element length, data => do
    let slices ← vectorSlices element length data
    return .seq (← deserializeEach element slices)
  -- List[type, N]: the count follows from the scope, then each element is read.
  | .list element limit, data => do
    let slices ← listSlices element (some limit) data
    return .seq (← deserializeEach element slices)
  -- EIP-7916: a ProgressiveList reads as a List[type, N], bounded only where a shape declares it.
  | .progressiveList element limit, data => do
    let slices ← listSlices element limit data
    return .seq (← deserializeEach element slices)
  -- Container: the fields in declaration order.
  | .container _ fields, data => return .seq (← deserializeStruct fields data)
  -- EIP-7495: a ProgressiveContainer reads as a Container of its declared fields.
  | .progressiveContainer _ _ fields, data => return .seq (← deserializeStruct fields data)
  -- EIP-8016: the first byte of the scope is the selector, and the rest is the selected type.
  --
  -- An input of less than one byte has no selector, and is refused.
  | .compatibleUnion selectors options, data => do
    if data.size < 1 then throw .noSelector
    deserializeOption selectors options (data[0]?.getD 0).toNat (data.extract 1 data.size)
termination_by d => (sizeOf d, 0)

/-- Each element of a sequence decoded on its own. -/
def deserializeEach (element : Desc) (slices : List Bytes) : Except Err (List Value) :=
  deserializeEachFrom element slices []
termination_by (sizeOf element, slices.length + 1)

/-- The values decoded so far, in reverse order, then each element of `slices` decoded.

The loop runs in constant stack for any number of elements. -/
def deserializeEachFrom (element : Desc) : List Bytes → List Value → Except Err (List Value)
  | [], done => .ok done.reverse
  | slice :: rest, done => do
    let head ← deserialize element slice
    deserializeEachFrom element rest (head :: done)
termination_by slices => (sizeOf element, slices.length)

/--
Each field of a struct, decoded from its encoding.

An input breaking several rules is refused for the first one met, in the order of the steps below.

That order is EthLib's choice, so that one input always gets one refusal.
-/
def deserializeStruct (fields : List Desc) (data : Bytes) : Except Err (List Value) := do
  -- EthLib's step 1, the budget: the input against the width of the fixed part.
  --
  -- EthLib's step 2, the fixed part: each fixed field and each offset, read in place.
  let (slots, leading) ← structSlots fields data
  -- Fixed fields are checked before any offset is trusted, if there are offsets at all.
  if !(bodyStarts slots).isEmpty then checkInline fields slots
  -- EthLib's step 3, the table: the offsets as a whole, against the fixed part and the scope.
  --
  -- EthLib's step 4, the bodies: each variable field, in declaration order.
  let slices ← structBodies data slots leading
  -- A fixed field checked above decodes the same way here, so only a body can refuse now.
  deserializeFields fields slices
termination_by (sizeOf fields, 1)

/-- Each field written in place decoded on its own, a field behind an offset skipped. -/
def checkInline : List Desc → List FixedPartSlot → Except Err Unit
  | [], _ | _ :: _, [] => .ok ()
  | field :: fields, .inline bytes :: slots => do
    let _ ← deserialize field bytes
    checkInline fields slots
  | _ :: fields, .offset _ :: slots => checkInline fields slots
termination_by fields => (sizeOf fields, 0)

/-- Each field of a struct decoded on its own, against the type it was declared as. -/
def deserializeFields : List Desc → List Bytes → Except Err (List Value)
  | [], [] => .ok []
  | field :: fields, slice :: slices => do
    let head ← deserialize field slice
    let tail ← deserializeFields fields slices
    return head :: tail
  | _, _ => .error .typeMismatch
termination_by fields => (sizeOf fields, 0)

/--
The value of the option a selector names, under that selector.

The option is searched for here rather than looked up and returned.

What is decoded then stays a part of the union's own type.
-/
def deserializeOption : List Nat → List Desc → Nat → Bytes → Except Err Value
  -- EIP-8016: a selector that names no option is out of bounds, and refused.
  | [], [], selector, _ => .error (.unknownSelector selector)
  | chosen :: selectors, option :: options, selector, data =>
    if chosen == selector then do
      -- EIP-8016 makes a union with a selector outside 1 to 127 an illegal type.
      --
      -- A legal declaration names only selectors in range, so an encoding is held to that range.
      checkSelector selector
      return .union selector (← deserialize option data)
    else deserializeOption selectors options selector data
  -- Selectors and options that do not pair up name no union.
  | _, _, _, _ => .error .badDeclaration
termination_by _ options => (sizeOf options, 0)

end

end EthLib.Serialization.Ssz
