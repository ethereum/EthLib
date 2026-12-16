module

public import EthLib.Serialization.Ssz.Type.Valid
public import EthLib.Serialization.Ssz.Eip8526.Hash

/-!
# EIP-8526 hash-tagged SSZ declarations

Each composite binds `sha256` or `shake256_320`, and mixed-hash nesting is rejected.

Ordinary SSZ `Union` is represented alongside `CompatibleUnion` without modifying `Desc`.

Source: [EIP-8526 SHAKE256/320 draft (ethereum/EIPs#12937, 2a471bdce)][spec].

[spec]: https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- An SSZ type declaration carrying an explicit `HashKind` on every composite constructor. -/
inductive TaggedDesc where
  /-- Boolean basic type (no declaration-level hash). -/
  | bool
  /-- Unsigned integer basic type of `byteWidth` bytes (no declaration-level hash). -/
  | uint (byteWidth : Nat)
  /-- Fixed-length byte vector with bound hash. -/
  | byteVector (hash : HashKind) (length : Nat)
  /-- Bounded byte list with bound hash. -/
  | byteList (hash : HashKind) (limit : Nat)
  /-- Fixed-length bitvector with bound hash. -/
  | bitVector (hash : HashKind) (length : Nat)
  /-- Bounded bitlist with bound hash. -/
  | bitList (hash : HashKind) (limit : Nat)
  /-- Progressive bitlist with bound hash. -/
  | progressiveBitList (hash : HashKind) (limit : Option Nat)
  /-- Fixed-length element vector with bound hash. -/
  | vector (hash : HashKind) (element : TaggedDesc) (length : Nat)
  /-- Bounded element list with bound hash. -/
  | list (hash : HashKind) (element : TaggedDesc) (limit : Nat)
  /-- Progressive element list with bound hash. -/
  | progressiveList (hash : HashKind) (element : TaggedDesc) (limit : Option Nat)
  /-- Container of named fields with bound hash. -/
  | container (hash : HashKind) (names : List String) (fields : List TaggedDesc)
  /-- Progressive container with active-fields layout and bound hash. -/
  | progressiveContainer (hash : HashKind) (activeFields : List Bool)
      (names : List String) (fields : List TaggedDesc)
  /-- Compatible union with explicit selectors (`1..127`) and bound hash. -/
  | compatibleUnion (hash : HashKind) (selectors : List Nat) (options : List TaggedDesc)
  /-- Ordinary SSZ union (`0..127`, optional `None` at selector 0) with bound hash. -/
  | union (hash : HashKind) (options : List (Option TaggedDesc))
  deriving Inhabited

/-- The declared hash of a composite type, or `none` for a basic type. -/
def TaggedDesc.hash? : TaggedDesc → Option HashKind
  | .bool | .uint _ => none
  | .byteVector h _ | .byteList h _ | .bitVector h _ | .bitList h _
  | .progressiveBitList h _ | .vector h _ _ | .list h _ _
  | .progressiveList h _ _ | .container h _ _ | .progressiveContainer h _ _ _
  | .compatibleUnion h _ _ | .union h _ => some h

/-- Immediate child type declarations of a composite type. -/
def TaggedDesc.children : TaggedDesc → List TaggedDesc
  | .bool | .uint _ | .byteVector _ _ | .byteList _ _
  | .bitVector _ _ | .bitList _ _ | .progressiveBitList _ _ => []
  | .vector _ elem _ | .list _ elem _ | .progressiveList _ elem _ => [elem]
  | .container _ _ fields | .progressiveContainer _ _ _ fields => fields
  | .compatibleUnion _ _ options => options
  | .union _ options => options.filterMap id

/-- Whether a tagged declaration is a basic type. -/
def TaggedDesc.isBasic : TaggedDesc → Bool
  | .bool | .uint _ => true
  | _ => false

/-- Size bound for an element wrapped in `Option.some` inside a list. -/
theorem sizeOf_lt_of_mem_opt {α : Type} [SizeOf α] {x : α} {xs : List (Option α)}
    (h : some x ∈ xs) : sizeOf x < sizeOf xs := by
  have h1 := List.sizeOf_lt_of_mem h
  simp only [Option.some.sizeOf_spec] at h1
  omega

/-- Nesting depth of a tagged declaration. -/
def TaggedDesc.nesting : TaggedDesc → Nat
  | .bool | .uint _ | .byteVector _ _ | .byteList _ _
  | .bitVector _ _ | .bitList _ _ | .progressiveBitList _ _ => 1
  | .vector _ elem _ | .list _ elem _ | .progressiveList _ elem _ => elem.nesting + 1
  | .container _ _ fields | .progressiveContainer _ _ _ fields =>
    fields.attach.foldl (fun acc ⟨field, _⟩ => max acc field.nesting) 0 + 1
  | .compatibleUnion _ _ options =>
    options.attach.foldl (fun acc ⟨opt, _⟩ => max acc opt.nesting) 0 + 1
  | .union _ options =>
    options.attach.foldl (fun acc ⟨opt, hopt⟩ =>
      match h : opt with
      | none => acc
      | some inner =>
        have : sizeOf inner < sizeOf options := sizeOf_lt_of_mem_opt (h ▸ hopt)
        max acc inner.nesting) 0 + 1

/-- Uniformly tag every composite constructor in a `Desc` with `hash`. -/
def TaggedDesc.ofDesc (hash : HashKind) : Desc → TaggedDesc
  | .bool => .bool
  | .uint w => .uint w
  | .byteVector n => .byteVector hash n
  | .byteList n => .byteList hash n
  | .bitVector n => .bitVector hash n
  | .bitList n => .bitList hash n
  | .progressiveBitList n => .progressiveBitList hash n
  | .vector e n => .vector hash (TaggedDesc.ofDesc hash e) n
  | .list e n => .list hash (TaggedDesc.ofDesc hash e) n
  | .progressiveList e n => .progressiveList hash (TaggedDesc.ofDesc hash e) n
  | .container names fields =>
    .container hash names (fields.map (TaggedDesc.ofDesc hash))
  | .progressiveContainer active names fields =>
    .progressiveContainer hash active names (fields.map (TaggedDesc.ofDesc hash))
  | .compatibleUnion sels opts =>
    .compatibleUnion hash sels (opts.map (TaggedDesc.ofDesc hash))

/-- Erase hash tags to an ordinary `Desc`, returning `none` if an ordinary `union` is present. -/
def TaggedDesc.erase? : TaggedDesc → Option Desc
  | .bool => some .bool
  | .uint w => some (.uint w)
  | .byteVector _ n => some (.byteVector n)
  | .byteList _ n => some (.byteList n)
  | .bitVector _ n => some (.bitVector n)
  | .bitList _ n => some (.bitList n)
  | .progressiveBitList _ n => some (.progressiveBitList n)
  | .vector _ e n => do return .vector (← e.erase?) n
  | .list _ e n => do return .list (← e.erase?) n
  | .progressiveList _ e n => do return .progressiveList (← e.erase?) n
  | .container _ names fields => do
    let erased ← fields.mapM TaggedDesc.erase?
    return .container names erased
  | .progressiveContainer _ active names fields => do
    let erased ← fields.mapM TaggedDesc.erase?
    return .progressiveContainer active names erased
  | .compatibleUnion _ sels opts => do
    let erased ← opts.mapM TaggedDesc.erase?
    return .compatibleUnion sels erased
  | .union _ _ => none

/-- Check whether every composite descendant uses `expected`. -/
def TaggedDesc.allHashesMatch (expected : HashKind) : TaggedDesc → Bool
  | .bool | .uint _ => true
  | .byteVector h _ | .byteList h _ | .bitVector h _ | .bitList h _
  | .progressiveBitList h _ => h == expected
  | .vector h e _ | .list h e _ | .progressiveList h e _ =>
    h == expected && e.allHashesMatch expected
  | .container h _ fields | .progressiveContainer h _ _ fields =>
    h == expected && fields.attach.all (fun ⟨f, _⟩ => f.allHashesMatch expected)
  | .compatibleUnion h _ opts =>
    h == expected && opts.attach.all (fun ⟨o, _⟩ => o.allHashesMatch expected)
  | .union h opts =>
    h == expected && opts.attach.all fun ⟨opt, hopt⟩ =>
      match h : opt with
      | none => true
      | some inner =>
        have : sizeOf inner < sizeOf opts := sizeOf_lt_of_mem_opt (h ▸ hopt)
        inner.allHashesMatch expected

/-- Whether a declaration is hash-homogeneous: every composite child agrees with its parent. -/
def TaggedDesc.homogeneous (t : TaggedDesc) : Bool :=
  match t.hash? with
  | none => true
  | some h => t.allHashesMatch h

/-- Byte-sequence spelling of a `TaggedDesc`, paired with its declared hash. -/
def TaggedDesc.byteShape? : TaggedDesc → Option (HashKind × ByteShape)
  | .byteVector h n | .vector h (.uint 1) n => some (h, .asVector n)
  | .byteList h n | .list h (.uint 1) n => some (h, .asList n)
  | _ => none

/-- Structural equality on `TaggedDesc` (recognizing `ByteVector`/`ByteList` aliases). -/
def taggedEqAt : Nat → TaggedDesc → TaggedDesc → Bool
  | 0, _, _ => false
  | b + 1, lhs, rhs =>
    match lhs.byteShape?, rhs.byteShape? with
    | some (hl, sl), some (hr, sr) => hl == hr && sl == sr
    | none, none =>
      match lhs, rhs with
      | .bool, .bool => true
      | .uint x, .uint y => x == y
      | .bitVector hl x, .bitVector hr y => hl == hr && x == y
      | .bitList hl x, .bitList hr y => hl == hr && x == y
      | .progressiveBitList hl x, .progressiveBitList hr y => hl == hr && x == y
      | .vector hl el la, .vector hr er lb => hl == hr && la == lb && taggedEqAt b el er
      | .list hl el la, .list hr er lb => hl == hr && la == lb && taggedEqAt b el er
      | .progressiveList hl el la, .progressiveList hr er lb =>
        hl == hr && la == lb && taggedEqAt b el er
      | .container hl na fa, .container hr nb fb =>
        hl == hr && na == nb && fa.length == fb.length &&
          (fa.zip fb).all fun (x, y) => taggedEqAt b x y
      | .progressiveContainer hl aa na fa, .progressiveContainer hr ab nb fb =>
        hl == hr && aa == ab && na == nb && fa.length == fb.length &&
          (fa.zip fb).all fun (x, y) => taggedEqAt b x y
      | .compatibleUnion hl sa oa, .compatibleUnion hr sb ob =>
        hl == hr && sa == sb && oa.length == ob.length &&
          (oa.zip ob).all fun (x, y) => taggedEqAt b x y
      | .union hl oa, .union hr ob =>
        hl == hr && oa.length == ob.length &&
          (oa.zip ob).all fun (x, y) =>
            match x, y with
            | none, none => true
            | some tx, some ty => taggedEqAt b tx ty
            | _, _ => false
      | _, _ => false
    | _, _ => false

/-- EIP-8016 pairwise Merkle compatibility over `TaggedDesc`, including ordinary `Union`. -/
def taggedCompatibleAt : Nat → TaggedDesc → TaggedDesc → Bool
  | 0, _, _ => false
  | budget + 1, left, right =>
    if taggedEqAt (budget + 1) left right then true
    else match left.byteShape?, right.byteShape? with
    | some (hl, sl), some (hr, sr) => hl == hr && sl == sr
    | none, none =>
      match left, right with
      | .bool, .bool => true
      | .uint a, .uint b => a == b
      | .bitVector hl a, .bitVector hr b => hl == hr && a == b
      | .bitList hl a, .bitList hr b => hl == hr && a == b
      | .progressiveBitList hl _, .progressiveBitList hr _ => hl == hr
      | .vector hl el a, .vector hr er b =>
        hl == hr && a == b && taggedCompatibleAt budget el er
      | .list hl el a, .list hr er b =>
        hl == hr && a == b && taggedCompatibleAt budget el er
      | .progressiveList hl el _, .progressiveList hr er _ =>
        hl == hr && taggedCompatibleAt budget el er
      | .container hl nl fl, .container hr nr fr =>
        hl == hr && nl == nr && fl.length == fr.length &&
          (fl.zip fr).all fun (a, b) => taggedCompatibleAt budget a b
      | .progressiveContainer hl al nl fl, .progressiveContainer hr ar nr fr =>
        hl == hr &&
          (placedOrdinals al nl).all fun (posL, nameL, ordL) =>
            (placedOrdinals ar nr).all fun (posR, nameR, ordR) =>
              if posL == posR then
                nameL == nameR &&
                  match fl[ordL]?, fr[ordR]? with
                  | some fL, some fR => taggedCompatibleAt budget fL fR
                  | _, _ => false
              else
                nameL != nameR
      | .compatibleUnion hl _ ol, .compatibleUnion hr _ or_ =>
        hl == hr &&
          ol.all fun optL => or_.all fun optR => taggedCompatibleAt budget optL optR
      | _, _ => false
    | _, _ => false

/-- Check pairwise EIP-8016 compatibility across `TaggedDesc` options of a `CompatibleUnion`. -/
def taggedOptionsCompatible : List Nat → List TaggedDesc → Except Err Unit
  | _, [] => .ok ()
  | selectors, option :: rest => do
    match (List.range rest.length).find? (fun slot =>
      !(rest[slot]?.all fun other =>
        taggedCompatibleAt (max option.nesting other.nesting + 1) option other)) with
    | some slot =>
      match selectors[0]?, selectors[slot + 1]? with
      | some a, some b => throw (.unionIncompatible a b)
      | _, _ => throw .badDeclaration
    | none => pure ()
    taggedOptionsCompatible (selectors.drop 1) rest

/-- Lookup an option inside a tagged `CompatibleUnion`. -/
def lookupTaggedOption (selectors : List Nat) (options : List TaggedDesc) (selector : Nat) :
    Except Err TaggedDesc :=
  match selectors.idxOf? selector with
  | some slot =>
    match options[slot]? with
    | some option => .ok option
    | none => .error .badDeclaration
  | none =>
    if selectors.length == options.length then .error (.unknownSelector selector)
    else .error .badDeclaration

/-- Validate an ordinary SSZ `Union` option list (`1..128` options, `None` only at index 0). -/
def checkOrdinaryUnionOptions : List (Option TaggedDesc) → Except Err Unit
  | [] => .error .unionEmpty
  | [none] => .error .badDeclaration
  | options =>
    if options.length > maxSelector + 1 then
      .error (.unionSelectorRange (options.length - 1) 0 maxSelector)
    else if (options.drop 1).any Option.isNone then .error .badDeclaration
    else .ok ()

/-- Validate declaration well-formedness including recursive hash homogeneity. -/
def TaggedDesc.wellFormedWithHash (t : TaggedDesc) : Except Err Unit := do
  if !t.homogeneous then throw .badDeclaration
  match t with
  | .bool => .ok ()
  | .uint w => (Desc.uint w).wellFormed
  | .byteVector _ n => (Desc.byteVector n).wellFormed
  | .byteList _ n => (Desc.byteList n).wellFormed
  | .bitVector _ n => (Desc.bitVector n).wellFormed
  | .bitList _ n => (Desc.bitList n).wellFormed
  | .progressiveBitList _ n => (Desc.progressiveBitList n).wellFormed
  | .vector _ e n =>
    if n == 0 then throw .vectorEmpty
    e.wellFormedWithHash
  | .list _ e _ => e.wellFormedWithHash
  | .progressiveList _ e _ => e.wellFormedWithHash
  | .container _ names fields =>
    if fields.isEmpty then throw .containerEmpty
    if names.length != fields.length then throw (.layoutFieldCount names.length fields.length)
    if (Base.firstRepeated names).isSome then throw .badDeclaration
    fields.attach.forM fun ⟨f, _⟩ => f.wellFormedWithHash
  | .progressiveContainer _ active names fields =>
    if active.isEmpty then throw .layoutWidth
    if active.getLast? == some false then throw .layoutTrailingGap
    if active.length > maxActiveFields then
      throw (.layoutTooWide active.length maxActiveFields)
    if fields.isEmpty then throw .containerEmpty
    let activeCount := active.countP (· == true)
    if activeCount != fields.length then throw (.layoutFieldCount activeCount fields.length)
    if names.length != fields.length then throw (.layoutFieldCount names.length fields.length)
    if (Base.firstRepeated names).isSome then throw .badDeclaration
    fields.attach.forM fun ⟨f, _⟩ => f.wellFormedWithHash
  | .compatibleUnion _ selectors options =>
    if selectors.isEmpty || options.isEmpty then throw .unionEmpty
    if selectors.length != options.length then throw .badDeclaration
    if let some selector := Base.firstRepeated selectors then
      throw (.unionSelectorRepeated selector)
    match selectors.find? (fun selector => selector < minSelector || selector > maxSelector) with
    | some selector => throw (.unionSelectorRange selector minSelector maxSelector)
    | none => pure ()
    options.attach.forM fun ⟨opt, _⟩ => opt.wellFormedWithHash
    taggedOptionsCompatible selectors options
  | .union _ options =>
    checkOrdinaryUnionOptions options
    options.attach.forM fun ⟨opt, hopt⟩ =>
      match h : opt with
      | none => .ok ()
      | some inner =>
        have : sizeOf inner < sizeOf options := sizeOf_lt_of_mem_opt (h ▸ hopt)
        inner.wellFormedWithHash

/-- Resolve the active hash for a root call against a declaration and optional override. -/
def TaggedDesc.resolveHash (t : TaggedDesc) (requested : Option HashKind := none) :
    Except Err HashKind := do
  t.wellFormedWithHash
  match t.hash?, requested with
  | none, none => return .sha256
  | none, some h => return h
  | some h, none => return h
  | some h, some k =>
    if h == k then return h
    else throw .badDeclaration

/-- Whether a `TaggedDesc` has a fixed SSZ serialized byte width. -/
def TaggedDesc.isFixedSize : TaggedDesc → Bool
  | .bool | .uint _ | .byteVector _ _ | .bitVector _ _ => true
  | .byteList _ _ | .bitList _ _ | .progressiveBitList _ _
  | .list _ _ _ | .progressiveList _ _ _
  | .compatibleUnion _ _ _ | .union _ _ => false
  | .vector _ elem _ => elem.isFixedSize
  | .container _ _ fields | .progressiveContainer _ _ _ fields =>
    fields.attach.all fun ⟨f, _⟩ => f.isFixedSize

/-- Check that a composite's aggregate encoded byte size fits in a 32-bit SSZ offset. -/
def checkOffsetBound (total : Nat) : Except Err Nat :=
  if total ≥ 2 ^ (8 * bytesPerOffset) then throw (.offsetOverflow total)
  else .ok total

/-- Compute and validate the SSZ encoded byte size of a `Value` against a `TaggedDesc`. -/
def encodedSizeTaggedAt : Nat → TaggedDesc → Value → Except Err Nat
  | 0, _, _ => throw .proofIncomplete
  | budget + 1, shape, value =>
    match shape, value with
    | .bool, .bool _ => .ok 1
    | .uint w, .uint n =>
      if uintFits w n then .ok w else throw .typeMismatch
    | .byteVector _ n, .bytes data =>
      if data.size != n then throw (.scope n data.size) else checkOffsetBound n
    | .byteList _ lim, .bytes data =>
      if data.size > lim then throw (.overLimit lim data.size)
      else checkOffsetBound data.size
    | .bitVector _ n, .bits data =>
      if data.size != n then throw (.scope n data.size) else checkOffsetBound ((n + 7) / 8)
    | .bitList _ lim, .bits data =>
      if data.size > lim then throw (.overLimit lim data.size)
      else checkOffsetBound (data.size / 8 + 1)
    | .progressiveBitList _ lim, .bits data => do
      boundCheck lim data.size
      checkOffsetBound (data.size / 8 + 1)
    | .vector _ elem n, .seq elems => do
      if elems.length != n then throw (.scope n elems.length)
      let sizes ← elems.mapM (encodedSizeTaggedAt budget elem)
      let fixed := elem.isFixedSize
      let step := fun acc sz => acc + (if fixed then sz else bytesPerOffset + sz)
      checkOffsetBound (sizes.foldl step 0)
    | .list _ elem lim, .seq elems => do
      if elems.length > lim then throw (.overLimit lim elems.length)
      let sizes ← elems.mapM (encodedSizeTaggedAt budget elem)
      let fixed := elem.isFixedSize
      let step := fun acc sz => acc + (if fixed then sz else bytesPerOffset + sz)
      checkOffsetBound (sizes.foldl step 0)
    | .progressiveList _ elem lim, .seq elems => do
      boundCheck lim elems.length
      let sizes ← elems.mapM (encodedSizeTaggedAt budget elem)
      let fixed := elem.isFixedSize
      let step := fun acc sz => acc + (if fixed then sz else bytesPerOffset + sz)
      checkOffsetBound (sizes.foldl step 0)
    | .container _ _ fields, .seq vals | .progressiveContainer _ _ _ fields, .seq vals => do
      if fields.length != vals.length then throw .typeMismatch
      let sizes ← (fields.zip vals).mapM fun (f, v) => do
        let sz ← encodedSizeTaggedAt budget f v
        return (f.isFixedSize, sz)
      let step : Nat → Bool × Nat → Nat :=
        fun acc (fx, sz) => acc + (if fx then sz else bytesPerOffset + sz)
      checkOffsetBound (sizes.foldl step 0)
    | .compatibleUnion _ sels opts, .union sel data => do
      let chosen ← lookupTaggedOption sels opts sel
      let sz ← encodedSizeTaggedAt budget chosen data
      checkOffsetBound (1 + sz)
    | .union _ opts, .union sel data => do
      match opts[sel]? with
      | none => throw (.unknownSelector sel)
      | some none =>
        match data with
        | .seq [] => .ok 1
        | _ => throw .typeMismatch
      | some (some inner) => do
        let sz ← encodedSizeTaggedAt budget inner data
        checkOffsetBound (1 + sz)
    | _, _ => throw .typeMismatch

/-- Validate SSZ serialization admissibility and `< 2^32` offset bounds for a `TaggedDesc`. -/
def encodedSizeTagged (shape : TaggedDesc) (value : Value) : Except Err Nat :=
  encodedSizeTaggedAt shape.nesting shape value

end EthLib.Serialization.Ssz.Eip8526
