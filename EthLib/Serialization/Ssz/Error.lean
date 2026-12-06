module

/-! Why a type, a value, an encoding, or a proof was refused. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Bytes, as the codec passes them around, stored unboxed. -/
abbrev Bytes := ByteArray

/-- A refusal, naming what was broken. -/
inductive Err where
  /-- A value of the wrong shape for the type it was read against. -/
  | typeMismatch
  /-- A count above the capacity the type declares. -/
  | overLimit (limit actual : Nat)
  /-- A budget that is not the exact width the type encodes to. -/
  | scope (expected actual : Nat)
  /-- A budget too small to hold even the fixed part. -/
  | scopeTooSmall (expected actual : Nat)
  /-- A budget that is no whole number of elements. -/
  | scopeUndivided (scope width : Nat)
  /-- A budget spent on elements that encode to nothing. -/
  | scopeWidthless
  /-- A first offset that does not land on the end of the fixed part. -/
  | firstOffset (expected actual : Nat)
  /-- An offset above the one after it, `next`, which would overlap two bodies. -/
  | offsetUnordered (offset next : Nat)
  /-- An offset past the end of a budget of `scope` bytes. -/
  | offsetPastScope (offset scope : Nat)
  /-- A first offset that is no whole number of table entries. -/
  | offsetUnaligned (offset : Nat)
  /-- A first offset pointing inside the table rather than past it. -/
  | offsetBelowTable (offset : Nat)
  /-- A field of the fixed part ending at byte `needed`, past a budget of `available` bytes. -/
  | truncated (needed available : Nat)
  /-- A boolean written as a byte other than zero or one. -/
  | notABit (value : Nat)
  /-- A count of bytes, bits, or elements other than the one the type has. -/
  | count (expected actual : Nat)
  /-- A last byte with padding bits set above the last declared bit. -/
  | paddingBits (byte : UInt8)
  /-- An empty encoding, where even an empty value takes a byte. -/
  | emptyEncoding
  /-- A bitlist encoding with no closing bit anywhere in it. -/
  | noDelimiter
  /-- Zero bytes past the closing bit, which would give one value two encodings. -/
  | trailingZeros
  /-- A union encoding too short to hold its selector. -/
  | noSelector
  /-- A selector naming no option of the union. -/
  | unknownSelector (selector : Nat)
  /-- A type whose parts do not pair up, which names no shape at all. -/
  | badDeclaration
  /-- A position written as something other than a plain integer. -/
  | notAPosition
  /-- A capacity declared by a shape that has none to declare. -/
  | notEntitled
  /-- Something a shape has to declare and left out. -/
  | undeclared
  /-- A count written as a negative number. -/
  | capacityNegative
  /-- A layout position written as something other than a gap or a field. -/
  | layoutNotBits
  /-- A number naming no node of any tree. -/
  | notAGindex (index : Nat)
  /-- The root, which sits on no branch of its own. -/
  | rootHasNoBranch
  /-- A request naming no index, which would check nothing. -/
  | emptyRequest
  /-- One index named twice, which would keep one value and drop the other. -/
  | repeatedIndex
  /-- An index below another in the same request, which the other would rebuild. -/
  | nestedIndex (index : Nat)
  /-- A branch whose length is not the depth of the index it authenticates. -/
  | branchLength (expected actual : Nat)
  /-- Leaves that do not pair one to one with the indices claimed. -/
  | leafCount (expected actual : Nat)
  /-- A proof carrying a different number of nodes than the request needs. -/
  | proofLength (expected actual : Nat)
  /-- A proof from which no root could be rebuilt, or a walk whose depth budget ran out. -/
  | proofIncomplete
  /-- A path descending into a mixed-in word, which has no parts. -/
  | pathIntoMixin
  /-- A path descending into packed data, where no element has a node of its own. -/
  | pathIntoPacked
  /-- A path descending into a layout position that holds no field. -/
  | pathIntoGap
  /-- A path onto a level past the end of a progressive spine. -/
  | pathPastSpine
  /-- A step into a basic value, which has no parts to address. -/
  | noParts
  /-- A step past a mixed-in word, which likewise has no parts. -/
  | noPartsMixin
  /-- A reserved step naming a word the type does not mix in. -/
  | noMixin
  /-- A leaf count asked of a shape that grows without bound. -/
  | noChunkCount
  /-- A step into a shape that cannot be stepped into. -/
  | notSteppable
  /-- A field name the struct does not declare. -/
  | noSuchField (name : String)
  /-- A selector the union does not declare. -/
  | noSuchOption (step : Nat)
  /-- A position the shape does not declare. -/
  | noSuchPosition (step : Nat)
  /-- More chunks than the merkleization capacity allows. -/
  | merkleizeLimit (count limit : Nat)
  /-- A zero subtree asked for at a width that is no power of two, or past the table. -/
  | zeroTreeWidth (width : Nat)
  /-- A vector of no elements, where a vector holds at least one. -/
  | vectorEmpty
  /-- A field layout of no positions, where a layout holds at least one. -/
  | layoutWidth
  /-- A field layout whose last position is a gap rather than a field. -/
  | layoutTrailingGap
  /-- A field layout wider than the limit. -/
  | layoutTooWide (width limit : Nat)
  /-- A field layout setting a different number of positions than the struct has fields. -/
  | layoutFieldCount (active declared : Nat)
  /-- A union declaring no option, where a union declares at least one. -/
  | unionEmpty
  /-- A selector outside the range a union may use. -/
  | unionSelectorRange (selector low high : Nat)
  /-- Two options of one union that merkleize differently. -/
  | unionIncompatible (selector other : Nat)
  /-- A union repeating one selector. -/
  | unionSelectorRepeated (selector : Nat)
  /-- An unsigned integer of a width SSZ does not define. -/
  | uintWidth (width : Nat)
  /-- An encoding whose parts run past what an offset can name. -/
  | offsetOverflow (offset : Nat)
  /-- A struct with no fields, whose encoding would be empty at any value. -/
  | containerEmpty
  /-- A hex byte string written without the marker that opens one. -/
  | hexPrefix
  /-- A hex byte string holding a character that is no hex digit. -/
  | hexDigits
  /-- A hex byte string spanning a length the type does not have. -/
  | hexLength (expected actual : Nat)
  /-- A bitfield document setting a bit past the length its type declares. -/
  | bitfieldPadding
  /-- A bit list document whose encoding closes with no delimiter bit. -/
  | bitfieldDelimiter
  /-- A bit list document whose encoding carries zero bytes past its delimiter. -/
  | bitfieldTrailingZeros
  /-- A number above what its unsigned integer type admits. -/
  | uintRange (limit actual : Nat)
  /-- A collection document holding more elements than its type admits. -/
  | documentOverLimit (limit actual : Nat)
  /-- An array element that is no value of the type the collection holds. -/
  | elementKind
  /-- An empty object asking for a default value of a type that has none. -/
  | noDefault
  /-- An object naming a field its struct does not declare. -/
  | undeclaredField (name : String)
  /-- An object leaving out a field its struct declares. -/
  | missingField (name : String)
  /-- A struct written as something other than an object. -/
  | structNotAnObject
  /-- An object naming a selector its union does not declare. -/
  | undeclaredSelector (selector : Nat)
  /-- Bytes of a text that are not UTF-8. -/
  | notUtf8
  /-- A mixed-in length too large for one node. -/
  | lengthWordRange (length : Nat)
  /-- A mixed-in layout of more positions than one node has bits. -/
  | activeFieldsWordWidth (width : Nat)
  deriving Repr, BEq, DecidableEq

/--
The name the specification records for a refusal.

The reference tests carry this name for every encoding they expect to be refused.

A refusal is then checked for its reason, and not merely for happening.
-/
def Err.reason : Err → String
  -- The names separate malformed input, an illegal declaration, and an unreadable request.
  | .typeMismatch => "WRONG_TYPE"
  | .overLimit _ _ => "LIMIT"
  | .scope _ _ => "SCOPE"
  | .scopeTooSmall _ _ => "SCOPE_TOO_SMALL"
  | .scopeUndivided _ _ => "SCOPE_UNDIVIDED"
  | .scopeWidthless => "SCOPE_WIDTHLESS"
  | .firstOffset _ _ => "FIRST_OFFSET"
  | .offsetUnordered .. => "OFFSET_UNORDERED"
  | .offsetPastScope .. => "OFFSET_PAST_SCOPE"
  | .offsetUnaligned .. => "OFFSET_UNALIGNED"
  | .offsetBelowTable .. => "OFFSET_BELOW_TABLE"
  | .truncated .. => "TRUNCATED"
  | .notABit _ => "NOT_A_BIT"
  | .count _ _ => "COUNT"
  | .paddingBits .. => "PADDING_BITS"
  | .emptyEncoding => "EMPTY_ENCODING"
  | .noDelimiter => "NO_DELIMITER"
  | .trailingZeros => "TRAILING_ZEROS"
  | .noSelector => "NO_SELECTOR"
  | .unknownSelector _ => "UNKNOWN_SELECTOR"
  | .notAGindex _ => "NOT_A_GINDEX"
  | .rootHasNoBranch => "ROOT_HAS_NO_BRANCH"
  | .emptyRequest => "EMPTY_REQUEST"
  | .repeatedIndex => "REPEATED_INDEX"
  | .nestedIndex _ => "NESTED_INDEX"
  | .branchLength _ _ => "BRANCH_LENGTH"
  | .leafCount _ _ => "LEAF_COUNT"
  | .proofLength _ _ => "PROOF_LENGTH"
  | .pathIntoMixin => "PATH_INTO_MIXIN"
  | .pathIntoPacked => "PATH_INTO_PACKED"
  | .pathIntoGap => "PATH_INTO_GAP"
  | .pathPastSpine => "PATH_PAST_SPINE"
  | .noParts => "NO_PARTS"
  | .noPartsMixin => "NO_PARTS_MIXIN"
  | .noMixin => "NO_MIXIN"
  | .noChunkCount => "NO_CHUNK_COUNT"
  | .notSteppable => "NOT_STEPPABLE"
  | .noSuchField _ => "NO_SUCH_FIELD"
  | .noSuchOption _ => "NO_SUCH_OPTION"
  | .noSuchPosition _ => "NO_SUCH_POSITION"
  | .merkleizeLimit _ _ => "MERKLEIZE_LIMIT"
  | .zeroTreeWidth _ => "ZERO_TREE_WIDTH"
  | .vectorEmpty => "VECTOR_EMPTY"
  | .layoutWidth => "LAYOUT_WIDTH"
  | .layoutTrailingGap => "LAYOUT_TRAILING_GAP"
  | .layoutTooWide _ _ => "LAYOUT_TOO_WIDE"
  | .layoutFieldCount _ _ => "LAYOUT_FIELD_COUNT"
  | .unionEmpty => "UNION_EMPTY"
  | .unionSelectorRange _ _ _ => "UNION_SELECTOR_RANGE"
  | .unionIncompatible _ _ => "UNION_INCOMPATIBLE"
  | .unionSelectorRepeated _ => "UNION_SELECTOR_REPEATED"
  | .uintWidth _ => "UINT_WIDTH"
  | .offsetOverflow _ => "OFFSET_OVERFLOW"
  | .containerEmpty => "CONTAINER_EMPTY"
  | .lengthWordRange _ => "LENGTH_WORD"
  | .activeFieldsWordWidth _ => "ACTIVE_FIELDS_WORD"
  -- The JSON mapping keeps a catalogue of its own, sharing no name with the two above.
  | .hexPrefix => "HEX_PREFIX"
  | .hexDigits => "HEX_DIGITS"
  | .hexLength _ _ => "HEX_LENGTH"
  | .bitfieldPadding => "BITFIELD_PADDING"
  | .bitfieldDelimiter => "BITFIELD_DELIMITER"
  | .bitfieldTrailingZeros => "BITFIELD_TRAILING_ZEROS"
  | .uintRange _ _ => "UINT_RANGE"
  | .documentOverLimit _ _ => "OVER_LIMIT"
  | .elementKind => "ELEMENT_KIND"
  | .noDefault => "NO_DEFAULT"
  | .undeclaredField _ => "UNDECLARED_FIELD"
  | .missingField _ => "MISSING_FIELD"
  | .structNotAnObject => "STRUCT_NOT_AN_OBJECT"
  | .undeclaredSelector _ => "UNDECLARED_SELECTOR"
  | .proofIncomplete => "PROOF_INCOMPLETE"
  | .badDeclaration => "BAD_DECLARATION"
  | .notAPosition => "NOT_A_POSITION"
  | .notEntitled => "NOT_ENTITLED"
  | .undeclared => "UNDECLARED"
  | .capacityNegative => "CAPACITY_NEGATIVE"
  | .layoutNotBits => "LAYOUT_NOT_BITS"
  | .notUtf8 => "NOT_UTF8"

/--
The code of a refusal, for the C exports: one number for each constructor, from 1.

The codes follow the order of the constructors, and a new constructor takes the next number.
-/
def Err.code : Err → UInt32
  | .typeMismatch => 1
  | .overLimit .. => 2
  | .scope .. => 3
  | .scopeTooSmall .. => 4
  | .scopeUndivided .. => 5
  | .scopeWidthless => 6
  | .firstOffset .. => 7
  | .offsetUnordered .. => 8
  | .offsetPastScope .. => 9
  | .offsetUnaligned .. => 10
  | .offsetBelowTable .. => 11
  | .truncated .. => 12
  | .notABit .. => 13
  | .count .. => 14
  | .paddingBits .. => 15
  | .emptyEncoding => 16
  | .noDelimiter => 17
  | .trailingZeros => 18
  | .noSelector => 19
  | .unknownSelector .. => 20
  | .badDeclaration => 21
  | .notAPosition => 22
  | .notEntitled => 23
  | .undeclared => 24
  | .capacityNegative => 25
  | .layoutNotBits => 26
  | .notAGindex .. => 27
  | .rootHasNoBranch => 28
  | .emptyRequest => 29
  | .repeatedIndex => 30
  | .nestedIndex .. => 31
  | .branchLength .. => 32
  | .leafCount .. => 33
  | .proofLength .. => 34
  | .proofIncomplete => 35
  | .pathIntoMixin => 36
  | .pathIntoPacked => 37
  | .pathIntoGap => 38
  | .pathPastSpine => 39
  | .noParts => 40
  | .noPartsMixin => 41
  | .noMixin => 42
  | .noChunkCount => 43
  | .notSteppable => 44
  | .noSuchField .. => 45
  | .noSuchOption .. => 46
  | .noSuchPosition .. => 47
  | .merkleizeLimit .. => 48
  | .zeroTreeWidth .. => 49
  | .vectorEmpty => 50
  | .layoutWidth => 51
  | .layoutTrailingGap => 52
  | .layoutTooWide .. => 53
  | .layoutFieldCount .. => 54
  | .unionEmpty => 55
  | .unionSelectorRange .. => 56
  | .unionIncompatible .. => 57
  | .unionSelectorRepeated .. => 58
  | .uintWidth .. => 59
  | .offsetOverflow .. => 60
  | .containerEmpty => 61
  | .hexPrefix => 62
  | .hexDigits => 63
  | .hexLength .. => 64
  | .bitfieldPadding => 65
  | .bitfieldDelimiter => 66
  | .bitfieldTrailingZeros => 67
  | .uintRange .. => 68
  | .documentOverLimit .. => 69
  | .elementKind => 70
  | .noDefault => 71
  | .undeclaredField .. => 72
  | .missingField .. => 73
  | .structNotAnObject => 74
  | .undeclaredSelector .. => 75
  | .notUtf8 => 76
  | .lengthWordRange .. => 77
  | .activeFieldsWordWidth .. => 78

end EthLib.Serialization.Ssz
