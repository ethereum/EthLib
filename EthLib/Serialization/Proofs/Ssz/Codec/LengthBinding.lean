module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Widths
public import EthLib.Serialization.Proofs.Ssz.Codec.Table

/-! Count and layout words preserve their information within their stated widths. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Equal fixed-width integer encodings contain the same integer when both values fit. -/
theorem uintBytes_injective {width left right : Nat}
    (leftFits : left < 2 ^ (8 * width)) (rightFits : right < 2 ^ (8 * width))
    (same : uintBytes width left = uintBytes width right) : left = right := by
  -- Reading the common byte string recovers each bounded integer exactly.
  have read := congrArg (fun bytes => readUint bytes 0 width) same
  simpa only [readUint_uintBytes width left leftFits, readUint_uintBytes width right rightFits] using read

/-- One length word comes from one count: a word exists only for a count below 2^256. -/
theorem lengthWord_injective {left right : Nat} {word : Bytes}
    (leftMade : lengthWord left = .ok word) (rightMade : lengthWord right = .ok word) :
    left = right := by
  -- A length word is a 32-byte unsigned encoding, so every count below 2^256 is recovered exactly.
  obtain ⟨leftFits, leftWord⟩ := lengthWord_eq_ok.mp leftMade
  obtain ⟨rightFits, rightWord⟩ := lengthWord_eq_ok.mp rightMade
  exact uintBytes_injective leftFits rightFits (leftWord.symm.trans rightWord)

/-- One layout word comes from one layout among those of a common length. -/
theorem activeFieldsWord_injective {left right : List Bool} {word : Bytes}
    (sameLength : left.length = right.length)
    (leftMade : activeFieldsWord left = .ok word) (rightMade : activeFieldsWord right = .ok word) :
    left = right := by
  have bounded := (activeFieldsWord_eq_ok.mp leftMade).1
  -- Equal words give equal bits, including clear positions between occupied fields.
  apply List.ext_getElem sameLength
  intro position insideLeft insideRight
  -- The packed bit at that position is exactly the corresponding active-field flag.
  have bit := (activeFieldsWord_bit leftMade position (by omega)).symm.trans
    (activeFieldsWord_bit rightMade position (by omega))
  simpa [insideLeft, insideRight] using bit

/-- Two layouts of one layout word carry the same flag at every position of the word. -/
theorem activeFieldsWord_flags {left right : List Bool} {word : Bytes}
    (leftMade : activeFieldsWord left = .ok word) (rightMade : activeFieldsWord right = .ok word)
    {position : Nat} (inside : position < bitsPerChunk) :
    left[position]?.getD false = right[position]?.getD false := by
  -- A position past the end of a layout reads as clear, like a gap inside it.
  exact (activeFieldsWord_bit leftMade position inside).symm.trans
    (activeFieldsWord_bit rightMade position inside)

/--
One layout word comes from one legal layout, whatever the two lengths.

A legal layout ends on a set position, which marks where it stops.

Without that rule, a layout and its copy with clear positions appended would share a word.
-/
theorem activeFieldsWord_injective_of_legal {left right : List Bool} {word : Bytes}
    (leftEnds : left.getLast? = some true) (rightEnds : right.getLast? = some true)
    (leftMade : activeFieldsWord left = .ok word) (rightMade : activeFieldsWord right = .ok word) :
    left = right := by
  have leftBounded := (activeFieldsWord_eq_ok.mp leftMade).1
  have rightBounded := (activeFieldsWord_eq_ok.mp rightMade).1
  rw [List.getLast?_eq_getElem?] at leftEnds rightEnds
  have ⟨leftInside, _⟩ := List.getElem?_eq_some_iff.mp leftEnds
  have ⟨rightInside, _⟩ := List.getElem?_eq_some_iff.mp rightEnds
  -- Each last position is set in its own layout, so it must be set in the other too.
  have atLeft := activeFieldsWord_flags leftMade rightMade (position := left.length - 1) (by omega)
  have atRight :=
    activeFieldsWord_flags leftMade rightMade (position := right.length - 1) (by omega)
  rw [leftEnds] at atLeft
  rw [rightEnds] at atRight
  refine activeFieldsWord_injective ?_ leftMade rightMade
  -- The shorter layout reads clear at the longer one's last position, which is set.
  rcases Nat.lt_trichotomy left.length right.length with shorter | equal | longer
  · rw [List.getElem?_eq_none (by omega)] at atRight; simp at atRight
  · exact equal
  · rw [List.getElem?_eq_none (by omega)] at atLeft; simp at atLeft

end EthLib.Serialization.Ssz
