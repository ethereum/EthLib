module

public import EthLib.Networking.Encoding.Base32
public import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: base32 is a bijection between byte strings and accepted texts

The decoder undoes the encoder, so every byte string reads back from its text.

The encoder writes back every text that the decoder accepts, so each byte string has one text.

Both hold group by group.

A group and the number that its characters write determine each other.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base32

open EthLib.Base

/-! ## Characters and numbers -/

/-- Every five-bit value reads back from its character. -/
theorem decodeQuint_encodeQuint : ∀ v : Fin 32, decodeQuint (encodeQuint v) = some v.val := by
  decide

/-- A character that reads as a value is the character of that value. -/
theorem encodeQuint_of_decodeQuint {c : Char} {v : Nat} (h : decodeQuint c = some v) :
    v < 32 ∧ encodeQuint v = c := by
  -- The code points of `A`, `Z`, `2` and `7`, as numerals for `omega`.
  have hA : 'A'.toNat = 65 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  have h2 : '2'.toNat = 50 := rfl
  have h7 : '7'.toNat = 55 := rfl
  unfold decodeQuint at h
  rw [hA, hZ, h2, h7] at h
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeQuint, hA, show c.toNat - 65 < 26 by omega, ↓reduceIte]
    rw [show 65 + (c.toNat - 65) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeQuint, h2, show ¬ c.toNat - 50 + 26 < 26 by omega, ↓reduceIte]
    rw [show 50 + (c.toNat - 50 + 26 - 26) = c.toNat by omega, hc]
  · cases h

/-- A number has `count` characters. -/
theorem length_digits : (count n : Nat) → (digits count n).length = count
  | 0, _ => rfl
  | count + 1, n => by simp [digits, length_digits count n]

/-- The characters of a number read back as its remainder by `32 ^ count`, after `acc`. -/
theorem value_digits {start acc : Nat} :
    (count n : Nat) → value start acc (digits count n) = .ok (acc * 32 ^ count + n % 32 ^ count)
  | 0, n => by simp [digits, value, pure, Except.pure, Nat.mod_one]
  | count + 1, n => by
    have hv : n / 32 ^ count % 32 < 32 := Nat.mod_lt _ (by decide)
    simp only [digits, value, decodeQuint_encodeQuint ⟨_, hv⟩, value_digits count n]
    congr 1
    rw [Nat.mod_pow_succ, Nat.pow_succ]
    grind

/-- The characters that read as a number are the characters of that number.

The number divided by `32 ^ length` is what came before them. -/
theorem digits_of_value {start acc n : Nat} :
    (cs : List Char) → value start acc cs = .ok n →
      digits cs.length n = cs ∧ n / 32 ^ cs.length = acc
  | [], h => by
    simp only [value, pure, Except.pure, Except.ok.injEq] at h
    simp [digits, h]
  | c :: rest, h => by
    simp only [value] at h
    split at h
    · rename_i v hv
      obtain ⟨small, char⟩ := encodeQuint_of_decodeQuint hv
      obtain ⟨rest_digits, high⟩ := digits_of_value rest h
      refine ⟨?_, ?_⟩
      · -- The first character is the digit that follows the earlier ones.
        simp only [List.length_cons, digits, high, rest_digits]
        rw [show (acc * 32 + v) % 32 = v by omega, char]
      · simp only [List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, high]
        omega
    · cases h

/-! ## One group -/

/-- The sizes of a group that the decoder accepts, by its number of characters. -/
theorem byteCount_charCount {size : Nat} (h : size ≤ 5) :
    byteCount (charCount size) = some size := by
  have : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3 ∨ size = 4 ∨ size = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A count of characters that the decoder accepts is the count of a group of at most five bytes. -/
theorem charCount_of_byteCount {count size : Nat} (h : byteCount count = some size) :
    charCount size = count ∧ size ≤ 5 := by
  unfold byteCount at h
  split at h <;> cases h <;> decide

/-- The bits of a group, with the zero bits after them, fit its characters. -/
theorem pow_charCount (size : Nat) (h : size ≤ 5) :
    256 ^ size * 2 ^ (5 * charCount size - 8 * size) = 32 ^ charCount size := by
  have : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3 ∨ size = 4 ∨ size = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The decoder undoes the encoder on a group of at most five bytes. -/
theorem decodeGroup_encodeGroup (start : Nat) {group : List UInt8} (h : group.length ≤ 5) :
    decodeGroup start (encodeGroup group) = .ok group := by
  have bound := ByteOrder.ofBE_lt group
  have fits := pow_charCount group.length h
  generalize hpad : 5 * charCount group.length - 8 * group.length = pad at fits
  have positive : 0 < 2 ^ pad := Nat.two_pow_pos pad
  -- The number of the group is below `32 ^ count`, so its characters read it back whole.
  have below : ByteOrder.ofBE group * 2 ^ pad < 32 ^ charCount group.length := by
    rw [← fits]
    exact Nat.mul_lt_mul_of_pos_right bound positive
  simp only [decodeGroup, encodeGroup, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    length_digits, byteCount_charCount h, hpad,
    value_digits, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt below, Nat.mul_mod_left,
    Nat.mul_div_cancel _ positive, ByteOrder.toList_toBE_ofBE, bind, Except.bind, pure, Except.pure]
  rfl

/-- The encoder writes back a group that the decoder accepts. -/
theorem encodeGroup_of_decodeGroup {start : Nat} {cs : List Char} {group : List UInt8}
    (h : decodeGroup start cs = .ok group) : encodeGroup group = cs := by
  unfold decodeGroup at h
  cases hsize : byteCount cs.length with
  | none => simp [hsize, throw, throwThe, MonadExceptOf.throw] at h
  | some size =>
  cases hv : value start 0 cs with
  | error e => simp [hsize, hv, bind, Except.bind] at h
  | ok n =>
  -- Nonzero unused bits are rejected.
  have zero : n % 2 ^ (5 * cs.length - 8 * size) = 0 := Decidable.byContradiction fun z => by
    simp [hsize, hv, z, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hsize, hv, zero, bind, Except.bind, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  obtain ⟨count, small⟩ := charCount_of_byteCount hsize
  obtain ⟨chars, high⟩ := digits_of_value cs hv
  have fits := pow_charCount size small
  rw [count] at fits
  generalize hpad : 5 * cs.length - 8 * size = pad at fits zero
  have positive : 0 < 2 ^ pad := Nat.two_pow_pos pad
  -- The number is below `32 ^ count`, so the bytes of its high bits hold all of it.
  have below : n < 32 ^ cs.length := by
    have := Nat.div_add_mod n (32 ^ cs.length)
    rw [high] at this
    have := Nat.mod_lt n (Nat.pow_pos (n := cs.length) (by decide : 0 < 32))
    omega
  have quotient : n / 2 ^ pad < 256 ^ size := by
    rw [Nat.div_lt_iff_lt_mul positive, fits]
    exact below
  have whole : n / 2 ^ pad * 2 ^ pad = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)
  simp only [encodeGroup, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    ByteOrder.length_toList_toBE, count,
    hpad, ByteOrder.ofBE_toBE_of_lt quotient, whole, chars]

/-- A group that the decoder accepts has the size that its number of characters gives. -/
theorem byteCount_of_decodeGroup {start : Nat} {cs : List Char} {group : List UInt8}
    (h : decodeGroup start cs = .ok group) : byteCount cs.length = some group.length := by
  unfold decodeGroup at h
  cases hsize : byteCount cs.length with
  | none => simp [hsize, throw, throwThe, MonadExceptOf.throw] at h
  | some size =>
  cases hv : value start 0 cs with
  | error e => simp [hsize, hv, bind, Except.bind] at h
  | ok n =>
  have zero : n % 2 ^ (5 * cs.length - 8 * size) = 0 := Decidable.byContradiction fun z => by
    simp [hsize, hv, z, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hsize, hv, zero, bind, Except.bind, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at h
  rw [← h, ByteOrder.length_toList_toBE]

/-! ## Whole texts -/

/-- A group has as many characters as its size gives. -/
theorem length_encodeGroup (group : List UInt8) :
    (encodeGroup group).length = charCount group.length := by
  simp [encodeGroup, length_digits]

/-- A list of at most five bytes is one group. -/
theorem encodeList_of_length_le {bytes : List UInt8} (h : bytes.length ≤ 5) :
    encodeList bytes = encodeGroup bytes := by
  unfold encodeList
  split
  · rename_i b0 b1 b2 b3 b4 rest
    -- Five bytes and nothing after them: the empty rest has no characters.
    cases rest with
    | nil => simp [encodeList, encodeGroup, charCount, digits, Nat.ceilDiv]
    | cons _ _ => simp at h
  · rfl

/-- A byte string has its bits in characters, five bits each, rounded up. -/
theorem length_encodeList :
    (bytes : List UInt8) → (encodeList bytes).length = charCount bytes.length
  | _ :: _ :: _ :: _ :: _ :: rest => by
    simp only [encodeList, List.length_append, length_encodeGroup, length_encodeList rest,
      List.length_cons, List.length_nil, charCount, Nat.ceilDiv]
    omega
  | [] => by rw [encodeList_of_length_le (by simp), length_encodeGroup]
  | [_] => by rw [encodeList_of_length_le (by simp), length_encodeGroup]
  | [_, _] => by rw [encodeList_of_length_le (by simp), length_encodeGroup]
  | [_, _, _] => by rw [encodeList_of_length_le (by simp), length_encodeGroup]
  | [_, _, _, _] => by rw [encodeList_of_length_le (by simp), length_encodeGroup]

/-- A list of fewer than eight characters is one group. -/
theorem decodeList_of_length_lt {start : Nat} {cs : List Char} (h : cs.length < 8) :
    decodeList start cs = decodeGroup start cs := by
  unfold decodeList
  split
  · simp at h
    omega
  · rfl

/-- The decoder undoes the encoder, five bytes at a time. -/
theorem decodeList_encodeList : (start : Nat) → (bytes : List UInt8) →
    decodeList start (encodeList bytes) = .ok bytes
  | start, b0 :: b1 :: b2 :: b3 :: b4 :: rest => by
    -- The group of five bytes is eight characters, written out.
    have group := decodeGroup_encodeGroup start (group := [b0, b1, b2, b3, b4]) (by simp)
    have tail := decodeList_encodeList (start + 8) rest
    simp only [encodeGroup, List.length_cons, List.length_nil, charCount, Nat.ceilDiv,
      digits] at group
    simp only [encodeList, encodeGroup, List.length_cons, List.length_nil, charCount, digits,
      Nat.ceilDiv, List.cons_append, List.nil_append, decodeList, group, tail, bind, Except.bind,
      pure, Except.pure]
  | start, [] => by
    rw [encodeList_of_length_le (by simp), decodeList_of_length_lt (by simp [length_encodeGroup,
      charCount, Nat.ceilDiv]), decodeGroup_encodeGroup _ (by simp)]
  | start, [b0] => by
    rw [encodeList_of_length_le (by simp), decodeList_of_length_lt (by simp [length_encodeGroup,
      charCount, Nat.ceilDiv]), decodeGroup_encodeGroup _ (by simp)]
  | start, [b0, b1] => by
    rw [encodeList_of_length_le (by simp), decodeList_of_length_lt (by simp [length_encodeGroup,
      charCount, Nat.ceilDiv]), decodeGroup_encodeGroup _ (by simp)]
  | start, [b0, b1, b2] => by
    rw [encodeList_of_length_le (by simp), decodeList_of_length_lt (by simp [length_encodeGroup,
      charCount, Nat.ceilDiv]), decodeGroup_encodeGroup _ (by simp)]
  | start, [b0, b1, b2, b3] => by
    rw [encodeList_of_length_le (by simp), decodeList_of_length_lt (by simp [length_encodeGroup,
      charCount, Nat.ceilDiv]), decodeGroup_encodeGroup _ (by simp)]

/-- The encoder writes back every list of characters that the decoder accepts. -/
theorem encodeList_of_decodeList {start : Nat} {cs : List Char} {bytes : List UInt8}
    (h : decodeList start cs = .ok bytes) : encodeList bytes = cs := by
  unfold decodeList at h
  split at h
  · rename_i c0 c1 c2 c3 c4 c5 c6 c7 rest
    cases hg : decodeGroup start [c0, c1, c2, c3, c4, c5, c6, c7] with
    | error e => simp [hg, bind, Except.bind] at h
    | ok group =>
    cases hr : decodeList (start + 8) rest with
    | error e => simp [hg, hr, bind, Except.bind] at h
    | ok tail =>
    simp only [hg, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    -- Eight characters are a group of five bytes.
    have five := byteCount_of_decodeGroup hg
    have back := encodeGroup_of_decodeGroup hg
    have tail := encodeList_of_decodeList hr
    rcases group with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, more⟩⟩⟩⟩⟩⟩ <;>
      simp [byteCount] at five
    simp only [List.cons_append, List.nil_append, encodeList, back, tail]
  · obtain ⟨_, small⟩ := charCount_of_byteCount (byteCount_of_decodeGroup h)
    rw [encodeList_of_length_le small, encodeGroup_of_decodeGroup h]
termination_by cs.length

/-! ## Letter case -/

/-- Every character of a number is the character of a value below 32. -/
private theorem mem_digits {c : Char} {count n : Nat} (h : c ∈ digits count n) :
    ∃ v : Fin 32, encodeQuint v = c := by
  induction count generalizing n with
  | zero => simp [digits] at h
  | succ count ih =>
    simp only [digits, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨⟨n / 32 ^ count % 32, Nat.mod_lt _ (by omega)⟩, rfl⟩
    · exact ih h

/-- Every character of an encoding is the character of a value below 32. -/
theorem exists_of_mem_encodeList {c : Char} {bytes : List UInt8} (h : c ∈ encodeList bytes) :
    ∃ v : Fin 32, encodeQuint v = c := by
  match bytes, h with
  | _ :: _ :: _ :: _ :: _ :: rest, h =>
    simp only [encodeList, List.mem_append] at h
    rcases h with h | h
    · exact mem_digits h
    · exact exists_of_mem_encodeList h
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h =>
    simp only [encodeList, encodeGroup] at h
    exact mem_digits h

/-- The character of a value is an uppercase letter or a digit. -/
private theorem toUpper_encodeQuint :
    ∀ v : Fin 32, (encodeQuint v).toUpper = encodeQuint v ∧
      (encodeQuint v).toLower.toUpper = encodeQuint v := by
  decide

/-- Every character of an encoding is already uppercase, and raises back from lowercase. -/
theorem toUpper_of_mem_encodeList {c : Char} {bytes : List UInt8} (h : c ∈ encodeList bytes) :
    c.toUpper = c ∧ c.toLower.toUpper = c := by
  obtain ⟨v, rfl⟩ := exists_of_mem_encodeList h
  exact toUpper_encodeQuint v

/-! ## Length errors -/

/-- The characters write a number exactly when every one of them is in the alphabet. -/
theorem exists_value_eq_ok_iff : ∀ (start acc : Nat) (cs : List Char),
    (∃ n, value start acc cs = .ok n) ↔ ∀ c ∈ cs, decodeQuint c ≠ none
  | start, acc, [] => by simp [value, pure, Except.pure]
  | start, acc, c :: rest => by
    cases h : decodeQuint c with
    | none => simp [value, h, throw, throwThe, MonadExceptOf.throw]
    | some v =>
      have ih := exists_value_eq_ok_iff (start + 1) (acc * 32 + v) rest
      simp only [value, h, List.mem_cons, forall_eq_or_imp, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and]
      simpa using ih

/-- Reading a number fails only on a character outside the alphabet. -/
private theorem value_eq_error : ∀ (start acc : Nat) (cs : List Char) (e : Base32Error),
    value start acc cs = .error e → ∃ p c, e = .invalidChar p c
  | start, acc, [], e, h => by simp [value, pure, Except.pure] at h
  | start, acc, c :: rest, e, h => by
    cases hc : decodeQuint c with
    | none =>
      simp only [value, hc, throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at h
      exact ⟨_, _, h.symm⟩
    | some v =>
      simp only [value, hc] at h
      exact value_eq_error (start + 1) (acc * 32 + v) rest e h

/-- Every character of a group that the decoder accepts is in the alphabet. -/
private theorem decodeQuint_ne_none_of_decodeGroup {start : Nat} {g : List Char}
    {group : List UInt8} (h : decodeGroup start g = .ok group) :
    ∀ c ∈ g, decodeQuint c ≠ none := by
  unfold decodeGroup at h
  cases hb : byteCount g.length with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
  | some size =>
    cases hv : value start 0 g with
    | error e => simp [hb, hv, bind, Except.bind] at h
    | ok m => exact (exists_value_eq_ok_iff start 0 g).mp ⟨m, hv⟩

/-- A group fails on its length exactly when no size has its count of characters.

The error gives the position just after the group. -/
theorem decodeGroup_eq_error_invalidLength_iff (start : Nat) (g : List Char) (n : Nat) :
    decodeGroup start g = .error (.invalidLength n) ↔
      n = start + g.length ∧ byteCount g.length = none := by
  unfold decodeGroup
  cases hb : byteCount g.length with
  | none =>
    simp [throw, throwThe, MonadExceptOf.throw, eq_comm]
  | some size =>
    cases hv : value start 0 g with
    | error e =>
      obtain ⟨p, c, rfl⟩ := value_eq_error start 0 g e hv
      simp [bind, Except.bind]
    | ok m =>
      by_cases hz : m % 2 ^ (5 * g.length - 8 * size) = 0
      · simp [hz, bind, Except.bind, pure, Except.pure]
      · simp [hz, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A group of eight characters that fails has a character outside the alphabet. -/
private theorem exists_decodeQuint_eq_none_of_decodeGroup_eq_error (start : Nat)
    (g : List Char) (hg : g.length = 8) (e : Base32Error) (h : decodeGroup start g = .error e) :
    ∃ c ∈ g, decodeQuint c = none := by
  unfold decodeGroup at h
  rw [hg] at h
  cases hv : value start 0 g with
  | error e' =>
    refine Classical.byContradiction fun hall => ?_
    have hall' : ∀ c ∈ g, decodeQuint c ≠ none := fun c hc hn => hall ⟨c, hc, hn⟩
    obtain ⟨m, hm⟩ := (exists_value_eq_ok_iff start 0 g).mpr hall'
    rw [hm] at hv
    cases hv
  | ok m =>
    -- Eight characters are five bytes, with no padding bits.
    have hz : m % 2 ^ (5 * 8 - 8 * 5) = 0 := Nat.mod_one m
    simp only [show byteCount 8 = some 5 from rfl, hv, hz, bind, Except.bind, pure, Except.pure,
      ↓reduceIte, reduceCtorEq] at h

/-- Up to eight characters, exactly the counts 1, 3 and 6 have no size. -/
private theorem byteCount_eq_none_iff (k : Nat) (hk : k ≤ 8) :
    byteCount k = none ↔ (k = 1 ∨ k = 3 ∨ k = 6) := by
  have key : ∀ k, k ≤ 8 → (byteCount k = none ↔ (k = 1 ∨ k = 3 ∨ k = 6)) := by
    decide
  exact key k hk

/-- A text fails on its length exactly when two conditions hold.

Its last group has one, three or six characters.

Every character of its whole groups before that is in the alphabet.

The error gives the position just after the text. -/
theorem decodeList_eq_error_invalidLength_iff (start : Nat) (cs : List Char) (n : Nat) :
    decodeList start cs = .error (.invalidLength n) ↔
      n = start + cs.length ∧ (cs.length % 8 = 1 ∨ cs.length % 8 = 3 ∨ cs.length % 8 = 6) ∧
      ∀ c ∈ cs.take (cs.length / 8 * 8), decodeQuint c ≠ none := by
  by_cases hs : cs.length < 8
  · rw [decodeList_of_length_lt hs, decodeGroup_eq_error_invalidLength_iff,
      byteCount_eq_none_iff _ (by omega), Nat.mod_eq_of_lt hs]
    have : cs.length / 8 * 8 = 0 := by omega
    simp [this]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rest, rfl⟩ :
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 rest,
        cs = c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest := by
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ |
      ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hs
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  have ih := decodeList_eq_error_invalidLength_iff (start + 8) rest n
  have hlen : (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest).length = rest.length + 8 := by
    simp
  have htake : (rest.length + 8) / 8 * 8 = rest.length / 8 * 8 + 8 := by omega
  have hmod : (rest.length + 8) % 8 = rest.length % 8 := by omega
  simp only [decodeList]
  cases hg : decodeGroup start [c0, c1, c2, c3, c4, c5, c6, c7] with
  | error e =>
    -- A whole group fails only on a character outside the alphabet, never on its length.
    obtain ⟨c, hc, hn⟩ := exists_decodeQuint_eq_none_of_decodeGroup_eq_error start _ rfl e hg
    simp only [bind, Except.bind, Except.error.injEq, hlen, htake, hmod]
    have hmem : c ∈ List.take (rest.length / 8 * 8 + 8)
        (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest) := by
      simp only [List.take_succ_cons, List.mem_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h | h | h | h | h <;> simp [h]
    constructor
    · rintro rfl
      have := (decodeGroup_eq_error_invalidLength_iff start _ n).mp hg
      simp [show byteCount 8 = some 5 from rfl] at this
    · rintro ⟨-, -, hall⟩
      exact absurd hn (hall c hmem)
  | ok group =>
    have hok := decodeQuint_ne_none_of_decodeGroup hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hok
    cases hr : decodeList (start + 8) rest with
    | error e =>
      simp only [bind, Except.bind, hlen, htake, hmod]
      rw [← hr, ih]
      simp only [List.take_succ_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1,
          hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2, h3⟩
      · rintro ⟨h1, h2, -, -, -, -, -, -, -, -, h3⟩
        exact ⟨by omega, h2, h3⟩
    | ok tail =>
      simp only [bind, Except.bind, pure, Except.pure, reduceCtorEq, false_iff]
      rintro ⟨h1, h2, h3⟩
      have := ih.mpr ⟨by simp only [List.length_cons] at h1; omega, by simpa [hmod] using h2, by
        intro c hc
        apply h3
        simp only [List.length_cons, htake, List.take_succ_cons, List.mem_cons]
        simp [hc]⟩
      rw [hr] at this
      cases this
termination_by cs.length

end EthLib.Networking.Encoding.Base32
