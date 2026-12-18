module

public import EthLib.Serialization.Der
public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.Bytes

/-!
# DER reader checks

This module proves what the DER reader accepts, value by value and type by type.

The reader is stated against X.690 itself, in terms of octets and numbers.

For r and s in [1, 2 ^ 256), the ECDSA encoder gives the unique DER signature of `(r, s)`.

The ECDSA decoder accepts exactly these encodings, which the general reader reads as r and s.
-/

@[expose] public section

namespace EthLib.Serialization.Proofs.Der

open EthLib.Serialization.Der
open EthLib.Base

/-- A header moved `a` octets later. -/
private def shift (a : Nat) (h : Header) : Header :=
  ⟨h.tag, h.encodingStart + a, h.contentStart + a, h.contentEnd + a⟩

/-- A header at an offset is the header at the start of the bytes from there, shifted back. -/
private theorem headerAt_shift {input : ByteArray} {stop : Nat} (pos : Nat)
    (hs : stop ≤ input.size) :
    headerAt input pos stop = shift pos <$> headerAt (input.extract pos stop) 0 (stop - pos) := by
  have hE : (input.extract pos stop).size = stop - pos := by
    simp [ByteArray.size_extract]
    omega
  unfold headerAt
  by_cases h : pos + 2 ≤ stop
  · rw [dite_eq_left_of_eq_true (by simp; omega), dite_eq_left_of_eq_true (by simp; omega)]
    simp only [ByteArray.getElem_extract, Nat.sub_zero, Nat.zero_add, ByteArray.extract_extract,
      Nat.add_zero]
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
    generalize input[pos] = tag
    generalize input[pos + 1] = first
    by_cases hc : stop - pos - 2 < first.toNat - 128
    · by_cases c1 : tag.toNat % 32 = 31 ∨ tag = 0 <;> simp only [c1, ite_true, ite_false] <;>
        by_cases c2 : first.toNat < 128 <;> simp only [c2, hc, ite_true, ite_false] <;>
        repeat (split <;> (try simp_all [shift, Nat.add_comm, Nat.add_assoc]))
    · rw [show min (pos + (2 + (first.toNat - 128))) stop = pos + 2 + (first.toNat - 128) by
        omega]
      generalize (input.extract (pos + 2) (pos + 2 + (first.toNat - 128))).data.toList = B
      rcases B with _ | ⟨b, B⟩ <;>
        by_cases c1 : tag.toNat % 32 = 31 ∨ tag = 0 <;> simp only [c1, ite_true, ite_false] <;>
        by_cases c2 : first.toNat < 128 <;> simp only [c2, hc, ite_true, ite_false] <;>
        repeat (split <;> (try simp_all [shift, Nat.add_comm, Nat.add_assoc]))
  · rw [dite_eq_right_of_eq_false (by simp; omega), dite_eq_right_of_eq_false (by simp; omega)]
    simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

/-- The reader at offset 0 in its form on the list of the input's octets. -/
theorem read_eq (input : ByteArray) :
    -- The reader on `input` runs as the program below on the list of its octets.
    read input = (do
    match input.data.toList with
    -- The input starts with an identifier octet and an initial length octet.
    | tag :: first :: rest =>
      -- A high tag number, or the end-of-contents octet 0, is rejected.
      if tag.toNat % 32 = 31 ∨ tag = 0 then throw (.tag none tag)
      -- The reader computes the length of the content and the count of octets before it.
      let (length, header) ←
        -- An initial octet below 128 is the length itself, and the content starts after two octets.
        if first.toNat < 128 then pure (first.toNat, 2)
        else do
          -- Otherwise its low seven bits count the length octets that follow.
          let count := first.toNat - 128
          -- The indefinite form and the reserved initial octet 255 are rejected.
          if count = 0 ∨ count = 127 then throw (.length first)
          -- The input must hold that many length octets.
          if rest.length < count then throw (.truncated (2 + count) input.size)
          -- The length octets are the first `count` octets of the rest.
          let bytes := rest.take count
          match bytes with
          -- An empty list of length octets is rejected as a bad length.
          | [] => throw (.length first)
          | head :: _ =>
            -- A leading zero octet is rejected.
            if head = 0 then throw (.length first)
            -- The length is the big-endian value of those octets.
            let length := EthLib.Base.ByteOrder.ofBE bytes
            -- A length below 128 must take the short form, so it is rejected here.
            if length < 128 then throw (.length first)
            -- The content starts after the two octets and the length octets.
            pure (length, 2 + count)
      -- The input must hold the whole content.
      if input.size < header + length then throw (.truncated (header + length) input.size)
      -- The value holds its tag and its content.
      return (⟨tag, input.extract header (header + length),
        -- It also holds its whole encoding, and a copy of the bytes after it comes back with it.
        input.extract 0 (header + length)⟩, input.extract (header + length) input.size)
    -- An input of fewer than two octets is truncated.
    | _ => throw (.truncated 2 input.size)
  : Except Error (Value × ByteArray)) := by
  unfold EthLib.Serialization.Der.read readAt headerAt
  have hsz : input.size = input.data.toList.length := by simp
  rcases hL : input.data.toList with _ | ⟨tag, _ | ⟨first, rest⟩⟩ <;> rw [hL] at hsz
  · simp at hsz
    simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp at hsz
    simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have h0 : ∀ hh, input[0]'hh = tag := by
      intro hh; simp [ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList, hL]
    have h1 : ∀ hh, input[0 + 1]'hh = first := by
      intro hh; simp [ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList, hL]
    have hb : ∀ n, (input.extract (0 + 2) (0 + 2 + n)).data.toList = rest.take n := by
      intro n; simp [ByteArray.data_extract, hL]
    simp at hsz
    rw [dite_eq_left ⟨by omega, Nat.le_refl _⟩]
    simp only [h0, h1, hb, Header.value, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      pure, Except.pure, Nat.sub_zero, Nat.zero_add]
    have hl : input.size - 2 = rest.length := by omega
    simp only [hl]
    symm
    generalize List.take (first.toNat - 128) rest = B
    rcases B with _ | ⟨b, B⟩ <;> repeat (split <;> (try simp_all))

/-- A header that the reader returns starts at its offset, and ends after its contents. -/
private theorem headerAt_ok {input : ByteArray} {pos stop : Nat} {h : Header}
    (hh : headerAt input pos stop = .ok h) :
    h.encodingStart = pos ∧ pos + 2 ≤ h.contentStart ∧ h.contentStart ≤ h.contentEnd ∧
      h.contentEnd ≤ stop ∧ stop ≤ input.size := by
  unfold headerAt at hh
  split at hh
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
      Except.pure] at hh
    repeat (split at hh <;> (try simp only [reduceCtorEq] at hh))
    all_goals repeat (split at hh <;> (try simp only [reduceCtorEq] at hh))
    all_goals
      simp only [Except.ok.injEq] at hh
      rw [← hh]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (try simp only) <;> omega
  · simp [throw, throwThe, MonadExceptOf.throw] at hh

/-- The headers of siblings come after the ones already read, in order. -/
private theorem headers_go_acc (input : ByteArray) (stop : Nat) :
    ∀ fuel pos acc, headers.go input stop fuel pos acc =
      (acc.reverse ++ ·) <$> headers.go input stop fuel pos [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos acc
    simp only [headers.go]
    split <;> simp [Functor.map, Except.map]
  | succ fuel ih =>
    intro pos acc
    simp only [headers.go]
    split
    · simp [Functor.map, Except.map]
    · cases headerAt input pos stop with
      | error e => rfl
      | ok h =>
        simp only
        rw [ih _ (h :: acc), ih _ [h]]
        cases headers.go input stop fuel h.contentEnd [] <;> simp [Functor.map, Except.map]

/-- The headers of siblings are the same for any fuel that covers the octets left. -/
private theorem headers_go_fuel (input : ByteArray) (stop : Nat) :
    ∀ f g pos acc, stop - pos ≤ f → stop - pos ≤ g →
      headers.go input stop f pos acc = headers.go input stop g pos acc := by
  intro f
  induction f with
  | zero =>
    intro g pos acc hf hg
    have hp : stop ≤ pos := by omega
    cases g <;> simp [headers.go, hp]
  | succ f ih =>
    intro g pos acc hf hg
    by_cases hp : stop ≤ pos
    · cases g <;> simp [headers.go, hp]
    · cases g with
      | zero => omega
      | succ g =>
        simp only [headers.go, hp, ite_false]
        cases hH : headerAt input pos stop with
        | error e => rfl
        | ok h =>
          obtain ⟨-, h1, h2, h3, -⟩ := headerAt_ok hH
          exact ih g _ _ (by omega) (by omega)

/-- A header at an offset is the header in the bytes from an earlier offset, shifted back. -/
private theorem headerAt_shift_from {input : ByteArray} {stop a pos : Nat}
    (hs : stop ≤ input.size) (ha : a ≤ pos) :
    headerAt input pos stop = shift a <$> headerAt (input.extract a stop) (pos - a) (stop - a) := by
  have hE : stop - a ≤ (input.extract a stop).size := by
    simp [ByteArray.size_extract]
    omega
  rw [headerAt_shift pos hs, headerAt_shift (pos - a) hE, ByteArray.extract_extract,
    show a + (pos - a) = pos by omega, show min (a + (stop - a)) stop = stop by omega,
    show stop - a - (pos - a) = stop - pos by omega]
  cases headerAt (input.extract pos stop) 0 (stop - pos) with
  | error e => rfl
  | ok h =>
    simp only [Functor.map, Except.map, shift, Except.ok.injEq, Header.mk.injEq]
    refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega

/-- The headers of siblings from an offset are those in the bytes from an earlier one, shifted. -/
private theorem headers_go_shift {input : ByteArray} {stop a : Nat} (hs : stop ≤ input.size) :
    ∀ fuel pos acc, a ≤ pos → headers.go input stop fuel pos (acc.map (shift a)) =
      List.map (shift a) <$> headers.go (input.extract a stop) (stop - a) fuel (pos - a) acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos acc ha
    simp only [headers.go]
    by_cases hp : stop ≤ pos
    · simp [hp, show stop - a ≤ pos - a by omega, Functor.map, Except.map, List.map_reverse]
    · simp [hp, show ¬ stop - a ≤ pos - a by omega, Functor.map, Except.map,
        show stop - a - (pos - a) = stop - pos by omega]
  | succ fuel ih =>
    intro pos acc ha
    simp only [headers.go]
    by_cases hp : stop ≤ pos
    · simp [hp, show stop - a ≤ pos - a by omega, Functor.map, Except.map, List.map_reverse]
    · rw [ite_eq_right hp, ite_eq_right (by omega), headerAt_shift_from hs ha]
      cases hH : headerAt (input.extract a stop) (pos - a) (stop - a) with
      | error e => rfl
      | ok h =>
        have := ih (h.contentEnd + a) (h :: acc) (by omega)
        rw [show h.contentEnd + a - a = h.contentEnd by omega] at this
        exact this

/-- Where a header lies: from `pos`, with a header of two octets or more, and ending by `stop`. -/
private def Within (pos stop : Nat) (h : Header) : Prop :=
  pos ≤ h.encodingStart ∧ h.encodingStart + 2 ≤ h.contentStart ∧ h.contentStart ≤ h.contentEnd ∧
    h.contentEnd ≤ stop

/-- The total length of the encodings of some headers. -/
private def span (hs : List Header) : Nat := (hs.map fun h => h.contentEnd - h.encodingStart).sum

/-- The span of a header and more is its length and the span of the rest. -/
private theorem span_cons (h : Header) (hs : List Header) :
    span (h :: hs) = (h.contentEnd - h.encodingStart) + span hs := by
  simp [span]

/-- The span of two lists of headers is the sum of their spans. -/
private theorem span_append (hs gs : List Header) : span (hs ++ gs) = span hs + span gs := by
  simp [span]

/-- The siblings lie in the range they are read from, and their encodings fit in it. -/
private theorem headers_go_within {input : ByteArray} {stop : Nat} :
    ∀ fuel pos hs, headers.go input stop fuel pos [] = .ok hs →
      (∀ h ∈ hs, Within pos stop h) ∧ span hs ≤ stop - pos := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos hs hg
    simp only [headers.go] at hg
    split at hg
    · simp only [List.reverse_nil, Except.ok.injEq] at hg
      subst hg
      simp [span]
    · cases hg
  | succ fuel ih =>
    intro pos hs hg
    simp only [headers.go] at hg
    split at hg
    · simp only [List.reverse_nil, Except.ok.injEq] at hg
      subst hg
      simp [span]
    · cases hH : headerAt input pos stop with
      | error e => simp [hH] at hg
      | ok h =>
        simp only [hH] at hg
        rw [headers_go_acc] at hg
        cases hr : headers.go input stop fuel h.contentEnd [] with
        | error e => simp [hr, Functor.map, Except.map] at hg
        | ok rs =>
          simp only [hr, Functor.map, Except.map, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, Except.ok.injEq] at hg
          subst hg
          obtain ⟨w, sp⟩ := ih _ _ hr
          obtain ⟨o, h1, h2, h3, -⟩ := headerAt_ok hH
          refine ⟨?_, ?_⟩
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact ⟨by omega, by omega, h2, h3⟩
            · obtain ⟨a1, a2, a3, a4⟩ := w g hg
              exact ⟨by omega, a2, a3, a4⟩
          · rw [span_cons]
            omega

/-- The value of a shifted header is the value of the header in the bytes from the shift on. -/
private theorem value_shift {input : ByteArray} {a stop : Nat} {h : Header}
    (hh : h.contentEnd + a ≤ stop) :
    (shift a h).value input = h.value (input.extract a stop) := by
  simp only [Header.value, shift, ByteArray.extract_extract, Nat.add_comm a]
  rw [Nat.min_eq_left hh]

/-- The siblings of an input are the values of the headers read from its start to its end. -/
private theorem children_eq_headers (input : ByteArray) :
    children input = List.map (·.value input) <$> headers.go input input.size input.size 0 [] := by
  simp only [children, headers, Nat.sub_zero]
  cases headers.go input input.size input.size 0 [] <;> rfl

/-- An empty input has no siblings, and any other has the value read first, then those after it. -/
theorem children_eq (input : ByteArray) :
    children input = (do
      if input.isEmpty then return []
      let (value, rest) ← read input
      return value :: (← children rest)) := by
  rw [children_eq_headers]
  by_cases he : input.isEmpty = true
  · have h0 : input.size = 0 := by simpa [ByteArray.isEmpty] using he
    simp [he, h0, headers.go, Functor.map, Except.map, pure, Except.pure]
  · have hpos : 0 < input.size := by
      simp only [ByteArray.isEmpty, beq_iff_eq] at he
      omega
    rw [headers_go_fuel input input.size input.size (input.size - 1 + 1) 0 [] (by omega)
      (by omega)]
    simp only [headers.go, he, Bool.false_eq_true, ite_false, Nat.le_zero,
      show input.size ≠ 0 by omega]
    unfold EthLib.Serialization.Der.read readAt
    cases hH : headerAt input 0 input.size with
    | error e => rfl
    | ok h =>
      obtain ⟨-, h1, h2, h3, -⟩ := headerAt_ok hH
      have hR : (input.extract h.contentEnd input.size).size = input.size - h.contentEnd := by
        simp [ByteArray.size_extract]
      have key : headers.go input input.size (input.size - 1) h.contentEnd [] =
          List.map (shift h.contentEnd) <$> headers.go (input.extract h.contentEnd input.size)
            (input.size - h.contentEnd) (input.size - h.contentEnd) 0 [] := by
        rw [headers_go_fuel input input.size (input.size - 1) (input.size - h.contentEnd)
          h.contentEnd [] (by omega) (by omega)]
        have := headers_go_shift (a := h.contentEnd) (Nat.le_refl input.size)
          (input.size - h.contentEnd) h.contentEnd [] (Nat.le_refl _)
        simpa using this
      simp only [bind, Except.bind, pure, Except.pure]
      rw [children_eq_headers, hR, headers_go_acc, key]
      cases hr : headers.go (input.extract h.contentEnd input.size) (input.size - h.contentEnd)
          (input.size - h.contentEnd) 0 [] with
      | error e => rfl
      | ok rs =>
        simp only [Functor.map, Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.map_cons, List.map_map, Except.ok.injEq, List.cons.injEq,
          true_and]
        apply List.map_congr_left
        intro g hg
        obtain ⟨-, -, -, hg4⟩ := (headers_go_within _ _ _ hr).1 g hg
        exact value_shift (by omega)

/-- A typed read succeeds only with the requested tag and the underlying reader's result. -/
theorem readTag_ok_iff {tag : UInt8} {input rest : ByteArray} {value : Value} :
    readTag tag input = .ok (value, rest) ↔
      read input = .ok (value, rest) ∧ value.tag = tag := by
  simp only [readTag, bind_ok_iff]
  constructor
  · rintro ⟨⟨v, r⟩, parsed, checked⟩
    split at checked
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact ⟨parsed, ‹v.tag = tag›⟩
    · simp at checked
  · rintro ⟨parsed, same⟩
    exact ⟨(value, rest), parsed, by simp [same, pure, Except.pure]⟩

/-- An exact read succeeds only when no trailing bytes remain. -/
theorem exact_ok_iff {tag : UInt8} {input : ByteArray} {value : Value} :
    exact tag input = .ok value ↔
      ∃ rest, readTag tag input = .ok (value, rest) ∧ rest.isEmpty = true := by
  simp only [exact, bind_ok_iff]
  constructor
  · rintro ⟨⟨v, r⟩, parsed, checked⟩
    split at checked
    · simp only [pure, Except.pure, Except.ok.injEq] at checked
      subst v
      exact ⟨r, parsed, ‹r.isEmpty = true›⟩
    · simp at checked
  · rintro ⟨rest, parsed, empty⟩
    exact ⟨(value, rest), parsed, by simp [empty, pure, Except.pure]⟩

/-- An INTEGER whose zero sign byte is redundant is rejected for every remaining byte. -/
theorem integer_redundant_zero (next : UInt8) (rest : List UInt8)
    (small : next.toNat < 128) (encoded : ByteArray) :
    integer ⟨2, ⟨(0 :: next :: rest).toArray⟩, encoded⟩ = .error .value := by
  simp [integer, small, throw, throwThe, MonadExceptOf.throw,
    Functor.map, Except.map]

/-! ## The length octets -/

/-- The bytes of a slice are the bytes after its start, up to its end. -/
private theorem toList_extract (b : ByteArray) (x y : Nat) :
    (b.extract x y).data.toList = (b.data.toList.drop x).take (y - x) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- A read gives `value` and `rest` exactly when the input encodes `value` in DER, then `rest`. -/
theorem read_ok_iff {input rest : ByteArray} {value : Value} :
    -- The read succeeds with `value` and `rest` exactly when the facts below hold.
    read input = .ok (value, rest) ↔
      -- The identifier is one octet whose five low bits are not all set (X.690 §8.1.2).
      value.tag.toNat % 32 ≠ 31 ∧
      -- It is not zero, the identifier of the end-of-contents octets (X.690 §8.1.5).
      value.tag ≠ 0 ∧
      -- The input is the encoding of `value`, then `rest`.
      input.data.toList = value.encoded.data.toList ++ rest.data.toList ∧
      -- A content of fewer than 128 octets has its length in one octet (X.690 §8.1.3.4).
      ((value.content.size < 128 ∧ value.encoded.data.toList =
          value.tag :: UInt8.ofNat value.content.size :: value.content.data.toList) ∨
        -- Or the length lies in `[256 ^ k, 256 ^ (k + 1))`, so its first length octet is not zero.
        ∃ k, 256 ^ k ≤ value.content.size ∧ value.content.size < 256 ^ (k + 1) ∧
          -- `k` is less than 126, because the initial octet 255 is reserved.
          k < 126 ∧
          -- The length is at least 128, so the short form does not fit it (X.690 §10.1).
          128 ≤ value.content.size ∧
          -- The encoding is the tag and an initial octet `129 + k`, of the definite long form.
          value.encoded.data.toList =
            value.tag :: UInt8.ofNat (129 + k) ::
              -- Then come the length on `k + 1` big-endian octets, and the content.
              ((ByteOrder.toBE (k + 1) value.content.size).toList
                ++ value.content.data.toList)) := by
  constructor
  · intro h
    have hsz : input.size = input.data.toList.length := by rw [Array.length_toList]; rfl
    rw [read_eq] at h
    generalize hL : input.data.toList = L at h hsz
    rcases L with _ | ⟨tag, _ | ⟨first, more⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only at h
    by_cases ht : tag.toNat % 32 = 31 ∨ tag = 0
    · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    have hsize : ∀ x y, (input.extract x y).size = min y input.size - x := fun x y =>
      ByteArray.size_extract
    -- The short form gives the length in the second octet, the long form in the octets after it.
    by_cases hs : first.toNat < 128
    · simp [ht, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure] at h
      split at h
      · cases h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_cons] at hsz
      simp only [toList_extract, hL, hsize, hsz]
      have hm : min (2 + first.toNat) (more.length + 1 + 1) - 2 = first.toNat := by omega
      have e : 2 + first.toNat = first.toNat + 1 + 1 := by omega
      rw [hm, e]
      simp only [Nat.sub_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
        UInt8.ofNat_toNat]
      refine ⟨by omega, fun h => ht (.inr h), ?_, .inl ⟨hs, rfl⟩⟩
      rw [List.take_of_length_le (l := List.drop first.toNat more)
        (by simp only [List.length_drop]; omega)]
      simp
    · simp [ht, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure] at h
      have hf : first.toNat < 256 := first.toNat_lt
      split at h
      · cases h
      split at h
      · cases h
      rename_i hc hmore
      rcases htake : List.take (first.toNat - 128) more with _ | ⟨head, tail⟩
      · simp only [htake] at h
        cases h
      simp only [htake] at h
      split at h
      · cases h
      rename_i hhead
      split at h
      · cases h
      rename_i hn
      split at h
      · cases h
      rename_i hin
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_cons] at hsz
      simp only [toList_extract, hL, hsize, hsz]
      -- The length octets: `c` bytes, the first nonzero, worth `n`.
      have hlen : (head :: tail).length = first.toNat - 128 := by
        rw [← htake, List.length_take]; omega
      have hlo := ByteOrder.ofBE_cons head tail
      have hhi := ByteOrder.ofBE_lt (head :: tail)
      have hh : 1 ≤ head.toNat := by
        have : head.toNat ≠ 0 := fun h => hhead (UInt8.toNat_inj.mp h)
        omega
      have hpow : 256 ^ tail.length ≤ head.toNat * 256 ^ tail.length :=
        Nat.le_mul_of_pos_left _ hh
      generalize hnb : ByteOrder.ofBE (head :: tail) = n at *
      obtain ⟨k, hk⟩ : ∃ k, first.toNat - 128 = k + 1 := ⟨first.toNat - 129, by omega⟩
      rw [hk] at hlen htake hin ⊢
      have hm : min (2 + (k + 1) + n) (more.length + 1 + 1) - (2 + (k + 1)) = n := by omega
      have e3 : 2 + (k + 1) + n - (2 + (k + 1)) = n := by omega
      have e : 2 + (k + 1) + n = (k + 1 + n) + 1 + 1 := by omega
      have e2 : 2 + (k + 1) = (k + 1) + 1 + 1 := by omega
      rw [hm, e3, e, e2]
      simp only [Nat.sub_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]
      have htl : tail.length = k := by simp at hlen; omega
      have hfirst : UInt8.ofNat (129 + k) = first := by
        apply UInt8.toNat_inj.mp
        simp only [UInt8.toNat_ofNat']
        omega
      have hbytes : (ByteOrder.toBE (k + 1) n).toList = List.take (k + 1) more := by
        rw [htake, ← hnb, ← hlen, ByteOrder.toList_toBE_ofBE]
      refine ⟨fun h => ht (.inl h), fun h => ht (.inr h), ?_,
        .inr ⟨k, ?_, ?_, ?_, by omega, ?_⟩⟩
      · rw [List.take_of_length_le (l := List.drop (k + 1 + n) more) (by
          simp only [List.length_drop]; omega)]
        simp
      · rw [← htl]; omega
      · simpa [hlen] using hhi
      · omega
      · rw [hfirst, hbytes, List.take_add]
  · rintro ⟨ht1, ht0, hin, hcases⟩
    obtain ⟨tag, content, encoded⟩ := value
    simp only at *
    have hsz : input.size = input.data.toList.length := by rw [Array.length_toList]; rfl
    have hcs : content.size = content.data.toList.length := by rw [Array.length_toList]; rfl
    generalize hC : content.data.toList = C at *
    generalize hR : rest.data.toList = R at *
    have hext : ∀ x y,
        (input.extract x y).data.toList = (input.data.toList.drop x).take (y - x) :=
      fun x y => toList_extract input x y
    -- Run the reader on the encoding, in the short form and then in the long form.
    rcases hcases with ⟨hs, he⟩ | ⟨k, hlo, hhi, hk, h128, he⟩
    · rw [he] at hin
      have hfirst : (UInt8.ofNat content.size).toNat = content.size := by
        simp only [UInt8.toNat_ofNat']; omega
      rw [read_eq]
      rw [hin]
      simp only [List.cons_append]
      simp [ht1, ht0, hfirst, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure]
      have hnot : ¬ input.size < 2 + content.size := by rw [hsz, hin]; simp; omega
      have e : 2 + C.length = C.length + 1 + 1 := by omega
      simp only [hnot, ite_false, Except.ok.injEq, Prod.mk.injEq, Value.mk.injEq, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply byteArray_eq_of_toList <;>
        simp [hin, hC, hR, he, hcs, hsz, e]
    · rw [he] at hin
      have hfirst : (UInt8.ofNat (129 + k)).toNat = 129 + k := by
        simp only [UInt8.toNat_ofNat']; omega
      -- The length octets: the first is the quotient by `256 ^ k`, which is not zero.
      have hpos : 0 < 256 ^ k := Nat.pow_pos (by decide)
      have hq1 : 1 ≤ content.size / 256 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hq2 : content.size / 256 ^ k < 256 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.pow_succ] at hhi; omega)
      have hsplit : (ByteOrder.toBE (k + 1) content.size).toList =
          UInt8.ofNat (content.size / 256 ^ k) :: (ByteOrder.toBE k content.size).toList := by
        rw [Nat.add_comm, ByteOrder.toList_toBE_add, ByteOrder.toList_toBE_succ,
          ByteOrder.toList_toBE_zero, List.nil_append,
          Nat.mod_eq_of_lt hq2]
        rfl
      have hhead : UInt8.ofNat (content.size / 256 ^ k) ≠ 0 := by
        intro h
        have := congrArg UInt8.toNat h
        simp only [UInt8.toNat_ofNat'] at this
        simp at this
        omega
      have hval : ByteOrder.ofBE ((ByteOrder.toBE (k + 1) content.size).toList) = content.size :=
        ByteOrder.ofBE_toBE_of_lt hhi
      rw [hsplit] at hin he hval
      have hnot : ¬ input.size < 2 + (k + 1) + content.size := by
        rw [hsz, hin]
        simp [← hcs]
        omega
      rw [read_eq]
      rw [hin]
      simp only [List.cons_append]
      simp [ht1, ht0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure]
      have htk : List.take (k + 1) (UInt8.ofNat (content.size / 256 ^ k) ::
          ((ByteOrder.toBE k content.size).toList ++ (C ++ R))) =
          UInt8.ofNat (content.size / 256 ^ k) :: (ByteOrder.toBE k content.size).toList := by
        rw [List.take_succ_cons, List.take_left' (ByteOrder.length_toList_toBE k _)]
      simp only [show (129 + k) % 256 = 129 + k by omega, show 129 + k - 128 = k + 1 by omega,
        htk, hhead, hval, hnot]
      have a3 : ¬ k + (C.length + R.length) + 1 < k + 1 := by omega
      simp only [show ¬ 129 + k < 128 by omega, show ¬ (k + 1 = 0 ∨ k + 1 = 127) by omega, a3,
        show ¬ content.size < 128 by omega, ite_false]
      simp only [Except.ok.injEq, Prod.mk.injEq, Value.mk.injEq, true_and]
      have e : 2 + (k + 1) = k + 1 + 1 + 1 := by omega
      rw [e]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply byteArray_eq_of_toList <;> rw [hext, hin]
      · simp [hC, hcs, List.drop_left' (ByteOrder.length_toList_toBE k _)]
      · have e2 : k + 1 + 1 + 1 + content.size = k + content.size + 1 + 1 + 1 := by omega
        have hl : ((ByteOrder.toBE k content.size).toList ++ C).length = k + content.size := by
          simp [hcs]
        simp only [Nat.sub_zero, List.drop_zero, he, e2, List.take_succ_cons, List.cons_append,
          ← hl, List.take_left']
      · have e2 : k + 1 + 1 + 1 + content.size = k + content.size + 1 + 1 + 1 := by omega
        have hl : ((ByteOrder.toBE k content.size).toList ++ C).length = k + content.size := by
          simp [hcs]
        rw [hR, hsz, hin, e2]
        simp only [List.drop_succ_cons, List.cons_append, ← hl,
          List.drop_left']
        exact List.take_of_length_le (by simp; omega)

/-- Two reads of one tag and one content have one encoding, so each value has a single header. -/
theorem encoded_eq_of_read_ok {a b rest rest' : ByteArray} {v w : Value}
    (ha : read a = .ok (v, rest)) (hb : read b = .ok (w, rest')) (tag : v.tag = w.tag)
    (content : v.content = w.content) : v.encoded = w.encoded := by
  obtain ⟨-, -, -, hv⟩ := read_ok_iff.mp ha
  obtain ⟨-, -, -, hw⟩ := read_ok_iff.mp hb
  rw [tag, content] at hv
  apply byteArray_eq_of_toList
  rcases hv with ⟨hs, hv⟩ | ⟨k, lo, hi, -, h128, hv⟩ <;>
    rcases hw with ⟨hs', hw⟩ | ⟨l, lo', hi', -, h128', hw⟩
  · rw [hv, hw]
  · omega
  · omega
  · -- The length lies in `[256 ^ k, 256 ^ (k + 1))` for one `k` only.
    have hkl : k = l := by
      rcases Nat.lt_trichotomy k l with h | h | h
      · have := Nat.pow_le_pow_right (show 0 < 256 by decide) h
        omega
      · exact h
      · have := Nat.pow_le_pow_right (show 0 < 256 by decide) h
        omega
    rw [hv, hw, hkl]

/-- A value that reads also reads from its own encoding followed by any bytes. -/
theorem read_encoded_append {a rest : ByteArray} {v : Value} (ha : read a = .ok (v, rest))
    (more : ByteArray) : read (v.encoded ++ more) = .ok (v, more) := by
  obtain ⟨t1, t2, -, hv⟩ := read_ok_iff.mp ha
  -- The conditions on the value do not depend on the bytes after it.
  exact read_ok_iff.mpr ⟨t1, t2, by simp, hv⟩

/-- No encoding that reads is a proper prefix of another one.

The header fixes the length of the whole encoding (X.690 §§8.1.3, 10.1). -/
theorem encoded_eq_of_prefix {a b rest rest' : ByteArray} {v w : Value}
    (ha : read a = .ok (v, rest)) (hb : read b = .ok (w, rest'))
    (hp : v.encoded.data.toList <+: w.encoded.data.toList) : v.encoded = w.encoded := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨-, -, hin, -⟩ := read_ok_iff.mp hb
  -- The input of the second read starts with the encoding of the first value.
  have hb' : b = v.encoded ++ ⟨(t ++ rest'.data.toList).toArray⟩ := by
    apply byteArray_eq_of_toList
    simp [hin, ← ht]
  rw [hb', read_encoded_append ha] at hb
  -- Both reads return the first value, so the two values are one.
  obtain ⟨hvw, -⟩ := Prod.mk.inj (Except.ok.inj hb)
  rw [hvw]

/-- Two lists of which neither is a prefix of the other compare as their extensions do. -/
private theorem le_append_iff_of_not_prefix {l1 l2 : List UInt8} (h12 : ¬ l1 <+: l2)
    (h21 : ¬ l2 <+: l1) (t1 t2 : List UInt8) : l1 ++ t1 ≤ l2 ++ t2 ↔ l1 ≤ l2 := by
  induction l1 generalizing l2 with
  | nil => exact absurd (List.nil_prefix) h12
  | cons a as ih =>
    cases l2 with
    | nil => exact absurd (List.nil_prefix) h21
    | cons b bs =>
      simp only [List.cons_append, List.cons_le_cons_iff]
      by_cases hab : a = b
      · -- Equal first bytes: the order is that of the rest, where neither is a prefix either.
        subst hab
        have h12' : ¬ as <+: bs := fun h => h12 (List.prefix_cons_inj a |>.mpr h)
        have h21' : ¬ bs <+: as := fun h => h21 (List.prefix_cons_inj a |>.mpr h)
        simp [ih h12' h21']
      · -- Different first bytes decide both comparisons alike.
        simp [hab]

/-- The order of two encodings that read is the order of §11.6, with zero padding. -/
theorem encoded_le_iff_padded {a b rest rest' : ByteArray} {v w : Value}
    (ha : read a = .ok (v, rest)) (hb : read b = .ok (w, rest')) (n : Nat) :
    v.encoded.data.toList ≤ w.encoded.data.toList ↔
      v.encoded.data.toList ++ List.replicate (n - v.encoded.size) 0 ≤
        w.encoded.data.toList ++ List.replicate (n - w.encoded.size) 0 := by
  by_cases heq : v.encoded = w.encoded
  · -- One encoding twice: both sides compare a list with itself.
    rw [heq]
    exact iff_of_true (List.le_refl _) (List.le_refl _)
  · -- Two encodings: neither is a prefix of the other, so the padding never decides.
    have h12 : ¬ v.encoded.data.toList <+: w.encoded.data.toList :=
      fun p => heq (encoded_eq_of_prefix ha hb p)
    have h21 : ¬ w.encoded.data.toList <+: v.encoded.data.toList :=
      fun p => heq (encoded_eq_of_prefix hb ha p).symm
    exact (le_append_iff_of_not_prefix h12 h21 _ _).symm

/-! ## INTEGER -/

/-- A power of 256 in the integers is the cast of the natural power. -/
private theorem natCast_pow_256 (n : Nat) : (256 : Int) ^ n = ((256 ^ n : Nat) : Int) := by
  rw [Int.natCast_pow]; rfl

/-- Modulo `M`, an integer in `[-M/2, M/2)` is itself, or `M` above itself if negative. -/
private theorem emod_cases {i M : Int} (lo : -M ≤ 2 * i) (hi : 2 * i < M) :
    (0 ≤ i ∧ i % M = i) ∨ (i < 0 ∧ i % M = i + M) := by
  by_cases h : 0 ≤ i
  · exact .inl ⟨h, Int.emod_eq_of_lt h (by omega)⟩
  · refine .inr ⟨by omega, ?_⟩
    rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Bytes with no redundant sign octet read as `i` exactly when they hold `i` on fewest octets. -/
private theorem twos_complement_iff (first : UInt8) (rest : List UInt8) (i : Int) :
    -- The second octet, if any, does not make a first octet 0 or 255 redundant.
    ((∀ next tail, rest = next :: tail →
        ¬ ((first = 0 ∧ next.toNat < 128) ∨ (first = 255 ∧ 128 ≤ next.toNat))) ∧
      -- The octets read as `i` in two's complement: a first octet of 128 or more is negative.
      i = if first.toNat < 128 then (ByteOrder.ofBE (first :: rest) : Int)
        else ByteOrder.ofBE (first :: rest) - 256 ^ (rest.length + 1)) ↔
    -- That holds exactly when `i` lies in `[-(128 * 256 ^ k), 128 * 256 ^ k)` for some `k`.
    ∃ k : Nat, -(128 * 256 ^ k : Int) ≤ i ∧ i < 128 * 256 ^ k ∧
      -- No smaller `j` has `i` in its range, so `k + 1` is the fewest octets.
      (∀ j < k, i < -(128 * 256 ^ j : Int) ∨ 128 * 256 ^ j ≤ i) ∧
      -- The octets are `i` modulo `256 ^ (k + 1)` on `k + 1` big-endian octets.
      first :: rest = (ByteOrder.toBE (k + 1) (i % 256 ^ (k + 1)).toNat).toList := by
  have hN := ByteOrder.ofBE_cons first rest
  have hR := ByteOrder.ofBE_lt rest
  have hf : first.toNat < 256 := first.toNat_lt
  have mulQ : ∀ a b, a ≤ b → a * 256 ^ rest.length ≤ b * 256 ^ rest.length :=
    fun a b h => Nat.mul_le_mul_right _ h
  -- The second byte, when there is one, is worth `256 ^ (k - 1)` per unit.
  have hsecond : ∀ next tail, rest = next :: tail →
      ByteOrder.ofBE rest = next.toNat * 256 ^ tail.length + ByteOrder.ofBE tail ∧
      ByteOrder.ofBE tail < 256 ^ tail.length ∧ 256 ^ rest.length = 256 * 256 ^ tail.length ∧
      (∀ a b, a ≤ b → a * 256 ^ tail.length ≤ b * 256 ^ tail.length) := by
    rintro next tail rfl
    exact ⟨ByteOrder.ofBE_cons next tail, ByteOrder.ofBE_lt tail, by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm], fun a b h => Nat.mul_le_mul_right _ h⟩
  have hsmall : ∀ j < rest.length, ∀ tail : List UInt8, rest.length = tail.length + 1 →
      256 ^ j ≤ 256 ^ tail.length := fun j hj tail ht =>
    Nat.pow_le_pow_right (by decide) (by omega)
  simp only [natCast_pow_256, Nat.pow_succ]
  constructor
  · rintro ⟨nr, hi⟩
    refine ⟨rest.length, ?_⟩
    have hrange : -(128 * ((256 ^ rest.length : Nat) : Int)) ≤ i ∧
        i < 128 * ((256 ^ rest.length : Nat) : Int) := by
      split at hi
      · have := mulQ first.toNat 127 (by omega)
        omega
      · have := mulQ 128 first.toNat (by omega)
        have := mulQ first.toNat 255 (by omega)
        omega
    have hmod : (i % ((256 ^ rest.length * 256 : Nat) : Int)).toNat =
        ByteOrder.ofBE (first :: rest) := by
      have := mulQ first.toNat 255 (by omega)
      rcases emod_cases (i := i) (M := ((256 ^ rest.length * 256 : Nat) : Int))
        (by omega) (by omega) with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h] <;> split at hi <;> omega
    refine ⟨hrange.1, hrange.2, ?_, ?_⟩
    · intro j hj
      rcases rest with _ | ⟨next, tail⟩
      · simp at hj
      · obtain ⟨hr, ht, hq, mulP⟩ := hsecond next tail rfl
        have hjP := hsmall j hj tail rfl
        have hnr := nr next tail rfl
        suffices i < -(128 * ((256 ^ tail.length : Nat) : Int)) ∨
            128 * ((256 ^ tail.length : Nat) : Int) ≤ i by omega
        split at hi
        · by_cases h0 : first = 0
          · subst h0
            have : 128 ≤ next.toNat := by simp at hnr; omega
            have := mulP 128 next.toNat this
            omega
          · have : first.toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.mp h)
            have := mulQ 1 first.toNat (by omega)
            omega
        · by_cases h255 : first = 255
          · subst h255
            have : next.toNat < 128 := by simp at hnr; omega
            have := mulP next.toNat 127 (by omega)
            have := mulQ 255 255 (by omega)
            simp at hN
            omega
          · have : first.toNat ≠ 255 := fun h => h255 (UInt8.toNat_inj.mp h)
            have := mulQ first.toNat 254 (by omega)
            omega
    · rw [hmod]
      exact (ByteOrder.toList_toBE_ofBE (first :: rest)).symm
  · rintro ⟨k, lo, hi, hmin, hc⟩
    have hk : k = rest.length := by
      have := congrArg List.length hc
      rw [ByteOrder.length_toList_toBE, List.length_cons] at this
      omega
    subst hk
    -- The bytes hold `i` modulo `256 ^ (k + 1)`, which is `i` or `i + 256 ^ (k + 1)`.
    have hval :
        ByteOrder.ofBE (first :: rest) = (i % ((256 ^ rest.length * 256 : Nat) : Int)).toNat := by
      rw [hc, ByteOrder.ofBE_toBE_of_lt]
      rcases emod_cases (i := i) (M := ((256 ^ rest.length * 256 : Nat) : Int))
        (by omega) (by omega) with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h, Nat.pow_succ] <;> omega
    have hcase := emod_cases (i := i) (M := ((256 ^ rest.length * 256 : Nat) : Int))
      (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rintro next tail rfl hred
      obtain ⟨hr, ht, hq, mulP⟩ := hsecond next tail rfl
      have := hmin tail.length (by simp)
      rcases hred with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
      · have := mulP next.toNat 127 (by omega)
        simp at hN
        rcases hcase with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h] at hval <;> omega
      · have := mulP 128 next.toNat hn
        simp at hN
        rcases hcase with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h] at hval <;> omega
    · split
      · have := mulQ first.toNat 127 (by omega)
        rcases hcase with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h] at hval <;> omega
      · have := mulQ 128 first.toNat (by omega)
        rcases hcase with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h] at hval <;> omega

/-- An INTEGER reads as `i` exactly when its tag is 2 and it holds `i` on the fewest octets. -/
theorem integer_ok_iff {value : Value} {i : Int} :
    -- The INTEGER reads as `i` exactly when the facts below hold.
    integer value = .ok i ↔
      -- The tag is 2, and some `k` gives the facts that follow.
      value.tag = 2 ∧ ∃ k : Nat,
      -- `i` lies in `[-(128 * 256 ^ k), 128 * 256 ^ k)`, the range of `k + 1` octets.
      -(128 * 256 ^ k : Int) ≤ i ∧ i < 128 * 256 ^ k ∧
      -- No shorter content holds `i`, so a first octet 0 or 255 is never redundant (X.690 §8.3.2).
      (∀ j < k, i < -(128 * 256 ^ j : Int) ∨ 128 * 256 ^ j ≤ i) ∧
      -- The content is `i` in two's complement on `k + 1` big-endian octets (X.690 §8.3.3).
      value.content.data.toList = (ByteOrder.toBE (k + 1) (i % 256 ^ (k + 1)).toNat).toList := by
  unfold integer
  generalize hc : value.content.data.toList = c
  have hsize : value.content.size = c.length := by
    rw [← hc, Array.length_toList]
    rfl
  rw [hsize]
  by_cases ht : value.tag = 2
  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and]
    rcases c with _ | ⟨first, rest⟩
    · simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro k _ _ _ h
      have := congrArg List.length h
      simp at this
    rw [← twos_complement_iff]
    rcases rest with _ | ⟨next, tail⟩
    · simp [pure, Except.pure, eq_comm]
    · by_cases hr : (first = 0 ∧ next.toNat < 128) ∨ (first = 255 ∧ 128 ≤ next.toNat)
      · simp only [hr, ite_true, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
          reduceCtorEq, false_iff, not_and]
        intro h
        exact absurd hr (h next tail rfl)
      · have hnr : ∀ n t, next :: tail = n :: t →
            ¬ ((first = 0 ∧ n.toNat < 128) ∨ (first = 255 ∧ 128 ≤ n.toNat)) := by
          intro n t h
          cases h
          exact hr
        rw [and_iff_right hnr]
        simp [hr, pure, Except.pure, eq_comm]
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Two INTEGERs that read as one value have one content. -/
theorem content_eq_of_integer_ok {v w : Value} {i : Int} (hv : integer v = .ok i)
    (hw : integer w = .ok i) : v.content = w.content := by
  obtain ⟨-, k, lo, hi, hmin, hc⟩ := integer_ok_iff.mp hv
  obtain ⟨-, l, lo', hi', hmin', hc'⟩ := integer_ok_iff.mp hw
  -- The fewest octets that hold `i` are one count, so both contents have it.
  have hkl : k = l := by
    rcases Nat.lt_trichotomy k l with h | h | h
    · rcases hmin' k h with h' | h' <;> omega
    · exact h
    · rcases hmin l h with h' | h' <;> omega
  subst hkl
  exact byteArray_eq_of_toList (hc.trans hc'.symm)

/-- A nonnegative INTEGER reads as `n` exactly when its tag is 2 and its content is `n` big-endian.

The content has the fewest octets that leave the top bit of the first clear (X.690 §§8.3.2, 8.3.3).

The content has `k + 1` octets, and `n` is below `128 * 256 ^ k`.

No shorter content holds `n`. -/
theorem natural_ok_iff {value : Value} {n : Nat} :
    natural value = .ok n ↔ value.tag = 2 ∧ ∃ k : Nat, n < 128 * 256 ^ k ∧
      (∀ j < k, 128 * 256 ^ j ≤ n) ∧ value.content.data.toList
        = (ByteOrder.toBE (k + 1) n).toList := by
  have hnat : natural value = .ok n ↔ integer value = .ok (n : Int) := by
    unfold natural
    cases h : integer value with
    | error e => simp [bind, Except.bind]
    | ok i =>
      by_cases hi : i < 0
      · simp only [bind, Except.bind, hi, ite_true, throw, throwThe, MonadExceptOf.throw,
          reduceCtorEq, false_iff, Except.ok.injEq]
        omega
      · simp only [bind, Except.bind, hi, ite_false, pure, Except.pure, Except.ok.injEq]
        omega
  rw [hnat, integer_ok_iff]
  simp only [natCast_pow_256]
  refine and_congr_right fun _ => exists_congr fun k => ?_
  -- A nonnegative value below `256 ^ (k + 1)` is its own residue.
  have hpow : 0 < 256 ^ k := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨-, hi, hmin, hc⟩
    refine ⟨by omega, fun j hj => ?_, ?_⟩
    · have := hmin j hj
      omega
    · rw [hc, Int.emod_eq_of_lt (by omega) (by rw [Nat.pow_succ]; omega)]
      rfl
  · rintro ⟨hi, hmin, hc⟩
    refine ⟨by omega, by omega, fun j hj => .inr (by have := hmin j hj; omega), ?_⟩
    rw [hc, Int.emod_eq_of_lt (by omega) (by rw [Nat.pow_succ]; omega)]
    rfl

/-! ## BOOLEAN and BIT STRING -/

/-- A BOOLEAN reads as `b` exactly when its tag is 1 and its content is the one octet of `b`.

TRUE is the octet FF and FALSE the octet 00, so every other content is rejected.

That is X.690 §§8.2.1 and 8.2.2, with the DER rule for TRUE of §11.1. -/
theorem boolean_ok_iff {value : Value} {b : Bool} :
    boolean value = .ok b ↔
      value.tag = 1 ∧ value.content.data.toList = [if b then 0xFF else 0x00] := by
  unfold boolean
  generalize value.content.data.toList = c
  by_cases ht : value.tag = 1
  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and]
    rcases c with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw]
    · by_cases h0 : x = 0
      · subst h0
        cases b <;> simp [pure, Except.pure]
      · by_cases h1 : x = 255
        · subst h1
          cases b <;> simp [pure, Except.pure]
        · cases b <;> simp [h0, h1, throw, throwThe, MonadExceptOf.throw]
    · simp [throw, throwThe, MonadExceptOf.throw]
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A BIT STRING reads as `bytes` exactly when its tag is 3 and its content is 0, then `bytes`.

The initial octet 0 says that no bit of the final octet is unused (X.690 §8.6.2.2). -/
theorem bitString_ok_iff {value : Value} {bytes : ByteArray} :
    bitString value = .ok bytes ↔
      value.tag = 3 ∧ value.content.data.toList = 0 :: bytes.data.toList := by
  unfold bitString
  generalize value.content.data.toList = c
  by_cases ht : value.tag = 3
  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and]
    rcases c with _ | ⟨x, rest⟩
    · simp [throw, throwThe, MonadExceptOf.throw]
    · by_cases h0 : x = 0
      · subst h0
        simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq, true_and]
        constructor
        · rintro rfl
          rfl
        · intro h
          apply byteArray_eq_of_toList
          simp [h]
      · simp [h0, throw, throwThe, MonadExceptOf.throw]
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The low `u` bits of `n` are zero exactly when `2 ^ u` divides it with no remainder. -/
private theorem mod_two_pow_eq_zero_iff (n u : Nat) :
    n % 2 ^ u = 0 ↔ ∀ i < u, n.testBit i = false := by
  constructor
  · intro h i hi
    have := Nat.testBit_mod_two_pow n u i
    rw [h, Nat.zero_testBit] at this
    simpa [hi] using this.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < u
    · simp [hi, h i hi]
    · simp [hi]

/-- BIT STRING contents pass exactly when the initial octet counts at most 7 unused bits, all zero.

The reader does not know the type, so it does not drop the trailing zero bits of §11.2.2. -/
theorem validBits_ok_iff {content : ByteArray} :
    -- The initial octet is 0 when no octet follows it (X.690 §8.6.2.3).
    validBits content = .ok () ↔ content.data.toList = [0] ∨
      -- Otherwise the unused bits are the low bits of the final octet (X.690 §§8.6.2.1, 8.6.2.2).
      ∃ unused init last, content.data.toList = unused :: (init ++ [last]) ∧
        -- At most 7 bits are unused, and each of them is zero (X.690 §11.2.1).
        unused.toNat ≤ 7 ∧ ∀ i < unused.toNat, last.toNat.testBit i = false := by
  unfold validBits
  generalize content.data.toList = c
  rcases c with _ | ⟨unused, bytes⟩
  · simp [throw, throwThe, MonadExceptOf.throw]
  rcases List.eq_nil_or_concat bytes with rfl | ⟨init, last, rfl⟩
  · by_cases h0 : unused = 0
    · subst h0
      simp [pure, Except.pure]
    · have : unused.toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.mp h)
      simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or]
    have hr : (unused :: (init ++ [last]) = [0] ∨ ∃ u i l, unused :: (init ++ [last]) =
        u :: (i ++ [l]) ∧ u.toNat ≤ 7 ∧ ∀ j < u.toNat, l.toNat.testBit j = false) ↔
        unused.toNat ≤ 7 ∧ last.toNat % 2 ^ unused.toNat = 0 := by
      constructor
      · rintro (h | ⟨u, i, l, h, h7, hb⟩)
        · simp at h
        · simp only [List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨-, hl⟩ := List.append_inj' h rfl
          simp only [List.cons.injEq, and_true] at hl
          subst hl
          exact ⟨h7, (mod_two_pow_eq_zero_iff _ _).mpr hb⟩
      · rintro ⟨h7, hb⟩
        exact .inr ⟨unused, init, last, rfl, h7, (mod_two_pow_eq_zero_iff _ _).mp hb⟩
    rw [hr]
    by_cases h7 : 7 < unused.toNat
    · simp [h7, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      omega
    · by_cases hm : last.toNat % 2 ^ unused.toNat = 0
      · simp [h7, hm, pure, Except.pure]
        omega
      · simp [h7, hm, throw, throwThe, MonadExceptOf.throw]

/-! ## BMPString and UniversalString -/

/-- One step of the code-unit reader: the octets of the current unit, their value, the verdict. -/
private def step (width : Nat) (state : Nat × Nat × Bool) (byte : UInt8) : Nat × Nat × Bool :=
  let n := state.2.1 * 256 + byte.toNat
  if state.1 + 1 = width then (0, 0, state.2.2 && unicodeScalar n)
  else (state.1 + 1, n, state.2.2)

/-- The verdict at the end: no partial code unit, and every code unit a scalar. -/
private def finish (state : Nat × Nat × Bool) : Bool := state.1 == 0 && state.2.2

/-- The code-unit reader is the fold of one step. -/
private theorem fixedString_eq (width : Nat) (bytes : List UInt8) :
    fixedString width bytes = finish (bytes.foldl (step width) (0, 0, true)) := rfl

/-- Octets that do not complete a code unit are counted and read big-endian. -/
private theorem foldl_step_partial {width : Nat} (bytes : List UInt8) (i acc : Nat) (ok : Bool)
    (h : i + bytes.length < width) :
    bytes.foldl (step width) (i, acc, ok) =
      (i + bytes.length, acc * 256 ^ bytes.length + ByteOrder.ofBE bytes, ok) := by
  induction bytes generalizing i acc with
  | nil => simp [ByteOrder.ofBE_eq_foldl]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have hne : ¬ i + 1 = width := by omega
    simp only [List.foldl_cons, step, hne, ite_false]
    rw [ih (i + 1) (acc * 256 + x.toNat) (by omega), ByteOrder.ofBE_cons]
    simp only [List.length_cons, Prod.mk.injEq, and_true]
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]

/-- A complete code unit resets the count and adds its scalar check to the verdict. -/
private theorem foldl_step_chunk {width : Nat} (chunk : List UInt8) (ok : Bool)
    (pos : 0 < width) (h : chunk.length = width) :
    chunk.foldl (step width) (0, 0, ok) = (0, 0, ok && unicodeScalar (ByteOrder.ofBE chunk)) := by
  rcases List.eq_nil_or_concat chunk with rfl | ⟨init, last, rfl⟩
  · simp at h
    omega
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at h ⊢
    rw [List.foldl_append, foldl_step_partial init 0 0 ok (by omega)]
    simp [step, h, ByteOrder.ofBE_eq_foldl, Nat.mul_comm]

/-- A Unicode scalar value is at most 10FFFF and is not a surrogate, D800 to DFFF. -/
private theorem unicodeScalar_iff (n : Nat) :
    unicodeScalar n = true ↔ n ≤ 0x10FFFF ∧ (n < 0xD800 ∨ 0xDFFF < n) := by
  simp only [unicodeScalar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- The fold accepts from a verdict `ok` exactly when `ok` holds and the octets write scalars.

Each scalar takes `width` octets, big-endian. -/
private theorem finish_foldl_iff {width : Nat} (pos : 0 < width) (bytes : List UInt8)
    (ok : Bool) :
    finish (bytes.foldl (step width) (0, 0, ok)) = true ↔ ok = true ∧ ∃ chars : List Nat,
      (∀ c ∈ chars, c < 256 ^ width ∧ c ≤ 0x10FFFF ∧ (c < 0xD800 ∨ 0xDFFF < c)) ∧
      bytes = chars.flatMap (fun x => (ByteOrder.toBE width x).toList) := by
  induction h : bytes.length using Nat.strongRecOn generalizing bytes ok with
  | _ n ih =>
    by_cases hw : width ≤ bytes.length
    · -- The first code unit is the first `width` octets.
      rw [← List.take_append_drop width bytes, List.foldl_append,
        foldl_step_chunk _ ok pos (by simp; omega),
        ih (bytes.drop width).length (by simp; omega) _ _ rfl]
      constructor
      · rintro ⟨hok, chars, hc, he⟩
        rw [Bool.and_eq_true, unicodeScalar_iff] at hok
        refine ⟨hok.1, ByteOrder.ofBE (bytes.take width) :: chars, ?_, ?_⟩
        · intro c hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · refine ⟨?_, hok.2⟩
            have := ByteOrder.ofBE_lt (bytes.take width)
            simpa [Nat.min_eq_left hw] using this
          · exact hc c hc'
        · have hl : (bytes.take width).length = width := by simp; omega
          rw [List.flatMap_cons, ← he]
          conv => lhs; rw [← ByteOrder.toList_toBE_ofBE (bytes.take width)]
          rw [hl]
      · rintro ⟨hok, chars, hc, he⟩
        rcases chars with _ | ⟨c, chars⟩
        · simp only [List.flatMap_nil, List.take_append_drop] at he
          rw [he] at hw
          simp at hw
          omega
        · rw [List.take_append_drop, List.flatMap_cons] at he
          have hc0 := hc c (by simp)
          have ht : bytes.take width = (ByteOrder.toBE width c).toList := by
            rw [he, List.take_left' (ByteOrder.length_toList_toBE width c)]
          have hd : bytes.drop width
              = chars.flatMap (fun x => (ByteOrder.toBE width x).toList) := by
            rw [he, List.drop_left' (ByteOrder.length_toList_toBE width c)]
          rw [Bool.and_eq_true, unicodeScalar_iff, ht, ByteOrder.ofBE_toBE_of_lt hc0.1]
          exact ⟨⟨hok, hc0.2⟩, chars, fun c' h' => hc c' (by simp [h']), hd⟩
    · -- Fewer than `width` octets pass only when there are none.
      rw [foldl_step_partial bytes 0 0 ok (by omega)]
      rcases bytes with _ | ⟨x, xs⟩
      · simp only [finish]
        simp
        intro _
        exact ⟨[], by simp, by simp⟩
      · have hz : (0 + (x :: xs).length == 0) = false := by simp
        simp only [finish, hz, Bool.false_and, Bool.false_eq_true, false_iff, not_and,
          not_exists]
        intro _ chars _ he
        rcases chars with _ | ⟨c, chars⟩
        · simp at he
        · have := congrArg List.length he
          simp at this
          simp at hw
          omega

/-- Code units of `width` octets pass exactly when they write a list of Unicode scalar values.

The reader takes a scalar value to be at most 10FFFF and outside the surrogates D800 to DFFF.

Each is written big-endian on `width` octets, so it is below `256 ^ width`.

A UniversalString has four octets per character and a BMPString two (X.690 §§8.23.7, 8.23.8). -/
theorem fixedString_eq_true_iff {width : Nat} (pos : 0 < width) {bytes : List UInt8} :
    fixedString width bytes = true ↔ ∃ chars : List Nat,
      (∀ c ∈ chars, c < 256 ^ width ∧ c ≤ 0x10FFFF ∧ (c < 0xD800 ∨ 0xDFFF < c)) ∧
      bytes = chars.flatMap (fun x => (ByteOrder.toBE width x).toList) := by
  rw [fixedString_eq, finish_foldl_iff pos]
  simp

/-! ## OBJECT IDENTIFIER -/

/-- One step of the subidentifier check: reject a leading 80, then note whether one ends here. -/
private def oidStep (atStart : Bool) (byte : UInt8) : Except Error Bool := do
  if atStart ∧ byte = 128 then throw .value
  return byte.toNat < 128

/-- The check of a content is the fold of one step from the start of a subidentifier. -/
private theorem oid_eq (value : Value) : oid value = (do
    if value.tag != 6 then throw (.tag (some 6) value.tag)
    if value.content.isEmpty then throw .value
    let atStart ← value.content.data.toList.foldlM oidStep true
    if atStart then return value.content else throw .value) := rfl

/-- Octets that end a subidentifier: bit 8 set on each but the last, clear on the last. -/
private def Tail (p : List UInt8) : Prop :=
  ∃ init last, p = init ++ [last] ∧ (∀ b ∈ init, 0x80 ≤ b.toNat) ∧ last.toNat < 0x80

/-- A subidentifier also has a first octet other than 80, so it is on the fewest octets. -/
private def Sub (p : List UInt8) : Prop := p.head? ≠ some 0x80 ∧ Tail p

/-- The octets that end a subidentifier are never empty. -/
private theorem tail_ne_nil {p : List UInt8} (h : Tail p) : p ≠ [] := by
  obtain ⟨init, last, rfl, -, -⟩ := h
  simp

/-- An octet that ends a subidentifier has bit 8 clear, and any other has it set. -/
private theorem tail_cons_iff (x : UInt8) (r : List UInt8) :
    Tail (x :: r) ↔ (r = [] ∧ x.toNat < 0x80) ∨ (0x80 ≤ x.toNat ∧ Tail r) := by
  constructor
  · rintro ⟨init, last, h, hi, hl⟩
    rcases init with _ | ⟨y, init⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨rfl, hl⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨hi _ (by simp), init, last, rfl, fun b hb => hi b (by simp [hb]), hl⟩
  · rintro (⟨rfl, hx⟩ | ⟨hx, init, last, rfl, hi, hl⟩)
    · exact ⟨[], x, rfl, by simp, hx⟩
    · refine ⟨x :: init, last, rfl, ?_, hl⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hx
      · exact hi b hb

/-- A split whose first piece is nonempty starts that piece with the first octet. -/
private theorem cons_eq_append_iff {Q : List UInt8 → Prop} (hQ : ∀ t, Q t → t ≠ [])
    (R : List (List UInt8) → Prop) (x : UInt8) (xs : List UInt8) :
    (∃ (t : List UInt8) (parts : List (List UInt8)),
        x :: xs = t ++ parts.flatten ∧ Q t ∧ R parts) ↔
      ∃ (r : List UInt8) (parts : List (List UInt8)),
        xs = r ++ parts.flatten ∧ Q (x :: r) ∧ R parts := by
  constructor
  · rintro ⟨t, parts, h, hq, hr⟩
    rcases t with _ | ⟨y, r⟩
    · exact absurd rfl (hQ _ hq)
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, parts, rfl, hq, hr⟩
  · rintro ⟨r, parts, rfl, hq, hr⟩
    exact ⟨x :: r, parts, rfl, hq, hr⟩

/-- Nonempty octets split into subidentifiers exactly when a first one comes before the rest. -/
private theorem cons_eq_flatten_iff (x : UInt8) (xs : List UInt8) :
    (∃ parts : List (List UInt8), x :: xs = parts.flatten ∧ ∀ q ∈ parts, Sub q) ↔
      ∃ (t : List UInt8) (parts : List (List UInt8)),
        x :: xs = t ++ parts.flatten ∧ Sub t ∧ ∀ q ∈ parts, Sub q := by
  constructor
  · rintro ⟨_ | ⟨t, parts⟩, h, hp⟩
    · simp at h
    · exact ⟨t, parts, h, hp t (by simp), fun q hq => hp q (by simp [hq])⟩
  · rintro ⟨t, parts, h, ht, hp⟩
    refine ⟨t :: parts, h, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ht
    · exact hp q hq

/-- From the start of a subidentifier the fold ends at a start exactly on whole subidentifiers.

From inside one, it ends at a start exactly when the octets end that one first. -/
private theorem foldlM_oidStep (c : List UInt8) :
    (c.foldlM oidStep true = .ok true ↔
      ∃ parts : List (List UInt8), c = parts.flatten ∧ ∀ q ∈ parts, Sub q) ∧
    (c.foldlM oidStep false = .ok true ↔
      ∃ (t : List UInt8) (parts : List (List UInt8)),
        c = t ++ parts.flatten ∧ Tail t ∧ ∀ q ∈ parts, Sub q) := by
  induction c with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp only [List.foldlM_nil, pure, Except.pure, true_iff]
      exact ⟨[], rfl, by simp⟩
    · simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Bool.false_eq_true,
        false_iff, not_exists, not_and]
      intro t parts h ht
      have := tail_ne_nil ht
      simp_all
  | cons x xs ih =>
    have hS : ∀ t, Sub t → t ≠ [] := fun t h => tail_ne_nil h.2
    rw [cons_eq_flatten_iff, cons_eq_append_iff hS, cons_eq_append_iff (fun t h => tail_ne_nil h)]
    have hsub : ∀ r, Sub (x :: r) ↔ x ≠ 0x80 ∧ Tail (x :: r) := fun r => by simp [Sub]
    simp only [hsub, tail_cons_iff]
    have hnil : ∀ P : List (List UInt8) → Prop,
        (∃ parts : List (List UInt8), xs = parts.flatten ∧ P parts) ↔
          ∃ (r : List UInt8) (parts : List (List UInt8)),
            xs = r ++ parts.flatten ∧ r = [] ∧ P parts := by
      intro P
      constructor
      · rintro ⟨parts, h, hp⟩
        exact ⟨[], parts, h, rfl, hp⟩
      · rintro ⟨r, parts, h, rfl, hp⟩
        exact ⟨parts, h, hp⟩
    by_cases h128 : x = 0x80
    · subst h128
      simp [List.foldlM_cons, oidStep, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind, pure, Except.pure, ih.2]
    · by_cases hx : x.toNat < 0x80
      · have hx' : ¬ 0x80 ≤ x.toNat := by omega
        simp only [List.foldlM_cons, oidStep, h128, hx, hx', and_false, ite_false, pure,
          Except.pure, bind, Except.bind, decide_true, ih.1, false_and, or_false, true_and,
          ne_eq, not_false_eq_true, and_true]
        exact ⟨hnil _, hnil _⟩
      · have hx' : 0x80 ≤ x.toNat := by omega
        simp only [List.foldlM_cons, oidStep, h128, hx, hx', and_false, ite_false, pure,
          Except.pure, bind, Except.bind, decide_false, ih.2, false_or, true_and,
          ne_eq, not_false_eq_true]

/-- An OBJECT IDENTIFIER reads as `bytes` exactly when its tag is 6 and `bytes` is its content. -/
theorem oid_ok_iff {value : Value} {bytes : ByteArray} :
    -- The OBJECT IDENTIFIER reads as `bytes` exactly when the facts below hold.
    oid value = .ok bytes ↔
      -- The tag is 6.
      value.tag = 6 ∧
      -- The result is the content.
      bytes = value.content ∧
      -- The content must be one or more subidentifiers (X.690 §8.19.2).
      ∃ parts : List (List UInt8), parts ≠ [] ∧ value.content.data.toList = parts.flatten ∧
        -- Each one has this form, and any first one names a valid pair of arcs (X.690 §8.19.4).
        ∀ p ∈ parts,
          -- The first octet of a subidentifier is not 0x80, so that it takes the fewest octets.
          p.head? ≠ some 0x80 ∧
          -- The subidentifier is some octets `init`, then a last octet `last`.
          ∃ init last, p = init ++ [last] ∧
          -- Bit 8 is set on each octet of `init`.
          (∀ b ∈ init, 0x80 ≤ b.toNat) ∧
          -- Bit 8 is clear on `last`.
          last.toNat < 0x80 := by
  rw [oid_eq]
  change _ ↔ _ ∧ _ ∧ ∃ parts : List (List UInt8), parts ≠ [] ∧
    value.content.data.toList = parts.flatten ∧ ∀ p ∈ parts, Sub p
  have hempty : value.content.isEmpty = true ↔ value.content.data.toList = [] := by
    have hsize : value.content.size = value.content.data.toList.length := by
      rw [Array.length_toList]
      rfl
    simp only [ByteArray.isEmpty, hsize, beq_iff_eq, List.length_eq_zero_iff]
  by_cases ht : value.tag = 6
  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and]
    revert hempty
    generalize value.content.data.toList = c
    intro hempty
    rcases c with _ | ⟨x, xs⟩
    · simp only [hempty, ite_true, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
        reduceCtorEq, false_iff, not_and, not_exists]
      intro _ parts hne h hp
      rcases parts with _ | ⟨p, parts⟩
      · exact hne rfl
      · have := tail_ne_nil (hp p (by simp)).2
        simp_all
    · have hne : ¬ value.content.isEmpty = true := by simp [hempty]
      have key := (foldlM_oidStep (x :: xs)).1
      cases h : (x :: xs).foldlM oidStep true with
      | error e =>
        simp only [hne, ↓reduceIte, bind, Except.bind, reduceCtorEq, false_iff, not_and,
          not_exists]
        intro _ parts _ hc hp
        rw [key.mpr ⟨parts, hc, hp⟩] at h
        cases h
      | ok a =>
        cases a
        · simp only [hne, ↓reduceIte, bind, Except.bind, Bool.false_eq_true, throw, throwThe,
            MonadExceptOf.throw, reduceCtorEq, false_iff, not_and, not_exists]
          intro _ parts _ hc hp
          rw [key.mpr ⟨parts, hc, hp⟩] at h
          cases h
        · obtain ⟨parts, hc, hp⟩ := key.mp h
          simp only [hne, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
            Bool.false_eq_true]
          constructor
          · rintro rfl
            refine ⟨rfl, parts, ?_, hc, hp⟩
            rintro rfl
            simp at hc
          · rintro ⟨rfl, -⟩
            rfl
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-! ## The certificate subset -/

/-- A value of a tag other than 48 and 49 is validated by the primitive check. -/
private theorem validate_eq_validatePrimitive {value : Value}
    (h : value.tag ≠ 48 ∧ value.tag ≠ 49) :
    validate value = validatePrimitive value := by
  rw [validate, ite_eq_right (fun h' => h'.elim h.1 h.2)]

/-- A value of tag 1 passes the primitive check exactly when its content is 00 or FF. -/
private theorem validatePrimitive_boolean_ok_iff {value : Value} (tag : value.tag = 1) :
    validatePrimitive value = .ok () ↔
      value.content.data.toList = [0x00] ∨ value.content.data.toList = [0xFF] := by
  have hb : (∃ b, boolean value = .ok b) ↔
      value.content.data.toList = [0x00] ∨ value.content.data.toList = [0xFF] := by
    simp only [boolean_ok_iff, tag, true_and]
    constructor
    · rintro ⟨b, h⟩
      cases b <;> simp_all
    · rintro (h | h)
      · exact ⟨false, by simp [h]⟩
      · exact ⟨true, by simp [h]⟩
  rw [← hb, validatePrimitive, tag]
  cases boolean value <;> simp [bind, Except.bind, pure, Except.pure]

/-- A value of tag 3 passes the primitive check exactly when its contents do. -/
private theorem validatePrimitive_bitString {value : Value} (tag : value.tag = 3) :
    validatePrimitive value = validBits value.content := by
  rw [validatePrimitive, tag]
  rfl

/-- A value of tag 30 passes the primitive check exactly when it writes scalar values.

Each takes two octets. -/
private theorem validatePrimitive_bmpString_ok_iff {value : Value} (tag : value.tag = 30) :
    validatePrimitive value = .ok () ↔ ∃ chars : List Nat,
      (∀ c ∈ chars, c < 256 ^ 2 ∧ c ≤ 0x10FFFF ∧ (c < 0xD800 ∨ 0xDFFF < c)) ∧
      value.content.data.toList = chars.flatMap (fun x => (ByteOrder.toBE 2 x).toList) := by
  rw [← fixedString_eq_true_iff (by decide), validatePrimitive, tag]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A value of tag 28 passes the primitive check exactly when it writes scalar values.

Each takes four octets. -/
private theorem validatePrimitive_universalString_ok_iff {value : Value} (tag : value.tag = 28) :
    validatePrimitive value = .ok () ↔ ∃ chars : List Nat,
      (∀ c ∈ chars, c < 256 ^ 4 ∧ c ≤ 0x10FFFF ∧ (c < 0xD800 ∨ 0xDFFF < c)) ∧
      value.content.data.toList = chars.flatMap (fun x => (ByteOrder.toBE 4 x).toList) := by
  rw [← fixedString_eq_true_iff (by decide), validatePrimitive, tag]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A value of tag 1 passes validation exactly when its content is the octet 00 or the octet FF. -/
theorem validate_boolean_ok_iff {value : Value} (tag : value.tag = 1) :
    validate value = .ok () ↔
      value.content.data.toList = [0x00] ∨ value.content.data.toList = [0xFF] := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_boolean_ok_iff tag

/-- A value of tag 3 passes validation exactly when its contents are those of a BIT STRING. -/
theorem validate_bitString {value : Value} (tag : value.tag = 3) :
    validate value = validBits value.content := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_bitString tag

/-- A BMPString passes validation exactly when it writes Unicode scalar values, two octets each. -/
theorem validate_bmpString_ok_iff {value : Value} (tag : value.tag = 30) :
    validate value = .ok () ↔ ∃ chars : List Nat,
      (∀ c ∈ chars, c < 256 ^ 2 ∧ c ≤ 0x10FFFF ∧ (c < 0xD800 ∨ 0xDFFF < c)) ∧
      value.content.data.toList = chars.flatMap (fun x => (ByteOrder.toBE 2 x).toList) := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_bmpString_ok_iff tag

/-- A UniversalString passes validation exactly when it writes scalar values, four octets each. -/
theorem validate_universalString_ok_iff {value : Value} (tag : value.tag = 28) :
    validate value = .ok () ↔ ∃ chars : List Nat,
      (∀ c ∈ chars, c < 256 ^ 4 ∧ c ≤ 0x10FFFF ∧ (c < 0xD800 ∨ 0xDFFF < c)) ∧
      value.content.data.toList = chars.flatMap (fun x => (ByteOrder.toBE 4 x).toList) := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_universalString_ok_iff tag

/-- A value of tag 6 passes the primitive check exactly when it is subidentifiers.

Each has bit 8 set on all its octets but the last, and a first octet other than 80. -/
private theorem validatePrimitive_oid_ok_iff {value : Value} (tag : value.tag = 6) :
    validatePrimitive value = .ok () ↔
      ∃ parts : List (List UInt8), parts ≠ [] ∧ value.content.data.toList = parts.flatten ∧
        ∀ p ∈ parts, p.head? ≠ some 0x80 ∧ ∃ init last, p = init ++ [last] ∧
          (∀ b ∈ init, 0x80 ≤ b.toNat) ∧ last.toNat < 0x80 := by
  have ho : (∃ b, oid value = .ok b) ↔ ∃ parts : List (List UInt8), parts ≠ [] ∧
      value.content.data.toList = parts.flatten ∧ ∀ p ∈ parts, p.head? ≠ some 0x80 ∧
        ∃ init last, p = init ++ [last] ∧ (∀ b ∈ init, 0x80 ≤ b.toNat) ∧
          last.toNat < 0x80 := by
    simp only [oid_ok_iff, tag, true_and, exists_eq_left]
  rw [← ho, validatePrimitive, tag]
  cases oid value <;> simp [bind, Except.bind, pure, Except.pure]

/-- A value of tag 5 passes the primitive check exactly when its content is empty.

That is the NULL of X.690 §8.8.2. -/
private theorem validatePrimitive_null_ok_iff {value : Value} (tag : value.tag = 5) :
    validatePrimitive value = .ok () ↔ value.content.data.toList = [] := by
  have hsize : value.content.size = value.content.data.toList.length := by
    rw [Array.length_toList]
    rfl
  rw [validatePrimitive, tag]
  simp only [ByteArray.isEmpty, hsize, beq_iff_eq, List.length_eq_zero_iff]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A value of tag 12 passes the primitive check exactly when it is UTF-8 characters.

That is the UTF8String of X.690 §8.23.10. -/
private theorem validatePrimitive_utf8String_ok_iff {value : Value} (tag : value.tag = 12) :
    validatePrimitive value = .ok () ↔
      ∃ chars : List Char, value.content = chars.utf8Encode := by
  have hv : (String.fromUTF8? value.content).isSome = true ↔
      ∃ chars : List Char, value.content = chars.utf8Encode := by
    by_cases h : value.content.IsValidUTF8
    · simp only [String.fromUTF8?, h, dite_true, Option.isSome_some, true_iff]
      obtain ⟨chars, hc⟩ := h
      exact ⟨chars, hc⟩
    · simp only [String.fromUTF8?, h, dite_false, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      exact fun chars hc => h ⟨chars, hc⟩
  rw [← hv, validatePrimitive, tag]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- The marks of PrintableString besides the letters and digits (X.680 §41.4). -/
private def printableMarks : List Char :=
  [' ', '\'', '(', ')', '+', ',', '-', '.', '/', ':', '=', '?']

/-- An octet is a PrintableString character: a Latin letter, a digit, or one of 12 marks. -/
private theorem printable_iff (b : UInt8) :
    ((48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
      (97 ≤ b.toNat && b.toNat ≤ 122) ||
      ([32, 39, 40, 41, 43, 44, 45, 46, 47, 58, 61, 63] : List UInt8).contains b) = true ↔
      (Char.ofNat b.toNat).isAlphanum ∨ Char.ofNat b.toNat ∈ printableMarks := by
  have key : ∀ n < 256,
      ((48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
        ([32, 39, 40, 41, 43, 44, 45, 46, 47, 58, 61, 63] : List UInt8).contains
          (UInt8.ofNat n)) = true ↔
        (Char.ofNat n).isAlphanum ∨ Char.ofNat n ∈ printableMarks := by
    decide +kernel
  have := key b.toNat b.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-- A value of tag 19 passes the primitive check exactly when it is PrintableString.

Each octet is then a Latin letter, a digit, a space or one of `'()+,-./:=?` (X.680 §41.4). -/
private theorem validatePrimitive_printableString_ok_iff {value : Value}
    (tag : value.tag = 19) :
    validatePrimitive value = .ok () ↔ ∀ b ∈ value.content.data.toList,
      (Char.ofNat b.toNat).isAlphanum ∨
        Char.ofNat b.toNat ∈ [' ', '\'', '(', ')', '+', ',', '-', '.', '/', ':', '=', '?'] := by
  simp only [show [' ', '\'', '(', ')', '+', ',', '-', '.', '/', ':', '=', '?'] = printableMarks
    from rfl, ← printable_iff]
  rw [← List.all_eq_true, validatePrimitive, tag]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A value of tag 2 passes the primitive check exactly when it is a DER INTEGER.

Its content has one octet or more (X.690 §8.3.1).

With two octets or more, its first nine bits are neither all zero nor all one (X.690 §8.3.2). -/
private theorem validatePrimitive_integer_ok_iff {value : Value} (tag : value.tag = 2) :
    validatePrimitive value = .ok () ↔ value.content.data.toList ≠ [] ∧
      ∀ first next rest, value.content.data.toList = first :: next :: rest →
        ¬(first = 0x00 ∧ next.toNat < 0x80) ∧ ¬(first = 0xFF ∧ 0x80 ≤ next.toNat) := by
  have step : validatePrimitive value = (do let _ ← integer value; pure ()) := by
    rw [validatePrimitive, tag]
    rfl
  rw [step, integer]
  simp only [tag, bne_self_eq_false, Bool.false_eq_true, ite_false]
  generalize value.content.data.toList = c
  rcases c with _ | ⟨first, _ | ⟨next, rest⟩⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [pure, Except.pure, bind, Except.bind]
  · by_cases hr : (first = 0 ∧ next.toNat < 128) ∨ (first = 255 ∧ 128 ≤ next.toNat)
    · simp only [hr, ite_true, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.cons.injEq, true_and]
      refine ⟨False.elim, fun h => ?_⟩
      obtain ⟨zero, one⟩ := h first next rest ⟨rfl, rfl, rfl⟩
      rcases hr with h | h
      · exact zero h
      · exact one h
    · simp only [hr, ite_false, pure, Except.pure, bind, Except.bind]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.cons.injEq, true_and]
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      rintro f n r ⟨rfl, rfl, rfl⟩
      exact ⟨fun h => hr (.inl h), fun h => hr (.inr h)⟩

/-- A value of tag 4 passes the primitive check whatever its content. -/
private theorem validatePrimitive_octetString {value : Value} (tag : value.tag = 4) :
    validatePrimitive value = .ok () := by
  rw [validatePrimitive, tag]
  rfl

/-- A value of tag 22 passes the primitive check exactly when each octet is below 128.

Those are the 128 characters of IA5, one octet each. -/
private theorem validatePrimitive_ia5String_ok_iff {value : Value} (tag : value.tag = 22) :
    validatePrimitive value = .ok () ↔ ∀ b ∈ value.content.data.toList, b.toNat < 0x80 := by
  have hall : (value.content.data.toList.all fun b => decide (b.toNat < 128)) = true ↔
      ∀ b ∈ value.content.data.toList, b.toNat < 0x80 := by
    simp only [List.all_eq_true, decide_eq_true_eq]
  rw [← hall, validatePrimitive, tag]
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A value of any tag outside the certificate subset fails the primitive check by its tag.

The subset is BOOLEAN, INTEGER, BIT STRING, OCTET STRING, NULL and OBJECT IDENTIFIER.

It also holds the UTF8String, PrintableString, IA5String, UniversalString and BMPString.

The constructed SEQUENCE and SET have identifier octets 48 and 49. -/
private theorem validatePrimitive_eq_error_tag {value : Value}
    (tag : value.tag.toNat ∉ [1, 2, 3, 4, 5, 6, 12, 19, 22, 28, 30, 48, 49]) :
    validatePrimitive value = .error (.tag none value.tag) := by
  rw [validatePrimitive]
  split <;> simp_all <;> rfl

/-- A value of tag 6 passes validation exactly when its content is one or more subidentifiers.

Each has bit 8 set on all its octets but the last, and a first octet other than 80. -/
theorem validate_oid_ok_iff {value : Value} (tag : value.tag = 6) :
    validate value = .ok () ↔
      ∃ parts : List (List UInt8), parts ≠ [] ∧ value.content.data.toList = parts.flatten ∧
        ∀ p ∈ parts, p.head? ≠ some 0x80 ∧ ∃ init last, p = init ++ [last] ∧
          (∀ b ∈ init, 0x80 ≤ b.toNat) ∧ last.toNat < 0x80 := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_oid_ok_iff tag

/-- A NULL passes validation exactly when its content is empty (X.690 §8.8.2). -/
theorem validate_null_ok_iff {value : Value} (tag : value.tag = 5) :
    validate value = .ok () ↔ value.content.data.toList = [] := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_null_ok_iff tag

/-- A UTF8String passes validation exactly when it is the UTF-8 encoding of some characters. -/
theorem validate_utf8String_ok_iff {value : Value} (tag : value.tag = 12) :
    validate value = .ok () ↔ ∃ chars : List Char, value.content = chars.utf8Encode := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_utf8String_ok_iff tag

/-- A PrintableString passes validation exactly when each octet is one of its characters.

Those are the Latin letters, the digits, the space and `'()+,-./:=?` (X.680 §41.4). -/
theorem validate_printableString_ok_iff {value : Value} (tag : value.tag = 19) :
    validate value = .ok () ↔ ∀ b ∈ value.content.data.toList,
      (Char.ofNat b.toNat).isAlphanum ∨
        Char.ofNat b.toNat ∈ [' ', '\'', '(', ')', '+', ',', '-', '.', '/', ':', '=', '?'] := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_printableString_ok_iff tag

/-- An INTEGER passes validation exactly when its content is the fewest octets of its value.

Its content has one octet or more (X.690 §8.3.1).

With two octets or more, its first nine bits are neither all zero nor all one (X.690 §8.3.2). -/
theorem validate_integer_ok_iff {value : Value} (tag : value.tag = 2) :
    validate value = .ok () ↔ value.content.data.toList ≠ [] ∧
      ∀ first next rest, value.content.data.toList = first :: next :: rest →
        ¬(first = 0x00 ∧ next.toNat < 0x80) ∧ ¬(first = 0xFF ∧ 0x80 ≤ next.toNat) := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_integer_ok_iff tag

/-- An OCTET STRING passes validation whatever its content (X.690 §8.7.2). -/
theorem validate_octetString {value : Value} (tag : value.tag = 4) : validate value = .ok () := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_octetString tag

/-- An IA5String passes validation exactly when each octet is below 128.

Those are the 128 characters of IA5, one octet each (X.680 §41.1, Table 8). -/
theorem validate_ia5String_ok_iff {value : Value} (tag : value.tag = 22) :
    validate value = .ok () ↔ ∀ b ∈ value.content.data.toList, b.toNat < 0x80 := by
  rw [validate_eq_validatePrimitive (by simp [tag])]
  exact validatePrimitive_ia5String_ok_iff tag

/-- A value of a tag outside the certificate subset fails validation with a tag error.

The error names that tag, and no expected one. -/
theorem validate_eq_error_tag {value : Value}
    (tag : value.tag.toNat ∉ [1, 2, 3, 4, 5, 6, 12, 19, 22, 28, 30, 48, 49]) :
    validate value = .error (.tag none value.tag) := by
  rw [validate_eq_validatePrimitive ⟨fun h => tag (by simp [h]), fun h => tag (by simp [h])⟩]
  exact validatePrimitive_eq_error_tag tag

/-! ## SEQUENCE and SET OF -/

/-- The size of a byte array is the length of its octet list. -/
theorem size_eq_length (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]
  rfl

/-- A value that the reader returns has an encoding longer than its content, by its header. -/
theorem size_lt_of_read_ok {input rest : ByteArray} {v : Value}
    (h : read input = .ok (v, rest)) :
    v.content.size < v.encoded.size ∧ v.encoded.size + rest.size = input.size := by
  obtain ⟨-, -, hin, hv⟩ := read_ok_iff.mp h
  refine ⟨?_, by rw [size_eq_length, size_eq_length, size_eq_length, hin, List.length_append]⟩
  rw [size_eq_length, size_eq_length]
  rcases hv with ⟨-, hv⟩ | ⟨k, -, -, -, -, hv⟩ <;> rw [hv] <;> simp <;> omega

/-- An empty byte array has no octets. -/
theorem data_toList_eq_nil_of_isEmpty {b : ByteArray} (h : b.isEmpty = true) :
    b.data.toList = [] := by
  have : b.size = 0 := by simpa [ByteArray.isEmpty] using h
  rw [size_eq_length] at this
  exact List.eq_nil_of_length_eq_zero this

/-- An input whose first value has under 128 content octets starts with that value.

It is the tag, one length octet, the content, then the rest. -/
theorem data_toList_eq_of_read_ok {input rest : ByteArray} {v : Value} {content : List UInt8}
    (h : read input = .ok (v, rest)) (hc : v.content.data.toList = content)
    (small : content.length < 128) :
    input.data.toList = v.tag :: UInt8.ofNat content.length :: (content ++ rest.data.toList) := by
  obtain ⟨-, -, hin, hv⟩ := read_ok_iff.mp h
  have hs : v.content.size = content.length := by rw [size_eq_length, hc]
  rcases hv with ⟨-, he⟩ | ⟨k, -, -, -, big, -⟩
  · rw [hin, he, hs, hc]
    rfl
  · omega

/-- A tag, a length octet under 128 and a content of that length read as one value. -/
theorem read_eq_ok_of_length_lt {tag : UInt8} {content rest : List UInt8}
    (low : tag.toNat % 32 ≠ 31) (nonzero : tag ≠ 0) (small : content.length < 128) :
    read ⟨(tag :: UInt8.ofNat content.length :: (content ++ rest)).toArray⟩ =
      .ok (⟨tag, ⟨content.toArray⟩, ⟨(tag :: UInt8.ofNat content.length :: content).toArray⟩⟩,
        ⟨rest.toArray⟩) :=
  read_ok_iff.mpr ⟨low, nonzero, by simp,
    .inl ⟨show content.toArray.size < 128 by simpa using small, by simp [ByteArray.size]⟩⟩

/-- A read of siblings that returns a value has read that value first. -/
theorem exists_of_children_eq_ok_cons {input : ByteArray} {v : Value} {vs : List Value}
    (h : children input = .ok (v :: vs)) :
    ∃ rest, read input = .ok (v, rest) ∧ children rest = .ok vs := by
  rw [children_eq] at h
  by_cases he : input.isEmpty = true
  · simp [he, pure, Except.pure] at h
  · cases hr : read input with
    | error e => simp [he, hr, bind, Except.bind] at h
    | ok p =>
      obtain ⟨w, rest⟩ := p
      cases hg : children rest with
      | error e => simp [he, hr, hg, bind, Except.bind] at h
      | ok ws =>
        simp [he, hr, hg, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rest, rfl, hg⟩

/-- A read of siblings that returns no value has read an empty input. -/
theorem isEmpty_of_children_eq_ok_nil {input : ByteArray} (h : children input = .ok []) :
    input.isEmpty = true := by
  rw [children_eq] at h
  by_cases he : input.isEmpty = true
  · exact he
  · cases hr : read input with
    | error e => simp [he, hr, bind, Except.bind] at h
    | ok p =>
      cases hg : children p.2 with
      | error e => simp [he, hr, hg, bind, Except.bind] at h
      | ok ws => simp [he, hr, hg, bind, Except.bind, pure, Except.pure] at h

/-- A value read first, then siblings read from the rest, are the siblings of the input. -/
theorem children_eq_ok_cons_of_read {input rest : ByteArray} {v : Value} {vs : List Value}
    (h : read input = .ok (v, rest)) (hg : children rest = .ok vs) :
    children input = .ok (v :: vs) := by
  obtain ⟨hv, hs⟩ := size_lt_of_read_ok h
  have he : input.isEmpty = false := by
    simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq]
    omega
  simp [children_eq input, he, h, hg, bind, Except.bind, pure, Except.pure]

/-- An empty input has no siblings. -/
theorem children_empty : children ⟨#[]⟩ = .ok [] := by
  rfl

/-- Two siblings are read in turn, and nothing follows them. -/
theorem exists_read_of_children_eq_ok_pair {input : ByteArray} {a b : Value}
    (h : children input = .ok [a, b]) :
    ∃ rest last, read input = .ok (a, rest) ∧ read rest = .ok (b, last) ∧
      last.isEmpty = true := by
  obtain ⟨rest, ha, h⟩ := exists_of_children_eq_ok_cons h
  obtain ⟨last, hb, h⟩ := exists_of_children_eq_ok_cons h
  exact ⟨rest, last, ha, hb, isEmpty_of_children_eq_ok_nil h⟩

/-- Each value that a read of siblings returns has a header and is at most as long as the input. -/
theorem children_sizes {input : ByteArray} {vs : List Value} (h : children input = .ok vs) :
    ∀ v ∈ vs, v.content.size < v.encoded.size ∧ v.encoded.size ≤ input.size := by
  rw [children_eq_headers] at h
  cases hr : headers.go input input.size input.size 0 [] with
  | error e => simp [hr, Functor.map, Except.map] at h
  | ok hs =>
    simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    intro v hv
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
    obtain ⟨-, h2, h3, h4⟩ := (headers_go_within _ _ _ hr).1 g hg
    simp only [Header.value, ByteArray.size_extract]
    omega

/-- The octets of a nonempty range start with its first octet. -/
private theorem extract_toList_succ {input : ByteArray} {i j : Nat} (h : i < j)
    (hj : j ≤ input.size) :
    (input.extract i j).data.toList =
      input[i]?.getD 0 :: (input.extract (i + 1) j).data.toList := by
  have hi : i < input.data.toList.length := by
    rw [Array.length_toList]
    exact Nat.lt_of_lt_of_le h hj
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_eq_getElem_cons hi, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
  congr 1
  rw [getElem?_pos input i (Nat.lt_of_lt_of_le h hj)]
  simp [ByteArray.getElem_eq_getElem_data]

/-- An empty range has no octets. -/
private theorem extract_toList_nil {input : ByteArray} {i j : Nat} (h : j ≤ i) :
    (input.extract i j).data.toList = [] := by
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    show j - i = 0 by omega]

/-- The comparison loop decides the order of the two ranges, octet by octet. -/
private theorem encodingLe_go {input : ByteArray} {l : Nat} (hl : l ≤ input.size) :
    ∀ n i k, i + n ≤ input.size → encodingLe.go input l n i k =
      decide ((input.extract i (i + n)).data.toList ≤ (input.extract k l).data.toList) := by
  intro n
  induction n with
  | zero =>
    intro i k _
    simp [encodingLe.go, List.nil_le]
  | succ n ih =>
    intro i k hi
    simp only [encodingLe.go]
    rw [extract_toList_succ (by omega) hi]
    by_cases hk : l ≤ k
    · rw [ite_eq_left hk, extract_toList_nil hk]
      simp
    · rw [ite_eq_right hk, extract_toList_succ (by omega) hl, show i + (n + 1) = i + 1 + n by omega]
      by_cases h1 : input[i]?.getD 0 < input[k]?.getD 0
      · simp [h1, List.cons_le_cons_iff]
      · by_cases h2 : input[k]?.getD 0 < input[i]?.getD 0
        · have : input[i]?.getD 0 ≠ input[k]?.getD 0 := fun e => by
            rw [e] at h2; exact UInt8.lt_irrefl _ h2
          simp [h1, h2, this, List.cons_le_cons_iff]
        · have : input[i]?.getD 0 = input[k]?.getD 0 := by
            rw [UInt8.lt_iff_toNat_lt] at h1 h2
            exact UInt8.toNat_inj.mp (by omega)
          simp [this, ih (i + 1) (k + 1) (by omega), List.cons_le_cons_iff]

/-- The in-place comparison is the order of the octets of the two ranges. -/
private theorem encodingLe_eq {input : ByteArray} {i j k l : Nat} (hj : j ≤ input.size)
    (hl : l ≤ input.size) : encodingLe input i j k l =
      decide ((input.extract i j).data.toList ≤ (input.extract k l).data.toList) := by
  unfold encodingLe
  by_cases hij : i ≤ j
  · rw [encodingLe_go hl (j - i) i k (by omega), show i + (j - i) = j by omega]
  · rw [show j - i = 0 by omega, extract_toList_nil (by omega : j ≤ i)]
    simp [encodingLe.go, List.nil_le]

/-- The order check of siblings holds exactly when all their encodings come in order. -/
private theorem ascending_iff {input : ByteArray} : ∀ hs : List Header,
    (∀ h ∈ hs, h.contentEnd ≤ input.size) → (ascending input hs = true ↔
      (hs.map fun h => (input.extract h.encodingStart h.contentEnd).data.toList).Pairwise (· ≤ ·))
  | [], _ => by simp [ascending]
  | [a], _ => by simp [ascending]
  | a :: b :: rest, hb => by
    have ih := ascending_iff (b :: rest) (fun h hh => hb h (List.mem_cons_of_mem a hh))
    have e : ascending input (a :: b :: rest) =
        (encodingLe input a.encodingStart a.contentEnd b.encodingStart b.contentEnd &&
          ascending input (b :: rest)) := rfl
    rw [e]
    simp only [Bool.and_eq_true, ih,
      encodingLe_eq (hb a (by simp)) (hb b (by simp)), decide_eq_true_eq, List.map_cons,
      List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hab, ⟨hb', hp⟩⟩
      exact ⟨⟨hab, fun z hz => List.le_trans hab (hb' z hz)⟩, hb', hp⟩
    · rintro ⟨⟨hab, -⟩, hb', hp⟩
      exact ⟨hab, hb', hp⟩

/-- The siblings read from an input come in order exactly when their encodings do. -/
theorem ascending_eq_true_iff {input : ByteArray} {found : List Header}
    (read : headers input 0 input.size = .ok found) :
    ascending input found = true ↔
      ((found.map (·.value input)).map (·.encoded.data.toList)).Pairwise (· ≤ ·) := by
  simp only [headers, Nat.sub_zero] at read
  obtain ⟨w, -⟩ := headers_go_within _ _ _ read
  rw [List.map_map]
  exact ascending_iff found (fun g hg => (w g hg).2.2.2)

/-- Components that read have read their headers. -/
private theorem headers_of_components {input : ByteArray} {tag : UInt8} {start stop : Nat}
    {found : List Header} (h : components input tag start stop = .ok found) :
    headers input start stop = .ok found := by
  unfold components at h
  cases hr : headers input start stop with
  | error e => simp [hr, bind, Except.bind] at h
  | ok hs =>
    simp only [hr, bind, Except.bind] at h
    split at h
    · cases h
    · simpa [pure, Except.pure] using h

/-- The components in a range are those of the bytes of that range, shifted. -/
private theorem components_shift {input : ByteArray} {tag : UInt8} {start stop : Nat}
    (hs : stop ≤ input.size) (hst : start ≤ stop) :
    components input tag start stop =
      List.map (shift start) <$> components (input.extract start stop) tag 0 (stop - start) := by
  have hh : headers input start stop =
      List.map (shift start) <$> headers (input.extract start stop) 0 (stop - start) := by
    have := headers_go_shift (a := start) hs (stop - start) start [] (Nat.le_refl _)
    simpa [headers] using this
  have hE : (input.extract start stop).size = stop - start := by
    simp [ByteArray.size_extract]
    omega
  unfold components
  rw [hh]
  cases hr : headers (input.extract start stop) 0 (stop - start) with
  | error e => rfl
  | ok found =>
    have w := (headers_go_within _ _ _ hr).1
    have hasc : ascending input (found.map (shift start)) =
        ascending (input.extract start stop) found := by
      apply Bool.eq_iff_iff.mpr
      rw [ascending_iff _ (fun g hg => by
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          have := (w g' hg').2.2.2
          simp only [shift]
          omega),
        ascending_iff _ (fun g hg => by have := (w g hg).2.2.2; omega), List.map_map]
      apply iff_of_eq
      congr 1
      apply List.map_congr_left
      intro g hg
      have := (w g hg).2.2.2
      simp only [Function.comp, shift, ByteArray.extract_extract, Nat.add_comm start]
      rw [Nat.min_eq_left (by omega)]
    simp only [Functor.map, Except.map, bind, Except.bind, hasc]
    split <;> rfl

/-- A walk over headers of a buffer, with fuel above their span, validates each one's value. -/
private theorem walk_ok_iff : ∀ (fuel : Nat) (input : ByteArray) (hs : List Header),
    (∀ h ∈ hs, Within 0 input.size h) → span hs ≤ fuel →
      (validate.walk input fuel hs = .ok () ↔ ∀ h ∈ hs, validate (h.value input) = .ok ()) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
  intro input hs hw hspan
  rcases hs with _ | ⟨h, rest⟩
  · simp [validate.walk]
  obtain ⟨-, h1, h2, h3⟩ := hw h (by simp)
  have hrest : ∀ g ∈ rest, Within 0 input.size g := fun g hg => hw g (by simp [hg])
  rw [span_cons] at hspan
  rcases fuel with _ | fuel
  · omega
  rw [List.forall_mem_cons]
  by_cases ht : h.tag = 48 ∨ h.tag = 49
  · simp only [validate.walk, ite_eq_left ht]
    -- The value of the header is validated on its own contents.
    have hval : validate (h.value input) = (do
        let found ← components (input.extract h.contentStart h.contentEnd) h.tag 0
          (h.contentEnd - h.contentStart)
        validate.walk (input.extract h.contentStart h.contentEnd)
          (h.contentEnd - h.contentStart + 1) found) := by
      have hE :
          (input.extract h.contentStart h.contentEnd).size = h.contentEnd - h.contentStart := by
        simp [ByteArray.size_extract]
        omega
      rw [validate]
      simp [Header.value, ht, hE]
    rw [components_shift h3 h2, hval]
    cases hc : components (input.extract h.contentStart h.contentEnd) h.tag 0
        (h.contentEnd - h.contentStart) with
    | error e => simp [Functor.map, Except.map, bind, Except.bind]
    | ok found =>
      obtain ⟨w, sp⟩ := headers_go_within _ _ _ (headers_of_components hc)
      have hE :
          (input.extract h.contentStart h.contentEnd).size = h.contentEnd - h.contentStart := by
        simp [ByteArray.size_extract]
        omega
      simp only [Functor.map, Except.map, bind, Except.bind]
      have hspan' : span (found.map (shift h.contentStart) ++ rest) ≤ fuel := by
        have : span (found.map (shift h.contentStart)) = span found := by
          simp only [span, List.map_map]
          congr 1
          apply List.map_congr_left
          intro g _
          simp only [Function.comp, shift]
          omega
        rw [span_append, this]
        omega
      rw [ih fuel (by omega) input _ (by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
            obtain ⟨-, a2, a3, a4⟩ := w g' hg'
            exact ⟨by omega, by simp only [shift]; omega, by simp only [shift]; omega,
              by simp only [shift]; omega⟩
          · exact hrest g hg) hspan',
        ih (h.contentEnd - h.contentStart + 1) (by omega) _ _ (by
          intro g hg
          obtain ⟨-, a2, a3, a4⟩ := w g hg
          exact ⟨by omega, a2, a3, by omega⟩) (by omega)]
      simp only [List.mem_append, List.mem_map]
      constructor
      · intro hall
        refine ⟨fun g hg => ?_, fun g hg => hall g (.inr hg)⟩
        rw [← value_shift (stop := h.contentEnd) (by have := (w g hg).2.2.2; omega)]
        exact hall _ (.inl ⟨g, hg, rfl⟩)
      · rintro ⟨hf, hr⟩ g (⟨g', hg', rfl⟩ | hg)
        · rw [value_shift (stop := h.contentEnd) (by have := (w g' hg').2.2.2; omega)]
          exact hf g' hg'
        · exact hr g hg
  · simp only [validate.walk, ite_eq_right ht]
    have hval : validate (h.value input) = validatePrimitive (h.value input) :=
      validate_eq_validatePrimitive (by simpa [Header.value, not_or] using ht)
    rw [hval]
    cases hp : validatePrimitive (h.value input) with
    | error e => simp
    | ok u =>
      simp only [true_and]
      exact ih fuel (by omega) input rest hrest (by omega)

/-- A constructed value passes validation exactly when its content reads as values that pass.

A SET OF also needs the encodings of those values in ascending order. -/
private theorem validate_constructed_ok_iff {value : Value}
    (tag : value.tag.toNat = 48 ∨ value.tag.toNat = 49) :
    validate value = .ok () ↔ ∃ values, children value.content = .ok values ∧
      (value.tag = 49 → (values.map (·.encoded.data.toList)).Pairwise (· ≤ ·)) ∧
        ∀ v ∈ values, validate v = .ok () := by
  have ht : value.tag = 48 ∨ value.tag = 49 := by
    rcases tag with h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (UInt8.toNat_inj.mp h)
  rw [validate, ite_eq_left ht, children_eq_headers]
  unfold components
  simp only [headers, Nat.sub_zero]
  cases hr : headers.go value.content value.content.size value.content.size 0 [] with
  | error e => simp [Functor.map, Except.map, bind, Except.bind]
  | ok found =>
    obtain ⟨w, sp⟩ := headers_go_within _ _ _ hr
    have hwalk := walk_ok_iff (value.content.size + 1) value.content found w (by omega)
    have hasc' := ascending_eq_true_iff (input := value.content) (found := found)
      (by simpa [headers] using hr)
    simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      exists_eq_left', List.forall_mem_map]
    by_cases hc : value.tag = 49 ∧ ascending value.content found = false
    · rw [ite_eq_left hc]
      simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff, not_and]
      intro hpw
      have := hasc'.mpr (hpw hc.1)
      simp [hc.2] at this
    · rw [ite_eq_right hc]
      simp only
      rw [hwalk]
      constructor
      · intro h
        refine ⟨fun h49 => hasc'.mp ?_, h⟩
        cases hb : ascending value.content found
        · exact absurd ⟨h49, hb⟩ hc
        · rfl
      · exact fun h => h.2

/-- A SEQUENCE passes validation exactly when its content reads as values that each pass. -/
theorem validate_sequence_ok_iff {value : Value} (tag : value.tag = 48) :
    validate value = .ok () ↔ ∃ values, children value.content = .ok values ∧
      ∀ v ∈ values, validate v = .ok () := by
  rw [validate_constructed_ok_iff (.inl (by rw [tag]; rfl))]
  simp [tag]

/-- Every value in a read of siblings reads on its own. -/
private theorem exists_read_of_mem_children : ∀ (input : ByteArray) (vs : List Value),
    children input = .ok vs → ∀ v ∈ vs, ∃ a rest, read a = .ok (v, rest) := by
  intro input vs
  induction vs generalizing input with
  | nil => intro _ v hv; simp at hv
  | cons w ws ih =>
    intro h v hv
    obtain ⟨rest, hw, h⟩ := exists_of_children_eq_ok_cons h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨input, rest, hw⟩
    · exact ih rest h v hv

/-- Siblings are in ascending order exactly when they are once padded with zero octets.

So the order check of a SET OF is the order of X.690 §11.6. -/
theorem pairwise_le_iff_padded {input : ByteArray} {values : List Value}
    (h : children input = .ok values) (n : Nat) :
    (values.map (·.encoded.data.toList)).Pairwise (· ≤ ·) ↔
      (values.map fun v => v.encoded.data.toList ++
        List.replicate (n - v.encoded.size) 0).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map, List.pairwise_map]
  apply List.Pairwise.iff_of_mem
  intro v w hv hw
  -- Each sibling reads, so each pair compares alike with or without the padding.
  obtain ⟨a, rest, ha⟩ := exists_read_of_mem_children _ _ h v hv
  obtain ⟨b, rest', hb⟩ := exists_read_of_mem_children _ _ h w hw
  exact encoded_le_iff_padded ha hb n

/-- A SET OF passes validation exactly when its content reads as values that each pass.

Their encodings must also come in ascending order, compared octet by octet, a proper prefix first.

X.690 §11.6 pads the shorter encoding with zero octets instead, which never changes the order. -/
theorem validate_set_ok_iff {value : Value} (tag : value.tag = 49) :
    validate value = .ok () ↔ ∃ values, children value.content = .ok values ∧
      (values.map (·.encoded.data.toList)).Pairwise (· ≤ ·) ∧
        ∀ v ∈ values, validate v = .ok () := by
  rw [validate_constructed_ok_iff (.inr (by rw [tag]; rfl))]
  simp [tag]

/-! ## ECDSA signatures

Rule 1 of BIP 62 asks for strict DER, which its section [DER encoding][bip62der] spells out.

X.690 §8.3.2 forbids a leading `0x00` before a byte below `0x80`.

So a positive number gets a leading zero byte exactly when its first nonzero byte is `0x80` or more.

The decoder accepts a signature only when the encoder writes the same bytes back.

[bip62der]: https://github.com/bitcoin/bips/blob/24e96e870fffaa257b465ce1f0370c14aac588e8/bip-0062.mediawiki#der-encoding
-/

/-- On `i + 1` bytes, the first byte is `n / 256 ^ i` modulo 256, then `n` follows on `i` bytes. -/
private theorem toBE_succ_eq_cons (i n : Nat) :
    (ByteOrder.toBE (i + 1) n).toList
      = UInt8.ofNat (n / 256 ^ i) :: (ByteOrder.toBE i n).toList := by
  rw [Nat.add_comm, ByteOrder.toList_toBE_add]
  rfl

/-- A number below `2 ^ 256` with `i + 1` significant bytes has them as its fewest bytes. -/
private theorem minimal_toBE {n i : Nat} (hn : n < 2 ^ 256) (low : 256 ^ i ≤ n)
    (high : n < 256 ^ (i + 1)) :
    (ByteOrder.toBE (ByteOrder.byteLength (n % 256 ^ 32)) (n % 256 ^ 32)).toList
      = (ByteOrder.toBE (i + 1) n).toList := by
  have h256 : n < 256 ^ 32 := by simpa using hn
  rw [Nat.mod_eq_of_lt h256, ByteOrder.byteLength_eq_of_bounds low high]

/-- `128 * 256 ^ k` is `2 ^ (8 * (k + 1) - 1)`.

A nonnegative INTEGER of `k + 1` octets is below it. -/
private theorem signedBound_eq (k : Nat) : 128 * 256 ^ k = 2 ^ (8 * (k + 1) - 1) := by
  rw [show 8 * (k + 1) - 1 = 7 + 8 * k by omega, Nat.pow_add, Nat.pow_mul]

/-- The DER INTEGER of a number below `2 ^ 256`, as BIP 62 spells out strict DER.

Its content is the number on `k` big-endian bytes, for the `k` that meets two bounds.

The number is below `2 ^ (8 * k - 1)`, and, for `k` above 1, at least `2 ^ (8 * (k - 1) - 1)`.

These bounds pick the fewest bytes such that the first has its top bit clear. -/
theorem ecdsaInteger_eq {n k : Nat} (hn : n < 2 ^ 256) (high : n < 2 ^ (8 * k - 1))
    (low : k = 1 ∨ 2 ^ (8 * (k - 1) - 1) ≤ n) :
    ecdsaInteger n = [0x02, UInt8.ofNat k] ++ (ByteOrder.toBE k n).toList := by
  obtain _ | j := k
  · simp at high low; omega
  have hhigh : n < 128 * 256 ^ j := signedBound_eq j ▸ high
  have h256 : n < 256 ^ 32 := by simpa using hn
  -- With the two bounds, the first content byte is below `0x80`.
  by_cases hj : 256 ^ j ≤ n
  · have hj32 : j < 32 := (Nat.pow_lt_pow_iff_right (a := 256) (by decide)).mp (by omega)
    have hdiv : n / 256 ^ j < 128 :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
    have hdrop := minimal_toBE (i := j) hn hj (by rw [Nat.pow_succ]; omega)
    rw [toBE_succ_eq_cons j n] at hdrop ⊢
    have : ¬ (UInt8.ofNat (n / 256 ^ j)).toNat ≥ 128 := by
      rw [UInt8.toNat_ofNat_of_lt' (by rw [UInt8.size]; omega)]; omega
    simp only [ecdsaInteger, hdrop]
    rw [ite_eq_right this]
    simp
  -- It is `0x00` only before `0x80` or more.
  · obtain _ | i := j
    -- Zero is one content byte, `0x00`.
    · have hzero : n = 0 := by simp at hj; omega
      subst hzero
      decide
    · have hlow : 128 * 256 ^ i ≤ n := by
        rcases low with h | h
        · omega
        · rw [signedBound_eq]
          simpa using h
      have hdrop := minimal_toBE (n := n) (i := i) hn (by omega) (by omega)
      have hdiv : 128 ≤ n / 256 ^ i :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
      have hdiv256 : n / 256 ^ i < 256 :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
          (by rw [Nat.pow_succ] at hj; omega)
      rw [toBE_succ_eq_cons i n] at hdrop
      rw [toBE_succ_eq_cons (i + 1) n, Nat.div_eq_of_lt (by omega),
        toBE_succ_eq_cons i n]
      have : (UInt8.ofNat (n / 256 ^ i)).toNat ≥ 128 := by
        rw [UInt8.toNat_ofNat_of_lt' hdiv256]; omega
      simp only [ecdsaInteger, hdrop]
      rw [ite_eq_left this]
      simp

-- The bound for 33 bytes is `2 ^ 263`, above the default threshold for evaluating a power.
set_option exponentiation.threshold 263 in
/-- Every number below `2 ^ 256` has a byte count from 1 to 33 that meets the bounds above. -/
theorem exists_derByteCount {n : Nat} (hn : n < 2 ^ 256) :
    ∃ k, 1 ≤ k ∧ k ≤ 33 ∧ n < 2 ^ (8 * k - 1) ∧
      (k = 1 ∨ 2 ^ (8 * (k - 1) - 1) ≤ n) := by
  suffices h : ∀ k, 1 ≤ k → k ≤ 33 → n < 2 ^ (8 * k - 1) →
      ∃ k, 1 ≤ k ∧ k ≤ 33 ∧ n < 2 ^ (8 * k - 1) ∧
        (k = 1 ∨ 2 ^ (8 * (k - 1) - 1) ≤ n) from
    h 33 (by decide) (by decide) (Nat.lt_trans hn (by decide))
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h1 h33 high
    by_cases hk : k = 0
    · exact ⟨k + 1, h1, h33, high, .inl (by omega)⟩
    by_cases hlow : 2 ^ (8 * (k + 1 - 1) - 1) ≤ n
    · exact ⟨k + 1, h1, h33, high, .inr hlow⟩
    · exact ih (by omega) (by omega)
        (by rw [show 8 * k - 1 = 8 * (k + 1 - 1) - 1 by omega]; omega)

/-- The minimal DER INTEGER content of `n` (X.690 §8.3), for EthLib's range `0 < n < 2 ^ 256`. -/
def IsScalarContent (n : Nat) (bytes : List UInt8) : Prop :=
  0 < n ∧ n < 2 ^ 256 ∧ ByteOrder.ofBE bytes = n ∧
    -- `n` is below `2 ^ (8 * length - 1)`, so the first content bit is 0.
    --
    -- One octet fewer would not hold `n` with that bit clear.
    --
    -- The two length bounds follow from the rest, and keep every length octet visibly short.
    1 ≤ bytes.length ∧ bytes.length ≤ 33 ∧ n < 2 ^ (8 * bytes.length - 1) ∧
    (bytes.length = 1 ∨ 2 ^ (8 * (bytes.length - 1) - 1) ≤ n)

/-- The complete DER encoding of two positive 256-bit scalars (RFC 3279 §2.2.3). -/
def IsEcdsaSignature (r s : Nat) (signature : ByteArray) : Prop :=
  ∃ rb sb : List UInt8, IsScalarContent r rb ∧ IsScalarContent s sb ∧
    -- Each INTEGER adds a tag and a short length, four octets in all (X.690 §§8.1, 8.9.2).
    --
    -- The SEQUENCE length is at most 70 and each INTEGER length at most 33.
    --
    -- So all three lengths use the short form (X.690 §§8.1.3.4, 10.1).
    signature = ⟨([0x30, UInt8.ofNat (rb.length + sb.length + 4), 0x02, UInt8.ofNat rb.length]
      ++ rb ++ [0x02, UInt8.ofNat sb.length] ++ sb).toArray⟩

/-- The INTEGER encoder writes exactly the given minimal content after its tag and length. -/
private theorem ecdsaInteger_eq_of_isScalarContent {n : Nat} {bytes : List UInt8}
    (h : IsScalarContent n bytes) :
    ecdsaInteger n = [0x02, UInt8.ofNat bytes.length] ++ bytes := by
  obtain ⟨_, hn, rfl, _, _, high, low⟩ := h
  rw [ecdsaInteger_eq hn high low, ByteOrder.toList_toBE_ofBE]

/-- Every scalar in range has a minimal signed representation. -/
private theorem exists_isScalarContent {n : Nat} (pos : 0 < n) (hn : n < 2 ^ 256) :
    ∃ bytes, IsScalarContent n bytes := by
  obtain ⟨k, hk, hk33, high, low⟩ := exists_derByteCount hn
  have fits : n < 256 ^ k := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨(ByteOrder.toBE k n).toList, pos, hn, ByteOrder.ofBE_toBE_of_lt fits, ?_⟩
  simpa only [ByteOrder.length_toList_toBE] using And.intro hk ⟨hk33, high, low⟩

/-- The SEQUENCE encoder writes the two minimal contents with their tags and lengths. -/
private theorem encodeEcdsaSignature_eq_of_content {r s : Nat} {rb sb : List UInt8}
    (hr : IsScalarContent r rb) (hs : IsScalarContent s sb) :
    encodeEcdsaSignature r s = ⟨([0x30, UInt8.ofNat (rb.length + sb.length + 4),
      0x02, UInt8.ofNat rb.length] ++ rb ++ [0x02, UInt8.ofNat sb.length] ++ sb).toArray⟩ := by
  simp [encodeEcdsaSignature, ecdsaInteger_eq_of_isScalarContent hr,
    ecdsaInteger_eq_of_isScalarContent hs, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc]

/-- For positive scalars below `2 ^ 256`, the encoder gives the unique DER signature. -/
theorem isEcdsaSignature_iff {r s : Nat} {signature : ByteArray}
    (hr : 0 < r) (hr256 : r < 2 ^ 256) (hs : 0 < s) (hs256 : s < 2 ^ 256) :
    IsEcdsaSignature r s signature ↔ encodeEcdsaSignature r s = signature := by
  constructor
  · rintro ⟨rb, sb, hrc, hsc, rfl⟩
    exact encodeEcdsaSignature_eq_of_content hrc hsc
  · rintro rfl
    obtain ⟨rb, hrc⟩ := exists_isScalarContent hr hr256
    obtain ⟨sb, hsc⟩ := exists_isScalarContent hs hs256
    exact ⟨rb, sb, hrc, hsc, encodeEcdsaSignature_eq_of_content hrc hsc⟩

/-- Every number below `2 ^ 256` has its DER INTEGER on at most 33 content bytes. -/
private theorem exists_ecdsaInteger_eq {n : Nat} (hn : n < 2 ^ 256) :
    ∃ k, 1 ≤ k ∧ k ≤ 33 ∧ n < 256 ^ k ∧
      ecdsaInteger n = [0x02, UInt8.ofNat k] ++ (ByteOrder.toBE k n).toList := by
  obtain ⟨k, h1, h33, high, low⟩ := exists_derByteCount hn
  refine ⟨k, h1, h33, ?_, ecdsaInteger_eq hn high low⟩
  have : 2 ^ (8 * k - 1) ≤ 256 ^ k := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The scalar reader accepts exactly the encodings of r and s in [1, 2^256), BIP 62.

It returns those r and s.

So each accepted pair r, s has exactly one byte encoding. -/
theorem decodeEcdsaScalars_eq_some_iff {signature : ByteArray} {r s : Nat} :
    decodeEcdsaScalars signature = some (r, s) ↔
      0 < r ∧ r < 2 ^ 256 ∧ 0 < s ∧ s < 2 ^ 256 ∧ encodeEcdsaSignature r s = signature := by
  constructor
  -- The last check of the reader is that the encoder writes the same bytes back.
  --
  -- So acceptance gives the encoding.
  · intro h
    unfold decodeEcdsaScalars at h
    split at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · simp at h
          · dsimp only at h
            split at h
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact hc
            · simp at h
        · simp at h
    · simp at h
  -- The converse is the content: the reader parses back every encoding of scalars in that range.
  · rintro ⟨hr, hr256, hs, hs256, rfl⟩
    obtain ⟨kr, hkr1, hkr, hrk, hder_r⟩ := exists_ecdsaInteger_eq hr256
    obtain ⟨ks, hks1, hks, hsk, hder_s⟩ := exists_ecdsaInteger_eq hs256
    have hdata : (encodeEcdsaSignature r s).data.toList =
        0x30 :: UInt8.ofNat (kr + ks + 4) :: 0x02 :: UInt8.ofNat kr ::
          ((ByteOrder.toBE kr r).toList
            ++ 0x02 :: UInt8.ofNat ks :: (ByteOrder.toBE ks s).toList) := by
      simp [encodeEcdsaSignature, hder_r, hder_s]
      apply UInt8.toNat_inj.mp
      simp
      omega
    have hsize : (encodeEcdsaSignature r s).size = kr + ks + 6 := by
      rw [ByteArray.size, ← Array.length_toList, hdata]
      simp
      omega
    have hkr8 : (UInt8.ofNat kr).toNat = kr := UInt8.toNat_ofNat_of_lt' (by rw [UInt8.size]; omega)
    have hks8 : (UInt8.ofNat ks).toNat = ks := UInt8.toNat_ofNat_of_lt' (by rw [UInt8.size]; omega)
    have htotal : (UInt8.ofNat (kr + ks + 4)).toNat = kr + ks + 4 :=
      UInt8.toNat_ofNat_of_lt' (by rw [UInt8.size]; omega)
    have hcond : 0 < r ∧ r < 2 ^ 256 ∧ 0 < s ∧ s < 2 ^ 256 ∧
        encodeEcdsaSignature r s = encodeEcdsaSignature r s := ⟨hr, hr256, hs, hs256, rfl⟩
    unfold decodeEcdsaScalars
    rw [hdata]
    simp only [hsize, htotal, hkr8, hks8, List.take_left' (ByteOrder.length_toList_toBE kr r),
      List.drop_left' (ByteOrder.length_toList_toBE kr r), ByteOrder.length_toList_toBE,
      ByteOrder.ofBE_toBE_of_lt hrk, ByteOrder.ofBE_toBE_of_lt hsk]
    simp only [hcond, and_self, ite_true]
    simp

/-- The decoder returns `(r, s)` exactly when the input is the DER encoding of that pair. -/
theorem decodeEcdsaScalars_eq_some_iff_isEcdsaSignature {signature : ByteArray} {r s : Nat} :
    decodeEcdsaScalars signature = some (r, s) ↔ IsEcdsaSignature r s signature := by
  rw [decodeEcdsaScalars_eq_some_iff]
  constructor
  · rintro ⟨hr, hr256, hs, hs256, h⟩
    exact (isEcdsaSignature_iff hr hr256 hs hs256).mpr h
  · rintro ⟨_, _, hr, hs, rfl⟩
    exact ⟨hr.1, hr.2.1, hs.1, hs.2.1, encodeEcdsaSignature_eq_of_content hr hs⟩

/-- A DER signature encodes one pair only. -/
theorem IsEcdsaSignature.unique {r s r' s' : Nat} {signature : ByteArray}
    (h : IsEcdsaSignature r s signature) (h' : IsEcdsaSignature r' s' signature) :
    r = r' ∧ s = s' := by
  -- The decoder is a function, and it returns each pair whose encoding the input is.
  have e := (decodeEcdsaScalars_eq_some_iff_isEcdsaSignature.mpr h).symm.trans
    (decodeEcdsaScalars_eq_some_iff_isEcdsaSignature.mpr h')
  cases e
  exact ⟨rfl, rfl⟩

/-! ## The ECDSA signature and the general reader -/

/-- The SEQUENCE of two INTEGERs, with its length octet spelled as the reader computes it. -/
private theorem ecdsaSequence_eq (rb sb : List UInt8) :
    [0x30, UInt8.ofNat (rb.length + sb.length + 4), 0x02, UInt8.ofNat rb.length] ++ rb ++
        [0x02, UInt8.ofNat sb.length] ++ sb =
      0x30 :: UInt8.ofNat (0x02 :: UInt8.ofNat rb.length ::
        (rb ++ 0x02 :: UInt8.ofNat sb.length :: sb)).length ::
          0x02 :: UInt8.ofNat rb.length :: (rb ++ 0x02 :: UInt8.ofNat sb.length :: sb) := by
  have len : (0x02 :: UInt8.ofNat rb.length :: (rb ++ 0x02 :: UInt8.ofNat sb.length :: sb)).length
      = rb.length + sb.length + 4 := by
    simp only [List.length_cons, List.length_append]
    omega
  rw [len]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- For n in [1, 2 ^ 256), a value reads as n exactly when two facts hold.

Its tag is 2, and its content is the minimal content of n. -/
private theorem natural_ok_iff_isScalarContent {value : Value} {n : Nat} (pos : 0 < n)
    (hn : n < 2 ^ 256) :
    natural value = .ok n ↔ value.tag = 2 ∧ IsScalarContent n value.content.data.toList := by
  rw [natural_ok_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k, high, low, content⟩
    have fits : n < 256 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    -- 34 octets or more would need `n` at least `2 ^ 263`, above `2 ^ 256`.
    have short : k ≤ 32 := Nat.le_of_not_lt fun big => by
      have least := low 32 big
      have h256 : n < 256 ^ 32 := by simpa using hn
      omega
    rw [content]
    refine ⟨pos, hn, ByteOrder.ofBE_toBE_of_lt fits, ?_⟩
    simp only [ByteOrder.length_toList_toBE]
    refine ⟨by omega, by omega, signedBound_eq k ▸ high, ?_⟩
    rcases k with _ | k
    · exact .inl rfl
    · exact .inr (by simpa only [Nat.add_sub_cancel, signedBound_eq] using low k (by omega))
  · rintro ⟨-, -, value_eq, one, -, high, low⟩
    obtain ⟨k, hk⟩ : ∃ k, value.content.data.toList.length = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos one).symm⟩
    rw [hk] at high low
    rw [Nat.add_sub_cancel] at low
    refine ⟨k, signedBound_eq k ▸ high, fun j lt => ?_, ?_⟩
    · obtain _ | i := k
      · omega
      rcases low with single | low
      · omega
      calc 128 * 256 ^ j ≤ 128 * 256 ^ i :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ n := signedBound_eq i ▸ low
    · rw [← hk, ← value_eq, ByteOrder.toList_toBE_ofBE]

/-- The ECDSA byte specification agrees with the general reader of the module.

A signature of `(r, s)` has r and s in [1, 2 ^ 256).

It reads, with no octet left over, as one SEQUENCE of two INTEGERs that read as r and s.

Conversely, such a read with r and s in [1, 2 ^ 256) gives the signature of `(r, s)`. -/
theorem isEcdsaSignature_iff_exact {r s : Nat} {signature : ByteArray} :
    IsEcdsaSignature r s signature ↔ 0 < r ∧ r < 2 ^ 256 ∧ 0 < s ∧ s < 2 ^ 256 ∧
      ∃ sequence first second, exact 0x30 signature = .ok sequence ∧
        children sequence.content = .ok [first, second] ∧
        natural first = .ok r ∧ natural second = .ok s := by
  constructor
  · rintro ⟨rb, sb, hr, hs, rfl⟩
    refine ⟨hr.1, hr.2.1, hs.1, hs.2.1, ?_⟩
    have rShort := hr.2.2.2.2.1
    have sShort := hs.2.2.2.2.1
    -- Each INTEGER, then the SEQUENCE, has a length below 128, so it takes the short form.
    have rRead := read_eq_ok_of_length_lt (tag := 2) (content := rb)
      (rest := 0x02 :: UInt8.ofNat sb.length :: sb) (by decide) (by decide) (by omega)
    have sRead := read_eq_ok_of_length_lt (tag := 2) (content := sb) (rest := [])
      (by decide) (by decide) (by omega)
    have seqRead := read_eq_ok_of_length_lt (tag := 0x30)
      (content := 0x02 :: UInt8.ofNat rb.length :: (rb ++ 0x02 :: UInt8.ofNat sb.length :: sb))
      (rest := []) (by decide) (by decide)
      (by simp only [List.length_cons, List.length_append]; omega)
    rw [ecdsaSequence_eq]
    rw [List.append_nil] at sRead seqRead
    refine ⟨_, _, _, exact_ok_iff.mpr ⟨_, readTag_ok_iff.mpr ⟨seqRead, rfl⟩, rfl⟩,
      children_eq_ok_cons_of_read rRead (children_eq_ok_cons_of_read sRead children_empty),
      (natural_ok_iff_isScalarContent hr.1 hr.2.1).mpr ⟨rfl, hr⟩,
      (natural_ok_iff_isScalarContent hs.1 hs.2.1).mpr ⟨rfl, hs⟩⟩
  · rintro ⟨hr, hr256, hs, hs256, sequence, first, second, exactly, kids, rNat, sNat⟩
    obtain ⟨rest, tagged, empty⟩ := exact_ok_iff.mp exactly
    obtain ⟨whole, seqTag⟩ := readTag_ok_iff.mp tagged
    obtain ⟨middle, last, firstRead, secondRead, lastEmpty⟩ :=
      exists_read_of_children_eq_ok_pair kids
    obtain ⟨firstTag, hrc⟩ := (natural_ok_iff_isScalarContent hr hr256).mp rNat
    obtain ⟨secondTag, hsc⟩ := (natural_ok_iff_isScalarContent hs hs256).mp sNat
    have rShort := hrc.2.2.2.2.1
    have sShort := hsc.2.2.2.2.1
    -- Each INTEGER, then the SEQUENCE, is short, so each read has its short form.
    have secondBytes := data_toList_eq_of_read_ok secondRead rfl (by omega)
    rw [data_toList_eq_nil_of_isEmpty lastEmpty, List.append_nil, secondTag] at secondBytes
    have firstBytes := data_toList_eq_of_read_ok firstRead rfl (by omega)
    rw [secondBytes, firstTag] at firstBytes
    have seqBytes := data_toList_eq_of_read_ok whole rfl
      (by rw [firstBytes]; simp only [List.length_cons, List.length_append]; omega)
    rw [data_toList_eq_nil_of_isEmpty empty, List.append_nil, seqTag, firstBytes] at seqBytes
    refine ⟨_, _, hrc, hsc, ?_⟩
    cases signature with
    | mk data =>
      congr 1
      apply Array.toList_inj.mp
      simp only at seqBytes
      rw [seqBytes, ecdsaSequence_eq]

end EthLib.Serialization.Proofs.Der
