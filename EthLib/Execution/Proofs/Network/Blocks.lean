module

public import EthLib.Execution.Network.Blocks
public import EthLib.Execution.Proofs.Blocks.Header
public import EthLib.Serialization.Proofs.Rlp.Codec
public import EthLib.Serialization.Proofs.Rlp.Item
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the block exchange

Each request reads back from its RLP item.

In an answer that passes the check, each header is `skip + 1` blocks from the one before it.

So the number of the first header gives the number at each index.

When the request skips no block, each later block names the earlier one by its hash.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

instance : LawfulCodec BlockId where
  ofItem_toItem b := by
    show BlockId.ofItem (BlockId.toItem b) = _
    cases b with
    | number n =>
      have hn : (Codec.toItem n : Item) = .bytes (bigEndian n.toNat) := rfl
      -- A number below 2^64 has at most 8 bytes, so it never reads as a 32-byte hash.
      have hsz : (bigEndian n.toNat).size ≠ 32 := by
        have := bigEndian_size_le n.toNat 8 (by simpa using n.toNat_lt)
        omega
      simp only [BlockId.toItem, hn, BlockId.ofItem, hsz, ↓reduceIte]
      rw [← hn, LawfulCodec.ofItem_toItem]
      rfl
    | hash h =>
      have hh : (Codec.toItem h : Item) = .bytes ⟨h.toArray⟩ := rfl
      have hs : (⟨h.toArray⟩ : ByteArray).size = 32 := by simp [ByteArray.size]
      simp only [BlockId.toItem, hh, BlockId.ofItem, hs, ↓reduceIte]
      rw [← hh, LawfulCodec.ofItem_toItem]
      rfl
  toItem_of_ofItem {item b} h := by
    change BlockId.ofItem item = .ok b at h
    cases item with
    | list _ => cases h
    | bytes d =>
      simp only [BlockId.ofItem] at h
      split at h
      · cases hx : (Codec.ofItem (.bytes d) : Except RlpError Hash32) with
        | error e => simp [hx, Functor.map, Except.map] at h
        | ok x =>
          simp only [hx, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          show Codec.toItem x = _
          exact LawfulCodec.toItem_of_ofItem hx
      · cases hx : (Codec.ofItem (.bytes d) : Except RlpError UInt64) with
        | error e => simp [hx, Functor.map, Except.map] at h
        | ok x =>
          simp only [hx, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          show Codec.toItem x = _
          exact LawfulCodec.toItem_of_ofItem hx

instance : LawfulCodec HeaderRequest where
  ofItem_toItem r := by
    show HeaderRequest.ofItem (HeaderRequest.toItem r) = _
    simp_fixed_list_roundtrip HeaderRequest.ofItem HeaderRequest.toItem
  toItem_of_ofItem {item r} h := by
    change HeaderRequest.ofItem item = .ok r at h
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨w, rfl, h1⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨x, rfl, h2⟩ := Item.field_bind_eq_ok.mp h1
    obtain ⟨y, rfl, h3⟩ := Item.field_bind_eq_ok.mp h2
    obtain ⟨z, rfl, h4⟩ := Item.field_bind_eq_ok.mp h3
    cases h4
    rfl

instance : LawfulCodec BlockAnnouncement where
  ofItem_toItem a := by
    show BlockAnnouncement.ofItem (BlockAnnouncement.toItem a) = _
    simp_fixed_list_roundtrip BlockAnnouncement.ofItem BlockAnnouncement.toItem
  toItem_of_ofItem {item a} h := by
    change BlockAnnouncement.ofItem item = .ok a at h
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    obtain ⟨u, rfl, h1⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨v, rfl, h2⟩ := Item.field_bind_eq_ok.mp h1
    cases h2
    rfl

/-! ## The headers that answer a request -/

/-- Two errors with one code come from one constructor. -/
theorem HeadersError.code_injective (e₁ e₂ : HeadersError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective HeadersError.code

/-- A header follows another exactly when two conditions hold.

It has the next number of the request.

When the request skips no block, the later block names the earlier one by its hash.

The later block is the second header, or the first when the request is reversed. -/
theorem followsIn_eq_ok_iff {r : HeaderRequest} {a b : Encoded} :
    followsIn r a b = .ok () ↔
      (∃ na nb, headerNumber a.item = .ok na ∧ headerNumber b.item = .ok nb ∧
        r.nextNumber na = some nb) ∧
        (r.skip = 0 → headerParent (if r.reverse then a else b).item =
          .ok (headerHash (if r.reverse then b else a))) := by
  unfold followsIn
  cases ha : headerNumber a.item with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok na =>
    cases hb : headerNumber b.item with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok nb =>
      by_cases hne : r.nextNumber na = some nb
      · by_cases hs : r.skip = 0
        · -- The later header must name the hash of the earlier one as its parent.
          cases hp : headerParent (if r.reverse then a else b).item with
          | error e =>
            cases hr : r.reverse <;> simp_all [Except.mapError, bind, Except.bind]
          | ok p =>
            by_cases hpq : p = headerHash (if r.reverse then b else a)
            · cases hr : r.reverse <;>
                simp_all [Except.mapError, bind, Except.bind, pure, Except.pure]
            · cases hr : r.reverse <;>
                simp_all [Except.mapError, bind, Except.bind, throw, throwThe,
                  MonadExceptOf.throw]
        · simp [Except.mapError, bind, Except.bind, hne, hs, pure, Except.pure]
      · -- No next number gives `pastGenesis`, and another next number gives `wrongNumber`.
        cases hn : r.nextNumber na with
        | none =>
          simp [Except.mapError, bind, Except.bind, hn, throw, throwThe, MonadExceptOf.throw]
        | some expected =>
          have hen : expected ≠ nb := fun h => hne (by rw [hn, h])
          simp [Except.mapError, bind, Except.bind, hn, hen, throw, throwThe, MonadExceptOf.throw]

/-- A number has no next number exactly when the answer falls and the number is below the step. -/
theorem HeaderRequest.nextNumber_eq_none_iff {r : HeaderRequest} {n : Nat} :
    r.nextNumber n = none ↔ r.reverse = true ∧ n < r.skip + 1 := by
  unfold HeaderRequest.nextNumber
  cases r.reverse <;> simp

/-- A header after one with no next number fails past block 0. -/
theorem followsIn_eq_error_pastGenesis {r : HeaderRequest} {a b : Encoded} {na nb : Nat}
    (ha : headerNumber a.item = .ok na) (hb : headerNumber b.item = .ok nb)
    (hn : r.nextNumber na = none) :
    followsIn r a b = .error (.pastGenesis na nb) := by
  simp [followsIn, ha, hb, hn, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A header that follows another has the next number of the request. -/
theorem numbers_of_followsIn {r : HeaderRequest} {a b : Encoded} (h : followsIn r a b = .ok ()) :
    ∃ na nb, headerNumber a.item = .ok na ∧ headerNumber b.item = .ok nb ∧
      r.nextNumber na = some nb :=
  (followsIn_eq_ok_iff.mp h).1

/-- Each header of a list that passes `followAll` follows the one before it. -/
theorem followsIn_of_followAll {r : HeaderRequest} :
    ∀ {l : List Encoded}, followAll r l = .ok () →
      ∀ (i : Nat) (hi : i + 1 < l.length), followsIn r l[i] l[i + 1] = .ok ()
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: rest, h, i, hi => by
    unfold followAll at h
    cases hab : followsIn r a b with
    | error e => simp [hab, bind, Except.bind] at h
    | ok u =>
      simp only [hab, bind, Except.bind] at h
      cases i with
      | zero => simpa using hab
      | succ i =>
        have := followsIn_of_followAll h i (by simpa using hi)
        simpa using this

/-- A list passes `followAll` exactly when each header follows the one before it. -/
theorem followAll_eq_ok_iff {r : HeaderRequest} :
    ∀ {l : List Encoded}, followAll r l = .ok () ↔
      ∀ (i : Nat) (hi : i + 1 < l.length), followsIn r l[i] l[i + 1] = .ok ()
  | [] => by simp [followAll, pure, Except.pure]
  | [_] => by simp [followAll, pure, Except.pure]
  | a :: b :: rest => by
    refine ⟨followsIn_of_followAll, fun h => ?_⟩
    have hab := h 0 (by simp)
    have hrest : followAll r (b :: rest) = .ok () :=
      (followAll_eq_ok_iff (l := b :: rest)).mpr fun i hi => by
        have := h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simp only [List.getElem_cons_succ] at this ⊢
        exact this
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab
    simp [followAll, hab, hrest, bind, Except.bind]

/-- An answer that passes the check holds at most as many headers as asked. -/
theorem length_le_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) : headers.length ≤ r.limit := by
  unfold checkHeaders at h
  by_cases hlt : r.limit < headers.length
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · omega

/-- An answer that passes the check has each header follow the one before it. -/
theorem followAll_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) : followAll r headers = .ok () := by
  unfold checkHeaders at h
  by_cases hlt : r.limit < headers.length
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte] at h
    cases headers with
    | nil => rfl
    | cons first rest =>
      cases hs : isStart r.start first with
      | error e => simp [hs, bind, Except.bind] at h
      | ok b =>
        cases b
        · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        · simpa [hs, bind, Except.bind] using h

/--
In an answer that passes the check, each header is `skip + 1` blocks after the one before it.

When the request is reversed, it is `skip + 1` blocks before it.
-/
theorem numbers_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) (i : Nat) (hi : i + 1 < headers.length) :
    ∃ na nb, headerNumber headers[i].item = .ok na ∧ headerNumber headers[i + 1].item = .ok nb ∧
      r.nextNumber na = some nb :=
  numbers_of_followsIn (followsIn_of_followAll (followAll_of_checkHeaders h) i hi)

/-- In a rising answer that passes the check, the first number gives the number at each index.

The header at index `i` is `i * (skip + 1)` blocks after the first.

The check reads the first number for a request by number, or for two headers or more. -/
theorem headerNumber_eq_add_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) (hr : r.reverse = false) (i : Nat)
    (hi : i < headers.length) {n₀ : Nat} (hfirst : headerNumber headers[0].item = .ok n₀) :
    headerNumber headers[i].item = .ok (n₀ + i * (r.skip + 1)) := by
  induction i with
  | zero => simpa using hfirst
  | succ i ih =>
    obtain ⟨na, nb, ha, hb, hnext⟩ := numbers_of_checkHeaders h i hi
    obtain rfl : na = n₀ + i * (r.skip + 1) :=
      Except.ok.inj (ha.symm.trans (ih (by omega) hfirst))
    simp only [HeaderRequest.nextNumber, hr, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hnext
    rw [hb, ← hnext, Nat.succ_mul]
    congr 1
    omega

/-- In a falling answer that passes the check, each index is a bounded step below the first. -/
private theorem headerNumber_falling_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) (hr : r.reverse = true) (i : Nat)
    (hi : i < headers.length) {n₀ : Nat} (hfirst : headerNumber headers[0].item = .ok n₀) :
    i * (r.skip + 1) ≤ n₀ ∧ headerNumber headers[i].item = .ok (n₀ - i * (r.skip + 1)) := by
  induction i with
  | zero => simpa using hfirst
  | succ i ih =>
    obtain ⟨hle, hprev⟩ := ih (by omega) hfirst
    obtain ⟨na, nb, ha, hb, hnext⟩ := numbers_of_checkHeaders h i hi
    obtain rfl : na = n₀ - i * (r.skip + 1) := Except.ok.inj (ha.symm.trans hprev)
    -- A next number exists only when the step stays at or above block 0.
    simp only [HeaderRequest.nextNumber, hr, ↓reduceIte] at hnext
    split at hnext
    · cases hnext
      rw [Nat.succ_mul]
      refine ⟨by omega, hb.trans ?_⟩
      congr 1
      omega
    · cases hnext

/-- In a falling answer that passes the check, the first number gives the number at each index.

The header at index `i` is `i * (skip + 1)` blocks before the first.

The subtraction is exact by the lower bound below.

The check reads the first number for a request by number, or for two headers or more. -/
theorem headerNumber_eq_sub_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) (hr : r.reverse = true) (i : Nat)
    (hi : i < headers.length) {n₀ : Nat} (hfirst : headerNumber headers[0].item = .ok n₀) :
    headerNumber headers[i].item = .ok (n₀ - i * (r.skip + 1)) :=
  (headerNumber_falling_of_checkHeaders h hr i hi hfirst).2

/-- In a falling answer that passes the check, the first number is at least `i * (skip + 1)`.

So the subtraction of the falling form is exact: it never stops at block 0. -/
theorem mul_le_headerNumber_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) (hr : r.reverse = true) (i : Nat)
    (hi : i < headers.length) {n₀ : Nat} (hfirst : headerNumber headers[0].item = .ok n₀) :
    i * (r.skip + 1) ≤ n₀ :=
  (headerNumber_falling_of_checkHeaders h hr i hi hfirst).1

/-- An answer passes the check exactly when three conditions on header numbers and hashes hold. -/
theorem checkHeaders_eq_ok_iff {r : HeaderRequest} {headers : List Encoded} :
    -- The answer passes the check, which never asks whether a header is valid.
    checkHeaders r headers = .ok () ↔
      -- It holds at most as many headers as asked, and a peer may send fewer.
      headers.length ≤ r.limit ∧
        -- Its first header, if any, is the start block, by number or by hash.
        (∀ first ∈ headers.head?, isStart r.start first = .ok true) ∧
        -- Each header follows the one before: by number, and with no skip by parent hash.
        followAll r headers = .ok () := by
  constructor
  · intro h
    refine ⟨length_le_of_checkHeaders h, fun first hfirst => ?_, followAll_of_checkHeaders h⟩
    unfold checkHeaders at h
    by_cases hlt : r.limit < headers.length
    · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hlt, ↓reduceIte] at h
      cases headers with
      | nil => simp at hfirst
      | cons f rest =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hfirst
        subst hfirst
        cases hs : isStart r.start f with
        | error e => simp [hs, bind, Except.bind] at h
        | ok b =>
          cases b
          · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          · rfl
  · rintro ⟨hle, hstart, hfollow⟩
    unfold checkHeaders
    simp only [Nat.not_lt.mpr hle, ↓reduceIte]
    cases headers with
    | nil => simp [hfollow]
    | cons f rest =>
      have hs := hstart f (by simp)
      simp [hs, hfollow, bind, Except.bind]

/-- In an answer that passes the check of a request by number, the first header has that number. -/
theorem headerNumber_getElem_zero_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) {s : UInt64} (hs : r.start = .number s)
    (h0 : 0 < headers.length) : headerNumber headers[0].item = .ok s.toNat := by
  obtain ⟨-, hstart, -⟩ := checkHeaders_eq_ok_iff.mp h
  cases headers with
  | nil => simp at h0
  | cons first rest =>
    have hf := hstart first (by simp)
    rw [hs] at hf
    simp only [isStart] at hf
    cases hn : headerNumber first.item with
    | error e => simp [hn, Except.mapError, bind, Except.bind] at hf
    | ok n =>
      simp only [hn, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        decide_eq_true_eq] at hf
      rw [List.getElem_cons_zero, hn, hf]

/-- In an answer that passes the check of a request that skips no block, neighbours are linked.

Take two neighbouring headers.

The parent hash of the later block is the hash of the earlier one.

The later block is the second, or the first when the request is reversed. -/
theorem headerParent_of_checkHeaders {r : HeaderRequest} {headers : List Encoded}
    (h : checkHeaders r headers = .ok ()) (hs : r.skip = 0) (i : Nat)
    (hi : i + 1 < headers.length) :
    headerParent (if r.reverse then headers[i] else headers[i + 1]).item =
      .ok (headerHash (if r.reverse then headers[i + 1] else headers[i])) :=
  (followsIn_eq_ok_iff.mp (followsIn_of_followAll (followAll_of_checkHeaders h) i hi)).2 hs

/-- The empty answer passes the check of every request. -/
theorem checkHeaders_nil (r : HeaderRequest) : checkHeaders r [] = .ok () := by
  simp [checkHeaders, followAll, pure, Except.pure]

/-- The number of the header of an encoded header is its number. -/
theorem headerNumber_toItem {fork : Fork} (h : Blocks.Header fork) :
    headerNumber (Codec.toItem h) = .ok h.number := by
  rw [Blocks.Header.toItem_eq]
  simp [headerNumber, HEADER_NUMBER_INDEX, Item.toItems, bind, Except.bind]
  exact LawfulCodec.ofItem_toItem _

/-- Reading the first field of a header's RLP item gives its parent hash. -/
theorem headerParent_toItem {fork : Fork} (h : Blocks.Header fork) :
    headerParent (Codec.toItem h) = .ok h.parentHash := by
  rw [Blocks.Header.toItem_eq]
  simp only [headerParent, Item.toItems, ok_bind]
  exact LawfulCodec.ofItem_toItem _

end EthLib.Execution.Network
