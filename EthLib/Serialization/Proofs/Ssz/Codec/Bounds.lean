module

public import EthLib.Serialization.Ssz.Type.Bounds
public import EthLib.Serialization.Proofs.Ssz.Codec.Size
public import EthLib.Base.Proofs.List

/-!
# `Serialization.Proofs.Ssz.Codec.Bounds`

The size of every encoding lies within the bounds of its type, which need not be attained.

A value that fits a type whose largest encoding stays below `2^32` bytes always encodes.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- The bytes of a field are its own, then its offset. -/
theorem fieldSize_eq (shape : Desc) (size : Nat) :
    fieldSize shape size = size + offsetWidth shape := rfl

/-- The bounds of a size: at least `low`, and at most `high` where there is one. -/
def WithinBounds (low : Nat) (high : Option Nat) (size : Nat) : Prop :=
  low ≤ size ∧ ∀ bound, high = some bound → size ≤ bound

/-- The fields of a struct, each within the bounds of its type, are within the struct's bounds. -/
theorem fields_withinBounds {g : Desc → Value → Nat} :
    ∀ {fields : List Desc} {values : List Value}, fields.length = values.length →
      (∀ pair ∈ fields.zip values,
        WithinBounds pair.1.minSize pair.1.maxSize (g pair.1 pair.2)) →
      WithinBounds (Desc.fieldsMinSize fields) (Desc.fieldsMaxSize fields)
        ((fields.zip values).map fun (field, value) => fieldSize field (g field value)).sum
  | [], [], _, _ => by simp [WithinBounds, Desc.fieldsMinSize, Desc.fieldsMaxSize]
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | field :: fields, value :: values, h, each => by
    have hHead := each (field, value) List.mem_cons_self
    have hTail := fields_withinBounds (g := g) (Nat.succ.inj h) fun pair hp =>
      each pair (List.mem_cons_of_mem _ hp)
    obtain ⟨lowHead, highHead⟩ := hHead
    obtain ⟨lowTail, highTail⟩ := hTail
    dsimp only at lowHead highHead
    refine ⟨?_, ?_⟩
    · simp only [Desc.fieldsMinSize, List.zip_cons_cons, List.map_cons, List.sum_cons,
        fieldSize_eq]
      simp only [fieldSize_eq] at lowTail
      omega
    · intro bound hb
      simp only [Desc.fieldsMaxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hb
      obtain ⟨size, hs, remaining, hr, rfl⟩ := hb
      have head := highHead size hs
      have tail := highTail remaining hr
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, fieldSize_eq] at tail ⊢
      omega

/-- An option of a union has at least the fewest bytes of the options. -/
theorem optionsMinSize_le {option : Desc} :
    ∀ {options : List Desc}, option ∈ options → Desc.optionsMinSize options ≤ option.minSize
  | [], h => by cases h
  | [o], h => by
    rw [List.mem_singleton] at h
    subst h
    simp [Desc.optionsMinSize]
  | o :: o' :: rest, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [Desc.optionsMinSize]
      omega
    · have := optionsMinSize_le h
      simp only [Desc.optionsMinSize] at this ⊢
      omega

/-- An option of a union has at most the most bytes of the options. -/
theorem le_optionsMaxSize {option : Desc} :
    ∀ {options : List Desc} {bound : Nat}, option ∈ options →
      Desc.optionsMaxSize options = some bound → ∃ size, option.maxSize = some size ∧ size ≤ bound
  | [], _, h, _ => by cases h
  | o :: rest, bound, h, hb => by
    simp only [Desc.optionsMaxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hb
    obtain ⟨size, hs, remaining, hr, rfl⟩ := hb
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨size, hs, Nat.le_max_left _ _⟩
    · obtain ⟨s, hs', hle⟩ := le_optionsMaxSize h hr
      exact ⟨s, hs', Nat.le_trans hle (Nat.le_max_right _ _)⟩

/-! ## Static types -/

/-- A type with a fixed size takes no offset. -/
theorem offsetWidth_of_fixedSize {shape : Desc} {width : Nat} (h : shape.fixedSize = some width) :
    offsetWidth shape = 0 := by
  simp [offsetWidth, Desc.isFixed, h]

/-- A static type has both bounds equal to its fixed size. -/
theorem bounds_of_fixedSize (shape : Desc) :
    ∀ {width : Nat}, shape.fixedSize = some width →
      shape.minSize = width ∧ shape.maxSize = some width := by
  induction shape using Desc.rec
    (motive_2 := fun fields => ∀ {width : Nat}, Desc.fieldsFixedSize fields = some width →
      Desc.fieldsMinSize fields = width ∧ Desc.fieldsMaxSize fields = some width) with
  | bool => intro width h; simp_all [Desc.fixedSize, Desc.minSize, Desc.maxSize]
  | uint w => intro width h; simp_all [Desc.fixedSize, Desc.minSize, Desc.maxSize]
  | byteVector n => intro width h; simp_all [Desc.fixedSize, Desc.minSize, Desc.maxSize]
  | bitVector n => intro width h; simp_all [Desc.fixedSize, Desc.minSize, Desc.maxSize]
  | byteList _ | bitList _ | progressiveBitList _ | list _ _ | progressiveList _ _
  | compatibleUnion _ _ => intro width h; simp [Desc.fixedSize] at h
  | vector element length ih =>
    intro width h
    simp only [Desc.fixedSize, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨hmin, hmax⟩ := ih he
    simp only [Desc.minSize, Desc.maxSize, hmin, hmax, offsetWidth_of_fixedSize he,
      Option.map_some, Nat.add_zero, Nat.mul_comm length e, and_self]
  | container names fields ih =>
    intro width h
    exact ih h
  | progressiveContainer active names fields ih =>
    intro width h
    exact ih h
  | nil =>
    rename_i width h
    simp_all [Desc.fieldsFixedSize, Desc.fieldsMinSize, Desc.fieldsMaxSize]
  | cons field fields ihHead ihTail =>
    rename_i width h
    simp only [Desc.fieldsFixedSize] at h
    split at h
    · rename_i w rest hw hrest
      cases h
      obtain ⟨hmin, hmax⟩ := ihHead hw
      obtain ⟨hmin', hmax'⟩ := ihTail hrest
      simp only [Desc.fieldsMinSize, Desc.fieldsMaxSize, hmin, hmax, hmin', hmax',
        offsetWidth_of_fixedSize hw, Nat.add_zero, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, and_self]
    · cases h

/-! ## Encodings -/

/-- A value that fits its type, with a structural size witness, is within the type's bounds. -/
theorem withinBounds_of_representable {shape : Desc} {value : Value} {size : Nat}
    (represented : Representable shape value size) :
    Fits shape value → WithinBounds shape.minSize shape.maxSize size := by
  induction represented with
  | bool value => exact fun _ => ⟨Nat.le_refl _, by simp [Desc.maxSize]⟩
  | uint width value => exact fun _ => ⟨Nat.le_refl _, by simp [Desc.maxSize]⟩
  | byteVector length data bounded =>
    intro fits
    cases fits with
    | byteVector exact => exact ⟨by simp [Desc.minSize, exact], by simp [Desc.maxSize, exact]⟩
  | byteList limit data bounded =>
    intro fits
    cases fits with
    | byteList within =>
      exact ⟨Nat.zero_le _, by simp only [Desc.maxSize, Option.some.injEq]; omega⟩
  | bitVector length data =>
    intro fits
    cases fits with
    | bitVector exact => exact ⟨by simp [Desc.minSize, exact], by simp [Desc.maxSize, exact]⟩
  | bitList limit data =>
    intro fits
    cases fits with
    | bitList within =>
      refine ⟨by simp only [Desc.minSize]; omega, ?_⟩
      simp only [Desc.maxSize, Option.some.injEq]
      omega
  | progressiveBitList limit data =>
    intro fits
    cases fits with
    | progressiveBitList within =>
      refine ⟨by simp only [Desc.minSize]; omega, ?_⟩
      intro bound hb
      cases limit with
      | none => simp [Desc.maxSize] at hb
      | some l =>
        simp only [Desc.maxSize, Option.map_some, Option.some.injEq] at hb
        simp only [withinBound, decide_eq_true_eq] at within
        omega
  | @vector element length values sizes each bounded ih =>
    intro fits
    cases fits with
    | vector count fitsEach =>
      have bounds v (hv : v ∈ values) := ih v hv (fitsEach v hv)
      simp only [fieldSize_eq]
      refine ⟨?_, ?_⟩
      · have := Base.le_sum_map (f := fun v => sizes v + offsetWidth element)
          (low := element.minSize + offsetWidth element) fun v hv => by
            have := (bounds v hv).1
            omega
        simp only [Desc.minSize]
        rw [← count]
        exact this
      · intro bound hb
        simp only [Desc.maxSize, Option.map_eq_some_iff] at hb
        obtain ⟨m, hm, rfl⟩ := hb
        have := Base.sum_map_le (f := fun v => sizes v + offsetWidth element)
          (high := m + offsetWidth element) fun v hv => by
            have := (bounds v hv).2 m hm
            omega
        rw [← count]
        exact this
  | @list element limit values sizes each bounded ih =>
    intro fits
    cases fits with
    | list within fitsEach =>
      have bounds v (hv : v ∈ values) := ih v hv (fitsEach v hv)
      refine ⟨Nat.zero_le _, ?_⟩
      intro bound hb
      simp only [Desc.maxSize, Option.map_eq_some_iff] at hb
      obtain ⟨m, hm, rfl⟩ := hb
      simp only [fieldSize_eq]
      have := Base.sum_map_le (f := fun v => sizes v + offsetWidth element)
        (high := m + offsetWidth element) fun v hv => by
          have := (bounds v hv).2 m hm
          omega
      exact Nat.le_trans this (Nat.mul_le_mul_right _ within)
  | @progressiveList element limit values sizes each bounded ih =>
    intro fits
    cases fits with
    | progressiveList within fitsEach =>
      have bounds v (hv : v ∈ values) := ih v hv (fitsEach v hv)
      refine ⟨Nat.zero_le _, ?_⟩
      intro bound hb
      cases limit with
      | none => simp [Desc.maxSize] at hb
      | some l =>
        simp only [Desc.maxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hb
        obtain ⟨_, hl, m, hm, rfl⟩ := hb
        cases hl
        simp only [withinBound, decide_eq_true_eq] at within
        simp only [fieldSize_eq]
        have := Base.sum_map_le (f := fun v => sizes v + offsetWidth element)
          (high := m + offsetWidth element) fun v hv => by
            have := (bounds v hv).2 m hm
            omega
        exact Nat.le_trans this (Nat.mul_le_mul_right _ within)
  | @container names fields values sizes each bounded ih =>
    intro fits
    cases fits with
    | container paired fitsEach =>
      exact fields_withinBounds paired fun pair hp => ih pair hp (fitsEach pair hp)
  | @progressiveContainer active names fields values sizes each bounded ih =>
    intro fits
    cases fits with
    | progressiveContainer paired fitsEach =>
      exact fields_withinBounds paired fun pair hp => ih pair hp (fitsEach pair hp)
  | @compatibleUnion selectors options selector option data size named inner ih =>
    intro fits
    cases fits with
    | compatibleUnion ranged named' fitsInner =>
      rw [named] at named'
      cases named'
      have hmem := lookupOption_mem _ _ _ _ named
      obtain ⟨low, high⟩ := ih fitsInner
      refine ⟨?_, ?_⟩
      · have := optionsMinSize_le hmem
        simp only [Desc.minSize]
        omega
      · intro bound hb
        simp only [Desc.maxSize, Option.map_eq_some_iff] at hb
        obtain ⟨m, hm, rfl⟩ := hb
        obtain ⟨s, hs, hle⟩ := le_optionsMaxSize hmem hm
        have := high s hs
        omega

/-- Every encoding of a value that fits its type has a size within the type's bounds. -/
theorem withinBounds_of_serialize {shape : Desc} {value : Value} {bytes : Bytes}
    (fits : Fits shape value) (wrote : serialize shape value = .ok bytes) :
    shape.minSize ≤ bytes.size ∧ ∀ bound, shape.maxSize = some bound → bytes.size ≤ bound :=
  withinBounds_of_representable (representable_of_serialize shape value bytes wrote) fits

/-- Every encoding under a well-formed type has a size within the type's bounds.

The encoder checks what `Fits` asks, so its success stands in for that hypothesis. -/
theorem withinBounds_of_serialize_of_wellFormed {shape : Desc} {value : Value} {bytes : Bytes}
    (formed : shape.wellFormed = .ok ()) (wrote : serialize shape value = .ok bytes) :
    shape.minSize ≤ bytes.size ∧ ∀ bound, shape.maxSize = some bound → bytes.size ≤ bound :=
  withinBounds_of_serialize (fits_of_serialize shape value formed ⟨bytes, wrote⟩) wrote

/-! ## Encodings that fit the offset range -/

/-- Members of a list that each have some size have them all under one size function. -/
private theorem choose_sizes {α : Type} {P : α → Nat → Prop} {xs : List α}
    (each : ∀ x ∈ xs, ∃ size, P x size) : ∃ sizes : α → Nat, ∀ x ∈ xs, P x (sizes x) := by
  classical
  -- Pick the chosen size where one exists, and zero elsewhere.
  refine ⟨fun x => if h : ∃ size, P x size then h.choose else 0, fun x hx => ?_⟩
  simp only [each x hx, ↓reduceDIte]
  exact (each x hx).choose_spec

/-- Elements within a count, whose most bytes in all stay below `2^32`, have sizes below it.

The sum of their bytes, offsets included, stays below `2^32` too. -/
private theorem sequence_witness {element : Desc} {values : List Value} {high count : Nat}
    (largest : element.maxSize = some high) (fitsEach : ∀ v ∈ values, Fits element v)
    (ih : ∀ v ∈ values, ∀ bound, element.maxSize = some bound → bound < 2 ^ 32 →
      ∃ size, Representable element v size)
    (within : values.length ≤ count) (small : count * (high + offsetWidth element) < 2 ^ 32) :
    ∃ sizes : Value → Nat, (∀ v ∈ values, Representable element v (sizes v)) ∧
      (values.map fun v => fieldSize element (sizes v)).sum < 2 ^ 32 := by
  -- A present element makes the count positive, so the element bound is below the total.
  have each : ∀ v ∈ values, ∃ size, Representable element v size := fun v hv => by
    have positive : 0 < count := Nat.lt_of_lt_of_le (List.length_pos_of_mem hv) within
    have : high ≤ count * (high + offsetWidth element) :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ positive)
    exact ih v hv high largest (by omega)
  obtain ⟨sizes, represented⟩ := choose_sizes each
  refine ⟨sizes, represented, ?_⟩
  -- Each element has at most the element bound, so the sum has at most the total.
  have := Base.sum_map_le (f := fun v => fieldSize element (sizes v))
    (high := high + offsetWidth element) fun v hv => by
      have := (withinBounds_of_representable (represented v hv) (fitsEach v hv)).2 high largest
      simp only [fieldSize_eq]
      omega
  have := Nat.mul_le_mul_right (high + offsetWidth element) within
  omega

/-- A field of a struct has at most the most bytes of the fields. -/
private theorem le_fieldsMaxSize {field : Desc} :
    ∀ {fields : List Desc} {bound : Nat}, field ∈ fields →
      Desc.fieldsMaxSize fields = some bound → ∃ size, field.maxSize = some size ∧ size ≤ bound
  | [], _, h, _ => by cases h
  | f :: rest, bound, h, hb => by
    simp only [Desc.fieldsMaxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hb
    obtain ⟨size, hs, remaining, hr, rfl⟩ := hb
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨size, hs, by omega⟩
    · obtain ⟨s, hs', hle⟩ := le_fieldsMaxSize h hr
      exact ⟨s, hs', by omega⟩

/-- Fields under a bound below `2^32` have sizes whose sum stays below `2^32`. -/
private theorem fields_witness {fields : List Desc} {values : List Value} {bound : Nat}
    (paired : fields.length = values.length)
    (fitsEach : ∀ pair ∈ fields.zip values, Fits pair.1 pair.2)
    (ih : ∀ pair ∈ fields.zip values, ∀ bound, pair.1.maxSize = some bound → bound < 2 ^ 32 →
      ∃ size, Representable pair.1 pair.2 size)
    (largest : Desc.fieldsMaxSize fields = some bound) (small : bound < 2 ^ 32) :
    ∃ sizes : Desc → Value → Nat,
      (∀ pair ∈ fields.zip values, Representable pair.1 pair.2 (sizes pair.1 pair.2)) ∧
      ((fields.zip values).map fun (field, value) => fieldSize field (sizes field value)).sum
        < 2 ^ 32 := by
  -- Each field's bound is at most the struct's, so the induction hypothesis applies.
  have each : ∀ pair ∈ fields.zip values, ∃ size, Representable pair.1 pair.2 size :=
    fun pair hp => by
      obtain ⟨size, hs, hle⟩ := le_fieldsMaxSize (List.of_mem_zip hp).1 largest
      exact ih pair hp size hs (by omega)
  obtain ⟨sizes, represented⟩ := choose_sizes each
  refine ⟨fun field value => sizes (field, value), represented, ?_⟩
  -- The fields within their bounds sum to at most the struct's bound.
  have := (fields_withinBounds (g := fun field value => sizes (field, value)) paired
    fun pair hp => withinBounds_of_representable (represented pair hp) (fitsEach pair hp)).2
      bound largest
  exact Nat.lt_of_le_of_lt this small

/-- A value that fits a type whose encodings stay below `2^32` bytes has a size witness. -/
theorem representable_of_maxSize {shape : Desc} {value : Value} (fits : Fits shape value)
    {bound : Nat} (largest : shape.maxSize = some bound) (small : bound < 2 ^ 32) :
    ∃ size, Representable shape value size := by
  induction fits generalizing bound with
  | bool b => exact ⟨_, .bool b⟩
  | @uint width n _ => exact ⟨_, .uint width n⟩
  | @byteVector length data exact =>
    simp only [Desc.maxSize, Option.some.injEq] at largest
    exact ⟨_, .byteVector length data (by omega)⟩
  | @byteList limit data within =>
    simp only [Desc.maxSize, Option.some.injEq] at largest
    exact ⟨_, .byteList limit data (by omega)⟩
  | @bitVector length data _ => exact ⟨_, .bitVector length data⟩
  | @bitList limit data _ => exact ⟨_, .bitList limit data⟩
  | @progressiveBitList limit data _ => exact ⟨_, .progressiveBitList limit data⟩
  | vector count fitsEach ih =>
    simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
    obtain ⟨high, hm, rfl⟩ := largest
    obtain ⟨sizes, each, bounded⟩ :=
      sequence_witness hm fitsEach ih (Nat.le_of_eq count) small
    exact ⟨_, .vector each bounded⟩
  | list within fitsEach ih =>
    simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
    obtain ⟨high, hm, rfl⟩ := largest
    obtain ⟨sizes, each, bounded⟩ := sequence_witness hm fitsEach ih within small
    exact ⟨_, .list each bounded⟩
  | @progressiveList element limit elements within fitsEach ih =>
    cases limit with
    | none => simp [Desc.maxSize] at largest
    | some l =>
      simp only [Desc.maxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at largest
      obtain ⟨_, hl, high, hm, rfl⟩ := largest
      cases hl
      simp only [withinBound, decide_eq_true_eq] at within
      obtain ⟨sizes, each, bounded⟩ := sequence_witness hm fitsEach ih within small
      exact ⟨_, .progressiveList each bounded⟩
  | container paired fitsEach ih =>
    obtain ⟨sizes, each, bounded⟩ := fields_witness paired fitsEach ih largest small
    exact ⟨_, .container each bounded⟩
  | progressiveContainer paired fitsEach ih =>
    obtain ⟨sizes, each, bounded⟩ := fields_witness paired fitsEach ih largest small
    exact ⟨_, .progressiveContainer each bounded⟩
  | compatibleUnion ranged named inner ih =>
    -- The named option has at most the union's bound less the selector byte.
    simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
    obtain ⟨high, hm, rfl⟩ := largest
    obtain ⟨size, hs, hle⟩ := le_optionsMaxSize (lookupOption_mem _ _ _ _ named) hm
    obtain ⟨inside, represented⟩ := ih hs (by omega)
    exact ⟨_, .compatibleUnion named represented⟩

/-- A value that fits a type whose encodings stay below `2^32` bytes encodes. -/
theorem serialize_fits_exists_ok_of_maxSize {shape : Desc} {value : Value}
    (fits : Fits shape value) {bound : Nat} (largest : shape.maxSize = some bound)
    (small : bound < 2 ^ 32) :
    ∃ bytes, serialize shape value = .ok bytes := by
  obtain ⟨size, represented⟩ := representable_of_maxSize fits largest small
  obtain ⟨bytes, wrote, -⟩ := represented.serialize fits
  exact ⟨bytes, wrote⟩

/-! ## Classification of size bounds -/

/-- The offset width is zero exactly for fixed-size types. -/
theorem offsetWidth_eq_zero_iff (shape : Desc) :
    offsetWidth shape = 0 ↔ shape.isFixed = true := by
  cases fixed : shape.isFixed with
  | false => simp [offsetWidth, fixed, bytesPerOffset]
  | true => simp [offsetWidth, fixed]

/-- The offset width is four bytes exactly for variable-size types. -/
theorem offsetWidth_eq_bytesPerOffset_iff (shape : Desc) :
    offsetWidth shape = bytesPerOffset ↔ shape.isFixed = false := by
  cases fixed : shape.isFixed with
  | false => simp [offsetWidth, fixed]
  | true => simp [offsetWidth, fixed, bytesPerOffset]

/-- A type's minimum size is at most its maximum when the type has a maximum. -/
theorem minSize_le_maxSize (shape : Desc) :
    ∀ {bound : Nat}, shape.maxSize = some bound → shape.minSize ≤ bound := by
  induction shape using Desc.rec
    (motive_2 := fun shapes =>
      (∀ {bound : Nat}, Desc.fieldsMaxSize shapes = some bound →
        Desc.fieldsMinSize shapes ≤ bound) ∧
      (∀ {bound : Nat}, Desc.optionsMaxSize shapes = some bound →
        Desc.optionsMinSize shapes ≤ bound)) with
  | bool | uint _ | byteVector _ | bitVector _ =>
    intro bound largest
    simp_all [Desc.minSize, Desc.maxSize]
  | byteList _ | list _ _ | progressiveList _ _ =>
    intro bound _
    simpa only [Desc.minSize] using Nat.zero_le bound
  | bitList limit =>
    intro bound largest
    simp only [Desc.maxSize, Option.some.injEq] at largest
    simp only [Desc.minSize]
    omega
  | progressiveBitList limit =>
    intro bound largest
    simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
    obtain ⟨count, _, rfl⟩ := largest
    simp only [Desc.minSize]
    omega
  | vector element length ih =>
    intro bound largest
    simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
    obtain ⟨size, hsize, rfl⟩ := largest
    simpa only [Desc.minSize] using
      Nat.mul_le_mul_left length (Nat.add_le_add_right (ih hsize) (offsetWidth element))
  | container _ _ ih | progressiveContainer _ _ _ ih => exact ih.1
  | compatibleUnion selectors options ih =>
    intro bound largest
    simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
    obtain ⟨size, hsize, rfl⟩ := largest
    simpa only [Desc.minSize] using Nat.add_le_add_left (ih.2 hsize) 1
  | nil =>
    constructor
    · intros
      exact Nat.zero_le _
    · intros
      exact Nat.zero_le _
  | cons head rest ihHead ihRest =>
    constructor
    · intro bound largest
      simp only [Desc.fieldsMaxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at largest
      obtain ⟨size, hsize, remaining, hremaining, rfl⟩ := largest
      simp only [Desc.fieldsMinSize]
      exact Nat.add_le_add (Nat.add_le_add_right (ihHead hsize) _) (ihRest.1 hremaining)
    · intro bound largest
      obtain ⟨size, hsize, hle⟩ := le_optionsMaxSize List.mem_cons_self largest
      exact Nat.le_trans (optionsMinSize_le List.mem_cons_self)
        (Nat.le_trans (ihHead hsize) hle)

/-- The sum of the field minima, with offsets, is at most the field maximum. -/
theorem fieldsMinSize_le_fieldsMaxSize {fields : List Desc} {bound : Nat}
    (largest : Desc.fieldsMaxSize fields = some bound) : Desc.fieldsMinSize fields ≤ bound :=
  minSize_le_maxSize (.container [] fields) largest

/-- The least option minimum is at most the option maximum. -/
theorem optionsMinSize_le_optionsMaxSize {options : List Desc} {bound : Nat}
    (largest : Desc.optionsMaxSize options = some bound) :
    Desc.optionsMinSize options ≤ bound := by
  have h : (Desc.compatibleUnion [] options).maxSize = some (1 + bound) := by
    simp [Desc.maxSize, largest]
  have := minSize_le_maxSize _ h
  simp only [Desc.minSize] at this
  omega

/-- A progressive bitlist has no maximum exactly when it has no limit. -/
theorem progressiveBitList_maxSize_eq_none_iff (limit : Option Nat) :
    (Desc.progressiveBitList limit).maxSize = none ↔ limit = none := by
  simp only [Desc.maxSize, Option.map_eq_none_iff]

/-- A vector has no maximum exactly when its element type has no maximum. -/
theorem vector_maxSize_eq_none_iff (element : Desc) (length : Nat) :
    (Desc.vector element length).maxSize = none ↔ element.maxSize = none := by
  simp only [Desc.maxSize, Option.map_eq_none_iff]

/-- A vector's maximum includes the offset of every element. -/
theorem vector_maxSize_eq_some_iff (element : Desc) (length bound : Nat) :
    (Desc.vector element length).maxSize = some bound ↔
      ∃ size, element.maxSize = some size ∧ bound = length * (size + offsetWidth element) := by
  simp only [Desc.maxSize, Option.map_eq_some_iff]
  constructor
  · rintro ⟨size, hsize, hbound⟩
    exact ⟨size, hsize, hbound.symm⟩
  · rintro ⟨size, hsize, hbound⟩
    exact ⟨size, hsize, hbound.symm⟩

/-- A list has no maximum exactly when its element type has no maximum. -/
theorem list_maxSize_eq_none_iff (element : Desc) (limit : Nat) :
    (Desc.list element limit).maxSize = none ↔ element.maxSize = none := by
  simp only [Desc.maxSize, Option.map_eq_none_iff]

/-- A list's maximum includes an offset for each element up to the limit. -/
theorem list_maxSize_eq_some_iff (element : Desc) (limit bound : Nat) :
    (Desc.list element limit).maxSize = some bound ↔
      ∃ size, element.maxSize = some size ∧ bound = limit * (size + offsetWidth element) := by
  simpa only [Desc.maxSize] using vector_maxSize_eq_some_iff element limit bound

/-- A progressive list has no maximum exactly when its limit or element maximum is absent. -/
theorem progressiveList_maxSize_eq_none_iff (element : Desc) (limit : Option Nat) :
    (Desc.progressiveList element limit).maxSize = none ↔
      limit = none ∨ element.maxSize = none := by
  cases limit with
  | none => simp [Desc.maxSize]
  | some count =>
    cases hsize : element.maxSize <;> simp [Desc.maxSize, hsize]

/-- A progressive list's maximum uses its declared limit and element maximum. -/
theorem progressiveList_maxSize_eq_some_iff (element : Desc) (limit : Option Nat) (bound : Nat) :
    (Desc.progressiveList element limit).maxSize = some bound ↔
      ∃ count size, limit = some count ∧ element.maxSize = some size ∧
        bound = count * (size + offsetWidth element) := by
  simp only [Desc.maxSize, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨count, hcount, size, hsize, hbound⟩
    exact ⟨count, size, hcount, hsize, hbound.symm⟩
  · rintro ⟨count, size, hcount, hsize, hbound⟩
    exact ⟨count, hcount, size, hsize, hbound.symm⟩

/-- Fields have no combined maximum exactly when some field has no maximum. -/
theorem fieldsMaxSize_eq_none_iff (fields : List Desc) :
    Desc.fieldsMaxSize fields = none ↔ ∃ field ∈ fields, field.maxSize = none := by
  constructor
  · induction fields with
    | nil => simp [Desc.fieldsMaxSize]
    | cons field rest ih =>
      intro largest
      cases hfield : field.maxSize with
      | none => exact ⟨field, List.mem_cons_self, hfield⟩
      | some size =>
        cases hrest : Desc.fieldsMaxSize rest with
        | none =>
          obtain ⟨f, member, hmax⟩ := ih hrest
          exact ⟨f, List.mem_cons_of_mem _ member, hmax⟩
        | some remaining => simp [Desc.fieldsMaxSize, hfield, hrest] at largest
  · rintro ⟨field, member, hfield⟩
    cases largest : Desc.fieldsMaxSize fields with
    | none => rfl
    | some bound =>
      obtain ⟨size, hsize, _⟩ := le_fieldsMaxSize member largest
      simp [hfield] at hsize

/-- Options have no combined maximum exactly when some option has no maximum. -/
theorem optionsMaxSize_eq_none_iff (options : List Desc) :
    Desc.optionsMaxSize options = none ↔ ∃ option ∈ options, option.maxSize = none := by
  constructor
  · induction options with
    | nil => simp [Desc.optionsMaxSize]
    | cons option rest ih =>
      intro largest
      cases hoption : option.maxSize with
      | none => exact ⟨option, List.mem_cons_self, hoption⟩
      | some size =>
        cases hrest : Desc.optionsMaxSize rest with
        | none =>
          obtain ⟨o, member, hmax⟩ := ih hrest
          exact ⟨o, List.mem_cons_of_mem _ member, hmax⟩
        | some remaining => simp [Desc.optionsMaxSize, hoption, hrest] at largest
  · rintro ⟨option, member, hoption⟩
    cases largest : Desc.optionsMaxSize options with
    | none => rfl
    | some bound =>
      obtain ⟨size, hsize, _⟩ := le_optionsMaxSize member largest
      simp [hoption] at hsize

/-- A container has no maximum exactly when some field has no maximum. -/
theorem container_maxSize_eq_none_iff (names : List String) (fields : List Desc) :
    (Desc.container names fields).maxSize = none ↔
      ∃ field ∈ fields, field.maxSize = none := by
  simp only [Desc.maxSize, fieldsMaxSize_eq_none_iff]

/-- A progressive container has no maximum exactly when some field has no maximum. -/
theorem progressiveContainer_maxSize_eq_none_iff (active : List Bool) (names : List String)
    (fields : List Desc) :
    (Desc.progressiveContainer active names fields).maxSize = none ↔
      ∃ field ∈ fields, field.maxSize = none := by
  simp only [Desc.maxSize, fieldsMaxSize_eq_none_iff]

/-- A compatible union has no maximum exactly when some option has no maximum. -/
theorem compatibleUnion_maxSize_eq_none_iff (selectors : List Nat) (options : List Desc) :
    (Desc.compatibleUnion selectors options).maxSize = none ↔
      ∃ option ∈ options, option.maxSize = none := by
  simp only [Desc.maxSize, Option.map_eq_none_iff, optionsMaxSize_eq_none_iff]

/-! ## Equality of size bounds -/

/-- A byte list has equal bounds exactly when its limit is zero. -/
theorem byteList_minSize_eq_maxSize_iff (limit : Nat) :
    (Desc.byteList limit).maxSize = some (Desc.byteList limit).minSize ↔ limit = 0 := by
  simp only [Desc.minSize, Desc.maxSize, Option.some.injEq]

/-- A bitlist has equal bounds exactly when its limit is less than eight bits. -/
theorem bitList_minSize_eq_maxSize_iff (limit : Nat) :
    (Desc.bitList limit).maxSize = some (Desc.bitList limit).minSize ↔ limit < 8 := by
  simp only [Desc.minSize, Desc.maxSize, Option.some.injEq]
  omega

/-- A bounded progressive bitlist has equal bounds exactly below eight bits. -/
theorem progressiveBitList_minSize_eq_maxSize_iff (limit : Nat) :
    (Desc.progressiveBitList (some limit)).maxSize =
      some (Desc.progressiveBitList (some limit)).minSize ↔ limit < 8 := by
  simpa only [Desc.minSize, Desc.maxSize, Option.map_some] using
    bitList_minSize_eq_maxSize_iff limit

/-- A bounded vector has equal bounds exactly when empty or when its element bounds agree. -/
theorem vector_minSize_eq_maxSize_iff {element : Desc} {size : Nat}
    (largest : element.maxSize = some size) (length : Nat) :
    (Desc.vector element length).maxSize = some (Desc.vector element length).minSize ↔
      length = 0 ∨ element.minSize = size := by
  simp only [Desc.minSize, Desc.maxSize, largest, Option.map_some, Option.some.injEq]
  constructor
  · intro equal
    by_cases empty : length = 0
    · exact Or.inl empty
    · have h := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero empty) equal
      exact Or.inr (Nat.add_right_cancel h).symm
  · rintro (rfl | equal)
    · simp
    · rw [equal]

/-- A bounded list has equal bounds exactly when its limit or element size with offset is zero. -/
theorem list_minSize_eq_maxSize_iff {element : Desc} {size : Nat}
    (largest : element.maxSize = some size) (limit : Nat) :
    (Desc.list element limit).maxSize = some (Desc.list element limit).minSize ↔
      limit = 0 ∨ size + offsetWidth element = 0 := by
  simp only [Desc.minSize, Desc.maxSize, largest, Option.map_some, Option.some.injEq,
    Nat.mul_eq_zero]

/-- Field bounds agree exactly when the bounds of each field agree. -/
theorem fieldsMinSize_eq_fieldsMaxSize_iff :
    ∀ {fields : List Desc} {bound : Nat}, Desc.fieldsMaxSize fields = some bound →
      (Desc.fieldsMinSize fields = bound ↔
        ∀ field ∈ fields, field.maxSize = some field.minSize)
  | [], bound, largest => by
    simp only [Desc.fieldsMaxSize, Option.some.injEq] at largest
    subst bound
    simp [Desc.fieldsMinSize]
  | field :: rest, bound, largest => by
    simp only [Desc.fieldsMaxSize, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at largest
    obtain ⟨size, hsize, remaining, hremaining, rfl⟩ := largest
    have headLe := minSize_le_maxSize field hsize
    have restLe := fieldsMinSize_le_fieldsMaxSize hremaining
    have ih := fieldsMinSize_eq_fieldsMaxSize_iff (fields := rest) hremaining
    simp only [Desc.fieldsMinSize, List.mem_cons]
    constructor
    · intro equal f member
      rcases member with same | member
      · subst f
        have : field.minSize = size := by omega
        rw [this, hsize]
      · exact (ih.mp (by omega)) f member
    · intro each
      have headEq := Option.some.inj (hsize.symm.trans (each field (Or.inl rfl)))
      have restEq := ih.mpr (fun f member => each f (Or.inr member))
      omega

/-- A bounded container has equal bounds exactly when every field's bounds agree. -/
theorem container_minSize_eq_maxSize_iff {names : List String} {fields : List Desc}
    {bound : Nat} (largest : (Desc.container names fields).maxSize = some bound) :
    (Desc.container names fields).minSize = bound ↔
      ∀ field ∈ fields, field.maxSize = some field.minSize :=
  fieldsMinSize_eq_fieldsMaxSize_iff largest

/-- A bounded progressive container has equal bounds exactly when every field's bounds agree. -/
theorem progressiveContainer_minSize_eq_maxSize_iff {active : List Bool} {names : List String}
    {fields : List Desc} {bound : Nat}
    (largest : (Desc.progressiveContainer active names fields).maxSize = some bound) :
    (Desc.progressiveContainer active names fields).minSize = bound ↔
      ∀ field ∈ fields, field.maxSize = some field.minSize :=
  fieldsMinSize_eq_fieldsMaxSize_iff largest

private theorem optionsMinSize_eq_of_each {bound : Nat} (option : Desc) (rest : List Desc)
    (each : ∀ o ∈ (option :: rest), o.minSize = bound) :
    Desc.optionsMinSize (option :: rest) = bound := by
  induction rest generalizing option with
  | nil => simpa only [Desc.optionsMinSize] using each option List.mem_cons_self
  | cons next tail ih =>
    have headEq := each option List.mem_cons_self
    have tailEq := ih next (fun o member => each o (List.mem_cons_of_mem _ member))
    simp only [Desc.optionsMinSize, headEq, tailEq, Nat.min_self]

/-- Option bounds agree exactly when every option has both bounds equal to the combined maximum. -/
theorem optionsMinSize_eq_optionsMaxSize_iff {options : List Desc} {bound : Nat}
    (largest : Desc.optionsMaxSize options = some bound) :
    Desc.optionsMinSize options = bound ↔
      ∀ option ∈ options, option.minSize = bound ∧ option.maxSize = some bound := by
  constructor
  · intro equal option member
    obtain ⟨size, hsize, hle⟩ := le_optionsMaxSize member largest
    have low := optionsMinSize_le member
    have ordered := minSize_le_maxSize option hsize
    have : size = bound := by omega
    exact ⟨(by omega), hsize.trans (congrArg some this)⟩
  · intro each
    cases options with
    | nil =>
      simpa only [Desc.optionsMaxSize, Desc.optionsMinSize, Option.some.injEq] using largest
    | cons option rest =>
      exact optionsMinSize_eq_of_each option rest (fun o member => (each o member).1)

/-- A bounded union has equal bounds exactly when both bounds of each option are one byte less. -/
theorem compatibleUnion_minSize_eq_maxSize_iff {selectors : List Nat} {options : List Desc}
    {bound : Nat} (largest : (Desc.compatibleUnion selectors options).maxSize = some bound) :
    (Desc.compatibleUnion selectors options).minSize = bound ↔
      ∀ option ∈ options, option.minSize = bound - 1 ∧ option.maxSize = some (bound - 1) := by
  simp only [Desc.maxSize, Option.map_eq_some_iff] at largest
  obtain ⟨size, hsize, rfl⟩ := largest
  simp only [Desc.minSize, Nat.add_sub_cancel_left]
  have equal := optionsMinSize_eq_optionsMaxSize_iff hsize
  constructor
  · intro h
    exact equal.mp (by omega)
  · intro each
    have := equal.mpr each
    omega

end EthLib.Serialization.Ssz
