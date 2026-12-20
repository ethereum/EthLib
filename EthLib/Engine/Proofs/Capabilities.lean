module

public import EthLib.Engine.Capabilities
public import EthLib.Engine.Proofs.Json
import EthLib.Base.Proofs.Digits
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-!
# Proofs: `engine_exchangeCapabilities` and `engine_getClientVersionV1`

Every method name that EthLib lists has a version, and no name appears twice.

Each method answers what the node holds, once its request decodes.

Its parameters, and a version object whose code is two letters, read back from their JSON.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Serialization.JsonRpc

/-! ## Method names -/

/-- A list cut at an element that occurs in neither tail is cut in one way only. -/
private theorem append_cons_inj {α : Type} {c : α} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, l₁ ++ c :: r₁ = l₂ ++ c :: r₂ → c ∉ r₁ → c ∉ r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, h, _, _ => by simpa using h
  | [], b :: l₂, r₁, r₂, h, h₁, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ List.mem_append_right _ List.mem_cons_self) h₁
  | a :: l₁, [], r₁, r₂, h, _, h₂ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2.symm ▸ List.mem_append_right _ List.mem_cons_self) h₂
  | a :: l₁, b :: l₂, r₁, r₂, h, h₁, h₂ => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hl, hr⟩ := append_cons_inj h.2 h₁ h₂
    exact ⟨by rw [h.1, hl], hr⟩

/-- The decimal digits of a number hold no letter `V`. -/
private theorem V_not_mem_toDigits (n : Nat) : 'V' ∉ Nat.toDigits 10 n := fun h =>
  absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)

/-- The characters of a full method name. -/
private theorem toList_versionedMethod (method : String) (version : Nat) :
    (versionedMethod method version).toList =
      ("engine_".toList ++ method.toList) ++ 'V' :: Nat.toDigits 10 version := by
  simp [versionedMethod, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr]

/-- Two full method names are equal exactly when their methods and their versions are. -/
theorem versionedMethod_inj {method method' : String} {version version' : Nat} :
    versionedMethod method version = versionedMethod method' version' ↔
      method = method' ∧ version = version' := by
  constructor
  · intro h
    have h' := congrArg String.toList h
    rw [toList_versionedMethod, toList_versionedMethod] at h'
    obtain ⟨hl, hr⟩ := append_cons_inj h' (V_not_mem_toDigits _) (V_not_mem_toDigits _)
    refine ⟨String.toList_inj.mp (List.append_cancel_left hl), ?_⟩
    have := congrArg (Nat.ofDigitChars 10 · 0) hr
    simpa [Nat.ofDigitChars_ten_toDigits] using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A method of letters at a positive version has a full name of the expected form. -/
theorem isVersionedMethod_versionedMethod {method : String} {version : Nat}
    (hne : method ≠ "") (letters : method.toList.all Char.isAlpha = true) (pos : 0 < version) :
    IsVersionedMethod (versionedMethod method version) := by
  have hl : (versionedMethod method version).toList = 'e' :: 'n' :: 'g' :: 'i' :: 'n' :: 'e' ::
      '_' :: (method.toList ++ 'V' :: Nat.toDigits 10 version) := by
    rw [toList_versionedMethod]
    simp
  have hs : (method.toList ++ 'V' :: Nat.toDigits 10 version).reverse.span Char.isDigit =
      ((Nat.toDigits 10 version).reverse, 'V' :: method.toList.reverse) := by
    have hr : (method.toList ++ 'V' :: Nat.toDigits 10 version).reverse =
        (Nat.toDigits 10 version).reverse ++ 'V' :: method.toList.reverse := by
      simp
    rw [hr]
    exact List.span_append_cons (fun a ha =>
      Nat.isDigit_of_mem_toDigits (by decide) (by decide) (List.mem_reverse.mp ha)) (by decide)
  unfold IsVersionedMethod isVersionedMethod
  rw [hl]
  have hm : method.toList ≠ [] := by simpa [String.toList_eq_nil_iff] using hne
  have hhead : (Nat.toDigits 10 version).head?.any (· ≠ '0') = true := by
    obtain ⟨first, rest, eq, ne⟩ := Base.toDigits_head_ne_zero version pos
    simp [eq, ne]
  simp only [hs, List.getLast?_reverse, List.all_reverse, letters, hhead]
  simp [hm]

/-- Every element in the first half of `List.span` satisfies the predicate. -/
private theorem mem_span_fst {α : Type} {p : α → Bool} {l : List α} {x : α}
    (mem : x ∈ (l.span p).1) : p x = true := by
  have loop : ∀ (xs acc : List α), x ∈ (List.span.loop p xs acc).1 →
      x ∈ acc ∨ p x = true := by
    intro xs
    induction xs with
    | nil =>
      intro acc h
      exact .inl (List.mem_reverse.mp h)
    | cons a xs ih =>
      intro acc h
      cases pa : p a with
      | false =>
        simp only [List.span.loop, pa] at h
        exact .inl (List.mem_reverse.mp h)
      | true =>
        simp only [List.span.loop, pa] at h
        cases ih (a :: acc) h with
        | inl hacc =>
          cases hacc with
          | head => exact .inr pa
          | tail _ hacc => exact .inl hacc
        | inr hp => exact .inr hp
  exact (loop l [] mem).resolve_left (by simp)

/-- A name is versioned when it comes from a nonempty letter method and a positive version. -/
theorem isVersionedMethod_iff {name : String} :
    IsVersionedMethod name ↔
      ∃ method version, name = versionedMethod method version ∧ method ≠ "" ∧
        method.toList.all Char.isAlpha = true ∧ 0 < version := by
  constructor
  · intro valid
    unfold IsVersionedMethod isVersionedMethod at valid
    split at valid
    · rename_i rest hlist
      split at valid
      · rename_i digits methodRev hspan
        simp only [Bool.and_eq_true] at valid
        obtain ⟨⟨nonempty, letters⟩, nonzero⟩ := valid
        -- Every character in `digits` is an ASCII digit.
        have hdigits : ∀ c ∈ digits, c.isDigit = true := fun c hc =>
          mem_span_fst (by rw [hspan]; exact hc)
        have hrest : rest.reverse = digits ++ 'V' :: methodRev := by
          have h := List.span_fst_append_snd Char.isDigit rest.reverse
          rw [hspan] at h
          exact h.symm
        -- The last reversed digit is the leading decimal digit, which is nonzero.
        obtain ⟨d, hlast, hdne⟩ : ∃ d, digits.getLast? = some d ∧ d ≠ '0' := by
          cases hgl : digits.getLast? with
          | none => simp [hgl] at nonzero
          | some d => exact ⟨d, rfl, by simpa [hgl] using nonzero⟩
        obtain ⟨ds, hrev⟩ : ∃ ds, digits.reverse = d :: ds := by
          have hhead : digits.reverse.head? = some d := by
            rw [List.head?_reverse, hlast]
          cases hr : digits.reverse with
          | nil => simp [hr] at hhead
          | cons x ds =>
            simp only [hr, List.head?_cons, Option.some.injEq] at hhead
            exact ⟨ds, by rw [hhead]⟩
        have hd : d.isDigit = true := hdigits d (List.mem_reverse.mp (by simp [hrev]))
        have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc =>
          hdigits c (List.mem_reverse.mp (by simp [hrev, hc]))
        have htoDigits := Base.toDigits_ofDigitChars hd hdne hds
        have hpos : 0 < Nat.ofDigitChars 10 (d :: ds) 0 :=
          Nat.pos_of_ne_zero fun hzero => by
            rw [hzero, Nat.toDigits_of_lt_base (by decide)] at htoDigits
            exact hdne ((List.cons.inj htoDigits).1.symm.trans (by simp [Nat.digitChar_eq_zero]))
        refine ⟨String.ofList methodRev.reverse, Nat.ofDigitChars 10 (d :: ds) 0,
          ?_, ?_, ?_, hpos⟩
        · apply String.toList_inj.mp
          rw [toList_versionedMethod, htoDigits, hlist]
          have hrest' : rest = methodRev.reverse ++ 'V' :: d :: ds := by
            have h := congrArg List.reverse hrest
            simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, hrev] at h
            simpa [List.append_assoc] using h
          simp [hrest']
        · intro empty
          have hnil : methodRev = [] :=
            List.reverse_eq_nil_iff.mp (by simpa using congrArg String.toList empty)
          simp [hnil] at nonempty
        · simpa [List.all_reverse] using letters
      · cases valid
    · cases valid
  · rintro ⟨method, version, rfl, nonempty, letters, pos⟩
    exact isVersionedMethod_versionedMethod nonempty letters pos

/-- Every name that EthLib lists has a version, and no name appears twice. -/
theorem isVersionedMethod_specifiedMethods :
    (∀ name ∈ specifiedMethods, IsVersionedMethod name) ∧ specifiedMethods.Nodup := by
  refine ⟨?_, ?_⟩
  · intro name h
    simp only [specifiedMethods, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨⟨method, last⟩, hm, i, -, rfl⟩ := h
    have key : ∀ p ∈ methodVersions, p.1 ≠ "" ∧ p.1.toList.all Char.isAlpha = true := by
      decide
    exact isVersionedMethod_versionedMethod (key _ hm).1 (key _ hm).2 (Nat.succ_pos i)
  · have hd : methodVersions.Pairwise fun a b => a.1 ≠ b.1 := by decide
    unfold specifiedMethods
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun ⟨method, last⟩ _ => ?_, hd.imp fun {a b} hab => ?_⟩
    · simp only [List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun hij h =>
        hij (by have := (versionedMethod_inj.mp h).2; omega)
    · obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      simp only [List.mem_map]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
      exact hab (versionedMethod_inj.mp h).1

/-- The name of the method, which has no version, is not of the versioned form. -/
theorem not_isVersionedMethod_exchangeCapabilities :
    ¬ IsVersionedMethod "engine_exchangeCapabilities" := by
  decide

/-- The list does not hold `engine_exchangeCapabilities`, as step 3 of the method requires. -/
theorem exchangeCapabilities_not_mem_specifiedMethods :
    "engine_exchangeCapabilities" ∉ specifiedMethods := by
  intro h
  exact not_isVersionedMethod_exchangeCapabilities
    (isVersionedMethod_specifiedMethods.1 "engine_exchangeCapabilities" h)

/-- No two entries of the table name the same method. -/
private theorem methodVersions_pairwise : methodVersions.Pairwise fun a b => a.1 ≠ b.1 := by
  decide

/-- In a list of distinct keys, a key looks up a value exactly when the pair is in the list. -/
private theorem lookup_eq_some_iff {k : String} {x : Nat} :
    ∀ {l : List (String × Nat)}, l.Pairwise (fun a b => a.1 ≠ b.1) →
      (l.lookup k = some x ↔ (k, x) ∈ l)
  | [], _ => by simp
  | (a, b) :: t, h => by
    rw [List.pairwise_cons] at h
    by_cases hk : k = a
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, List.mem_cons,
        Prod.mk.injEq, true_and]
      constructor
      · rintro rfl
        exact Or.inl rfl
      · rintro (rfl | hm)
        · rfl
        · exact absurd rfl (h.1 (k, x) hm)
    · have hb : (k == a) = false := by simpa using hk
      simp [List.lookup_cons, hb, hk, lookup_eq_some_iff h.2]

/-- The list holds a method at a version exactly when EthLib defines it up to that version. -/
theorem mem_specifiedMethods {method : String} {version : Nat} :
    versionedMethod method version ∈ specifiedMethods ↔
      ∃ last, methodVersions.lookup method = some last ∧ 1 ≤ version ∧ version ≤ last := by
  simp only [specifiedMethods, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨m, last⟩, hm, i, hi, h⟩
    obtain ⟨rfl, rfl⟩ := versionedMethod_inj.mp h
    exact ⟨last, (lookup_eq_some_iff methodVersions_pairwise).mpr hm, by omega, by omega⟩
  · rintro ⟨last, hl, h1, h2⟩
    refine ⟨(method, last), (lookup_eq_some_iff methodVersions_pairwise).mp hl, version - 1,
      by omega, ?_⟩
    exact versionedMethod_inj.mpr ⟨rfl, by omega⟩

/-- The table reads a full name back to its version, and only a name in the list. -/
theorem methodVersion_eq_some_iff {method name : String} {version : Nat} :
    methodVersion method name = some version ↔
      name = versionedMethod method version ∧
        ∃ last, methodVersions.lookup method = some last ∧ 1 ≤ version ∧ version ≤ last := by
  unfold methodVersion
  rcases hl : methodVersions.lookup method with _ | last
  · simp
  · simp only [Option.map_eq_some_iff, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hp := List.find?_some hi
      have hm := List.mem_of_find?_eq_some hi
      simp only [beq_iff_eq, List.mem_range] at hp hm
      exact ⟨hp.symm, by omega, by omega⟩
    · rintro ⟨rfl, h1, h2⟩
      let p := fun i => versionedMethod method (i + 1) == versionedMethod method version
      have hsome : ((List.range last).find? p).isSome := List.find?_isSome.mpr
        ⟨version - 1, List.mem_range.mpr (by omega),
          beq_iff_eq.mpr (versionedMethod_inj.mpr ⟨rfl, by omega⟩)⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
      have hp := List.find?_some hj
      simp only [p, beq_iff_eq, versionedMethod_inj, true_and] at hp
      exact ⟨j, hj, hp⟩

/-- The versions of `engine_newPayload` are 1 to 5. -/
theorem specifiedMethods_newPayload {version : Nat} :
    versionedMethod "newPayload" version ∈ specifiedMethods ↔ 1 ≤ version ∧ version ≤ 5 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "newPayload" = some 5 by decide]
  simp only [Option.some.injEq, exists_eq_left']

/-- The versions of `engine_forkchoiceUpdated` are 1 to 4. -/
theorem specifiedMethods_forkchoiceUpdated {version : Nat} :
    versionedMethod "forkchoiceUpdated" version ∈ specifiedMethods ↔
      1 ≤ version ∧ version ≤ 4 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "forkchoiceUpdated" = some 4 by decide]
  simp only [Option.some.injEq, exists_eq_left']

/-- The versions of `engine_getPayload` are 1 to 6. -/
theorem specifiedMethods_getPayload {version : Nat} :
    versionedMethod "getPayload" version ∈ specifiedMethods ↔ 1 ≤ version ∧ version ≤ 6 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "getPayload" = some 6 by decide]
  simp only [Option.some.injEq, exists_eq_left']

/-- The versions of `engine_getPayloadBodiesByHash` are 1 and 2. -/
theorem specifiedMethods_getPayloadBodiesByHash {version : Nat} :
    versionedMethod "getPayloadBodiesByHash" version ∈ specifiedMethods ↔
      1 ≤ version ∧ version ≤ 2 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "getPayloadBodiesByHash" = some 2 by decide]
  simp only [Option.some.injEq, exists_eq_left']

/-- The versions of `engine_getPayloadBodiesByRange` are 1 and 2. -/
theorem specifiedMethods_getPayloadBodiesByRange {version : Nat} :
    versionedMethod "getPayloadBodiesByRange" version ∈ specifiedMethods ↔
      1 ≤ version ∧ version ≤ 2 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "getPayloadBodiesByRange" = some 2 by decide]
  simp only [Option.some.injEq, exists_eq_left']

/-- The versions of `engine_getBlobs` are 1 to 4. -/
theorem specifiedMethods_getBlobs {version : Nat} :
    versionedMethod "getBlobs" version ∈ specifiedMethods ↔ 1 ≤ version ∧ version ≤ 4 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "getBlobs" = some 4 by decide]
  simp only [Option.some.injEq, exists_eq_left']

/-- The only version of `engine_exchangeTransitionConfiguration` is 1. -/
theorem specifiedMethods_exchangeTransitionConfiguration {version : Nat} :
    versionedMethod "exchangeTransitionConfiguration" version ∈ specifiedMethods ↔
      version = 1 := by
  rw [mem_specifiedMethods,
    show methodVersions.lookup "exchangeTransitionConfiguration" = some 1 by decide]
  simp only [Option.some.injEq, exists_eq_left']
  omega

/-- The only version of `engine_getClientVersion` is 1. -/
theorem specifiedMethods_getClientVersion {version : Nat} :
    versionedMethod "getClientVersion" version ∈ specifiedMethods ↔ version = 1 := by
  rw [mem_specifiedMethods, show methodVersions.lookup "getClientVersion" = some 1 by decide]
  simp only [Option.some.injEq, exists_eq_left']
  omega

/-! ## `engine_exchangeCapabilities` -/

/-- Reading each string of a list as itself succeeds with the list. -/
private theorem mapM_ok (l : List String) :
    l.mapM (fun x => (Except.ok x : Read String)) = .ok l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]

/-- A list of names reads back from the parameters that hold it. -/
theorem exchangeCapabilitiesParams_json (methods : List String) :
    exchangeCapabilitiesParams (exchangeCapabilitiesParamsJson methods) = .ok methods := by
  simp [exchangeCapabilitiesParams, exchangeCapabilitiesParamsJson, paramsArray, array_listJson,
    string, mapM_ok, Json.lift, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The method succeeds exactly when the request decodes, and then answers the supported names.
-/
theorem exchangeCapabilities_eq_ok_iff {supported r : List String} {params : Lean.Json} :
    exchangeCapabilities supported params = .ok r ↔
      r = supported ∧ ∃ methods, exchangeCapabilitiesParams params = .ok methods := by
  unfold exchangeCapabilities
  rcases exchangeCapabilitiesParams params with e | m <;>
    simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- The request that a consensus node writes gets the names that the execution node supports. -/
theorem exchangeCapabilities_paramsJson (supported methods : List String) :
    exchangeCapabilities supported (exchangeCapabilitiesParamsJson methods) = .ok supported :=
  exchangeCapabilities_eq_ok_iff.mpr ⟨rfl, methods, exchangeCapabilitiesParams_json methods⟩

/-! ## `engine_getClientVersionV1` -/

/-- A version object whose code is two letters reads back from its JSON. -/
theorem clientVersionOfJson_json (v : ClientVersion) (h : IsClientCode v.code) :
    clientVersionOfJson (clientVersionJson v) = .ok v := by
  have hd : [("code", Lean.Json.str v.code), ("name", .str v.name),
      ("version", .str v.version), ("commit", dataJson v.commit.toList)].Pairwise
      fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := fields_mkObj "clientVersion" hd (by simp [dataJson])
  have hex : hasExactly fs clientVersionFields = true := hasExactly_of_perm hp
  have r1 := field_of_perm (what := "clientVersion") hp hd (List.mem_cons_self ..)
  have r2 := field_of_perm (what := "clientVersion") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have r3 := field_of_perm (what := "clientVersion") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have r4 := field_of_perm (what := "clientVersion") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
  have hc : decide (IsClientCode v.code) = true := decide_eq_true h
  unfold clientVersionOfJson clientVersionJson
  simp only [hfs, hex, r1, r2, r3, r4, hc, string, fixedBytes_dataJson, Json.liftM_ok, bind,
    Except.bind, pure, Except.pure, ite_true]

/-- A JSON value reads as a version object exactly when it is an object of the form below. -/
theorem clientVersionOfJson_eq_ok_iff {j : Lean.Json} {v : ClientVersion} :
    -- The value `j` reads as the version object `v`.
    clientVersionOfJson j = .ok v ↔
      -- It is an object, and `fs` are its members, where a member whose value is `null` is absent.
      ∃ fs, fields "clientVersion" j = .ok fs ∧
        -- Each of `code`, `name`, `version` and `commit` occurs once, and no other member occurs.
        hasExactly fs ["code", "name", "version", "commit"] = true ∧
        -- The code of `v` is two ASCII letters, in either case.
        IsClientCode v.code ∧
        -- The member `code` is the code of `v` as a string.
        fs.lookup "code" = some (.str v.code) ∧
        -- The member `name` is the name of `v` as a string.
        fs.lookup "name" = some (.str v.name) ∧
        -- The member `version` is the version of `v` as a string.
        fs.lookup "version" = some (.str v.version) ∧
        -- The member `commit` is `0x` and 8 lowercase hex digits, two for each of its 4 bytes.
        fs.lookup "commit" = some (.str (hexString v.commit.toList)) := by
  unfold clientVersionOfJson clientVersionFields
  simp only [bind_ok_iff, Json.liftM_eq_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  by_cases hex : hasExactly fs ["code", "name", "version", "commit"] = true
  · rw [and_iff_right hex]
    simp only [hex, ↓reduceIte, bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff,
      string_eq_ok_iff]
    obtain ⟨code, name, version, commit⟩ := v
    constructor
    · rintro ⟨_, hc, code, rfl, h⟩
      by_cases hcc : IsClientCode code
      · simp only [decide_eq_true hcc, ↓reduceIte, bind_ok_iff, Json.liftM_eq_ok_iff,
          field_eq_ok_iff, string_eq_ok_iff, fixedBytes_false_eq_ok_iff, pure, Except.pure,
          Except.ok.injEq] at h
        obtain ⟨_, hn, name, rfl, _, hv, version, rfl, _, hm, commit, rfl, he⟩ := h
        cases he
        exact ⟨hcc, hc, hn, hv, hm⟩
      -- A code that is not two letters fails with an invalid parameter.
      · simp [decide_eq_false hcc, bind, Except.bind] at h
    · rintro ⟨hcc, hc, hn, hv, hm⟩
      refine ⟨_, hc, code, rfl, ?_⟩
      simp only [decide_eq_true hcc, ↓reduceIte,
        bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff, string_eq_ok_iff,
        fixedBytes_false_eq_ok_iff, pure, Except.pure, Except.ok.injEq]
      exact ⟨_, hn, name, rfl, _, hv, version, rfl, _, hm, commit, rfl, rfl⟩
  -- Any other set of members fails with an invalid parameter, never with a version object.
  · simp only [hex, Bool.false_eq_true, ↓reduceIte]
    simp [bind, Except.bind]

/-- A version object that decodes has a code of two letters. -/
theorem isClientCode_of_clientVersionOfJson {j : Lean.Json} {v : ClientVersion}
    (h : clientVersionOfJson j = .ok v) : IsClientCode v.code :=
  let ⟨_, _, _, code, _⟩ := clientVersionOfJson_eq_ok_iff.mp h
  code

/-- The method succeeds exactly on one parameter that decodes, and then answers its own object.
-/
theorem getClientVersion_eq_ok_iff {own : ClientVersion} {r : List ClientVersion}
    {params : Lean.Json} :
    getClientVersion own params = .ok r ↔
      r = [own] ∧ ∃ j v, params = .arr #[j] ∧ clientVersionOfJson j = .ok v := by
  unfold getClientVersion
  constructor
  · intro h
    cases params with
    | arr items =>
      simp only [paramsArray, bind, Except.bind, pure, Except.pure] at h
      match hi : items.toList, h with
      | [j], h =>
        simp only [Json.liftM_ok] at h
        rcases hj : clientVersionOfJson j with e | v
        · simp [hj] at h
        · simp only [hj, Except.ok.injEq] at h
          refine ⟨h.symm, j, v, ?_, hj⟩
          congr 1
          exact Array.toList_inj.mp hi
      | [], h => simp [Json.liftM_ok, Json.invalid_eq] at h
      | _ :: _ :: _, h => simp [Json.liftM_ok, Json.invalid_eq] at h
    | _ => simp [paramsArray, bind, Except.bind] at h
  · rintro ⟨rfl, j, v, rfl, hj⟩
    simp [paramsArray, hj, bind, Except.bind, pure, Except.pure]

/-- The request that a consensus node writes gets the object of the execution node alone. -/
theorem getClientVersion_paramsJson (own v : ClientVersion) (h : IsClientCode v.code) :
    getClientVersion own (getClientVersionParamsJson v) = .ok [own] :=
  getClientVersion_eq_ok_iff.mpr ⟨rfl, _, v, rfl, clientVersionOfJson_json v h⟩

end EthLib.Engine
