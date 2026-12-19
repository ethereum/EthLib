module

public import EthLib.Consensus.BuilderApi.AuthData
public import EthLib.Networking.Proofs.Encoding.IpAddress
public import EthLib.Base.Proofs.Bytes
public import EthLib.Base.Proofs.Digits
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the default data of a builder from its URL

Two URLs whose hosts are IPv6 literals give the same data exactly when they name the same address.

More generally, two URLs that give the same data have the same host.

A URL reads past its scheme exactly when it starts with an RFC 3986 §3.1 scheme and `://`.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open EthLib.Networking.Encoding.IpAddress
open EthLib.Networking.Proofs.Encoding.IpAddress

/-! ## The scheme of a URL -/

/-- A scheme character is never a colon. -/
private theorem ne_colon_of_scheme {x : Char}
    (hx : x.isAlphanum = true ∨ x = '+' ∨ x = '-' ∨ x = '.') : x ≠ ':' := by
  rintro rfl
  revert hx
  decide

/-- A URL reads past its scheme exactly when it starts with an RFC 3986 §3.1 scheme and `://`. -/
theorem afterScheme_eq_some_iff (cs rest : List Char) :
    afterScheme cs = some rest ↔ ∃ c scheme, c.isAlpha = true ∧
      (∀ x ∈ scheme, x.isAlphanum = true ∨ x = '+' ∨ x = '-' ∨ x = '.') ∧
      cs = c :: scheme ++ ':' :: '/' :: '/' :: rest := by
  constructor
  · intro h
    unfold afterScheme at h
    split at h
    · rename_i c scheme rest' hspan
      have hcs := List.span_fst_append_snd (fun x => decide (x ≠ ':')) cs
      rw [hspan] at hcs
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true, isSchemeChar, Bool.or_eq_true,
          decide_eq_true_eq] at hok
        refine ⟨c, scheme, hok.1, fun x hx => ?_, hcs.symm⟩
        rcases hok.2 x hx with ((h | h) | h) | h <;> simp [h]
      · cases h
    · cases h
  · rintro ⟨c, scheme, hc, hs, rfl⟩
    have hne : ∀ x ∈ c :: scheme, x ≠ ':' := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rintro rfl; revert hc; decide
      · exact ne_colon_of_scheme (hs x hx)
    unfold afterScheme
    rw [show c :: scheme ++ ':' :: '/' :: '/' :: rest =
      (c :: scheme) ++ ':' :: ('/' :: '/' :: rest) from rfl,
      List.span_append_cons (by simpa using hne) (by decide)]
    have hall : scheme.all isSchemeChar = true := by
      simp only [List.all_eq_true, isSchemeChar, Bool.or_eq_true, decide_eq_true_eq]
      intro x hx
      rcases hs x hx with h | h | h | h <;> simp [h]
    simp [hc, hall]

/-! ## The bytes of the default data -/

/-- Only an opening bracket lowercases to an opening bracket. -/
private theorem eq_of_toLower_eq_bracket {c : Char} (h : c.toLower = '[') : c = '[' := by
  unfold Char.toLower at h
  split at h
  · rename_i hc
    have := congrArg (fun c : Char => c.val.toNat) h
    simp only [UInt32.le_iff_toNat_le, ge_iff_le] at hc
    simp only [UInt32.toNat_add] at this
    have h1 : ('A' : Char).val.toNat = 65 := rfl
    have h2 : ('Z' : Char).val.toNat = 90 := rfl
    have h3 : ('a' : Char).val - ('A' : Char).val = 32 := rfl
    have h4 : ('[' : Char).val.toNat = 91 := rfl
    rw [h3, h4] at this
    rw [h1, h2] at hc
    have h5 : c.toNat = c.val.toNat := rfl
    simp at this
    omega
  · exact h

/-- A name that a URL gives as its host is not empty and does not start with a bracket. -/
theorem urlHost_name_spec {url : String} {text : String} (h : urlHost url = .ok (.name text)) :
    text.toList ≠ [] ∧ text.toList.head? ≠ some '[' := by
  unfold urlHost at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · split at h
        · simp only [pure, Except.pure] at h
          split at h <;> cases h
        · cases h
      · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · rename_i hne hall
            injection h with h
            injection h with h
            subst h
            simp only [String.toList_ofList, ne_eq, List.map_eq_nil_iff]
            refine ⟨hne, ?_⟩
            obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
            rw [hct] at hall ⊢
            intro hc
            simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hc
            have := (List.all_eq_true.1 hall) c List.mem_cons_self
            rw [eq_of_toLower_eq_bracket hc] at this
            exact absurd this (by decide)
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The first part of a split has at most as many elements as the list. -/
private theorem length_span_fst_le {α : Type} (p : α → Bool) (l : List α) :
    (l.span p).1.length ≤ l.length := by
  have whole := congrArg List.length (List.span_fst_append_snd p l)
  rw [List.length_append] at whole
  omega

/-- A name that a URL gives as its host has at most as many characters as the URL. -/
theorem urlHost_name_length_le {url text : String} (h : urlHost url = .ok (.name text)) :
    text.toList.length ≤ url.toList.length := by
  unfold urlHost at h
  split at h
  · rename_i rest scheme
    -- What follows the scheme has at most as many characters as the URL.
    have short : rest.length ≤ url.toList.length := by
      obtain ⟨c, scheme, -, -, whole⟩ := (afterScheme_eq_some_iff _ _).mp scheme
      rw [whole]
      simp only [List.length_cons, List.length_append]
      omega
    dsimp only at h
    split at h
    · split at h
      · split at h
        · simp only [pure, Except.pure] at h
          split at h <;> cases h
        · cases h
      · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · injection h with h
            injection h with h
            subst h
            simp only [String.toList_ofList, List.length_map]
            refine Nat.le_trans (length_span_fst_le _ _) ?_
            rw [List.length_reverse]
            refine Nat.le_trans (List.takeWhile_sublist _).length_le ?_
            rw [List.length_reverse]
            exact Nat.le_trans (List.takeWhile_sublist _).length_le short
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Each character of the compressed text of an IPv6 address is ASCII. -/
theorem compressIpv6_ascii (address : Vector UInt16 8) :
    ∀ c ∈ (compressIpv6 false address).toList, c.toNat < 128 := by
  intro c hc
  rcases mem_compressIpv6 hc with ⟨g, hg⟩ | rfl | hd | rfl
  · exact (mem_hexGroup hg).2
  · decide
  · have := Char.isDigit_iff_toNat.mp hd
    have nine : '9'.toNat = 57 := rfl
    omega
  · decide

/-- Lists of ASCII characters with the same byte values are equal. -/
private theorem map_toUInt8_injective : ∀ {xs ys : List Char}, (∀ c ∈ xs, c.toNat < 128) →
    (∀ c ∈ ys, c.toNat < 128) →
    xs.map (fun c => c.toNat.toUInt8) = ys.map (fun c => c.toNat.toUInt8) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx' := hx x List.mem_cons_self
    have hy' := hy y List.mem_cons_self
    have hxy : x.toNat = y.toNat := by
      have := congrArg UInt8.toNat h.1
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at this
      omega
    rw [Char.toNat_inj.1 hxy, map_toUInt8_injective (fun c hc => hx c (List.mem_cons_of_mem _ hc))
      (fun c hc => hy c (List.mem_cons_of_mem _ hc)) h.2]

/-- Two lists of ASCII characters with the same bytes are equal. -/
theorem asciiBytes_injective {xs ys : List Char} (hx : ∀ c ∈ xs, c.toNat < 128)
    (hy : ∀ c ∈ ys, c.toNat < 128) (h : asciiBytes xs = asciiBytes ys) : xs = ys := by
  simp only [asciiBytes, ByteArray.mk.injEq] at h
  exact map_toUInt8_injective hx hy (by simpa using congrArg Array.toList h)

/-- The text of an IPv6 host in brackets is ASCII. -/
theorem bracketed_ascii (address : Vector UInt16 8) :
    ∀ c ∈ '[' :: (compressIpv6 false address).toList ++ [']'], c.toNat < 128 := by
  intro c hc
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | hc | rfl
  · decide
  · exact compressIpv6_ascii address c hc
  · decide

/-- The default data of a URL whose host is an IPv6 literal is its bracketed compressed text. -/
theorem defaultAuthData_of_ipv6 {url : String} {address : Vector UInt16 8}
    (host : urlHost url = .ok (.ipv6 address)) :
    defaultAuthData url =
      .ok (asciiBytes ('[' :: (compressIpv6 false address).toList ++ [']'])) := by
  have hall : ('[' :: (compressIpv6 false address).toList ++ [']']).all (·.toNat < 128) = true :=
    List.all_eq_true.2 fun c hc => decide_eq_true (bracketed_ascii address c hc)
  simp only [defaultAuthData, host, bind, Except.bind, hall, ite_true, pure, Except.pure]

/-- The text of a host whose bytes are the default data. -/
private def hostText : UrlHost → List Char
  | .name text => text.toList
  | .ipv6 address => '[' :: (compressIpv6 false address).toList ++ [']']

/-- The default data is the bytes of the ASCII text of the host. -/
private theorem defaultAuthData_eq_ok {url : String} {data : ByteArray}
    (h : defaultAuthData url = .ok data) :
    ∃ host, urlHost url = .ok host ∧ (∀ c ∈ hostText host, c.toNat < 128) ∧
      data = asciiBytes (hostText host) := by
  unfold defaultAuthData at h
  cases hu : urlHost url with
  | error e =>
    rw [hu] at h
    cases h
  | ok host =>
    rw [hu] at h
    have key : ∀ text : List Char,
        (if text.all (·.toNat < 128) = true then Except.ok (asciiBytes text)
          else Except.error AuthDataError.nonAscii) = Except.ok data →
        (∀ c ∈ text, c.toNat < 128) ∧ data = asciiBytes text := by
      intro text h
      split at h
      · rename_i hall
        injection h with h
        exact ⟨fun c hc => by simpa using List.all_eq_true.1 hall c hc, h.symm⟩
      · cases h
    refine ⟨host, rfl, ?_⟩
    cases host with
    | name t => exact key _ h
    | ipv6 a => exact key ('[' :: (compressIpv6 false a).toList ++ [']']) h

/-- The default data is the bytes of a nonempty ASCII text. -/
theorem defaultAuthData_spec {url : String} {data : ByteArray}
    (h : defaultAuthData url = .ok data) :
    ∃ text : List Char, text ≠ [] ∧ (∀ c ∈ text, c.toNat < 128) ∧ data = asciiBytes text := by
  obtain ⟨host, hu, hascii, rfl⟩ := defaultAuthData_eq_ok h
  refine ⟨_, ?_, hascii, rfl⟩
  cases host with
  | name t => exact (urlHost_name_spec hu).1
  | ipv6 a => simp [hostText]

/-- Two URLs whose hosts are IPv6 literals give the same data exactly when the addresses match.

So every spelling of an address signs the same bytes, and two different addresses never do. -/
theorem defaultAuthData_eq_iff_of_ipv6 {url url' : String} {address address' : Vector UInt16 8}
    (host : urlHost url = .ok (.ipv6 address)) (host' : urlHost url' = .ok (.ipv6 address')) :
    defaultAuthData url = defaultAuthData url' ↔ address = address' := by
  rw [defaultAuthData_of_ipv6 host, defaultAuthData_of_ipv6 host']
  constructor
  · intro h
    injection h with h
    have h := asciiBytes_injective (bracketed_ascii address) (bracketed_ascii address') h
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_cancel_right_eq] at h
    exact compressIpv6_injective false (String.toList_inj.1 h)
  · rintro rfl
    rfl

/-- The default data, when a URL gives it, is never empty. -/
theorem defaultAuthData_nonempty {url : String} {data : ByteArray}
    (h : defaultAuthData url = .ok data) : 0 < data.size := by
  obtain ⟨text, hne, -, rfl⟩ := defaultAuthData_spec h
  simpa [asciiBytes, ByteArray.size, List.length_pos_iff] using hne

/-- A text has at most as many characters as its UTF-8 bytes. -/
private theorem length_le_utf8ByteSize :
    ∀ cs : List Char, cs.length ≤ (String.ofList cs).utf8ByteSize
  | [] => by simp
  | c :: cs => by
    have rest := length_le_utf8ByteSize cs
    have pos := c.utf8Size_pos
    have split : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
      apply String.toList_inj.mp
      simp
    rw [split, String.utf8ByteSize_append, String.utf8ByteSize_singleton, List.length_cons]
    omega

/-- The default data of a URL has at most the larger of the bytes of the URL and 41 bytes.

A name as host has at most the bytes of the URL.

An IPv6 host has at most 41: the 39 characters of the longest compressed address, and brackets.
-/
theorem defaultAuthData_size_le {url : String} {data : ByteArray}
    (h : defaultAuthData url = .ok data) : data.size ≤ max url.utf8ByteSize 41 := by
  obtain ⟨host, found, -, rfl⟩ := defaultAuthData_eq_ok h
  simp only [asciiBytes, ByteArray.size, List.size_toArray, List.length_map]
  cases host with
  | name text =>
    have chars := urlHost_name_length_le found
    have bytes : url.toList.length ≤ url.utf8ByteSize := by
      simpa using length_le_utf8ByteSize url.toList
    simp only [hostText]
    omega
  | ipv6 address =>
    have := length_compressIpv6_le address
    simp only [hostText, List.length_cons, List.length_append, List.length_nil]
    omega

/-- Each byte of the default data is ASCII. -/
theorem defaultAuthData_ascii {url : String} {data : ByteArray}
    (h : defaultAuthData url = .ok data) : ∀ byte ∈ data.data, byte < 128 := by
  obtain ⟨text, -, hascii, rfl⟩ := defaultAuthData_spec h
  intro byte hb
  simp only [asciiBytes, List.mem_toArray, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have := hascii c hc
  rw [UInt8.lt_iff_toNat_lt]
  have h128 : (128 : UInt8).toNat = 128 := rfl
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', h128]
  omega

/-- Two URLs that give the same default data have the same host. -/
theorem urlHost_eq_of_defaultAuthData_eq {url url' : String} {data : ByteArray}
    (h : defaultAuthData url = .ok data) (h' : defaultAuthData url' = .ok data) :
    urlHost url = urlHost url' := by
  obtain ⟨host, hu, hascii, rfl⟩ := defaultAuthData_eq_ok h
  obtain ⟨host', hu', hascii', hdata⟩ := defaultAuthData_eq_ok h'
  have htext := asciiBytes_injective hascii hascii' hdata
  rw [hu, hu']
  congr 1
  cases host with
  | name t =>
    cases host' with
    | name t' => rw [String.toList_inj.1 htext]
    | ipv6 a' =>
      exact absurd (by simp only [hostText] at htext; rw [htext]; rfl) (urlHost_name_spec hu).2
  | ipv6 a =>
    cases host' with
    | name t' =>
      exact absurd (by simp only [hostText] at htext; rw [← htext]; rfl)
        (urlHost_name_spec hu').2
    | ipv6 a' =>
      simp only [hostText, List.cons_append, List.cons.injEq, true_and,
        List.append_cancel_right_eq] at htext
      rw [compressIpv6_injective false (String.toList_inj.1 htext)]

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem AuthDataError.code_injective (e₁ e₂ : AuthDataError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective AuthDataError.code

end EthLib.Consensus.BuilderApi
