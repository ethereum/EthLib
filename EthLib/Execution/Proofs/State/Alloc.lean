module

public import EthLib.Execution.State.Alloc

/-!
# Proofs: the state that a list of accounts holds

A list of accounts makes a state exactly when no address comes twice.

The state then holds each account of the list, with the hash of its code, and its storage.

It holds no other account.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- An insertion at another key leaves the value at a key unchanged. -/
private theorem getElem?_insert_ne {β : Type} (m : Std.ExtTreeMap Address β) (k : Address)
    (v : β) (a : Address) (h : k ≠ a) : (m.insert k v)[a]? = m[a]? := by
  rw [Std.ExtTreeMap.getElem?_insert]
  simp [h]

/-- The state of a list of accounts is the fold of its additions from the empty state. -/
private theorem ofAllocEntries_eq (entries : List AllocEntry) :
    ofAllocEntries entries =
        entries.foldlM addAllocEntry { accounts := ∅, storage := ∅, code := ∅ } := rfl

/-- An addition that succeeds takes a new address and inserts the account and its storage. -/
private theorem addAllocEntry_eq_ok {state state' : State} {entry : AllocEntry}
    (h : addAllocEntry state entry = .ok state') :
    entry.address ∉ state.accounts ∧
      state'.accounts = state.accounts.insert entry.address
        { nonce := entry.nonce, balance := entry.balance, codeHash := keccak256 entry.code } ∧
      state'.storage = state.storage.insert entry.address (.ofList entry.storage) := by
  unfold addAllocEntry at h
  by_cases hm : entry.address ∈ state.accounts
  · simp [hm] at h
    cases h
  · simp only [hm, ite_false] at h
    have h' := Except.ok.inj h
    subst h'
    exact ⟨hm, rfl, rfl⟩

/-- An addition at a new address succeeds. -/
private theorem addAllocEntry_ok_of_not_mem {state : State} {entry : AllocEntry}
    (h : entry.address ∉ state.accounts) : ∃ state', addAllocEntry state entry = .ok state' := by
  unfold addAllocEntry
  simp only [h, ite_false]
  exact ⟨_, rfl⟩

/-- The fold succeeds exactly when no address comes twice or is already in the state. -/
private theorem foldlM_addAllocEntry_isOk_iff (entries : List AllocEntry) (state : State) :
    (entries.foldlM addAllocEntry state).isOk ↔
      (entries.map (·.address)).Nodup ∧ ∀ e ∈ entries, e.address ∉ state.accounts := by
  induction entries generalizing state with
  | nil => simp [Except.isOk, Except.toBool, pure, Except.pure]
  | cons e l ih =>
    rw [List.foldlM_cons]
    by_cases hm : e.address ∈ state.accounts
    · have : addAllocEntry state e = .error (.repeatedAddress e.address) := by
        unfold addAllocEntry; simp [hm]; rfl
      rw [this]
      simp only [bind, Except.bind, Except.isOk, Except.toBool, Bool.false_eq_true, false_iff]
      intro hc
      exact hc.2 e (List.mem_cons_self ..) hm
    · obtain ⟨s', hs'⟩ := addAllocEntry_ok_of_not_mem hm
      obtain ⟨-, h1, -⟩ := addAllocEntry_eq_ok hs'
      rw [hs']
      simp only [bind, Except.bind]
      rw [ih]
      rw [h1]
      simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons, forall_eq_or_imp,
        Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      constructor
      · rintro ⟨hn, h⟩
        refine ⟨⟨?_, hn⟩, hm, fun x hx => fun hx' => h x hx (Or.inr hx')⟩
        rintro ⟨x, hx, hxe⟩
        exact h x hx (Or.inl hxe.symm)
      · rintro ⟨⟨hnot, hn⟩, -, h⟩
        refine ⟨hn, fun x hx => ?_⟩
        rintro (hxe | hx')
        · exact hnot ⟨x, hx, hxe.symm⟩
        · exact h x hx hx'

/-- A successful fold keeps the old accounts, holds each entry and adds no other address. -/
private theorem foldlM_addAllocEntry_ok (entries : List AllocEntry) (state final : State)
    -- Adding the entries one by one to `state` succeeds with the state `final`.
    (h : entries.foldlM addAllocEntry state = .ok final) :
    -- The next two facts hold for each address `a` with an account in `state`.
    (∀ a ∈ state.accounts,
      -- The account at `a` stays.
      final.accounts[a]? = state.accounts[a]? ∧
      -- The storage at `a` stays.
      final.storage[a]? = state.storage[a]?) ∧
    -- The next two facts hold for each entry `e`.
    (∀ e ∈ entries,
      -- The address of `e` holds an account with the nonce, balance and code hash of `e`.
      final.accounts[e.address]? =
          some { nonce := e.nonce, balance := e.balance, codeHash := keccak256 e.code } ∧
      -- The address of `e` holds the storage of `e`.
      final.storage[e.address]? = some (.ofList e.storage)) ∧
    -- Exactly the addresses of `state` and of the entries have an account in `final`.
    (∀ a, a ∈ final.accounts ↔ a ∈ state.accounts ∨ ∃ e ∈ entries, e.address = a) := by
  induction entries generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons e l ih =>
    rw [List.foldlM_cons] at h
    cases hs : addAllocEntry state e with
    | error err => rw [hs] at h; simp [bind, Except.bind] at h
    | ok s' =>
      rw [hs] at h
      simp only [bind, Except.bind] at h
      obtain ⟨hnot, h1, h2⟩ := addAllocEntry_eq_ok hs
      obtain ⟨ih1, ih2, ih3⟩ := ih s' h
      have hne : ∀ a ∈ state.accounts, a ≠ e.address := fun a ha hae => hnot (hae ▸ ha)
      have hin : e.address ∈ s'.accounts := by simp [h1]
      refine ⟨fun a ha => ?_, ?_, fun a => ?_⟩
      · have hne' := hne a ha
        have hin' : a ∈ s'.accounts := by simp [h1, ha]
        obtain ⟨i1, i2⟩ := ih1 a hin'
        rw [i1, i2, h1, h2]
        rw [getElem?_insert_ne _ _ _ _ hne'.symm, getElem?_insert_ne _ _ _ _ hne'.symm]
        exact ⟨rfl, rfl⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨i1, i2⟩ := ih1 x.address hin
          rw [i1, i2, h1, h2]
          simp
        · exact ih2 x hx
      · rw [ih3 a, h1]
        simp only [Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
        constructor
        · rintro ((ha | ha) | ⟨x, hx, hxa⟩)
          · exact Or.inr ⟨e, Or.inl rfl, ha⟩
          · exact Or.inl ha
          · exact Or.inr ⟨x, Or.inr hx, hxa⟩
        · rintro (ha | ⟨x, hx | hx, hxa⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl (hx ▸ hxa))
          · exact Or.inr ⟨x, hx, hxa⟩

/-- An insertion of a code under its hash keeps every code at its hash and meeting `P`. -/
private theorem code_insert_inv (P : ByteArray → Prop) (m : Std.ExtTreeMap Hash32 ByteArray)
    (k : Hash32) (v : ByteArray) (hk : keccak256 v = k) (hv : P v)
    (hinv : ∀ (a : Hash32) (c : ByteArray), m[a]? = some c → keccak256 c = a ∧ P c) :
    ∀ (a : Hash32) (c : ByteArray), (m.insert k v)[a]? = some c → keccak256 c = a ∧ P c := by
  intro a c hc
  rw [Std.ExtTreeMap.getElem?_insert] at hc
  by_cases hka : k = a
  · simp [hka] at hc
    subst hc
    exact ⟨hk.trans hka, hv⟩
  · simp [hka] at hc
    exact hinv a c hc

/-- A successful fold keeps each code key, and each entry's code hash is a key.

Each code sits at its hash and meets `P`, when the codes of the entries and the start meet it. -/
private theorem foldlM_addAllocEntry_code (P : ByteArray → Prop) (entries : List AllocEntry)
    (state final : State) (hP : ∀ e ∈ entries, P e.code)
    (hinv : ∀ (h : Hash32) (c : ByteArray), state.code[h]? = some c → keccak256 c = h ∧ P c)
    (h : entries.foldlM addAllocEntry state = .ok final) :
    (∀ k : Hash32, k ∈ state.code → k ∈ final.code) ∧
    (∀ (k : Hash32) (c : ByteArray), final.code[k]? = some c → keccak256 c = k ∧ P c) ∧
    (∀ e ∈ entries, ∀ k : Hash32, k = keccak256 e.code → k ∈ final.code) := by
  induction entries generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hk => hk, hinv, by simp⟩
  | cons e l ih =>
    rw [List.foldlM_cons] at h
    cases hs : addAllocEntry state e with
    | error err => rw [hs] at h; simp [bind, Except.bind] at h
    | ok s' =>
      rw [hs] at h
      simp only [bind, Except.bind] at h
      have hc : s'.code = state.code.insert (keccak256 e.code) e.code := by
        unfold addAllocEntry at hs
        split at hs
        · simp at hs
          cases hs
        · have := Except.ok.inj hs
          subst this
          rfl
      have hinv' : ∀ (k : Hash32) (c : ByteArray), s'.code[k]? = some c →
          keccak256 c = k ∧ P c :=
        hc ▸ code_insert_inv P state.code _ _ rfl (hP e List.mem_cons_self) hinv
      obtain ⟨i1, i2, i3⟩ := ih s' (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hinv' h
      refine ⟨fun k hk => i1 k ?_, i2, ?_⟩
      · rw [hc]
        exact Std.ExtTreeMap.mem_insert.2 (Or.inr hk)
      · intro x hx k hk
        rcases List.mem_cons.1 hx with rfl | hx
        · exact i1 _ (by rw [hc, hk]; exact Std.ExtTreeMap.mem_insert_self)
        · exact i3 x hx k hk

/-- A list of accounts makes a state exactly when no address comes twice. -/
theorem ofAllocEntries_isOk_iff (entries : List AllocEntry) :
    (ofAllocEntries entries).isOk ↔ (entries.map (·.address)).Nodup := by
  rw [ofAllocEntries_eq, foldlM_addAllocEntry_isOk_iff]
  simp

/-- The state of a list of accounts holds each account, with the hash of its code. -/
theorem ofAllocEntries_accounts {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (entry : AllocEntry) (hentry : entry ∈ entries) :
    state.accounts[entry.address]? =
      some
        { nonce := entry.nonce, balance := entry.balance, codeHash := keccak256 entry.code } := by
  rw [ofAllocEntries_eq] at h
  exact (foldlM_addAllocEntry_ok _ _ _ h).2.1 entry hentry |>.1

/-- The state of a list of accounts holds the storage of each account. -/
theorem ofAllocEntries_storage {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (entry : AllocEntry) (hentry : entry ∈ entries) :
    state.storage[entry.address]? = some (.ofList entry.storage) := by
  rw [ofAllocEntries_eq] at h
  exact (foldlM_addAllocEntry_ok _ _ _ h).2.1 entry hentry |>.2

/-- The state of a list of accounts holds, under the code hash of each account, a code of the list.

It has the same hash, so it is the code of the account unless two codes of the list collide. -/
theorem ofAllocEntries_code {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (entry : AllocEntry) (hentry : entry ∈ entries) :
    ∃ other ∈ entries, state.code[show Hash32 from keccak256 entry.code]? = some other.code ∧
      keccak256 other.code = keccak256 entry.code := by
  rw [ofAllocEntries_eq] at h
  obtain ⟨-, i2, i3⟩ := foldlM_addAllocEntry_code (fun c => ∃ other ∈ entries, other.code = c)
    entries ⟨∅, ∅, ∅⟩ state (fun e he => ⟨e, he, rfl⟩) (by simp) h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (Std.ExtTreeMap.mem_iff_isSome_getElem?.1 (i3 entry hentry _ rfl))
  obtain ⟨hhash, other, hother, rfl⟩ := i2 _ _ hc
  exact ⟨other, hother, hc, hhash⟩

/-- The state of a list of accounts holds each code under its own Keccak-256 hash. -/
theorem ofAllocEntries_code_hash {entries : List AllocEntry} {state : State}
    -- The list of accounts makes the state.
    (h : ofAllocEntries entries = .ok state) :
    -- Each code that the state holds sits under its hash.
    ∀ (codeHash : Hash32) (code : ByteArray), state.code[codeHash]? = some code →
      codeHash = keccak256 code := by
  rw [ofAllocEntries_eq] at h
  intro codeHash code hcode
  exact ((foldlM_addAllocEntry_code (fun _ => True) entries _ state (fun _ _ => trivial)
    (by simp) h).2.1 codeHash code hcode).1.symm

/-- The state of a list of accounts has an account only at an address of the list. -/
theorem mem_accounts_ofAllocEntries {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (address : Address) :
    address ∈ state.accounts ↔ ∃ entry ∈ entries, entry.address = address := by
  rw [ofAllocEntries_eq] at h
  simp [(foldlM_addAllocEntry_ok _ _ _ h).2.2 address]

end EthLib.Execution.State
