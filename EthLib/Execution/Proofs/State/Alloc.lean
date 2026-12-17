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

/-- An address is in a map after an insertion exactly when it is the key or was in the map. -/
private theorem mem_insert_iff {β : Type} (m : Std.ExtTreeMap Address β) (k : Address) (v : β)
    (a : Address) : a ∈ m.insert k v ↔ k = a ∨ a ∈ m := by
  simp [Std.ExtTreeMap.mem_insert]

/-- An insertion at another key leaves the value at a key unchanged. -/
private theorem getElem?_insert_ne {β : Type} (m : Std.ExtTreeMap Address β) (k : Address)
    (v : β) (a : Address) (h : k ≠ a) : (m.insert k v)[a]? = m[a]? := by
  rw [Std.ExtTreeMap.getElem?_insert]
  simp [h]

/-- The state of a list of accounts is the fold of its additions from the empty state. -/
private theorem ofAllocEntries_eq (entries : List AllocEntry) :
    ofAllocEntries entries = entries.foldlM addAllocEntry ⟨∅, ∅, ∅⟩ := rfl

/-- An addition that succeeds takes a new address and inserts the account and its storage. -/
private theorem addAllocEntry_eq_ok {state state' : State} {entry : AllocEntry}
    (h : addAllocEntry state entry = .ok state') :
    entry.address ∉ state.accounts ∧
      state'.accounts = state.accounts.insert entry.address
        ⟨entry.nonce, entry.balance, keccak256 entry.code⟩ ∧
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
        mem_insert_iff]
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
    (h : entries.foldlM addAllocEntry state = .ok final) :
    (∀ a ∈ state.accounts,
      final.accounts[a]? = state.accounts[a]? ∧ final.storage[a]? = state.storage[a]?) ∧
    (∀ e ∈ entries,
      final.accounts[e.address]? = some ⟨e.nonce, e.balance, keccak256 e.code⟩ ∧
      final.storage[e.address]? = some (.ofList e.storage)) ∧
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
        simp only [mem_insert_iff, List.mem_cons]
        constructor
        · rintro ((ha | ha) | ⟨x, hx, hxa⟩)
          · exact Or.inr ⟨e, Or.inl rfl, ha⟩
          · exact Or.inl ha
          · exact Or.inr ⟨x, Or.inr hx, hxa⟩
        · rintro (ha | ⟨x, hx | hx, hxa⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl (hx ▸ hxa))
          · exact Or.inr ⟨x, hx, hxa⟩

/-- A list of accounts makes a state exactly when no address comes twice. -/
theorem ofAllocEntries_isOk_iff (entries : List AllocEntry) :
    (ofAllocEntries entries).isOk ↔ (entries.map (·.address)).Nodup := by
  rw [ofAllocEntries_eq, foldlM_addAllocEntry_isOk_iff]
  simp

/-- The state of a list of accounts holds each account, with the hash of its code. -/
theorem ofAllocEntries_accounts {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (entry : AllocEntry) (hentry : entry ∈ entries) :
    state.accounts[entry.address]? =
      some ⟨entry.nonce, entry.balance, keccak256 entry.code⟩ := by
  rw [ofAllocEntries_eq] at h
  exact (foldlM_addAllocEntry_ok _ _ _ h).2.1 entry hentry |>.1

/-- The state of a list of accounts holds the storage of each account. -/
theorem ofAllocEntries_storage {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (entry : AllocEntry) (hentry : entry ∈ entries) :
    state.storage[entry.address]? = some (.ofList entry.storage) := by
  rw [ofAllocEntries_eq] at h
  exact (foldlM_addAllocEntry_ok _ _ _ h).2.1 entry hentry |>.2

/-- The state of a list of accounts has an account only at an address of the list. -/
theorem mem_accounts_ofAllocEntries {entries : List AllocEntry} {state : State}
    (h : ofAllocEntries entries = .ok state) (address : Address) :
    address ∈ state.accounts ↔ ∃ entry ∈ entries, entry.address = address := by
  rw [ofAllocEntries_eq] at h
  simp [(foldlM_addAllocEntry_ok _ _ _ h).2.2 address]

end EthLib.Execution.State
