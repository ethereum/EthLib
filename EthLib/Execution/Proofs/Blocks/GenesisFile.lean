module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.GenesisFile
public import EthLib.Execution.Proofs.State.Alloc

/-!
# Proofs: the allocation of a genesis file

The allocation of a genesis file reads when each of its accounts reads and no address comes twice.

The state then holds each account at the address of its key.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.GenesisFile

open Lean (Json)
open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (Entry ofEntries)

/-- The allocation reads its pairs one by one, then makes the state of the entries. -/
private theorem readAlloc_eq (accounts : Std.TreeMap.Raw String Json) :
    readAlloc (.obj accounts) =
      (accounts.toList.mapM readAllocEntry >>= fun entries =>
        (ofEntries entries).mapError .alloc) := rfl

/-- A pair that reads is read as an account. -/
private theorem readAllocEntry_ok {key : String} {account : Json} {entry : Entry}
    (h : readAllocEntry (key, account) = .ok entry) : readAccount key account = .ok entry := by
  cases account <;> simp [readAllocEntry] at h ⊢ <;> first | exact h | cases h

/-- An allocation that reads comes from entries that its pairs read and that make the state. -/
private theorem readAlloc_ok {accounts : Std.TreeMap.Raw String Json} {state : State.State}
    (h : readAlloc (.obj accounts) = .ok state) :
    ∃ entries, accounts.toList.mapM readAllocEntry = .ok entries ∧
      ofEntries entries = .ok state := by
  rw [readAlloc_eq] at h
  cases hm : accounts.toList.mapM readAllocEntry with
  | error err => rw [hm] at h; simp [bind, Except.bind] at h
  | ok entries =>
    rw [hm] at h
    refine ⟨entries, rfl, ?_⟩
    simp only [bind, Except.bind] at h
    cases ho : ofEntries entries with
    | error err => rw [ho] at h; simp [Except.mapError] at h
    | ok st =>
      rw [ho] at h
      simp only [Except.mapError, Except.ok.injEq] at h
      rw [h]

/-- The state of an allocation holds the account that each of its keys reads. -/
theorem readAlloc_accounts {accounts : Std.TreeMap.Raw String Json} {state : State.State}
    (h : readAlloc (.obj accounts) = .ok state) (key : String) (account : Json)
    (hmem : (key, account) ∈ accounts.toList) :
    ∃ entry, readAccount key account = .ok entry ∧
      state.accounts[entry.address]? = some ⟨entry.nonce, entry.balance, keccak256 entry.code⟩ ∧
      state.storage[entry.address]? = some (.ofList entry.storage) := by
  obtain ⟨entries, hm, ho⟩ := readAlloc_ok h
  obtain ⟨entry, hentry, hre⟩ := exists_mem_of_mapM_ok hm hmem
  exact ⟨entry, readAllocEntry_ok hre, State.ofEntries_accounts ho entry hentry,
    State.ofEntries_storage ho entry hentry⟩

/-- The state of an allocation has an account only at an address that one of its keys reads. -/
theorem mem_accounts_readAlloc {accounts : Std.TreeMap.Raw String Json}
    {state : State.State} (h : readAlloc (.obj accounts) = .ok state) (address : Address) :
    address ∈ state.accounts ↔ ∃ key account entry, (key, account) ∈ accounts.toList ∧
      readAccount key account = .ok entry ∧ entry.address = address := by
  obtain ⟨entries, hm, ho⟩ := readAlloc_ok h
  rw [State.mem_accounts_ofEntries ho]
  constructor
  · rintro ⟨entry, hentry, rfl⟩
    obtain ⟨⟨key, account⟩, hmem, hre⟩ := mapM_ok_mem hm entry hentry
    exact ⟨key, account, entry, hmem, readAllocEntry_ok hre, rfl⟩
  · rintro ⟨key, account, entry, hmem, hre, rfl⟩
    obtain ⟨entry', hentry', hre'⟩ := exists_mem_of_mapM_ok hm hmem
    have := readAllocEntry_ok hre'
    rw [hre] at this
    cases this
    exact ⟨entry, hentry', rfl⟩

end EthLib.Execution.Blocks.GenesisFile
