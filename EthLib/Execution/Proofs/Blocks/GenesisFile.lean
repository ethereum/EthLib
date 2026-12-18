module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.GenesisFile
public import EthLib.Execution.Proofs.State.Alloc

/-!
# Proofs: the allocation of a genesis file

The state of a genesis file that reads is the state of its allocation.

That state holds the account that each key of the allocation reads, and no other account.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.GenesisFile

open Lean (Json)
open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (AllocEntry ofAllocEntries)

/-- The allocation reads its pairs one by one, then makes the state of the entries. -/
private theorem readAlloc_eq (accounts : Std.TreeMap.Raw String Json) :
    readAlloc (.obj accounts) =
      (accounts.toList.mapM readAllocEntry >>= fun entries =>
        (ofAllocEntries entries).mapError .alloc) := rfl

/-- A pair that reads is read as an account. -/
private theorem readAllocEntry_ok {key : String} {account : Json} {entry : AllocEntry}
    (h : readAllocEntry (key, account) = .ok entry) : readAccount key account = .ok entry := by
  cases account <;> simp [readAllocEntry] at h ⊢ <;> first | exact h | cases h

/-- An allocation that reads comes from entries that its pairs read and that make the state. -/
private theorem readAlloc_ok {accounts : Std.TreeMap.Raw String Json} {state : State.State}
    (h : readAlloc (.obj accounts) = .ok state) :
    ∃ entries, accounts.toList.mapM readAllocEntry = .ok entries ∧
      ofAllocEntries entries = .ok state := by
  rw [readAlloc_eq] at h
  cases hm : accounts.toList.mapM readAllocEntry with
  | error err => rw [hm] at h; simp [bind, Except.bind] at h
  | ok entries =>
    rw [hm] at h
    refine ⟨entries, rfl, ?_⟩
    simp only [bind, Except.bind] at h
    cases ho : ofAllocEntries entries with
    | error err => rw [ho] at h; simp [Except.mapError] at h
    | ok st =>
      rw [ho] at h
      simp only [Except.mapError, Except.ok.injEq] at h
      rw [h]

/-- The state of an allocation holds the account and storage of each key, and a code under its hash.
-/
theorem readAlloc_accounts {accounts : Std.TreeMap.Raw String Json} {state : State.State}
    -- The allocation, an object of accounts by key, reads to the state.
    (h : readAlloc (.obj accounts) = .ok state)
    -- A key, and an account in JSON.
    (key : String) (account : Json)
    -- The allocation holds that account under that key.
    (hmem : (key, account) ∈ accounts.toList) :
    -- The account under the key reads to an entry.
    ∃ entry, readAccount key account = .ok entry ∧
      -- The state holds an account at the address of the entry: its nonce, balance and code hash.
      state.accounts[entry.address]? = some
          { nonce := entry.nonce, balance := entry.balance, codeHash := keccak256 entry.code } ∧
      -- The state holds the storage of the entry at its address.
      state.storage[entry.address]? = some (.ofList entry.storage) ∧
      -- The state holds a code under the hash of the code of the entry.
      ∃ code, state.code[show Hash32 from keccak256 entry.code]? = some code ∧
        -- That code has the code hash of the entry.
        keccak256 code = keccak256 entry.code := by
  obtain ⟨entries, hm, ho⟩ := readAlloc_ok h
  obtain ⟨entry, hentry, hre⟩ := exists_mem_of_mapM_ok hm hmem
  exact ⟨entry, readAllocEntry_ok hre, State.ofAllocEntries_accounts ho entry hentry,
    State.ofAllocEntries_storage ho entry hentry,
    let ⟨other, _, hc, hh⟩ := State.ofAllocEntries_code ho entry hentry; ⟨other.code, hc, hh⟩⟩

/-- The state of an allocation has an account only at an address that one of its keys reads. -/
theorem mem_accounts_readAlloc {accounts : Std.TreeMap.Raw String Json}
    {state : State.State} (h : readAlloc (.obj accounts) = .ok state) (address : Address) :
    address ∈ state.accounts ↔ ∃ key account entry, (key, account) ∈ accounts.toList ∧
      readAccount key account = .ok entry ∧ entry.address = address := by
  obtain ⟨entries, hm, ho⟩ := readAlloc_ok h
  rw [State.mem_accounts_ofAllocEntries ho]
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

/-- The state of a genesis file that reads is the state that its allocation reads to. -/
theorem read_alloc {file : Json} {params : GenesisParams} {state : State.State}
    (h : read file = .ok (params, state)) :
    ∃ alloc, required file "alloc" = .ok alloc ∧ readAlloc alloc = .ok state := by
  cases file with
  | obj kv =>
    revert h
    simp only [read, bind, Except.bind]
    cases readParams (.obj kv) with
    | error e => simp
    | ok p =>
      cases required (.obj kv) "alloc" with
      | error e => simp
      | ok alloc =>
        cases ha : readAlloc alloc with
        | error e => dsimp only; rw [ha]; simp
        | ok st =>
          dsimp only; rw [ha]
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
          rintro ⟨-, rfl⟩
          exact ⟨alloc, rfl, ha⟩
  | _ => simp [read, throw, throwThe, MonadExceptOf.throw] at h

end EthLib.Execution.Blocks.GenesisFile
