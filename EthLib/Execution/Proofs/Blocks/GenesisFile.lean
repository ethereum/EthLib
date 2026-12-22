module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.GenesisFile
public import EthLib.Execution.Proofs.State.Alloc
import EthLib.Base.Proofs.HexDigits
import EthLib.Base.Proofs.Nat

/-!
# Proofs: the allocation of a genesis file

The state of a genesis file that reads is the state of its allocation.

That state holds the account that each key of the allocation reads, and no other account.

Each number of the file reads in hex, in decimal or as a JSON number, to the value it writes.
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
  cases account <;> simp [readAllocEntry] at h ⊢
  exact h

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

/-- A JSON number reads as a natural number exactly when its value is that number.

Its value is the mantissa over `10^exponent`, so `1.0` and `1e3` read, and `1.5` and `-1` do not. -/
theorem readNat_num_eq_ok_iff {field : String} {m : Lean.JsonNumber} {n : Nat} :
    readNat field (.num m) = .ok n ↔ m.mantissa = ((n * 10 ^ m.exponent : Nat) : Int) := by
  have hpow : 0 < 10 ^ m.exponent := Nat.pow_pos (by decide)
  simp only [readNat, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  by_cases hneg : m.mantissa < 0
  · simp only [hneg, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  by_cases hzero : m.mantissa = 0
  · simp only [hzero, Int.lt_irrefl, ↓reduceIte, Except.ok.injEq]
    constructor
    · rintro rfl; simp
    · intro h
      have : n * 10 ^ m.exponent = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact h.symm
      · omega
  -- From here the mantissa is positive, so its natural value is not zero.
  have hM : (m.mantissa.toNat : Int) = m.mantissa := Int.toNat_of_nonneg (by omega)
  have hM0 : m.mantissa.toNat ≠ 0 := by omega
  by_cases hlog : m.mantissa.toNat.log2 < m.exponent
  · simp only [hneg, hzero, hlog, ↓reduceIte, reduceCtorEq, false_iff]
    intro h
    -- A multiple of `10^exponent` that is not zero has a `log2` of at least the exponent.
    have hdvd : 10 ^ m.exponent ∣ m.mantissa.toNat := ⟨n, by rw [Nat.mul_comm]; omega⟩
    exact absurd (le_log2_of_ten_pow_dvd hM0 hdvd) (Nat.not_le.2 hlog)
  by_cases hdvd : m.mantissa.toNat % 10 ^ m.exponent = 0
  · simp only [hneg, hzero, hlog, hdvd, ↓reduceIte, Except.ok.injEq]
    constructor
    · rintro rfl
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)]
      exact hM.symm
    · intro h
      have : m.mantissa.toNat = n * 10 ^ m.exponent := by omega
      rw [this, Nat.mul_div_cancel _ hpow]
  · simp only [hneg, hzero, hlog, hdvd, ↓reduceIte, reduceCtorEq, false_iff]
    intro h
    have : m.mantissa.toNat = n * 10 ^ m.exponent := by omega
    exact hdvd (by rw [this, Nat.mul_mod_left])

/-- A string of decimal digits has no `0x` or `0X` marker. -/
private theorem hexDigits?_eq_none_of_isDigit {s : String} (h : ∀ c ∈ s.toList, c.isDigit) :
    hexDigits? s = none := by
  unfold hexDigits?
  split
  · rename_i digits heq
    simpa using h 'x' (by simp [heq])
  · rename_i digits heq
    simpa using h 'X' (by simp [heq])
  · rfl

/-- Each number of a genesis file reads in one of three forms, and to the value it writes.

Hex digits after `0x` or `0X`, at least one, each in either case, the first the most significant.

Decimal digits, the empty string being 0, or a JSON number whose value is a natural number.

So `0x` alone, a sign, a fraction such as `1.5` and a negative number are refused. -/
theorem readNat_eq_ok_iff {field : String} {j : Json} {n : Nat} :
    -- The reader reads `j` as `n` exactly when `j` has one of the three forms below.
    readNat field j = .ok n ↔
      -- Hex digits after `0x` or `0X`, at least one, the first the most significant.
      (∃ s digits values, j = .str s ∧ hexDigits? s = some digits ∧ digits ≠ [] ∧
        digits.mapM (fun c => (hexValue? c).map UInt8.toNat) = some values ∧
        n = values.foldl (fun n d => 16 * n + d) 0) ∨
      -- Decimal digits, the empty string being 0.
      (∃ s, j = .str s ∧ (∀ c ∈ s.toList, c.isDigit) ∧ n = Nat.ofDigitChars 10 s.toList 0) ∨
      -- A JSON number whose value, the mantissa over `10^exponent`, is `n`.
      (∃ m : Lean.JsonNumber, j = .num m ∧ m.mantissa = ((n * 10 ^ m.exponent : Nat) : Int)) := by
  cases j with
  | num m =>
    rw [readNat_num_eq_ok_iff]
    simp
  | str s =>
    simp only [reduceCtorEq, false_and, exists_false, or_false, Json.str.injEq, exists_and_left,
      exists_eq_left']
    cases hd : hexDigits? s with
    | none =>
      simp only [readNat, hd, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        reduceCtorEq, false_and, exists_false, false_or]
      by_cases hall : s.toList.all Char.isDigit
      · have hall' : ∀ c ∈ s.toList, c.isDigit = true := List.all_eq_true.1 hall
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
          Nat.ofDigitChars_eq_foldl]
        exact ⟨fun h => ⟨hall', h.symm⟩, fun h => h.2.symm⟩
      · have hall' : ¬ ∀ c ∈ s.toList, c.isDigit = true := fun h => hall (List.all_eq_true.2 h)
        simp [hall, hall']
    | some digits =>
      have hnd : ¬ ∀ c ∈ s.toList, c.isDigit = true := fun h => by
        simp [hexDigits?_eq_none_of_isDigit h] at hd
      simp only [readNat, hd, hnd, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        false_and, or_false, Option.some.injEq, exists_eq_left']
      cases hm : digits.mapM (fun c => (hexValue? c).map UInt8.toNat) with
      | none => simp
      | some values =>
        have hlen : values.length = digits.length := mapM_some_length hm
        by_cases he : values.isEmpty
        · have : digits = [] := by
            rw [List.isEmpty_iff] at he
            subst he
            exact List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
          simp [he, this]
        · have hne : digits ≠ [] := by
            intro h; subst h; simp_all
          simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, ne_eq, hne,
            not_false_eq_true, Option.some.injEq, true_and, exists_eq_left']
          rw [ofHexDigits_eq, eq_comm]
  | _ => simp [readNat, throw, throwThe, MonadExceptOf.throw]

end EthLib.Execution.Blocks.GenesisFile
