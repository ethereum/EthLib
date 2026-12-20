module

public import EthLib.Engine.TransitionConfiguration
public import EthLib.Engine.Proofs.Json
public import EthLib.Consensus.ForkChoice.Handlers
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-!
# Proofs: `engine_exchangeTransitionConfigurationV1`

Once its request decodes, the method answers the configuration of the execution node.

A configuration reads back from its JSON.

The undecided terminal total difficulty is `2^256 - 2^10`.

When both layers hold the same terminal total difficulty, they check the terminal block alike.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Serialization.JsonRpc

/-- A configuration reads back from its JSON. -/
theorem transitionConfigurationOfJson_json (c : TransitionConfiguration) :
    transitionConfigurationOfJson (transitionConfigurationJson c) = .ok c := by
  have hd : [("terminalTotalDifficulty", quantityJson c.terminalTotalDifficulty.toNat),
      ("terminalBlockHash", dataJson c.terminalBlockHash.toList),
      ("terminalBlockNumber", quantityJson c.terminalBlockNumber.toNat)].Pairwise
      fun a b => a.1 ≠ b.1 := by simp
  obtain ⟨fs, hfs, hp⟩ := fields_mkObj "transitionConfiguration" hd
    (by simp [quantityJson, dataJson])
  have hex : hasExactly fs transitionConfigurationFields = true := hasExactly_of_perm hp
  have r1 := field_of_perm (what := "transitionConfiguration") hp hd (List.mem_cons_self ..)
  have r2 := field_of_perm (what := "transitionConfiguration") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have r3 := field_of_perm (what := "transitionConfiguration") hp hd
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  unfold transitionConfigurationOfJson transitionConfigurationJson
  simp only [hfs, hex, r1, r2, r3, quantity_toDigits _ c.terminalTotalDifficulty.isLt,
    fixedBytes_dataJson, uint64_toDigits, Json.liftM_ok, bind, Except.bind, ite_true, pure,
    Except.pure, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A JSON value reads as a configuration exactly when it is an object of the form below. -/
theorem transitionConfigurationOfJson_eq_ok_iff {j : Lean.Json} {c : TransitionConfiguration} :
    -- The value reads as the configuration `c`.
    transitionConfigurationOfJson j = .ok c ↔
      -- It is an object, whose members other than those with value `null` are `fs`.
      ∃ fs, fields "transitionConfiguration" j = .ok fs ∧
        -- Those members are the three below, each once, and no other member occurs.
        hasExactly fs ["terminalTotalDifficulty", "terminalBlockHash", "terminalBlockNumber"] =
          true ∧
        -- The total difficulty is `0x` and its lowercase hex digits without leading zeros.
        fs.lookup "terminalTotalDifficulty" = some (quantityJson c.terminalTotalDifficulty.toNat) ∧
        -- The block hash is `0x` and 64 lowercase hex digits, two for each of its 32 bytes.
        fs.lookup "terminalBlockHash" = some (.str (hexString c.terminalBlockHash.toList)) ∧
        -- The block number is `0x` and its lowercase hex digits without leading zeros.
        fs.lookup "terminalBlockNumber" = some (quantityJson c.terminalBlockNumber.toNat) := by
  unfold transitionConfigurationOfJson transitionConfigurationFields
  simp only [bind_ok_iff, Json.liftM_eq_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  by_cases hex : hasExactly fs
      ["terminalTotalDifficulty", "terminalBlockHash", "terminalBlockNumber"] = true
  · rw [and_iff_right hex]
    simp only [hex, ↓reduceIte, bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff,
      quantity_eq_ok_iff, fixedBytes_false_eq_ok_iff, uint64_eq_ok_iff_quantityJson,
          pure, Except.pure,
      Except.ok.injEq]
    obtain ⟨t, h, n⟩ := c
    constructor
    · rintro ⟨_, ht, v, ⟨hv, rfl⟩, _, hh, h, rfl, _, hn, n, rfl, he⟩
      simp only [TransitionConfiguration.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      exact ⟨ht, hh, hn⟩
    · rintro ⟨ht, hh, hn⟩
      exact ⟨_, ht, t.toNat, ⟨t.isLt, rfl⟩, _, hh, h, rfl, _, hn, n, rfl,
        by simp⟩
  -- Any other set of members fails with an invalid parameter, never with a configuration.
  · simp only [hex, Bool.false_eq_true, ↓reduceIte]
    simp [bind, Except.bind]

/-- The method succeeds exactly on one parameter that decodes, and then answers its own values.
-/
theorem exchangeTransitionConfiguration_eq_ok_iff {own r : TransitionConfiguration}
    {params : Lean.Json} :
    exchangeTransitionConfiguration own params = .ok r ↔
      r = own ∧ ∃ j c, params = .arr #[j] ∧ transitionConfigurationOfJson j = .ok c := by
  unfold exchangeTransitionConfiguration
  constructor
  · intro h
    cases params with
    | arr items =>
      simp only [paramsArray, bind, Except.bind, pure, Except.pure] at h
      match hi : items.toList, h with
      | [j], h =>
        simp only [Json.liftM_ok] at h
        rcases hj : transitionConfigurationOfJson j with e | c
        · simp [hj] at h
        · simp only [hj, Except.ok.injEq] at h
          refine ⟨h.symm, j, c, ?_, hj⟩
          congr 1
          exact Array.toList_inj.mp hi
      | [], h => simp [Json.liftM_ok, Json.invalid_eq] at h
      | _ :: _ :: _, h => simp [Json.liftM_ok, Json.invalid_eq] at h
    | _ => simp [paramsArray, bind, Except.bind] at h
  · rintro ⟨rfl, j, c, rfl, hj⟩
    simp [paramsArray, hj, bind, Except.bind, pure, Except.pure]

/-- The request that a consensus node writes gets the configuration of the execution node. -/
theorem exchangeTransitionConfiguration_paramsJson (own c : TransitionConfiguration) :
    exchangeTransitionConfiguration own (exchangeTransitionConfigurationParamsJson c) = .ok own :=
  exchangeTransitionConfiguration_eq_ok_iff.mpr
    ⟨rfl, _, c, rfl, transitionConfigurationOfJson_json c⟩

/-- The undecided terminal total difficulty is `2^256 - 2^10`. -/
theorem toNat_UNDECIDED_TERMINAL_TOTAL_DIFFICULTY :
    UNDECIDED_TERMINAL_TOTAL_DIFFICULTY.toNat = 2 ^ 256 - 2 ^ 10 := by
  decide

/-- The minimal configuration of the consensus layer sets the undecided total difficulty. -/
theorem minimal_terminalTotalDifficulty :
    Consensus.Config.minimal.TERMINAL_TOTAL_DIFFICULTY = UNDECIDED_TERMINAL_TOTAL_DIFFICULTY := by
  decide

/-- The terminal block check of the execution layer agrees with that of the consensus layer.

Both layers must hold the same terminal total difficulty. -/
theorem isTerminalPowBlock_eq_isValidTerminalPowBlock {config : Consensus.Config}
    {t : TransitionConfiguration} {block parent : Consensus.PowBlock}
    (h : t.terminalTotalDifficulty = config.TERMINAL_TOTAL_DIFFICULTY) :
    isTerminalPowBlock t block.totalDifficulty.toNat parent.totalDifficulty.toNat =
      Consensus.isValidTerminalPowBlock config block parent := by
  simp [isTerminalPowBlock, Consensus.isValidTerminalPowBlock, h, BitVec.le_def, BitVec.lt_def]


private theorem exists_least (P : Nat → Prop) :
    ∀ N : Nat, (∃ n : Nat, n ≤ N ∧ P n) →
      ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  intro N
  induction N with
  | zero =>
    rintro ⟨n, hn, hPn⟩
    have : n = 0 := by omega
    subst this
    exact ⟨0, hPn, fun k _ => Nat.zero_le k⟩
  | succ N ih =>
    rintro ⟨n, hn, hPn⟩
    classical
    by_cases h : ∃ k : Nat, k ≤ N ∧ P k
    · exact ih h
    · refine ⟨N + 1, ?_, ?_⟩
      · by_cases hnN : n ≤ N
        · exact absurd ⟨n, hnN, hPn⟩ h
        · have : n = N + 1 := by omega
          rwa [this] at hPn
      · intro k hk
        by_cases hkN : k ≤ N
        · exact absurd ⟨k, hkN, hk⟩ h
        · omega

/-- A terminal block exists exactly when the terminal total difficulty is positive. -/
theorem exists_isTerminalPowBlock_iff (config : TransitionConfiguration) :
    (∃ td ptd, isTerminalPowBlock config td ptd = true) ↔
      0 < config.terminalTotalDifficulty.toNat := by
  constructor
  · rintro ⟨td, ptd, h⟩
    simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · intro h
    refine ⟨config.terminalTotalDifficulty.toNat, config.terminalTotalDifficulty.toNat - 1, ?_⟩
    simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- A monotone total-difficulty chain crossing the threshold has a unique terminal block. -/
theorem exists_unique_isTerminalPowBlock (config : TransitionConfiguration) {f : Nat → Nat}
    (hmono : ∀ m n, m ≤ n → f m ≤ f n)
    (hstart : f 0 < config.terminalTotalDifficulty.toNat)
    (hreach : ∃ n, config.terminalTotalDifficulty.toNat ≤ f n) :
    ∃ n, isTerminalPowBlock config (f (n + 1)) (f n) = true ∧
      ∀ k, isTerminalPowBlock config (f (k + 1)) (f k) = true → k = n := by
  obtain ⟨N, hN⟩ := hreach
  obtain ⟨m, hm, hmin⟩ := exists_least
    (fun k => config.terminalTotalDifficulty.toNat ≤ f k) N ⟨N, Nat.le_refl N, hN⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨n, ?_, ?_⟩
  · simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hm, ?_⟩
    by_cases hle : config.terminalTotalDifficulty.toNat ≤ f n
    · have := hmin n hle
      omega
    · omega
  · intro k hk
    simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hle : n ≤ k := by
      have := hmin (k + 1) hk.1
      omega
    by_cases hkn : k = n
    · exact hkn
    · have := hmono (n + 1) k (by omega)
      omega

/-- The parent total difficulty of a terminal pair lies below any terminal total difficulty. -/
theorem lt_of_isTerminalPowBlock {config : TransitionConfiguration} {td ptd td' ptd' : Nat}
    (h : isTerminalPowBlock config td ptd = true)
    (h' : isTerminalPowBlock config td' ptd' = true) :
    ptd < td' := by
  simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq] at h h'
  omega

end EthLib.Engine
