module

public import EthLib.Engine.TransitionConfiguration
public import EthLib.Engine.Proofs.Json
public import EthLib.Consensus.ForkChoice.Handlers
import EthLib.Base.Proofs.Toolchain.JsonBasic
import Mathlib.Order.Monotone.Basic

/-!
# Proofs: `engine_exchangeTransitionConfigurationV1`

Once its request decodes, the method answers the configuration of the execution node.

A configuration reads back from its JSON.

The undecided terminal total difficulty is `2^256 - 2^10`.

When both layers hold the same terminal total difficulty, they check the terminal block alike.

Along a chain whose total difficulty never falls, at most one block is terminal.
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
        -- The three members hold the values `t`, `h` and `n`.
        ∃ t h n, fs.lookup "terminalTotalDifficulty" = some t ∧
          fs.lookup "terminalBlockHash" = some h ∧ fs.lookup "terminalBlockNumber" = some n ∧
          -- In lowercase, `t` is `0x` and the hex digits of the total difficulty, no leading zero.
          CaseFoldsTo t (quantityJson c.terminalTotalDifficulty.toNat) ∧
          -- In lowercase, `h` is `0x` and the 64 hex digits of the block hash.
          CaseFoldsTo h (.str (hexString c.terminalBlockHash.toList)) ∧
          -- In lowercase, `n` is `0x` and the hex digits of the block number, no leading zero.
          CaseFoldsTo n (quantityJson c.terminalBlockNumber.toNat) := by
  unfold transitionConfigurationOfJson transitionConfigurationFields
  simp only [bind_ok_iff, Json.liftM_eq_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  by_cases hex : hasExactly fs
      ["terminalTotalDifficulty", "terminalBlockHash", "terminalBlockNumber"] = true
  · rw [and_iff_right hex]
    simp only [hex, ↓reduceIte, bind_ok_iff, Json.liftM_eq_ok_iff, field_eq_ok_iff,
      quantity_true_eq_ok_iff, fixedBytes_true_eq_ok_iff, uint64_true_eq_ok_iff, pure,
      Except.pure, Except.ok.injEq]
    obtain ⟨t, h, n⟩ := c
    constructor
    · rintro ⟨jt, ht, v, ⟨hv, hct⟩, jh, hh, h, hch, jn, hn, n, hcn, he⟩
      simp only [TransitionConfiguration.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      exact ⟨jt, jh, jn, ht, hh, hn, hct, hch, hcn⟩
    · rintro ⟨jt, jh, jn, ht, hh, hn, hct, hch, hcn⟩
      exact ⟨jt, ht, t.toNat, ⟨t.isLt, hct⟩, jh, hh, h, hch, jn, hn, n, hcn, by simp⟩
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

/-- When the terminal total difficulty is zero, no block is terminal: no parent lies below it. -/
theorem isTerminalPowBlock_eq_false_of_zero {config : TransitionConfiguration}
    (zero : config.terminalTotalDifficulty = 0) (totalDifficulty parentTotalDifficulty : Nat) :
    isTerminalPowBlock config totalDifficulty parentTotalDifficulty = false := by
  simp [isTerminalPowBlock, zero]

/-- Along a chain whose total difficulty never falls, some later block is terminal exactly when:

- the first block lies below the terminal total difficulty;
- and some block reaches it. -/
theorem exists_isTerminalPowBlock_iff {config : TransitionConfiguration}
    {totalDifficultyAt : Nat → Nat}
    -- Block `n + 1` is the child of block `n`, and its total difficulty is not lower.
    (rises : ∀ n, totalDifficultyAt n ≤ totalDifficultyAt (n + 1)) :
    -- Some block `n + 1` of the chain is terminal, with block `n` as its parent.
    (∃ n, isTerminalPowBlock config (totalDifficultyAt (n + 1)) (totalDifficultyAt n) = true) ↔
      -- The first block lies below the terminal total difficulty.
      totalDifficultyAt 0 < config.terminalTotalDifficulty.toNat ∧
        -- Some block reaches it.
        ∃ n, config.terminalTotalDifficulty.toNat ≤ totalDifficultyAt n := by
  simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, reached, below⟩
    exact ⟨Nat.lt_of_le_of_lt (monotone_nat_of_le_succ rises (Nat.zero_le n)) below, n + 1,
      reached⟩
  · rintro ⟨start, last, reached⟩
    induction last with
    | zero => omega
    | succ last step =>
      by_cases before : config.terminalTotalDifficulty.toNat ≤ totalDifficultyAt last
      · exact step before
      · exact ⟨last, reached, by omega⟩

/-- Along a chain whose total difficulty never falls, at most one block is terminal. -/
theorem eq_of_isTerminalPowBlock {config : TransitionConfiguration}
    {totalDifficultyAt : Nat → Nat}
    -- Block `n + 1` is the child of block `n`, and its total difficulty is not lower.
    (rises : ∀ n, totalDifficultyAt n ≤ totalDifficultyAt (n + 1)) {m n : Nat}
    -- Block `m + 1` is terminal.
    (first : isTerminalPowBlock config (totalDifficultyAt (m + 1)) (totalDifficultyAt m) = true)
    -- Block `n + 1` is terminal.
    (second : isTerminalPowBlock config (totalDifficultyAt (n + 1)) (totalDifficultyAt n) = true) :
    -- The two terminal blocks are the same block.
    m = n := by
  simp only [isTerminalPowBlock, Bool.and_eq_true, decide_eq_true_eq] at first second
  rcases Nat.lt_trichotomy m n with lt | same | gt
  · have := monotone_nat_of_le_succ rises (show m + 1 ≤ n by omega)
    omega
  · exact same
  · have := monotone_nat_of_le_succ rises (show n + 1 ≤ m by omega)
    omega

end EthLib.Engine
