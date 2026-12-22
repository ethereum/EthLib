module

public import EthLib.Execution.Proofs.Evm.OpTables.Parts
public import EthLib.Execution.Proofs.Evm.Gas.Prices
public import EthLib.Execution.Proofs.Evm.Call.Reads
public import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate
import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
import EthLib.Execution.Proofs.Evm.Instructions.Storage

/-!
# Proofs: the instructions on accounts, storage, logs and code follow the tables

Each one takes and leaves the words of its tables, and pays its constant price.

SSTORE, SELFDESTRUCT and SETSELFDELEGATE may instead halt once they read the state.

Their words are taken by then.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## Other accounts -/

/-- BALANCE takes a word, leaves one and pays at least its price. -/
theorem balanceStep_moves {evm after : Evm fork Meter} (h : balanceStep evm = .ok after) :
    Moves 1 1 (balanceCost fork false) evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((((popWord_moves h1).trans (accessAddress_moves _ _)).trans (chargeGas_moves h2)).trans
    (recordAccountRead_moves _ _)).trans (pushWord_moves h3)).trans (advance_moves _ _)).weaken
    (hp := by simp only [Nat.add_zero, Nat.zero_add]; exact balanceCost_le _ _)

/-- EXTCODESIZE takes a word, leaves one and pays at least its price. -/
theorem extcodesizeStep_moves {evm after : Evm fork Meter} (h : extcodesizeStep evm = .ok after) :
    Moves 1 1 (externalBaseCost fork false) evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((((popWord_moves h1).trans (accessAddress_moves _ _)).trans (chargeGas_moves h2)).trans
    (recordAccountRead_moves _ _)).trans (pushWord_moves h3)).trans (advance_moves _ _)).weaken
    (hp := by simp only [Nat.add_zero, Nat.zero_add]; exact externalBaseCost_le _ _)

/-- EXTCODECOPY takes four words and pays at least its price. -/
theorem extcodecopyStep_moves {evm after : Evm fork Meter} (h : extcodecopyStep evm = .ok after) :
    Moves 4 0 (externalBaseCost fork false) evm after := by
  obtain ⟨⟨word, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((((((popWord_moves h1).trans (popWord_moves h2)).trans (popWord_moves h3)).trans
    (popWord_moves h4)).trans (accessAddress_moves _ _)).trans
    (chargeGasAndMemory_moves h5)).trans
    (recordAccountRead_moves _ (Base.toAddressMasked word))).weaken (t' := 4)
    (l' := 0) (p' := externalBaseCost fork false) (hp := by
      simp only [Nat.add_zero, Nat.zero_add]
      exact Nat.le_trans (externalBaseCost_le _ _) (Nat.le_add_right _ _))).keep rfl rfl rfl rfl

/-- EXTCODEHASH takes a word, leaves one and pays at least its price. -/
theorem extcodehashStep_moves {evm after : Evm fork Meter} (h : extcodehashStep evm = .ok after) :
    Moves 1 1 (extcodehashCost fork false) evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((((popWord_moves h1).trans (accessAddress_moves _ _)).trans (chargeGas_moves h2)).trans
    (recordAccountRead_moves _ _)).trans (pushWord_moves h3)).trans (advance_moves _ _)).weaken
    (hp := by simp only [Nat.add_zero, Nat.zero_add]; exact extcodehashCost_le _ _)

/-- Each instruction that reads another account follows the tables. -/
theorem accountStep_moves {op : Op} {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} {takes leaves : Nat} {immediate : UInt8}
    (hf : accountStep fork op = some f) (hw : op.stackWords immediate = some (takes, leaves))
    (h : f evm = .ok after) : Moves takes leaves (op.constantGas fork) evm after := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hf <;>
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw <;> obtain ⟨rfl, rfl⟩ := hw
  all_goals (repeat' split at hf) <;> (try simp only [Option.some.injEq] at hf) <;> (try subst hf)
  all_goals first
    | cases hf
    | exact balanceStep_moves h
    | exact extcodesizeStep_moves h
    | exact extcodecopyStep_moves h
    | exact extcodehashStep_moves h
    | exact ((recordAccountRead_moves _ _).trans (readFrame_moves h)).weaken (hp := Nat.le_refl _)

/-! ## Storage -/

/-- SSTORE costs at least its constant price, at every fork. -/
theorem constantGas_sstore_le (fork : Fork) (original current new : U256) (cold : Bool) :
    Op.constantGas fork .sstore ≤ sstoreCost fork original current new cold := by
  unfold Op.constantGas sstoreCost sstoreCase sstoreReadCost sstoreResetCost
  dsimp only [sloadCost]
  cases fork <;> simp (config := { decide := true }) only [ite_true, ite_false]
  all_goals repeat' split
  -- Before Istanbul, a write is a set or a reset, never an unchanged or a dirty slot.
  all_goals first
    | decide
    | (exfalso; revert ‹(if _ then SstoreWrite.set else SstoreWrite.reset) = _›; split <;> simp)

/-- SLOAD takes a word, leaves one and pays at least its price. -/
theorem sloadStep_moves {evm after : Evm fork Meter} (h : sloadStep evm = .ok after) :
    Moves 1 1 (sloadCost fork false) evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((((popWord_moves h1).trans (accessStorageKey_moves _ _ _)).trans
    (chargeGas_moves h2)).trans (recordStorageRead_moves _ _ _)).trans (pushWord_moves h3)).trans
    (advance_moves _ _)).weaken
    (hp := by simp only [Nat.add_zero, Nat.zero_add]; exact sloadCost_le _ _)

/-- SSTORE takes two words and pays at least its price, or halts once it has read the slot. -/
theorem sstoreStep_follows {evm after : Evm fork Meter} (h : sstoreStep evm = .ok after) :
    FollowsTables 2 0 (Op.constantGas fork .sstore) evm after := by
  obtain ⟨-, word, _, new, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have m := (((popWord_moves h1).trans (popWord_moves h2)).trans
    (accessStorageKey_moves e2 e2.message.currentTarget (U256.toBeBytes word))).trans
    (recordStorageRead_moves _ e2.message.currentTarget (U256.toBeBytes word))
  rcases h with ⟨_, _, _, h3, h4, -, -, rfl⟩ | ⟨e, he, rfl⟩
  · refine (((((m.trans (refillSlotStateGas_moves _ _ _ _)).trans (chargeGas_moves h3)).trans
      (chargeSlotStateGas_moves h4)).weaken (t' := 2) (l' := 0) (p' := Op.constantGas fork .sstore)
      (hp := ?_)).follows rfl rfl rfl rfl)
    simp only [Nat.add_zero, Nat.zero_add]
    exact constantGas_sstore_le _ _ _ _ _
  · exact .halt m (Nat.le_refl _) he

/-! ## Transient storage -/

/-- TLOAD takes a word, leaves one and pays at least its price. -/
theorem tloadStep_moves {evm after : Evm fork Meter} (h : tloadStep evm = .ok after) :
    Moves 1 1 OPCODE_TLOAD evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ((((popWord_moves h1).trans (chargeGas_moves h2)).trans (pushWord_moves h3)).trans
    (advance_moves _ _)).weaken

/-- TSTORE takes two words and pays at least its price. -/
theorem tstoreStep_moves {evm after : Evm fork Meter} (h : tstoreStep evm = .ok after) :
    Moves 2 0 OPCODE_TSTORE evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact ((((popWord_moves h1).trans (popWord_moves h2)).trans (chargeGas_moves h3)).weaken
      (t' := 2) (l' := 0) (p' := OPCODE_TSTORE)).keep rfl rfl rfl rfl

/-- VOUCH takes two words and pays at least its price. -/
theorem vouchStep_moves {evm after : Evm fork Meter} (h : vouchStep evm = .ok after) :
    Moves 2 0 OPCODE_VOUCH evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact ((((popWord_moves h1).trans (popWord_moves h2)).trans (chargeGas_moves h3)).weaken
      (t' := 2) (l' := 0) (p' := OPCODE_VOUCH)).keep rfl rfl rfl rfl

/-- An instruction of transient or vouch storage takes and leaves its words.

It pays at least its constant price. -/
theorem transientStorageStep_moves {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    {takes leaves : Nat} {immediate : UInt8} (hf : transientStorageStep fork op = some f)
    (hw : op.stackWords immediate = some (takes, leaves)) (h : f evm = .ok after) :
    Moves takes leaves (op.constantGas fork) evm after := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
    simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw <;>
    obtain ⟨rfl, rfl⟩ := hw
  · exact tloadStep_moves h
  · exact tstoreStep_moves h
  · exact vouchStep_moves h

/-! ## Logs -/

omit [LawfulGasMeter Meter] in
/-- The pops of the topics of a log take one word for each topic. -/
theorem popTopics_moves {evm after : Evm fork Meter} {n : Nat} {topics : List EthLib.Base.Hash32}
    (h : popTopics evm n = .ok (topics, after)) : Moves n 0 0 evm after := by
  induction n generalizing evm topics with
  | zero =>
    cases h
    exact .refl _
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((popWord_moves h1).trans (ih h2)).weaken

/-- LOGn takes its words and pays at least its price. -/
theorem logStep_moves {n : Nat} {evm after : Evm fork Meter} (h : logStep n evm = .ok after) :
    Moves (n + 2) 0 (OPCODE_LOG_BASE + OPCODE_LOG_TOPIC * n) evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact ((((((popWord_moves h1).trans (popWord_moves h2)).trans (popTopics_moves h3)).trans
      (chargeGasAndMemory_moves h4)).weaken (t' := n + 2) (l' := 0)
      (p' := OPCODE_LOG_BASE + OPCODE_LOG_TOPIC * n) (hp := by simp only [logCost]; omega))).keep
      rfl rfl rfl rfl

/-- An instruction of a log takes its words and pays at least its constant price. -/
theorem logOpStep_moves {op : Op} {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} {takes leaves : Nat} {immediate : UInt8}
    (hf : logOpStep op = some f) (hw : op.stackWords immediate = some (takes, leaves))
    (h : f evm = .ok after) : Moves takes leaves (op.constantGas fork) evm after := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  exact logStep_moves h

/-! ## SELFDESTRUCT -/

/-- SELFDESTRUCT takes a word and pays at least its price, or halts once it has read the state. -/
theorem selfdestructStep_follows {evm after : Evm fork Meter}
    -- SELFDESTRUCT runs outside a frame transaction, since in one it reverts at once.
    (plain : evm.message.txEnv.frame = none)
    (h : selfdestructStep fork evm = .ok after) :
    FollowsTables 1 0 (selfdestructBaseCost fork) evm after := by
  unfold selfdestructStep at h
  simp only [plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  have m := ((popWord_moves h1).trans (accessAddress_moves e1 (Base.toAddressMasked word))).trans
    (recordAccountRead_moves _ (Base.toAddressMasked word))
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, he, rfl⟩
  · obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    -- The end of SELFDESTRUCT returns a run, whose result keeps the stack, gas, code and jumps.
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    exact ((((m.trans (chargeGas_moves h2)).trans (chargeStateGas_moves h3)).weaken (t' := 1)
      (l' := 0) (p' := selfdestructBaseCost fork)
      (hp := by simp only [selfdestructCost]; omega)).follows rfl rfl rfl rfl)
  · exact .halt m (Nat.le_refl _) he

/-! ## SETSELFDELEGATE -/

/-- SETSELFDELEGATE takes a word, leaves none and pays its access. -/
theorem setselfdelegateStep_follows {evm after : Evm fork Meter}
    (h : setselfdelegateStep fork evm = .ok after) :
    FollowsTables 1 0 SETSELFDELEGATE_ACCESS_GAS evm after := by
  obtain ⟨-, word, e1, e2, code, e3, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
  have m := ((popWord_moves h1).trans (chargeGas_moves h2)).trans (chargeGas_moves h3)
  -- The record of the indicator and the end of the frame keep the stack, the gas and the code.
  have m' : Moves 0 0 0 e3 { e3 with
      state := selfDelegateState e3.state e3.message.currentTarget (Base.toAddressMasked word)
      output := .empty
      running := false } := .of_eq rfl rfl rfl rfl
  exact ((m.trans m').weaken (hp := by omega)).toFollows

end EthLib.Execution.Evm
