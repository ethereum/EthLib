module

public import EthLib.Execution.Proofs.Transactions.KeyCharges

/-!
# Native set-key frames

The [default code][default] still applies after a successful [set-key operation][set].

[default]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#default-code
[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State

/-- A sender that selects set-key either fails at entry or runs the native operation. -/
theorem executeFrame_dispatch_setKey
    -- The frame and its context at entry.
    {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame} {run : FrameRun}
    -- The frame runs on behalf of the sender.
    (mode : frame.mode = .sender)
    -- The call targets the sender itself.
    (target : env.tx.resolveTarget frame = env.tx.sender)
    -- The call transfers no value.
    (value : frame.value = 0)
    -- The data has at least one byte.
    (size : 1 ≤ frame.data.size)
    -- The first byte selects set-key.
    (selector : frame.data.extract 0 1 = SET_KEY_SELECTOR)
    -- No precompile takes precedence.
    (pre : frameHasPrecompile .hegota precompiles env.tx.sender = false)
    -- Nor does a protocol verifier.
    (protocol : isProtocolVerifier .hegota env.tx.sender = false)
    -- The sender has no code or delegates to the default code.
    (code : (run.state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH ∨
      isKeyedAccount .hegota run.state env.tx.sender = true) :
    -- The access charge depends on whether the sender is warm.
    let warm := frameWarm .hegota blockEnv run
    let access := accountAccessCost .hegota (AccessKind.of env.tx.sender warm)
    let budget := frame.limits.execution.toNat
    -- The operation receives the gas left after entry and the record of the account read.
    executeFrame .hegota blockEnv env gasPrice precompiles index frame run =
      .ok (if budget < access then { receipt := failedReceipt budget, refund := 0, run }
        else executeSetKey .hegota env index frame
          { run with state := run.state.recordAccountRead env.tx.sender }
          (budget - access) (warm.insert env.tx.sender)) := by
  let state := run.state.recordAccountRead env.tx.sender
  have active : runsDefaultOperation .hegota state env frame env.tx.sender precompiles
      SET_KEY_SELECTOR = true := by
    simp [runsDefaultOperation, mode, size, selector, pre, protocol]
    exact ⟨by decide, code⟩
  -- The other two selectors cannot match.
  have vouch : runsDefaultOperation .hegota state env frame env.tx.sender precompiles
      VOUCH_SELECTOR = false := by
    simp only [runsDefaultOperation, selector,
      show (SET_KEY_SELECTOR == VOUCH_SELECTOR) = false from rfl, Bool.and_false, Bool.false_and]
  have delegate : runsKeyedSetDelegate .hegota state env frame env.tx.sender precompiles =
      false := by
    simp only [runsKeyedSetDelegate, selector,
      show (SET_KEY_SELECTOR == SET_DELEGATE_SELECTOR) = false from rfl, Bool.and_false,
      Bool.false_and]
  dsimp only [state] at vouch delegate active
  unfold executeFrame
  simp only [mode, target, value, reduceCtorEq, ↓reduceIte, false_and, ne_eq, not_true_eq_false,
    vouch, delegate, active, Bool.false_eq_true, pure, Except.pure]
  split <;> rfl

open EthLib.Cryptography.Hash.Keccak

/-- A commit keeps the sender keyed and writes exactly the words that the frame paid for. -/
theorem KeyCharges.store {state written : TransactionState} {sender : Address}
    -- The outstanding charges and the words to commit.
    {words : List (Bytes32 × U256)} {q : KeyCharges} (i : Nat)
    -- The sender committed all the words.
    (stored : storeKey .hegota state sender words = .ok written)
    -- Assumed: the default indicator and empty code have different hashes.
    (indicator : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The sender had no code or already held the keyed indicator.
    (code : (state.getAccount sender).codeHash = EMPTY_CODE_HASH ∨
      isKeyedAccount .hegota state sender = true)
    -- Each word agrees with the outstanding charges at entry.
    (current : ∀ s ∈ slots, state.getStorage sender s = q.word s) :
    -- Later frames still run the default code.
    isKeyedAccount .hegota written sender = true ∧
      -- The account now exists.
      written.isAccountAlive sender = true ∧
      -- The transaction's original words are unchanged.
      written.getStorageOriginal = state.getStorageOriginal ∧
      -- A slot that the new key skips keeps its old value.
      ∀ s ∈ slots, written.getStorage sender s = (words.foldl (write i) q).word s := by
  -- The indicator write makes the sender keyed before the first storage write.
  obtain ⟨base, keyed, original, same, writes⟩ : ∃ base : TransactionState,
      isKeyedAccount .hegota base sender = true ∧
      base.getStorageOriginal = state.getStorageOriginal ∧
      (∀ s ∈ slots, base.getStorage sender s = q.word s) ∧
      writeKeyWords sender base words = .ok written := by
    unfold storeKey at stored
    split at stored
    · split at stored
      · cases stored
      rename_i next set
      have hash := (TransactionState.getAccount_setCode set).1
      have present : next.getAccount sender ≠ EMPTY_ACCOUNT := by
        rw [hash]
        exact fun eq => indicator (congrArg Account.codeHash eq)
      refine ⟨next, ?_, TransactionState.getStorageOriginal_setCode set, ?_, stored⟩
      · rw [isKeyedAccount, TransactionState.getAccountCode, hash,
          TransactionState.getCode_setCode_self set indicator]
        rfl
      · exact fun s mem =>
          (TransactionState.getStorage_setCode_self set (.inr present) s).trans (current s mem)
    · exact ⟨state, code.resolve_left (by assumption), rfl, current, stored⟩
  clear stored code current
  induction words generalizing q base with
  | nil =>
    cases writes
    refine ⟨keyed, ?_, original, same⟩
    cases dead : written.isAccountAlive sender with
    | true => rfl
    | false =>
      have empty := TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty.mp dead
      exact absurd (congrArg Account.codeHash empty) (codeHash_ne_empty_of_isKeyedAccount keyed)
  | cons item rest ih =>
    obtain ⟨slot, value⟩ := item
    rw [writeKeyWords] at writes
    split at writes
    · cases writes
    rename_i next set
    apply ih (q := write i q (slot, value)) (base := next) _ _ _ writes
    · rw [isKeyedAccount, TransactionState.getAccountCode, TransactionState.getCode_setStorage set,
        TransactionState.getAccount, TransactionState.getAccountOptional_setStorage set]
      exact keyed
    · exact (TransactionState.getStorageOriginal_setStorage set).trans original
    · intro s mem
      dsimp only [write]
      split
      · rename_i eq
        rw [eq]
        exact TransactionState.getStorage_setStorage_self set
      · rename_i ne
        exact (TransactionState.getStorage_setStorage_of_ne set (.inr ne)).trans (same s mem)

end EthLib.Execution.Transactions
