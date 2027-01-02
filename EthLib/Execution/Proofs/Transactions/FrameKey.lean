module

public import EthLib.Execution.Proofs.State.Frame
public import EthLib.Execution.Proofs.Transactions.DefaultVerify
public import EthLib.Execution.Proofs.Transactions.HasClaim
public import EthLib.Execution.Proofs.Transactions.SetKey
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.Transactions.SetDelegate

/-!
# Proofs for keyed accounts in frame transactions

A keyed account approves only a claim under its [stored key][key] on the transaction digest.

The [set-delegate operation][delegate] checks the current key before replacing the indicator.

[delegate]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#set-delegate-operation
[key]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#account-key
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- The proof frame must name the verifier and bind the key to one of the two digest widths. -/
theorem provesKey_eq_true_iff
    -- Any verifier and key.
    {env : FrameTxEnv} {verifier : Address} {key : ByteArray} :
    -- The key matches exactly when the transaction contains a matching claim.
    provesKey env verifier key = true ↔
      -- A proof frame must supply the claim.
      ∃ frame ∈ env.tx.frames, frame.mode = .proof ∧
        -- The target is the stored verifier.
        (env.tx.resolveTarget frame).toU256 = verifier.toU256 ∧
        -- The message is the first 32 bytes of the signature hash or all 40 bytes.
        ∃ msg ∈ [bytesOfVector env.signatureHash, bytesOfVector env.signatureHash40],
          -- Both length bytes, one byte each, and the complete key and message must match.
          env.resolvedClaim frame.data =
            (⟨#[key.size.toUInt8, msg.size.toUInt8]⟩ : ByteArray) ++ key ++ msg := by
  simp only [provesKey, Bool.or_eq_true, FrameTxEnv.provesClaim_eq_true_iff]
  constructor
  · rintro (⟨f, hf, mode, target, claim⟩ | ⟨f, hf, mode, target, claim⟩)
    · exact ⟨f, hf, mode, target, _, List.mem_cons_self, claim⟩
    · exact ⟨f, hf, mode, target, _, List.mem_cons_of_mem _ List.mem_cons_self, claim⟩
  · rintro ⟨f, hf, mode, target, msg, hm, claim⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inl ⟨f, hf, mode, target, claim⟩
    · exact .inr ⟨f, hf, mode, target, claim⟩

/-- Authentication requires all the reads for the stored key and a claim under its verifier. -/
theorem checkAccountKey_eq_some_true_iff
    -- The state, transaction, target, execution gas and warm slots at entry.
    (state : TransactionState) (env : FrameTxEnv) (target : Address) (gas : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    -- The key occupies up to three consecutive slots.
    let slot0 := KEY_SLOT.toBeBytes
    let slot1 := U256.toBeBytes (KEY_SLOT + 1)
    let slot2 := U256.toBeBytes (KEY_SLOT + 2)
    -- The first word gives the verifier and the length of the key.
    let word := (state.getStorage target slot0).toBeBytes
    let verifier : Address := Vector.ofFn fun i => word[i.val]
    let k := word[20].toNat
    -- Two words hold up to 43 bytes of key after the 21 bytes of metadata.
    let twoWords := bytesOfVector word ++ bytesOfVector (state.getStorage target slot1).toBeBytes
    let data := if 43 < k then twoWords ++ bytesOfVector (state.getStorage target slot2).toBeBytes
      else twoWords
    (checkAccountKey fork state env target gas warm).result = some true ↔
      -- The length is valid.
      32 ≤ k ∧ k ≤ 64 ∧
      -- The budget covers the required words.
      keyReadCost fork warm target slot0 + keyReadCost fork warm target slot1 +
        (if 43 < k then keyReadCost fork warm target slot2 else 0) ≤ gas ∧
      -- The verifier and key match a claim, ignoring padding after the key.
      provesKey env verifier (data.extract 21 (21 + k)) = true := by
  unfold checkAccountKey
  dsimp only
  split
  · exact iff_of_false (by simp) (fun h => by omega)
  split
  · exact iff_of_false (by simp) (fun h => by omega)
  split
  · exact iff_of_false (by simp) (fun h => by omega)
  split
  · split
    · exact iff_of_false (by simp) (fun h => by omega)
    · simp only [Option.some.injEq]
      exact ⟨fun h => ⟨by omega, by omega, by omega, h⟩, fun h => h.2.2.2⟩
  · simp only [Option.some.injEq]
    exact ⟨fun h => ⟨by omega, by omega, by omega, h⟩, fun h => h.2.2.2⟩

/-- The key check lists exactly the paid reads, even on a revert or halt. -/
theorem checkAccountKey_paid_reads
    -- The target, its available execution gas and the slots warm before this check.
    (state : TransactionState) (env : FrameTxEnv) (target : Address) (gas : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    -- The consecutive slots have independent access prices.
    let slot0 := KEY_SLOT.toBeBytes
    let slot1 := U256.toBeBytes (KEY_SLOT + 1)
    let slot2 := U256.toBeBytes (KEY_SLOT + 2)
    let oneWordCost := keyReadCost fork warm target slot0
    let twoWordsCost := oneWordCost + keyReadCost fork warm target slot1
    -- Only a valid length above 43 requires a third word.
    let k := (state.getStorage target slot0).toBeBytes[20].toNat
    let third := 43 < k ∧ k ≤ 64
    let price := if third then twoWordsCost + keyReadCost fork warm target slot2 else twoWordsCost
    let check := checkAccountKey fork state env target gas warm
    -- The check covers only the slots that the budget paid for.
    check.slots = (if gas < oneWordCost then [] else if gas < twoWordsCost then [slot0]
      else if third ∧ price ≤ gas then [slot0, slot1, slot2] else [slot0, slot1]) ∧
    -- The gas left is the budget less the price, so a halt leaves none.
    check.gasLeft = gas - price ∧
    -- The check halts exactly when the budget falls short of the price.
    (check.result = none ↔ gas < price) := by
  unfold checkAccountKey
  dsimp only
  generalize (state.getStorage target KEY_SLOT.toBeBytes).toBeBytes[20].toNat = k
  generalize keyReadCost fork warm target KEY_SLOT.toBeBytes = first
  generalize keyReadCost fork warm target (KEY_SLOT + 1).toBeBytes = second
  generalize keyReadCost fork warm target (KEY_SLOT + 2).toBeBytes = last
  -- Split first at each shortfall, then at the length boundaries.
  repeat' split
  all_goals
    simp only [Option.some_ne_none, true_iff, false_iff, true_and]
    omega

/-- A keyed account's indicator cannot be the empty code. -/
theorem codeHash_ne_empty_of_isKeyedAccount {state : TransactionState} {target : Address}
    (keyed : isKeyedAccount fork state target = true) :
    (state.getAccount target).codeHash ≠ EMPTY_CODE_HASH := by
  intro empty
  simp only [isKeyedAccount, TransactionState.getAccountCode, empty, TransactionState.getCode,
    ↓reduceIte, Except.toOption, Option.any, isKeyedCode, Bool.and_eq_true,
    beq_iff_eq] at keyed
  have h := congrArg ByteArray.size keyed.2
  simp only [ecdsaDisabledIndicator, ByteArray.size_append] at h
  exact (by decide : (0 : Nat) ≠ 3 + 20) h

/-- A successful keyed verification authenticates the stored key and grants the exact scope. -/
theorem executeFrame_keyedVerify_success
    -- The transaction, execution environment and frame being verified.
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome} {target : Address}
    -- The frame resolves to this target.
    (ht : env.tx.resolveTarget frame = target)
    -- The target holds the disabled indicator for the default account.
    (keyed : isKeyedAccount fork run.state target = true)
    -- The target is no precompile.
    (hp : frameHasPrecompile fork precompiles target = false)
    -- Nor does the target name a protocol verifier.
    (hv : isProtocolVerifier fork target = false)
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The frame runs to completion.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- Its receipt records success.
    (success : outcome.receipt.status = .success) :
    -- The check has the gas left after target access.
    let access := accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
    let state := run.state.recordAccountRead target
    let check := checkAccountKey fork state env target (frame.limits.execution.toNat - access)
      run.journal.warmKeys
    -- The execution limit covers entry.
    access ≤ frame.limits.execution.toNat ∧
    -- The flags allow at least one approval.
    frame.flags.toNat % 4 ≠ 0 ∧
    -- A keyed verification carries no data.
    frame.data.size = 0 ∧
    -- The stored key has a matching claim.
    check.result = some true ∧
    -- The frame paid for entry and the reads.
    outcome.receipt.gasUsed.execution = frame.limits.execution.toNat - check.gasLeft ∧
    -- The paid slots join the warm set.
    outcome.run.journal.warmKeys = check.warmKeys run.journal.warmKeys target ∧
    -- The approval used the scope in the frame.
    ∃ approved pool, attemptApproval fork state { env, index, receipts := run.receipts }
        frame.limits.state.toNat run.st (frame.flags.toNat % 4) =
          .approved approved pool outcome.run.st ∧
      -- The final state records the reads of this key.
      outcome.run.state = check.record approved target := by
  have ne := codeHash_ne_empty_of_isKeyedAccount keyed
  have hk : isKeyedAccount fork (run.state.recordAccountRead target) target = true := keyed
  unfold executeFrame at ran
  simp only [mode, ht, reduceCtorEq, ↓reduceIte, hp, hv, Bool.not_false, hk, or_true,
    and_self, TransactionState.getAccount_recordAccountRead, ne, beq_eq_false_iff_ne.mpr ne,
    verifyApproval, Bool.false_eq_true, verifyKeyCheck, false_or] at ran
  dsimp only
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at ran
    cases ran
    cases success
  rw [ite_eq_right short] at ran
  refine ⟨Nat.le_of_not_gt short, ?_⟩
  -- Scope and calldata are checked before reading the key.
  by_cases bad : frame.flags.toNat % 4 = 0 ∨ frame.data.size ≠ 0
  · rw [ite_eq_left bad] at ran
    cases ran
    cases success
  rw [ite_eq_right bad] at ran
  obtain ⟨scope, data⟩ := not_or.mp bad
  refine ⟨scope, Classical.byContradiction data, ?_⟩
  -- A successful receipt requires a grant, which in turn requires the stored key.
  split at ran
  · rename_i grant
    cases ran
    split at grant
    · cases grant
    · cases grant
    · exact ⟨‹_ = some true›, rfl, rfl, _, _, grant, rfl⟩
  · cases ran
    cases success
  · cases ran
    cases success
  · cases ran

/-- A failed keyed verification retains only the paid reads and the charge for execution. -/
theorem executeFrame_keyedVerify_failure
    -- The transaction, execution environment and frame being verified.
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome} {target : Address}
    -- The frame resolves to this target.
    (ht : env.tx.resolveTarget frame = target)
    -- The target holds the disabled indicator for the default account.
    (keyed : isKeyedAccount fork run.state target = true)
    -- The target is no precompile.
    (hp : frameHasPrecompile fork precompiles target = false)
    -- Nor does the target name a protocol verifier.
    (hv : isProtocolVerifier fork target = false)
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The frame runs to completion.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The execution limit covers the target access.
    (paid : accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run)) ≤
      frame.limits.execution.toNat)
    -- Verification failed after entry.
    (failed : outcome.receipt.status = .failure) :
    -- A bad scope or nonempty data can prevent the key reads.
    let access := accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
    let state := run.state.recordAccountRead target
    let check := verifyKeyCheck fork state env frame target false
      (frame.limits.execution.toNat - access) run.journal.warmKeys
    -- Account, storage, transient storage and code reads give the original values.
    outcome.run.state.ReadsAs run.state ∧
    -- The approvals and journal are unchanged, with paid reads retained for the block.
    outcome.run = { run with state := check.record state target } ∧
    -- No refund accrues.
    outcome.refund = 0 ∧
    -- Refusal charges the gas spent, while an exceptional halt consumes the full budget.
    let approval := verifyApproval fork state { env, index, receipts := run.receipts }
      frame.limits.state.toNat run.st frame false check
    (approval = .refused ∧
      outcome.receipt = failedReceipt (frame.limits.execution.toNat - check.gasLeft)) ∨
    (approval = .halted ∧ outcome.receipt = failedReceipt frame.limits.execution.toNat) := by
  have ne := codeHash_ne_empty_of_isKeyedAccount keyed
  have hk : isKeyedAccount fork (run.state.recordAccountRead target) target = true := keyed
  unfold executeFrame at ran
  simp only [mode, ht, reduceCtorEq, ↓reduceIte, hp, hv, Bool.not_false, hk, or_true,
    and_self, TransactionState.getAccount_recordAccountRead, ne, beq_eq_false_iff_ne.mpr ne,
    Nat.not_lt.mpr paid] at ran
  dsimp only
  split at ran
  · cases ran
    cases failed
  · rename_i refused
    cases ran
    exact ⟨.refl run.state, rfl, rfl, .inl ⟨refused, rfl⟩⟩
  · rename_i halted
    cases ran
    exact ⟨.refl run.state, rfl, rfl, .inr ⟨halted, rfl⟩⟩
  · cases ran

/-- A keyed set-delegate frame cannot select vouch. -/
private theorem noVouch_of_keyedSetDelegate
    {state : TransactionState} {env : FrameTxEnv} {frame : Frame} {target : Address}
    {precompiles : Address → Option Address}
    (keyed : runsKeyedSetDelegate fork state env frame target precompiles = true) :
    runsDefaultOperation fork state env frame target precompiles VOUCH_SELECTOR = false := by
  simp only [runsKeyedSetDelegate, Bool.and_eq_true, beq_iff_eq, and_assoc] at keyed
  have selector : frame.data.extract 0 1 = SET_DELEGATE_SELECTOR := keyed.2.2.2.2.1
  simp only [runsDefaultOperation, selector,
    show (SET_DELEGATE_SELECTOR == VOUCH_SELECTOR) = false from rfl, Bool.and_false,
    Bool.false_and]

/-- Replacing a keyed indicator requires the current key and charges only execution gas. -/
theorem executeFrame_keyedSetDelegate_success
    -- The transaction, execution environment and sender frame.
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    -- The frame's target is the keyed sender, and it selects the set-delegate operation.
    (keyed : runsKeyedSetDelegate fork run.state env frame (env.tx.resolveTarget frame)
      precompiles = true)
    -- The frame returns a receipt.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The replacement succeeds.
    (success : outcome.receipt.status = .success) :
    -- Check the key in storage at the start of this frame with the gas left after entry.
    let sender := env.tx.sender
    let budget := frame.limits.execution.toNat
    let access := accountAccessCost fork (AccessKind.of sender (frameWarm fork blockEnv run))
    let state := run.state.recordAccountRead sender
    let check := checkAccountKey fork state env sender (budget - access) run.journal.warmKeys
    -- The frame paid for entry, and the sender covered the transfer to itself.
    access ≤ budget ∧ frame.value.toNat ≤ (run.state.getAccount sender).balance.toNat ∧
    -- The data names an allowed wallet.
    ∃ address : WalletDelegate, setDelegateRecipient frame.data = some address ∧
      -- The transaction proves the key and can pay for the write.
      check.result = some true ∧ SETSELFDELEGATE_WRITE_GAS ≤ check.gasLeft ∧
      -- The sender receives the ECDSA-disabled indicator for that wallet.
      ∃ written, state.setCode fork sender (ecdsaDisabledIndicator address.val) = .ok written ∧
        -- Entry, key reads and the write account for the entire charge.
        outcome.receipt = {
          status := .success,
          gasUsed := {
            execution := budget - (check.gasLeft - SETSELFDELEGATE_WRITE_GAS), state := 0 },
          logs := [] } ∧
        -- No refund accrues.
        outcome.refund = 0 ∧
        -- The sender and paid slots stay warm and the block retains the reads.
        outcome.run = { run with
          state := check.record written sender,
          journal := { run.journal with
            warmAddresses := (frameWarm fork blockEnv run).insert sender,
            warmKeys := check.warmKeys run.journal.warmKeys sender } } := by
  have ht : env.tx.resolveTarget frame = env.tx.sender := by
    simp only [runsKeyedSetDelegate, Bool.and_eq_true, beq_iff_eq, and_assoc] at keyed
    exact keyed.2.2.1
  rw [ht] at keyed
  have mode : frame.mode = .sender := by
    simp only [runsKeyedSetDelegate, Bool.and_eq_true, beq_iff_eq, and_assoc] at keyed
    exact keyed.2.1
  have hk : runsKeyedSetDelegate fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender precompiles = true := keyed
  -- A frame that cannot pay for entry fails.
  have paid : accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) ≤
      frame.limits.execution.toNat := by
    refine Nat.not_lt.mp fun short => ?_
    rw [executeFrame_of_lt_access (by simp [mode]) (by rwa [ht])] at ran
    cases ran
    cases success
  -- A frame whose sender cannot cover the transfer fails.
  have balance : frame.value.toNat ≤ (run.state.getAccount env.tx.sender).balance.toNat := by
    refine Nat.not_lt.mp fun short => ?_
    have nonzero : frame.value ≠ 0 := fun zero => by simp [zero] at short
    unfold executeFrame at ran
    simp only [mode, ht, reduceCtorEq, ↓reduceIte, Nat.not_lt.mpr paid, false_and, frameOrigin,
      TransactionState.recordAccountRead_recordAccountRead,
      TransactionState.getAccount_recordAccountRead, nonzero, short, ne_eq, not_false_eq_true,
      and_self, pure, Except.pure] at ran
    cases ran
    cases success
  unfold executeFrame at ran
  simp only [mode, ht, reduceCtorEq, ↓reduceIte, Nat.not_lt.mpr paid, false_and, frameOrigin,
    TransactionState.recordAccountRead_recordAccountRead, ite_self,
    TransactionState.getAccount_recordAccountRead, Nat.not_lt.mpr balance, and_false,
    noVouch_of_keyedSetDelegate hk, hk] at ran
  dsimp only
  refine ⟨paid, balance, ?_⟩
  split at ran
  · cases ran
    cases success
  · cases ran
    cases success
  · cases ran
  · rename_i wrote
    obtain ⟨address, recipient, valid, enough, hset, left, _⟩ :=
      keyedSetDelegateOperation_written_iff.mp wrote
    cases ran
    rw [left]
    rw [recipient] at valid enough ⊢
    exact ⟨address, rfl, valid, enough, _, hset, rfl, rfl, rfl⟩

/-- A failed replacement keeps the paid reads and restores the previous journal. -/
theorem executeFrame_keyedSetDelegate_failure
    -- The transaction, execution environment and sender frame.
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    -- The frame's target is the keyed sender, and it selects the set-delegate operation.
    (keyed : runsKeyedSetDelegate fork run.state env frame (env.tx.resolveTarget frame)
      precompiles = true)
    -- The frame pays for entry.
    (paid : accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) ≤
      frame.limits.execution.toNat)
    -- The sender can cover the transfer to itself.
    (balance : frame.value.toNat ≤ (run.state.getAccount env.tx.sender).balance.toNat)
    -- The frame returns a receipt.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The replacement fails.
    (failed : outcome.receipt.status = .failure) :
    -- A malformed destination prevents any key reads.
    let sender := env.tx.sender
    let budget := frame.limits.execution.toNat
    let access := accountAccessCost fork (AccessKind.of sender (frameWarm fork blockEnv run))
    let state := run.state.recordAccountRead sender
    let delegate := setDelegateRecipient frame.data
    let check := keyedSetDelegateCheck fork state env sender delegate (budget - access)
      run.journal.warmKeys
    -- All account, storage, transient storage and code reads give the original values.
    outcome.run.state.ReadsAs run.state ∧
    -- Only the paid reads persist.
    outcome.run = { run with state := check.record state sender } ∧
    -- No refund accrues.
    outcome.refund = 0 ∧
    -- Reverting charges the gas spent, while a halt consumes the full budget.
    let op := keyedSetDelegateOperation fork state env delegate check frame.limits.state.toNat
    (op = .reverted ∧ outcome.receipt = failedReceipt (budget - check.gasLeft)) ∨
    (op = .halted ∧ outcome.receipt = failedReceipt budget) := by
  have ht : env.tx.resolveTarget frame = env.tx.sender := by
    simp only [runsKeyedSetDelegate, Bool.and_eq_true, beq_iff_eq, and_assoc] at keyed
    exact keyed.2.2.1
  rw [ht] at keyed
  have mode : frame.mode = .sender := by
    simp only [runsKeyedSetDelegate, Bool.and_eq_true, beq_iff_eq, and_assoc] at keyed
    exact keyed.2.1
  have hk : runsKeyedSetDelegate fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender precompiles = true := keyed
  unfold executeFrame at ran
  simp only [mode, ht, reduceCtorEq, ↓reduceIte, Nat.not_lt.mpr paid, false_and, frameOrigin,
    TransactionState.recordAccountRead_recordAccountRead, ite_self,
    TransactionState.getAccount_recordAccountRead, Nat.not_lt.mpr balance, and_false,
    noVouch_of_keyedSetDelegate hk, hk] at ran
  dsimp only
  split at ran
  · rename_i reverted
    cases ran
    exact ⟨.refl run.state, rfl, rfl, .inl ⟨reverted, rfl⟩⟩
  · rename_i halted
    cases ran
    exact ⟨.refl run.state, rfl, rfl, .inr ⟨halted, rfl⟩⟩
  · cases ran
  · cases ran
    cases failed

/-! ## Installing or replacing a key

The [set-key operation][set] checks both claims and writes the new key in two or three words.

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
-/

variable {env : FrameTxEnv} {sender : Address}

/-- Storage writes preserve the code hash and leave the last value written at each slot. -/
private theorem writeKeyWords_reads {state written : TransactionState}
    -- The sender committed a sequence of storage writes.
    {words : List (Bytes32 × U256)} (ok : writeKeyWords sender state words = .ok written) :
    -- The sender keeps its code hash.
    (written.getAccount sender).codeHash = (state.getAccount sender).codeHash ∧
    -- Looking up any code hash gives the same result.
    (∀ hash, written.getCode hash = state.getCode hash) ∧
    -- Each slot holds its last write or, if untouched, its original value.
    ∀ slot, written.getStorage sender slot = words.foldl
      (fun value item => if slot = item.1 then item.2 else value)
        (state.getStorage sender slot) := by
  induction words generalizing state with
  | nil => cases ok; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | cons item rest ih =>
    obtain ⟨key, value⟩ := item
    rw [writeKeyWords] at ok
    split at ok
    · cases ok
    · rename_i next hset
      obtain ⟨code, codes, storage⟩ := ih ok
      constructor
      · rw [code, TransactionState.getAccount, TransactionState.getAccountOptional_setStorage hset]
        rfl
      refine ⟨fun hash => ?_, ?_⟩
      · rw [codes, TransactionState.getCode_setStorage hset]
        rfl
      intro slot
      rw [storage, List.foldl_cons]
      congr 1
      split
      · rename_i eq
        rw [eq]
        exact TransactionState.getStorage_setStorage_self hset
      · rename_i ne
        rw [TransactionState.getStorage_setStorage_of_ne hset (.inr ne)]
        rfl

private theorem keySlot_ne_add_one : KEY_SLOT.toBeBytes ≠ (KEY_SLOT + 1).toBeBytes :=
  fun eq => (by decide : KEY_SLOT ≠ KEY_SLOT + 1) (U256.toBeBytes_inj eq)

private theorem keySlot_ne_add_two : KEY_SLOT.toBeBytes ≠ (KEY_SLOT + 2).toBeBytes :=
  fun eq => (by decide : KEY_SLOT ≠ KEY_SLOT + 2) (U256.toBeBytes_inj eq)

private theorem keySlot_add_one_ne_add_two : (KEY_SLOT + 1).toBeBytes ≠ (KEY_SLOT + 2).toBeBytes :=
  fun eq => (by decide : KEY_SLOT + 1 ≠ KEY_SLOT + 2) (U256.toBeBytes_inj eq)

/-- Read the words after the storage writes, independently of how the sender obtained its code. -/
private theorem getStorage_of_writeKeyWords
    {state written : TransactionState} {verifier : Address} {key : ByteArray}
    -- The sender wrote the packed key.
    (ok : writeKeyWords sender state (keyWords verifier key) = .ok written)
    (slot : Bytes32) :
    -- The packed bytes begin with the verifier and the one-byte length.
    let data := bytesOfVector verifier ++ (⟨#[key.size.toUInt8]⟩ : ByteArray) ++ key
    -- Every other slot keeps its old value.
    written.getStorage sender slot =
      if slot = KEY_SLOT.toBeBytes then keyWord data 0
      else if slot = (KEY_SLOT + 1).toBeBytes then keyWord data 32
      else if 43 < key.size ∧ slot = (KEY_SLOT + 2).toBeBytes then keyWord data 64
      else state.getStorage sender slot := by
  dsimp only
  rw [(writeKeyWords_reads ok).2.2]
  by_cases long : 43 < key.size <;>
    simp only [keyWords, long, ↓reduceIte, List.foldl_cons, List.foldl_nil, true_and, false_and]
  all_goals
    by_cases h0 : slot = KEY_SLOT.toBeBytes
    · simp only [h0, keySlot_ne_add_one, keySlot_ne_add_two, ↓reduceIte]
    · rw [ite_eq_right h0, ite_eq_right h0] <;>
        by_cases h1 : slot = (KEY_SLOT + 1).toBeBytes <;>
        simp only [h1, keySlot_add_one_ne_add_two, ↓reduceIte]

open EthLib.Cryptography.Hash.Keccak in
/-- Set-key leaves the default indicator and preserves the third word for a short key. -/
theorem storeKey_keyed {state written : TransactionState} {verifier : Address} {key : ByteArray}
    -- The sender runs the default code at a fork with frame transactions.
    (since : .hegota ≤ fork)
    -- The sender has either no code or the keyed indicator.
    (code : (state.getAccount sender).codeHash = EMPTY_CODE_HASH ∨
      isKeyedAccount fork state sender = true)
    -- Assumed only on installation, the indicator and empty code have distinct hashes.
    (install : (state.getAccount sender).codeHash = EMPTY_CODE_HASH →
      keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The sender committed the key.
    (stored : storeKey fork state sender (keyWords verifier key) = .ok written) :
    -- The sender holds the default indicator.
    isKeyedAccount fork written sender = true ∧
    -- A shorter replacement leaves any old third word in place.
    (key.size ≤ 43 → written.getStorage sender (KEY_SLOT + 2).toBeBytes =
      state.getStorage sender (KEY_SLOT + 2).toBeBytes) := by
  -- Separate the indicator write from the storage writes.
  obtain ⟨base, keyed, third, writes⟩ : ∃ base : TransactionState,
      isKeyedAccount fork base sender = true ∧
      base.getStorage sender (KEY_SLOT + 2).toBeBytes =
        state.getStorage sender (KEY_SLOT + 2).toBeBytes ∧
      writeKeyWords sender base (keyWords verifier key) = .ok written := by
    unfold storeKey at stored
    split at stored
    · rename_i empty
      split at stored
      · cases stored
      · rename_i next set
        have hash := (TransactionState.getAccount_setCode set).1
        refine ⟨next, ?_, TransactionState.getStorage_setCode_self set (.inr ?_) _, stored⟩
        · rw [isKeyedAccount, TransactionState.getAccountCode, hash,
            TransactionState.getCode_setCode_self set (install empty)]
          simp [Except.toOption, isKeyedCode, since]
        · rw [hash]
          exact fun eq => install empty (congrArg Account.codeHash eq)
    · exact ⟨state, code.resolve_left (by assumption), rfl, stored⟩
  obtain ⟨hash, codes, -⟩ := writeKeyWords_reads writes
  constructor
  · rw [isKeyedAccount, TransactionState.getAccountCode, hash, codes]
    exact keyed
  · intro short
    rw [getStorage_of_writeKeyWords writes]
    simp only [Ne.symm keySlot_ne_add_two, Ne.symm keySlot_add_one_ne_add_two,
      Nat.not_lt.mpr short, false_and, ↓reduceIte, third]

/-- Set-key replaces the first two words and replaces the third only for a key over 43 bytes. -/
theorem storeKey_storage {state written : TransactionState} {verifier : Address} {key : ByteArray}
    -- The indicator and words were committed.
    (ok : storeKey fork state sender (keyWords verifier key) = .ok written)
    -- Assumed: no indicator has the Keccak-256 hash of the empty code.
    (indicators : IndicatorsNotEmpty) (slot : Bytes32) :
    -- The packed bytes begin with the verifier and the one-byte length.
    let data := bytesOfVector verifier ++ (⟨#[key.size.toUInt8]⟩ : ByteArray) ++ key
    -- Every other slot keeps its old value.
    written.getStorage sender slot =
      if slot = KEY_SLOT.toBeBytes then keyWord data 0
      else if slot = (KEY_SLOT + 1).toBeBytes then keyWord data 32
      else if 43 < key.size ∧ slot = (KEY_SLOT + 2).toBeBytes then keyWord data 64
      else state.getStorage sender slot := by
  unfold storeKey at ok
  split at ok
  · split at ok
    · cases ok
    · rename_i next hcode
      have nonempty : next.getAccount sender ≠ EMPTY_ACCOUNT := by
        rw [(TransactionState.getAccount_setCode hcode).1]
        exact fun eq => indicators _ (congrArg Account.codeHash eq)
      -- An installation also preserves the slots outside the new key.
      dsimp only
      rw [getStorage_of_writeKeyWords ok, TransactionState.getStorage_setCode_self hcode
        (.inr nonempty)]
  · exact getStorage_of_writeKeyWords ok slot

/-- A successful set-key frame proves both keys and writes precisely the proposed key. -/
theorem executeSetKey_success {index : Nat} {frame : Frame} {run : FrameRun}
    {gas : Nat} {warm : Std.ExtTreeSet Address}
    -- The receipt records success.
    (success : (executeSetKey fork env index frame run gas warm).receipt.status = .success) :
    -- The frame carries a verifier and a key of 32 to 64 bytes.
    ∃ h : 53 ≤ frame.data.size ∧ frame.data.size ≤ 85,
      let verifier := setKeyVerifier frame.data h.1
      let key := frame.data.extract 21 frame.data.size
    -- The current key passes its check.
      (senderKeyCheck fork run.state env env.tx.sender gas run.journal.warmKeys).result =
        some true ∧
    -- A claim also proves the proposed key.
      provesKey env verifier key = true ∧
    -- The resulting state records the reads and stores exactly those words.
      ∃ reads : KeyCheck, storeKey fork (reads.record run.state env.tx.sender) env.tx.sender
        (keyWords verifier key) =
          .ok (executeSetKey fork env index frame run gas warm).run.state := by
  unfold executeSetKey applySetKey at success ⊢
  dsimp only at success ⊢
  split
  · rename_i failed
    rw [failed] at success
    cases success
  · rename_i paid words writes
    rw [writes] at success
    dsimp only at success
    split
    · rename_i e failed
      rw [failed] at success
      cases success
    · rename_i written stored
      unfold prepareSetKey at writes
      split at writes
      · rename_i valid
        dsimp only at writes
        split at writes
        · rename_i proved
          refine ⟨valid, proved.1, proved.2, ?_⟩
          -- Pricing can reject the writes, but it never changes their contents.
          unfold priceSetKey at writes
          dsimp only at writes
          split at writes <;> split at writes
          · cases writes
          · split at writes <;> cases writes
            exact ⟨_, stored⟩
          · cases writes
          · split at writes <;> cases writes
            exact ⟨_, stored⟩
        · cases writes
      · cases writes

/-! ## Reading the new [account key][account] after set-key

[account]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key
-/

/-- Reading a packed word in big-endian order recovers each byte, including zero padding. -/
private theorem getElem_keyWord (data : ByteArray) (offset i : Nat) (hi : i < 32) :
    (keyWord data offset).toBeBytes[i] = byteAtOrZero data (offset + i) := by
  rw [keyWord, U256.toBeBytes_fromBeBytes, Vector.getElem_ofFn]
  rfl

/-- The verifier and the length byte fill the first 21 bytes of the packed key. -/
private theorem size_keyHeader (verifier : Address) (size : Nat) :
    (bytesOfVector verifier ++ ByteArray.mk #[size.toUInt8]).size = 21 := by
  rw [ByteArray.size_append, size_bytesOfVector]
  rfl

/-- The slice after the header recovers the key from the two or three words that contain it. -/
private theorem extract_keyWords (verifier : Address) (key : ByteArray) (hi : key.size ≤ 64) :
    let data := bytesOfVector verifier ++ ByteArray.mk #[key.size.toUInt8] ++ key
    let word := fun offset => bytesOfVector (keyWord data offset).toBeBytes
    let first := word 0 ++ word 32
    let packed := if 43 < key.size then first ++ word 64 else first
    packed.extract 21 (21 + key.size) = key := by
  intro data word first packed
  have fits : 21 + key.size ≤ packed.size := by
    unfold packed first word
    split <;> simp only [ByteArray.size_append, size_bytesOfVector] <;> omega
  apply eq_of_byteAtOrZero (by rw [ByteArray.size_extract, Nat.min_eq_left fits]; omega)
  intro i
  rw [byteAtOrZero_extract, Nat.min_eq_left fits]
  split
  · rename_i inside
    -- Locate each byte in the first, second or third word.
    have read (offset j : Nat) (hj : j < 32) :
        byteAtOrZero (word offset) j = byteAtOrZero data (offset + j) := by
      rw [byteAtOrZero_bytesOfVector _ hj, getElem_keyWord]
    have bytes : byteAtOrZero packed (21 + i) = byteAtOrZero data (21 + i) := by
      unfold packed first
      have size (j : Nat) : (word j).size = 32 := size_bytesOfVector _
      split <;> simp only [byteAtOrZero_append, ByteArray.size_append, size]
      all_goals
        repeat' split
        all_goals rw [read _ _ (by omega)]; congr 1; omega
    rw [bytes]
    -- The 20-byte verifier and length byte precede the key.
    unfold data
    rw [byteAtOrZero_append, size_keyHeader, ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  · exact (byteAtOrZero_of_size_le (by omega)).symm

/-- Checking a stored key tests exactly the written verifier and bytes if the reads fit. -/
theorem checkAccountKey_of_storeKey
    {state written : TransactionState} {verifier : Address} {key : ByteArray}
    -- The commit returned this state.
    (stored : storeKey fork state sender (keyWords verifier key) = .ok written)
    -- The key length is in the range accepted by set-key.
    (lo : 32 ≤ key.size) (hi : key.size ≤ 64)
    -- The next check can use different claims, gas and warm slots.
    (query : FrameTxEnv) (gas : Nat) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    -- The key occupies up to three consecutive slots.
    let slot0 := KEY_SLOT.toBeBytes
    let slot1 := (KEY_SLOT + 1).toBeBytes
    let slot2 := (KEY_SLOT + 2).toBeBytes
    -- Only keys longer than 43 bytes require the third word.
    let price := keyReadCost fork warm sender slot0 + keyReadCost fork warm sender slot1 +
      (if 43 < key.size then keyReadCost fork warm sender slot2 else 0)
    let check := checkAccountKey fork written query sender gas warm
    -- Insufficient gas halts the check before it can return a truth value.
    check.result = (if gas < price then none else some (provesKey query verifier key)) ∧
    -- A check that can pay reads exactly the slots of the new key.
    (price ≤ gas → check.slots = [slot0, slot1] ++ (if 43 < key.size then [slot2] else [])) := by
  -- Only the written slots matter, even if installing the indicator changed the account.
  obtain ⟨before, wrote⟩ : ∃ before,
      writeKeyWords sender before (keyWords verifier key) = .ok written := by
    unfold storeKey at stored
    split at stored
    · split at stored
      · cases stored
      · exact ⟨_, stored⟩
    · exact ⟨_, stored⟩
  let data := bytesOfVector verifier ++ ByteArray.mk #[key.size.toUInt8] ++ key
  have first : written.getStorage sender KEY_SLOT.toBeBytes = keyWord data 0 := by
    simp only [getStorage_of_writeKeyWords wrote, ↓reduceIte, data]
  have second : written.getStorage sender (KEY_SLOT + 1).toBeBytes = keyWord data 32 := by
    simp only [getStorage_of_writeKeyWords wrote, Ne.symm keySlot_ne_add_one, ↓reduceIte, data]
  have third (long : 43 < key.size) :
      written.getStorage sender (KEY_SLOT + 2).toBeBytes = keyWord data 64 := by
    simp only [getStorage_of_writeKeyWords wrote, Ne.symm keySlot_ne_add_two,
      Ne.symm keySlot_add_one_ne_add_two, long, and_self, ↓reduceIte, data]
  -- The first word recovers the verifier and the length without truncation.
  have header := size_keyHeader verifier key.size
  have address : (Vector.ofFn fun i : Fin 20 => (keyWord data 0).toBeBytes[i.val]) = verifier := by
    apply Vector.ext
    intro i bound
    rw [Vector.getElem_ofFn, getElem_keyWord]
    simp only [data, Nat.zero_add, byteAtOrZero_append, header, size_bytesOfVector,
      bound, show i < 21 by omega, ↓reduceIte, byteAtOrZero_bytesOfVector _ bound]
  have length : (keyWord data 0).toBeBytes[20].toNat = key.size := by
    rw [getElem_keyWord]
    simp only [data, byteAtOrZero_append, header, size_bytesOfVector]
    change key.size.toUInt8.toNat = key.size
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' (show key.size < 256 by omega)]
  have slice := extract_keyWords verifier key hi
  dsimp only at slice ⊢
  unfold checkAccountKey
  dsimp only
  rw [first, second, length, address, ite_eq_right (by omega : ¬(key.size < 32 ∨ 64 < key.size))]
  -- A short key leaves the old third word out of both the price and the claim.
  by_cases long : 43 < key.size
  case' pos =>
    simp only [long, ↓reduceIte, third long, data] at slice ⊢
    rw [slice]
  case' neg =>
    simp only [long, ↓reduceIte, Nat.add_zero, data] at slice ⊢
    rw [slice]
  all_goals
    repeat' split
    all_goals first | omega | exact ⟨rfl, fun _ => rfl⟩ | exact ⟨rfl, by omega⟩

open EthLib.Cryptography.Hash.Keccak in
/-- After set-key, the sender's code hash differs from the hash of empty code. -/
private theorem codeHash_ne_empty_of_storeKey
    {state written : TransactionState} {words : List (Bytes32 × U256)}
    -- The sender committed the writes.
    (stored : storeKey fork state sender words = .ok written)
    -- Assumed on a first installation: the default indicator does not hash like empty code.
    (install : (state.getAccount sender).codeHash = EMPTY_CODE_HASH →
      keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH) :
    -- The sender check takes the stored key path.
    (written.getAccount sender).codeHash ≠ EMPTY_CODE_HASH := by
  unfold storeKey at stored
  split at stored
  · rename_i empty
    split at stored
    · cases stored
    · rename_i next hcode
      rw [(writeKeyWords_reads stored).1, (TransactionState.getAccount_setCode hcode).1]
      exact install empty
  · rw [(writeKeyWords_reads stored).1]
    assumption

open EthLib.Cryptography.Hash.Keccak in
/-- After set-key succeeds, the sender check reads the new verifier and key from storage. -/
theorem senderKeyCheck_of_executeSetKey
    {index : Nat} {frame : Frame} {run : FrameRun} {gas : Nat} {warm : Std.ExtTreeSet Address}
    -- The set-key operation succeeded.
    (success : (executeSetKey fork env index frame run gas warm).receipt.status = .success)
    -- Assumed on a first installation: the default indicator does not hash like empty code.
    (install : (run.state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH →
      keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The next check has its own claims, execution gas and warm slots.
    (query : FrameTxEnv) (budget : Nat) (slots : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    -- The committed key consists of all bytes after the selector and verifier.
    ∃ h : 53 ≤ frame.data.size ∧ frame.data.size ≤ 85,
      let verifier := setKeyVerifier frame.data h.1
      let key := frame.data.extract 21 frame.data.size
      let written := (executeSetKey fork env index frame run gas warm).run.state
      let sender := env.tx.sender
      let check := checkAccountKey fork written query sender budget slots
      -- Each read costs its warm or cold price.
      let cost := keyReadCost fork slots sender
      let price := cost KEY_SLOT.toBeBytes + cost (KEY_SLOT + 1).toBeBytes +
        (if 43 < key.size then cost (KEY_SLOT + 2).toBeBytes else 0)
      -- The sender check reads storage, even on the first installation.
      senderKeyCheck fork written query sender budget slots = check ∧
      -- The check halts without enough gas, and otherwise tests the new key against the query.
      check.result = (if budget < price then none else some (provesKey query verifier key)) := by
  obtain ⟨h, _, _, _, stored⟩ := executeSetKey_success success
  refine ⟨h, ?_, ?_⟩
  · rw [senderKeyCheck, ite_eq_right (codeHash_ne_empty_of_storeKey stored install)]
  · exact (checkAccountKey_of_storeKey stored (by rw [ByteArray.size_extract]; omega)
      (by rw [ByteArray.size_extract]; omega) query budget slots).1

end EthLib.Execution.Transactions
