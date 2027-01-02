module

import EthLib.Execution.Proofs.Evm.Instructions.Storage
import EthLib.Execution.Proofs.Transactions.SetDelegate
public import EthLib.Execution.Proofs.Transactions.AccessListWarm
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.FrameTransientStorage

/-!
# Warm addresses and storage keys across frames

[EIP-8141][frames] shares the [access sets][sets] and charges the [access prices][prices].

[frames]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#cross-frame-interactions
[sets]: https://eips.ethereum.org/EIPS/eip-2929#storage-read-changes
[prices]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8038.md#parameters
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {fork : Fork} {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
  {a target : Address} {k : Bytes32}

/-- A key check adds exactly its paid slots at the target to the warm keys. -/
theorem mem_warmKeys_iff {check : KeyCheck} :
    k ∈ (check.warmKeys warm target).getD a ∅ ↔
      k ∈ warm.getD a ∅ ∨ (a = target ∧ k ∈ check.slots) := by
  unfold KeyCheck.warmKeys
  induction check.slots generalizing warm with
  | nil => simp
  | cons slot slots ih =>
    rw [List.foldl_cons, ih, Std.ExtTreeMap.getD_alter]
    simp only [Std.compare_eq_iff_eq]
    by_cases same : a = target
    · subst a
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
      cases warm[target]? <;>
        simp [Std.ExtTreeSet.mem_insert] <;> grind
    · simp [same, Ne.symm same]

/-- A native key read pays the SLOAD price of the pair in the frame journal. -/
theorem keyReadCost_eq (hf : .hegota ≤ fork) :
    keyReadCost fork warm a k = if k ∈ warm.getD a ∅ then 100 else 2100 := by
  have berlin : .berlin ≤ fork := Nat.le_trans (by decide : Fork.berlin ≤ .hegota) hf
  rw [keyReadCost, Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases warm[a]? <;> simp [sloadCost, berlin, Std.ExtTreeSet.contains_iff_mem]
  · rfl
  rename_i keys
  by_cases h : k ∈ keys <;> simp only [h, ↓reduceIte] <;> rfl

/-- A later native read of a warm slot costs 100 gas. -/
theorem keyReadCost_eq_of_mem (hf : .hegota ≤ fork) (h : k ∈ warm.getD a ∅) :
    keyReadCost fork warm a k = 100 := by
  rw [keyReadCost_eq hf, ite_eq_left h]

variable {be : BlockEnvironment fork} {env : FrameTxEnv} {gp i : Nat}
  {pc : Address → Option Address} {f : Frame} {r : FrameRun} {o : FrameOutcome}

/-- The coinbase and active precompiles are warm even before the first ordinary frame. -/
theorem mem_frameWarm_iff :
    a ∈ frameWarm fork be r ↔
      a = be.coinbase ∨ a ∈ r.journal.warmAddresses ∨ a ∈ precompileAddresses fork := by
  simp [frameWarm, Std.ExtTreeSet.mem_insertMany_list, Std.ExtTreeSet.mem_insert,
    or_assoc]
  grind

/-- Before a transaction runs, only the sender, coinbase and precompiles are warm. -/
theorem frameWarm_start {tx : FrameTransaction} {s : TransactionState} :
    let r := (FrameLoop.start tx s).run
    (a ∈ frameWarm fork be r ↔
      a = be.coinbase ∨ a = tx.sender ∨ a ∈ precompileAddresses fork) ∧
    r.journal.warmKeys = ∅ := by
  simp [mem_frameWarm_iff, FrameLoop.start, Std.ExtTreeSet.mem_insert]
  grind

/-- Only a successful ordinary frame adds accesses to the shared journal. -/
theorem executeFrame_warmth
    -- Execution returned an outcome, even if the frame failed.
    (ran : executeFrame fork be env gp pc i f r = .ok o) :
    -- A proof uses its own sets.
    if f.mode = .proof then
      o.run.journal = r.journal ∧ o.receipt.gasUsed.execution = f.limits.execution.toNat ∧
        o.receipt.status ≠ .skipped
    else
    -- A failure restores both sets.
    (o.receipt.status = .failure ∧ o.run.journal = r.journal) ∨
    -- A success keeps the target, the other warm addresses and all warm keys.
    (o.receipt.status = .success ∧
      (∀ x, x ∈ (frameWarm fork be r).insert (env.tx.resolveTarget f) →
        x ∈ o.run.journal.warmAddresses) ∧
      ∀ x key, key ∈ r.journal.warmKeys.getD x ∅ →
        key ∈ o.run.journal.warmKeys.getD x ∅) := by
  unfold executeFrame at ran
  dsimp only at ran
  split
  · rename_i proof
    rw [ite_eq_left proof] at ran
    obtain ⟨⟨holds, _⟩, -, eq⟩ := bind_ok_iff.mp ran
    cases eq
    exact ⟨rfl, rfl, by cases holds <;> simp⟩
  rename_i ordinary
  rw [ite_eq_right ordinary] at ran
  generalize (if f.value ≠ 0 then
      (r.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead (frameOrigin env f)
    else r.state.recordAccountRead (env.tx.resolveTarget f)) = s at ran
  have keep (c : KeyCheck) (t : Address) (x : Address) (key : Bytes32)
      (old : key ∈ r.journal.warmKeys.getD x ∅) :
      key ∈ (c.warmKeys r.journal.warmKeys t).getD x ∅ :=
    mem_warmKeys_iff.mpr (.inl old)
  -- The entry charge, native verification and the balance check precede sender operations.
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨-, ran⟩
  · cases ran
    exact .inl ⟨rfl, rfl⟩
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨-, ran⟩
  · split at ran <;> cases ran
    · exact .inr ⟨rfl, fun _ h => h, keep _ _⟩
    all_goals exact .inl ⟨rfl, rfl⟩
  split at ran
  · cases ran
    exact .inl ⟨rfl, rfl⟩
  -- Only successful vouch, set-delegate and set-key operations keep their paid slots.
  split at ran
  · unfold executeVouch at ran
    dsimp only at ran
    split at ran
    · split at ran <;> cases ran
      · exact .inr ⟨rfl, fun _ h => h, keep _ _⟩
      · exact .inl ⟨rfl, rfl⟩
    · cases ran
      exact .inl ⟨rfl, rfl⟩
  split at ran
  · split at ran <;> cases ran
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, fun _ h => h, keep _ _⟩
  split at ran
  · cases ran
    unfold executeSetKey applySetKey
    dsimp only
    split
    · exact .inl ⟨rfl, rfl⟩
    · split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, fun _ h => h, keep _ _⟩
  -- Preparation and message execution both preserve the accesses at entry.
  split at ran
  · split at ran <;> cases ran
    exact .inl ⟨rfl, rfl⟩
  rename_i first prepared
  obtain ⟨⟨evm, _⟩, call, ran⟩ := bind_ok_iff.mp ran
  have grows := (accessesLe_prepareFirstFrame prepared).trans (accessesLe_processMessage call)
  split at ran
  · split at ran
    · split at ran <;> cases ran
      · exact .inl ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, grows.addresses, grows.storageKeys⟩
    · cases ran
      exact .inr ⟨rfl, grows.addresses, grows.storageKeys⟩
  · cases ran
    exact .inl ⟨rfl, rfl⟩

/-- A DEFAULT frame with no value pays for entry before any code or delegate can run. -/
theorem executeFrame_default_charge
    -- The frame calls its target without transferring ether.
    (mode : f.mode = .default) (zero : f.value = 0)
    -- The executor returned the receipt, including on a revert or halt.
    (ran : executeFrame fork be env gp pc i f r = .ok o) :
    -- Entry uses the effective warm set before inserting the target.
    let target := env.tx.resolveTarget f
    let cost := accountAccessCost fork (AccessKind.of target (frameWarm fork be r))
    let budget := f.limits.execution.toNat
    -- A shortfall exhausts the budget before the target read.
    if budget < cost then o.receipt = failedReceipt budget ∧ o.run = r else
    -- Otherwise the read survives and the charge includes at least the access.
    target ∈ o.run.state.accountReads ∧ cost ≤ o.receipt.gasUsed.execution ∧
    o.receipt.gasUsed.execution ≤ budget ∧
    -- A successful call keeps precisely the two access sets of the returned machine.
    (o.receipt.status = .success →
      let read := r.state.recordAccountRead target
      ∃ first ended, framePrepare fork be env gp pc i f r read = .ok first ∧
        processMessage fork first.message first.state first.substate first.meter first.held =
          .ok ended ∧
        o.receipt.gasUsed.execution = budget - GasMeter.gasLeft ended.val.gas ∧
        o.run.journal.warmAddresses = ended.val.substate.accessedAddresses ∧
        o.run.journal.warmKeys = ended.val.substate.accessedStorageKeys) := by
  intro target cost budget
  split
  · rename_i short
    rw [executeFrame_of_lt_access (by simp [mode]) short] at ran
    cases ran
    exact ⟨rfl, rfl⟩
  rename_i enough
  have paid := Nat.le_of_not_gt enough
  have ordinary : f.mode ≠ .proof := by simp [mode]
  -- Recording the same read twice leaves the executor unchanged.
  have repeatRead : executeFrame fork be env gp pc i f
      { r with state := r.state.recordAccountRead target } = .ok o := by
    unfold executeFrame frameWarm at ran ⊢
    unfold budget cost target frameWarm at enough
    unfold target
    dsimp only at ran ⊢
    rw [ite_eq_right ordinary, ite_eq_right enough,
      TransactionState.recordAccountRead_recordAccountRead]
    rw [ite_eq_right ordinary, ite_eq_right enough] at ran
    exact ran
  refine ⟨(FrameSteps.executeFrame_readsLe repeatRead).accountReads _
    ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)), ?_⟩
  have ne : (FrameMode.default == FrameMode.sender) = false := rfl
  unfold executeFrame at ran
  dsimp only at ran
  rw [ite_eq_right ordinary, ite_eq_right enough] at ran
  simp only [mode, zero, reduceCtorEq, false_and, ne_eq, not_true_eq_false, ↓reduceIte,
    runsDefaultOperation, runsKeyedSetDelegate, runsSetDelegate, ne, Bool.and_false,
    Bool.false_and, Bool.false_eq_true] at ran
  split at ran
  · split at ran <;> cases ran
    exact ⟨paid, Nat.le_refl _, fun h => nomatch h⟩
  rename_i first prepared
  obtain ⟨ended, call, ran⟩ := bind_ok_iff.mp ran
  -- Neither preparation nor the interpreter can replenish the entry charge.
  have bound := meter_prepareFirstFrame
    (Q := fun a b : FrameGasMeter => GasMeter.gasHeld b ≤ GasMeter.gasHeld a)
    (fun _ => Nat.le_refl _) (fun hab hbc => Nat.le_trans hbc hab)
    (fun h => Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge h))
    (fun h => LawfulGasMeter.gasHeld_chargeState h) (fun _ => Nat.le_refl _) prepared
  have left : GasMeter.gasLeft ended.val.gas ≤ budget - cost := by
    exact Nat.le_trans ended.property
      (Nat.le_trans (Nat.le_of_eq (gas_prepareFirstFrame prepared)) bound)
  have spent : cost ≤ budget - GasMeter.gasLeft ended.val.gas := by omega
  split at ran <;> cases ran
  · exact ⟨spent, Nat.sub_le _ _, fun _ => ⟨first, ended, prepared, call, rfl, rfl, rfl⟩⟩
  · exact ⟨spent, Nat.sub_le _ _, fun h => nomatch h⟩

/-- With no code, transfer or special dispatch, an affordable call spends just the access. -/
theorem executeFrame_empty_default
    -- The call transfers no ether.
    (mode : f.mode = .default) (zero : f.value = 0)
    -- The executor returned a receipt.
    (ran : executeFrame fork be env gp pc i f r = .ok o)
    -- The target has empty code.
    (empty : r.state.getAccountCode (env.tx.resolveTarget f) = .ok .empty)
    -- No precompile handles the call.
    (ordinary : frameHasPrecompile fork pc (env.tx.resolveTarget f) = false)
    -- A message to a protocol verifier would halt.
    (plain : isProtocolVerifier fork (env.tx.resolveTarget f) = false) :
    -- The budget covers entry.
    let cost := accountAccessCost fork
      (AccessKind.of (env.tx.resolveTarget f) (frameWarm fork be r))
    cost ≤ f.limits.execution.toNat →
    -- The receipt charges exactly that price, even with gas to spare.
    o.receipt.status = .success ∧ o.receipt.gasUsed.execution = cost := by
  intro cost enough
  let target := env.tx.resolveTarget f
  let read := r.state.recordAccountRead target
  let call := frameCall fork be env gp pc i f r
  have code : read.getCode (read.getAccount target).codeHash = .ok .empty := by
    simp only [read, TransactionState.getCode_recordAccountRead,
      TransactionState.getAccount_recordAccountRead]
    exact empty
  -- With no value or delegation, preparation leaves the meter at the entry balance.
  have prepare := prepareFirstFrame_of_value_eq_zero (Meter := FrameGasMeter)
    (chainId := be.chainId.toNat) (message := call.1) (substate := call.2)
    (paid := (∅ : Std.ExtTreeSet Address).insert env.tx.sender) (target := target)
    rfl zero code (fun _ => delegatedAddress_empty)
  let first := FirstFrame.ofMeter (Meter := FrameGasMeter) { call.1 with code := .empty }
    (read.recordAccountRead target) call.2 0
    (GasMeter.commit (GasMeter.start call.1.gas call.1.reservoir : FrameGasMeter))
  have normal : first.message.codeAddress.filter (isProtocolVerifier fork) = none := by
    change (some (env.tx.resolveTarget f)).filter (isProtocolVerifier fork) = none
    simp [Option.filter, plain]
  have noPre : precompileAddress fork first.message = none := by
    exact Option.isNone_iff_eq_none.mp <| Option.isSome_eq_false_iff.mp
      ((frameHasPrecompile_eq_precompileAddress (message := first.message)
        (target := target) rfl).symm.trans ordinary)
  -- Empty code stops at once, so the message consumes no more gas.
  have stops := Evm.Logic.processMessage_map_val (fork := fork) (Meter := FrameGasMeter)
    (message := first.message) (state := first.state) (substate := first.substate)
    (meter := first.meter) (held := first.held)
    (fun h => h.2 zero) normal noPre
    (Evm.Logic.runFrame_startFrame_of_code_empty (fork := fork) (Meter := FrameGasMeter) rfl)
  -- The executor uses that same preparation and message.
  have affordable := Nat.not_lt.mpr enough
  unfold executeFrame at ran
  dsimp only at ran
  rw [ite_eq_right (show f.mode ≠ .proof by simp [mode]), ite_eq_right affordable] at ran
  have ne : (FrameMode.default == FrameMode.sender) = false := rfl
  simp only [mode, zero, reduceCtorEq, false_and, ne_eq, not_true_eq_false, ↓reduceIte,
    runsDefaultOperation, runsKeyedSetDelegate, runsSetDelegate, ne, Bool.and_false,
    Bool.false_and, Bool.false_eq_true] at ran
  erw [prepare] at ran
  obtain ⟨ended, executed, ran⟩ := bind_ok_iff.mp ran
  erw [executed] at stops
  have result := Except.ok.inj stops
  have success : ended.val.error.isNone = true := by rw [result]; rfl
  rw [ite_eq_left success] at ran
  cases ran
  refine ⟨rfl, ?_⟩
  change f.limits.execution.toNat - GasMeter.gasLeft ended.val.gas = cost
  rw [result]
  change f.limits.execution.toNat - (f.limits.execution.toNat - cost) = cost
  omega

/-- Preparing the call keeps exactly the keys, and every reached machine keeps prior warmth. -/
theorem framePrepare_accesses
    {state : TransactionState} {first : FirstFrame fork FrameGasMeter}
    -- The frame starts a call with this journal.
    (prepared : framePrepare fork be env gp pc i f r state = .ok first) :
    -- Preparing the call cannot warm a new slot.
    first.substate.accessedStorageKeys = r.journal.warmKeys ∧
    -- Follow the call into its children and back.
    ∀ evm, RunReaches fork FrameGasMeter
        (.call first.message first.state first.substate first.meter) evm →
      -- Each earlier address and the target are warm.
      (∀ x, x ∈ (frameWarm fork be r).insert (env.tx.resolveTarget f) →
        (accessAddress evm x).1 = .warm) ∧
      -- Each earlier slot is warm at its own address.
      ∀ x k, k ∈ r.journal.warmKeys.getD x ∅ →
        k ∈ evm.substate.accessedStorageKeys.getD x ∅ := by
  constructor
  · have target : (frameCall fork be env gp pc i f r).1.target =
        some (env.tx.resolveTarget f) := rfl
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps target prepared
    exact run.result_of (fun _ => rfl) (fun _ _ _ => rfl)
  intro evm reach
  have grows := accessesLe_of_runReaches prepared (.inl rfl) reach
  exact ⟨fun x h => accessAddress_fst_of_mem (grows.addresses x h), grows.storageKeys⟩

/-- A successful SLOAD in a frame debits the execution meter and warms that exact pair. -/
theorem frame_sload_charge (hf : .hegota ≤ fork)
    {evm after : Evm fork FrameGasMeter} {word : U256} {rest : List U256}
    -- The key is on top of the stack and the instruction succeeds.
    (stack : evm.stack.val = word :: rest) (step : sloadStep evm = .ok after) :
    -- The address is that of the current call, even inside a child.
    let a := evm.message.currentTarget
    let k := word.toBeBytes
    -- The price depends on the pair before the instruction.
    evm.gas.gasLeft = after.gas.gasLeft +
      (if k ∈ evm.substate.accessedStorageKeys.getD a ∅ then 100 else 2100) ∧
    -- Either charge leaves the pair warm.
    k ∈ after.substate.accessedStorageKeys.getD a ∅ := by
  have berlin : .berlin ≤ fork := Nat.le_trans (by decide : Fork.berlin ≤ .hegota) hf
  rw [sloadStep_cons stack] at step
  simp only [accessStorageKey, berlin, ↓reduceIte, GasMeter.charge, AccessKind.of] at step
  dsimp only
  split at step
  all_goals
    rename_i mem
    simp only [sloadCost, berlin, ↓reduceIte, COLD_STORAGE_ACCESS, WARM_ACCESS] at step
    split at step
    · cases step
    · cases step
      simp [Std.ExtTreeSet.mem_insert, mem]
      omega

end EthLib.Execution.Transactions
