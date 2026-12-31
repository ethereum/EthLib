module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.StorageAt
import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
import EthLib.Execution.Proofs.Transactions.LoggedMoves

/-!
# Proofs: a receipt log names the account whose frame wrote it

A LOG writes a log with the address of its frame's account ([Yellow Paper, Appendix H.2][yp]).

The only other logs are the transfer logs of [EIP-7708][e7708], at the system address.

Take a block that passes its transition, and a receipt log that names another address.

A frame of the transaction of that receipt wrote it, by a LOG at that address.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[e7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The frame writes `log` by a LOG instruction at its own account.

Its next opcode is LOG0 to LOG4, and its step appends `log` to its logs. -/
def WritesLog (frame : Evm fork Meter) (log : Log) : Prop :=
  -- The log names the account of the frame.
  frame.message.currentTarget = log.address ∧
    -- The byte at the program counter decodes to LOG0 to LOG4.
    (∃ (_ : frame.pc < frame.code.size) (n : _),
      Op.ofByte fork frame.code[frame.pc] = some (.log n)) ∧
    -- The step of the frame appends the log.
    ∃ after, step fork frame = .ok (.next after) ∧
      after.substate.logs = frame.substate.logs.push log

/-! ## A step and a run -/

/-- A step that sends no message keeps the logs, adds a transfer log, or writes a log by LOG. -/
private theorem logs_of_step_next_written {evm after : Evm fork Meter}
    (h : step fork evm = .ok (.next after)) :
    after.substate.logs = evm.substate.logs ∨
      (∃ log : Log, log.address = SYSTEM_ADDRESS ∧
        after.substate.logs = evm.substate.logs.push log) ∨
      ∃ log, WritesLog evm log ∧ after.substate.logs = evm.substate.logs.push log := by
  rcases step_eq_ok_iff.mp h with ⟨-, eq⟩ |
    ⟨within, op, decoded, ⟨_, _, hop, hr, eq⟩ | ⟨_, -, hcall, hr⟩⟩
  · cases eq
    exact .inl rfl
  · cases eq
    rcases logs_instruction hop hr with same | ⟨⟨n, rfl⟩, log, writer, written⟩ | ⟨-, hd⟩
    · exact .inl same
    · exact .inr (.inr ⟨log, ⟨writer.symm, ⟨within, n, decoded⟩, _, h, written⟩, written⟩)
    · obtain ⟨_, -, _, -, paid, -, -, ⟨_, finished⟩ | ⟨_, rfl⟩⟩ := selfdestructStep_eq_ok hd
      · rw [finishSelfdestruct_logs finished, pushTransferLog_default, paid.logs]
        split
        · exact .inr (.inl ⟨_, transferLog_address _ _ _, rfl⟩)
        · exact .inl rfl
      · exact .inl paid.logs
  · exact .inl (logs_messageInstruction hcall hr)

/-- The logs that a run starts with. -/
private def startLogs : BurnStart fork Meter → Array Log
  | .frame evm | .body evm => evm.substate.logs
  | .call _ _ substate _ | .create _ _ substate _ => substate.logs

/-- The log is a start log, a transfer log, or written by a frame that the run reaches. -/
private def WrittenInRun (start : BurnStart fork Meter) (log : Log) : Prop :=
  log ∈ startLogs start ∨ log.address = SYSTEM_ADDRESS ∨
    ∃ reached, RunReaches fork Meter start reached ∧ WritesLog reached log

omit [GasMeter Meter] in
/-- A message passes on only logs of its last frame. -/
private theorem mem_of_mem_passedLogs {evm : Evm fork Meter} {log : Log}
    (h : log ∈ passedLogs evm) : log ∈ evm.substate.logs := by
  unfold passedLogs at h
  split at h
  · simp at h
  · exact h

/-- Each log at the end of a run is a start log, a transfer log, or written by a reached frame. -/
private theorem writtenInRun_of_runBurns {start : BurnStart fork Meter} {ended : Evm fork Meter}
    {burns : BurnLog} (h : RunBurns fork Meter start ended burns) {log : Log}
    (mem : log ∈ ended.substate.logs) : WrittenInRun start log := by
  induction h with
  | stopped | skipPrecompile => exact .inl mem
  | halt | failedResume => exact .inl mem
  | precompile _ _ hrun =>
    rw [(staticStep_runPrecompile hrun).logs] at mem
    exact .inl mem
  | @next evm after ended rest running hstep _ ih =>
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · have old : log ∈ after.substate.logs := old
      rcases logs_of_step_next_written hstep with same | ⟨new, sys, push⟩ | ⟨new, writes, push⟩
      · exact .inl (by rw [same] at old; exact old)
      · rw [push] at old
        rcases Array.mem_push.mp old with old | rfl
        · exact .inl old
        · exact .inr (.inl sys)
      · rw [push] at old
        rcases Array.mem_push.mp old with old | rfl
        · exact .inl old
        · exact .inr (.inr ⟨evm, .here evm, writes⟩)
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .next running hstep reach, writes⟩)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    rcases ihTail mem with old | sys | ⟨reached, reach, writes⟩
    · have old : log ∈ after.substate.logs := old
      rw [(sameContext_of_step_eq_child hstep resumed).substate, logs_incorporateChild,
        logs_of_step_child hstep] at old
      rcases Array.mem_append.mp old with old | new
      · exact .inl old
      · rcases ihRun (mem_of_mem_passedLogs new) with old | sys | ⟨reached, reach, writes⟩
        · -- A child starts with no log.
          have empty : startLogs (BurnStart.child caller message) = #[] := by
            unfold BurnStart.child
            cases message.target <;> rfl
          rw [empty] at old
          simp at old
        · exact .inr (.inl sys)
        · exact .inr (.inr ⟨reached, .childRun running hstep reach, writes⟩)
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .childTail running hstep run resumed reach, writes⟩)
  | bodyFrame selected _ ih =>
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .body selected reach, writes⟩)
  | @call message state entry substate entrySubstate meter ended burns entered _ parent ih =>
    have mem : log ∈ ended.substate.logs := by
      unfold rollbackOnError at mem
      split at mem <;> exact mem
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · have old : log ∈ entrySubstate.logs := old
      rcases entered with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact .inl old
      · dsimp only at old
        rw [pushTransferLog_default] at old
        split at old
        · rcases Array.mem_push.mp old with old | rfl
          · exact .inl old
          · exact .inr (.inl (transferLog_address _ _ _))
        · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .call entered reach, writes⟩)
  | createRollback preparation _ deposit _ _ ih =>
    rw [(depositCode_cases deposit).1] at mem
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .create preparation reach, writes⟩)
  | createKeep preparation _ deposit _ ih =>
    rw [(depositCode_cases deposit).1] at mem
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .create preparation reach, writes⟩)

/-! ## A message and a transaction -/

variable [LawfulGasMeter Meter]

/-- Each log of a message that starts with none is a transfer log, or a frame of it writes it. -/
private theorem processMessageCall_written {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The message starts with no log.
    (empty : substate.logs = #[]) {log : Log} (mem : log ∈ output.logs) :
    -- The log is a transfer log, or not every frame of the message fails to write it.
    log.address = SYSTEM_ADDRESS ∨
      ¬CallAll (Meter := Meter) (fun frame => ¬WritesLog frame log) chainId message state
        substate auths paid := by
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt] at mem
  rw [hfirst] at h
  dsimp only at h
  -- The first frame starts with the logs of the message.
  have startEmpty : startLogs first.start = #[] := by
    have firstLogs : first.substate.logs = substate.logs := by
      cases htarget : message.target with
      | none =>
        obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget hfirst
        rfl
      | some _ =>
        obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget hfirst
        exact run.result_of (P := fun f => f.substate.logs = substate.logs) (fun _ => rfl)
          fun _ _ _ => rfl
    unfold FirstFrame.start
    cases first.message.target <;> exact firstLogs.trans empty
  have fromRun : ∀ {ended : Evm fork Meter} {burns : BurnLog},
      RunBurns fork Meter first.start ended burns → log ∈ ended.substate.logs →
      log.address = SYSTEM_ADDRESS ∨
        ¬CallAll (Meter := Meter) (fun frame => ¬WritesLog frame log) chainId message state
          substate auths paid := by
    intro ended burns run mem
    rcases writtenInRun_of_runBurns run mem with old | sys | ⟨reached, reach, writes⟩
    · rw [startEmpty] at old
      simp at old
    · exact .inl sys
    · exact .inr fun all => all first hfirst reached reach writes
  unfold FirstFrame.start at fromRun
  rw [(substate_prepareFirstFrame hfirst).2.2.1] at fromRun
  rcases hsome : message.target with _ | t
  · rw [hsome] at h fromRun
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨burnt, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    rw [logs_ofFrame] at mem
    exact fromRun burns (mem_of_mem_passedLogs mem)
  · rw [hsome] at h fromRun
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨burnt, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    rw [logs_ofFrame] at mem
    exact fromRun burns (mem_of_mem_passedLogs mem)

/-- Each log of a transaction is a transfer log, or a frame of its run writes it. -/
private theorem runTransaction_written {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out) {log : Log} (mem : log ∈ out.logs) :
    log.address = SYSTEM_ADDRESS ∨
      ¬TransactionAll Meter (fun frame => ¬WritesLog frame log) env block included tx out := by
  obtain ⟨target, bought, message, output, settled, used, final, hTarget, hBought, hMessage,
    hOutput, hSettle, hFinal, rfl⟩ := runTransaction_eq_ok_iff.mp h
  rcases processMessageCall_written hOutput rfl mem with sys | written
  · exact .inl sys
  · exact .inr fun all => written (all ⟨hTarget, hBought, hMessage, hOutput, rfl, hSettle, hFinal⟩)

omit [LawfulGasMeter Meter]

/-- A frame of the run of the transaction, with the gas meter of the fork, writes the log. -/
private def TransactionWritesLog (log : Log) (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam ∧
    ¬TransactionAll Nat (fun frame => ¬WritesLog frame log) env block included tx out) ∨
  (.glamsterdam ≤ fork ∧
    ¬TransactionAll StateGasMeter (fun frame => ¬WritesLog frame log) env block included tx out)

/-- Each log of a transaction that names no system address is written by a frame of its run. -/
private theorem processTransaction_written {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) {log : Log} (mem : log ∈ out.logs)
    (user : log.address ≠ SYSTEM_ADDRESS) :
    TransactionWritesLog log env block included tx out := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact .inr ⟨late, (runTransaction_written h mem).resolve_left user⟩
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact .inl ⟨Nat.lt_of_not_le late, (runTransaction_written h mem).resolve_left user⟩

/-! ## A block -/

/-- Each receipt log that names no system address is written in the run of its transaction. -/
private theorem applyTransactions_written {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {txs : BodyOutput fork}
    -- The transactions run on the body to `txs`.
    (h : applyTransactions env body transactions = .ok txs) :
    -- Take a log of the receipt at position `i` that names no system address.
    ∀ i receipt log, txs.receipts[i]? = some receipt → log ∈ receipt.2.logs →
      log.address ≠ SYSTEM_ADDRESS →
      -- The transaction at `i` runs after those before it, and gives the log,
      ∃ tx before included out, transactions[i]? = some tx ∧
        applyTransactions env body (transactions.take i) = .ok before ∧
        checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
        processTransaction env before.block included tx = .ok out ∧
        log ∈ out.logs.toList ∧
        -- and a frame of its run writes the log.
        TransactionWritesLog log env before.block included tx out := by
  intro i receipt log at_ mem user
  obtain ⟨hi, found⟩ := List.getElem?_eq_some_iff.mp at_
  have ht : i < transactions.length := by
    rw [← applyTransactions_receipts_length h]
    exact hi
  -- The receipts before a transaction stay the first receipts of the body.
  obtain ⟨-, steps⟩ := applyTransactions_steps (fun a b => a.receipts <+: b.receipts)
    (fun _ => List.prefix_refl _) (fun hab hbc => hab.trans hbc)
    (fun hStep => by
      obtain ⟨_, _, hr⟩ := applyTransaction_receipts hStep
      rw [hr]
      exact List.prefix_append _ _) h
  obtain ⟨before, next, hBefore, hNext, prefix_⟩ := steps i ht
  have counted : before.receipts.length = i := by
    rw [applyTransactions_receipts_length hBefore, List.length_take]
    omega
  obtain ⟨run, rfl⟩ := applyTransaction_steps hNext
  -- The receipt at `i` is the one that the run of the transaction at `i` adds.
  have last : run.result.receipts[i]'(by simp [counted]) = txs.receipts[i] :=
    List.IsPrefix.getElem prefix_ _
  have logs : (run.result.receipts[i]'(by simp [counted])).2.logs = run.out.logs.toList := by
    simp [List.getElem_append_right, counted, makeReceipt]
  rw [← found, ← last, logs] at mem
  exact ⟨transactions[i], before, run.included, run.out, List.getElem?_eq_getElem ht, hBefore,
    run.includedOk, run.outOk, mem,
    processTransaction_written run.outOk (Array.mem_toList_iff.mp mem) user⟩

/-- Each receipt log of an accepted block that names no system address has its writer.

That writer is a frame of the transaction of the receipt, at the address that the log names.

The frame writes the log by a LOG instruction. -/
theorem stateTransition_receipt_log_written {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State}
    -- The chain accepts the block.
    (accepted : stateTransition chain block checkSeal = .ok post) :
    -- The recent hashes give the environment, and the body runs to an output.
    ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
      let env := blockEnvironment chain.config hashes block.header
      let first : BlockState :=
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ }
      applyBody chain.config env block first = .ok output ∧
      -- The header commits to the receipts of that output.
      receiptsRoot output.receipts = .ok block.header.receiptRoot ∧
      -- The DAO transfer and the system calls give the body before the transactions.
      ∃ state body, daoTransfer chain.config fork block.header.number first = .ok state ∧
        startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
        -- Take any log of the receipt at position `i` that names no system address.
        ∀ (i : Nat) receipt log, output.receipts[i]? = some receipt → log ∈ receipt.2.logs →
          log.address ≠ SYSTEM_ADDRESS →
          -- The transaction at `i` runs after those before it, and gives the log,
          ∃ tx before included out, block.transactions[i]? = some tx ∧
            applyTransactions env body (block.transactions.take i) = .ok before ∧
            checkInclusion env.chainId env before.gas (.ofBlock before.block) tx =
              .ok included ∧
            processTransaction env before.block included tx = .ok out ∧
            log ∈ out.logs.toList ∧
            -- and, with the gas meter of the fork, some frame of its run writes the log.
            ((fork < .glamsterdam ∧ ¬TransactionAll Nat (fun frame => ¬WritesLog frame log)
                env before.block included tx out) ∨
              (.glamsterdam ≤ fork ∧ ¬TransactionAll StateGasMeter
                (fun frame => ¬WritesLog frame log) env before.block included tx out)) := by
  obtain ⟨-, -, hashes, output, roots, hHashes, hbody, hroots, checks, -⟩ :=
    stateTransition_eq_ok accepted
  obtain ⟨state, body, txs, hState, hBody, hTxs, receipts⟩ := applyBody_receipts hbody
  refine ⟨hashes, output, hHashes, hbody, ?_, state, body, hState, hBody, ?_⟩
  · rw [outputRoots_receipts hroots, outputChecks_receipts checks]
  · rw [receipts]
    exact applyTransactions_written hTxs

end EthLib.Execution.Blocks
