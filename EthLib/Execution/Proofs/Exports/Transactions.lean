module

public import EthLib.Execution.Exports.Transactions
import all EthLib.Execution.Exports.Transactions
import all EthLib.Base.Exports
import all EthLib.Execution.Exports.State
import all EthLib.Base.Exports.Result
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.Fork
import EthLib.Execution.Proofs.Rpc.Trace

/-!
# Proofs: the transaction run and EIP-3155 trace exports

When the transaction run export succeeds on an input, the EIP-3155 trace export also succeeds.

Its last line carries the same post-state root, gas used and pass flag, including on reverts.
-/

@[expose] public section

namespace EthLib.Execution.Transactions.Exports

open EthLib.Base (Fork Hash32 bind_ok_iff bytesOfVector exactBytes?_bytesOfVector
  fromUTF8?_toByteArray map_ok_iff mapError_ok_bind mapError_ok_iff ok_bind)
open EthLib.Exports (rejectArgument toResult)
open EthLib.Execution.Rpc (eip3155Config eip3155Lines eip3155SummaryFields traceRun_output)
open EthLib.Serialization.JsonRpc (dataJson quantityJson)

/-- A fork read from its name, as UTF-8 bytes, has that name. -/
private theorem forkUpTo_name {last fork : Fork} {name : String}
    (read : EthLib.Exports.forkUpTo last name.toUTF8 = .ok fork) : fork.name = name := by
  obtain ⟨_, byName, read⟩ := bind_ok_iff.mp read
  -- A later fork than the last is refused, so the fork read is the fork of the name.
  split at read
  · cases read
    have decodedName : String.fromUTF8? name.toUTF8 = some name := by
      simpa using fromUTF8?_toByteArray name
    simp only [EthLib.Exports.forkOfName, decodedName] at byName
    cases found : Fork.ofName? name with
    | none => simp [found, rejectArgument, toResult, Except.mapError] at byName
    | some f =>
      simp only [found, pure, Except.pure, Except.ok.injEq] at byName
      exact byName ▸ Fork.name_of_ofName? found
  · simp [rejectArgument, toResult, Except.mapError] at read

/-- A state root returned by the state root export is the bytes of a hash. -/
private theorem rootOf_eq_ok {state : State.State} {bytes : ByteArray}
    (computed : State.Exports.rootOf state = .ok bytes) :
    ∃ root : Hash32, bytes = bytesOfVector root := by
  unfold State.Exports.rootOf at computed
  obtain ⟨root, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  exact ⟨root, computed.symm⟩

/-- A block environment read from its item has the chain ID given. -/
private theorem ofEnvironmentItem_chainId {fork : Fork} {chainId : UInt64}
    {item : Serialization.Rlp.Item} {env : Evm.BlockEnvironment fork}
    (read : ofEnvironmentItem fork chainId item = .ok env) : env.chainId = chainId := by
  unfold ofEnvironmentItem at read
  simp only [bind, Except.bind] at read
  repeat' split at read
  all_goals first
    | contradiction
    | (simp only [pure, Except.pure, Except.ok.injEq] at read; subst read; rfl)

/-- When the transaction run export succeeds, the EIP-3155 trace export also succeeds.

Its last line carries the same post-state root, gas used and pass flag, including on reverts.

That line also names the fork given. -/
theorem traceEip3155Of_summary_matches_runOf
    -- The fork name, chain ID, raw transaction, raw state and raw block environment.
    {args : String × UInt64 × ByteArray × ByteArray × ByteArray}
    -- The post-state root bytes, logs hash, gas used, pass flag and post-state accounts.
    {rootBytes : ByteArray} {logsHash : Hash32} {gasUsed : Nat} {passed : Bool}
    {accounts : List StateEntry}
    -- The transaction run export succeeds on those inputs.
    (ran : runOf args = .ok (rootBytes, logsHash, gasUsed, passed, accounts)) :
    -- The trace export succeeds and its summary matches the run export.
    ∃ (lines : List String) (root : Hash32) (output : ByteArray),
      -- The EIP-3155 trace export returns those lines.
      traceEip3155Of args = .ok lines ∧
      -- The post-state root bytes of the run export are the bytes of that root hash.
      rootBytes = bytesOfVector root ∧
      -- The last line is the summary with the same root, gas used, pass flag and fork name.
      lines.getLast? = some (objectLine [
        ("stateRoot", dataJson root.toList),
        ("output", dataJson output.toList),
        ("gasUsed", quantityJson gasUsed),
        ("pass", .bool passed),
        ("fork", .str args.1)]) := by
  obtain ⟨forkName, chainId, rawTx, rawState, rawEnv⟩ := args
  unfold runOf at ran
  obtain ⟨⟨fork, tx⟩, decoded, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨pre, preRes, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨env, envRes, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨included, incRes, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨out, procRes, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨computedRoot, rootOk, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨computedAccounts, -, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨computedLogsHash, -, ran⟩ := bind_ok_iff.mp ran
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ran
  -- The fork decoded is the fork of the name given.
  have named : fork.name = forkName := by
    have read := decoded
    unfold decodeAt at read
    obtain ⟨found, foundOk, read⟩ := bind_ok_iff.mp read
    -- The transaction decodes at the fork read, which the result returns.
    obtain ⟨_, _, read⟩ := bind_ok_iff.mp read
    cases read
    exact forkUpTo_name foundOk
  -- The block environment read has the chain ID given, so the trace checks inclusion as the run.
  have chainEq : env.chainId = chainId := by
    obtain ⟨_, -, read⟩ := bind_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp envRes))
    exact ofEnvironmentItem_chainId read
  -- The logger changes nothing in the run, so the traced run gives the same output.
  have erased := traceRun_output eip3155Config env
    { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
      storageClears := ∅ } included tx some {}
  rw [mapError_ok_iff.mp procRes] at erased
  obtain ⟨⟨traced, tracer⟩, tracedOk, rfl⟩ := map_ok_iff.mp erased
  obtain ⟨root, rfl⟩ := rootOf_eq_ok rootOk
  refine ⟨(eip3155Lines fork (.ofRun traced tracer) root).map objectLine, root,
    traced.messageOutput, ?_, rfl, ?_⟩
  · simp only [traceEip3155Of, traceOn, decoded, preRes, envRes, chainEq,
      Transactions.BlockGas.zero, incRes, ok_bind]
    simp only [toResult, tracedOk, mapError_ok_bind, rootOk, exactBytes?_bytesOfVector, ok_bind,
      pure, Except.pure]
  · subst named
    simp [eip3155Lines, eip3155SummaryFields, Rpc.TransactionTrace.ofRun]

end EthLib.Execution.Transactions.Exports
