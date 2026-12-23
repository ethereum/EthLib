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

That holds for a transaction other than a frame transaction, with the default protocol verifiers.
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

/-- A fork read for an export of the execution layer, from its name as UTF-8 bytes, has that name.
-/
private theorem executionForkOfName_name {fork : Fork} {name : String}
    (read : EthLib.Exports.executionForkOfName name.toUTF8 = .ok fork) : fork.name = name := by
  obtain ⟨found, foundOk, read⟩ := bind_ok_iff.mp read
  split at read
  · simp [rejectArgument, toResult, Except.mapError] at read
  · simp only [pure, Except.pure, Except.ok.injEq] at read
    subst read
    exact forkUpTo_name foundOk

/-- A block environment read from its RLP item rejects every proof of the protocol verifiers. -/
private theorem ofEnvironmentItem_verifiers {fork : Fork} {chainId : UInt64}
    {item : EthLib.Serialization.Rlp.Item} {env : Evm.BlockEnvironment fork}
    (read : ofEnvironmentItem fork chainId item = .ok env) : env.verifiers = .rejectAll := by
  unfold ofEnvironmentItem at read
  obtain ⟨fields, -, read⟩ := bind_ok_iff.mp read
  split at read
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := read
    rfl
  · cases read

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

/-- When the transaction run export succeeds with a pass flag, the EIP-3155 trace export succeeds.

The run must reject every proof of the protocol verifiers, as the trace does.

A frame transaction runs with no pass flag, so the run is of another transaction.

The last line of the trace carries the same post-state root, gas used and pass flag.

That holds on reverts too, and that line also names the fork given. -/
theorem traceEip3155Of_summary_matches_runOf
    -- The fork name, chain ID, raw transaction, raw state and raw block environment.
    {args : RunArgs}
    -- The post-state root bytes, logs hash, gas used, pass flag, receipt and post-state accounts.
    {rootBytes : ByteArray} {logsHash : Hash32} {gasUsed : Nat} {passed : Bool}
    {receipt : ByteArray} {accounts : List StateEntry}
    -- The transaction run export succeeds on those inputs, with a pass flag.
    (ran : runOf .rejectAll args =
      .ok (rootBytes, logsHash, gasUsed, some passed, receipt, accounts)) :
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
  -- The decoded environment already rejects every proof of the protocol verifiers.
  have rejects : env.verifiers = .rejectAll := by
    obtain ⟨item, -, read⟩ := bind_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp envRes))
    exact ofEnvironmentItem_verifiers read
  -- The block environment read has the chain ID given, so the trace checks inclusion as the run.
  have chainEq : env.chainId = chainId := by
    obtain ⟨_, -, read⟩ := bind_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp envRes))
    exact ofEnvironmentItem_chainId read
  obtain ⟨⟩ := env
  dsimp only at rejects chainEq
  subst rejects
  dsimp only at ran
  -- A frame transaction runs with no pass flag, so the transaction is another one.
  split at ran
  · obtain ⟨out, outRes, ran⟩ := bind_ok_iff.mp ran
    obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
    obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
    obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
    obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    obtain ⟨-, ran⟩ := Prod.mk.inj ran
    obtain ⟨-, ran⟩ := Prod.mk.inj ran
    obtain ⟨-, ran⟩ := Prod.mk.inj ran
    obtain ⟨succeeded, -⟩ := Prod.mk.inj ran
    unfold runFrame at outRes
    obtain ⟨_, -, outRes⟩ := bind_ok_iff.mp outRes
    split at outRes <;>
      simp only [toResult, Except.mapError, pure, Except.pure, bind, Except.bind, reduceCtorEq,
        Except.ok.injEq] at outRes
    subst outRes
    simp at succeeded
  obtain ⟨out, outRes, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨computedRoot, rootOk, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  obtain ⟨rootEq, ran⟩ := Prod.mk.inj ran
  obtain ⟨-, ran⟩ := Prod.mk.inj ran
  obtain ⟨gasEq, ran⟩ := Prod.mk.inj ran
  obtain ⟨succeeded, -⟩ := Prod.mk.inj ran
  unfold runOne at outRes
  obtain ⟨included, incRes, outRes⟩ := bind_ok_iff.mp outRes
  obtain ⟨processed, procRes, outRes⟩ := bind_ok_iff.mp outRes
  simp only [pure, Except.pure, Except.ok.injEq] at outRes
  subst outRes rootEq gasEq
  simp only [Option.some.injEq] at succeeded
  subst succeeded
  -- The fork decoded is the fork of the name given.
  have named : fork.name = forkName := by
    have read := decoded
    unfold decodeAt at read
    obtain ⟨found, foundOk, read⟩ := bind_ok_iff.mp read
    -- The transaction decodes at the fork read, which the result returns.
    obtain ⟨_, _, read⟩ := bind_ok_iff.mp read
    cases read
    exact executionForkOfName_name foundOk
  -- The logger changes nothing in the run, so the traced run gives the same output.
  have erased := (traceRun_output eip3155Config _ _ included tx some {}).trans
    (mapError_ok_iff.mp procRes)
  obtain ⟨⟨traced, tracer⟩, tracedOk, rfl⟩ := map_ok_iff.mp erased
  refine ⟨(eip3155Lines fork (.ofRun traced tracer) computedRoot).map objectLine, computedRoot,
    traced.messageOutput, ?_, rfl, ?_⟩
  · dsimp only at rootOk
    subst chainEq
    simp only [traceEip3155Of, traceOn, decoded, preRes, envRes,
      Transactions.BlockGas.zero, incRes, ok_bind]
    simp only [toResult, tracedOk, mapError_ok_bind, State.Exports.rootOf, rootOk, ok_bind,
      pure, Except.pure]
    rw [show (⟨computedRoot.toArray⟩ : ByteArray) = bytesOfVector computedRoot from rfl,
      exactBytes?_bytesOfVector]
    rfl
  · subst named
    simp [eip3155Lines, eip3155SummaryFields, Rpc.TransactionTrace.ofRun]

end EthLib.Execution.Transactions.Exports
