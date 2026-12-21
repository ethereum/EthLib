module

public import EthLib.Execution.Exports.Transactions
import all EthLib.Execution.Exports.Transactions
import all EthLib.Execution.Exports.State
import all EthLib.Base.Exports.Result
import EthLib.Execution.Proofs.Rpc.Trace

/-!
# Proofs: the transaction run and EIP-3155 trace exports

When the transaction run export succeeds on an input, the EIP-3155 trace export also succeeds.

Its last line carries the same post-state root, gas used and pass flag, including on reverts.
-/

@[expose] public section

namespace EthLib.Execution.Transactions.Exports

open EthLib.Base (Fork Hash32 exactBytes?)
open EthLib.Exports (Result UnreadArgument toResult)
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Rpc (eip3155Config eip3155Lines eip3155SummaryFields traceRun traceRun_output)
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions (Included Transaction TransactionOutput processTransaction)
open EthLib.Serialization.JsonRpc (dataJson quantityJson)

/-- Tracing an included transaction that succeeds produces the same execution output. -/
private theorem trace_of_processed {fork : Fork} (env : BlockEnvironment fork)
    (block : BlockState) (included : Included) (tx : Transaction) {out : TransactionOutput}
    (processed : processTransaction env block included tx = .ok out) :
    ∃ tracer, traceRun eip3155Config env block included tx = .ok (out, tracer) := by
  have erased := traceRun_output eip3155Config env block included tx some {}
  rw [processed] at erased
  cases traced : traceRun eip3155Config env block included tx with
  | error err => simp only [traced] at erased; contradiction
  | ok pair =>
    obtain ⟨found, tracer⟩ := pair
    simp only [traced, Functor.map, Except.map, Except.ok.injEq] at erased
    subst erased
    exact ⟨tracer, rfl⟩

/-- A state root returned by the state root export has 32 bytes and parses back as a hash. -/
private theorem rootOf_eq_ok {state : State.State} {bytes : ByteArray}
    (computed : State.Exports.rootOf state = .ok bytes) :
    ∃ root : Hash32, bytes = ByteArray.mk root.toArray ∧ exactBytes? 32 bytes = some root := by
  unfold State.Exports.rootOf at computed
  cases hashed : State.stateRoot Cryptography.Hash.Keccak.keccak256 state with
  | error err =>
    simp only [hashed, Except.mapError, toResult, bind, Except.bind, reduceCtorEq] at computed
  | ok root =>
    simp only [hashed, Except.mapError, toResult, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at computed
    subst computed
    refine ⟨root, rfl, ?_⟩
    cases root with
    | mk data sizeEq => simp [exactBytes?, Base.exactArray?, sizeEq]

/-- Binding a successful `Except` applies the continuation directly. -/
private theorem bind_ok_eq {ε α β : Type} (v : α) (f : α → Except ε β) :
    (Except.ok v >>= f) = f v := rfl

/-- A successful `Except` bind returns `ok` from both sides. -/
private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- Mapping an error succeeds exactly when the inner `Except` succeeds. -/
private theorem mapError_eq_ok {ε δ α : Type} {f : ε → δ} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error err => simp [Except.mapError] at h
  | ok v =>
    simp only [Except.mapError, Except.ok.injEq] at h
    exact congrArg Except.ok h

/-- Lifting an `Except` with `toResult` succeeds only when the inner `Except` succeeds. -/
private theorem toResult_eq_ok {ε α : Type} [Exports.ExportError ε] {ctx : Option String}
    {x : Except ε α} {a : α} (h : toResult ctx x = .ok a) : x = .ok a :=
  mapError_eq_ok h

/-- When the transaction run export succeeds, the EIP-3155 trace export also succeeds.

Its last line carries the same post-state root, gas used and pass flag, including on reverts. -/
theorem traceEip3155Of_summary_matches_runOf
    -- The fork name, chain ID, raw transaction, raw state and raw block environment.
    {args : String × UInt64 × ByteArray × ByteArray × ByteArray}
    -- The post-state root bytes, logs hash, gas used, pass flag and post-state accounts.
    {rootBytes : ByteArray} {logsHash : Hash32} {gasUsed : Nat} {passed : Bool}
    {accounts : List StateEntry}
    -- The transaction run export succeeds on those inputs.
    (ran : runOf args = .ok (rootBytes, logsHash, gasUsed, passed, accounts)) :
    -- The trace export succeeds and its summary matches the run export.
    ∃ (fork : Fork) (lines : List String) (root : Hash32) (output : ByteArray),
      -- The EIP-3155 trace export returns those lines.
      traceEip3155Of args = .ok lines ∧
      -- The post-state root bytes of the run export are those 32 bytes.
      rootBytes = ByteArray.mk root.toArray ∧
      -- The last line is the summary with the same root, gas used and pass flag.
      lines.getLast? = some (objectLine [
        ("stateRoot", dataJson root.toList),
        ("output", dataJson output.toList),
        ("gasUsed", quantityJson gasUsed),
        ("pass", .bool passed),
        ("fork", .str fork.name)]) := by
  obtain ⟨forkName, chainId, rawTx, rawState, rawEnv⟩ := args
  unfold runOf at ran
  obtain ⟨⟨fork, tx⟩, decoded, ran⟩ := bind_eq_ok ran
  obtain ⟨pre, preRes, ran⟩ := bind_eq_ok ran
  obtain ⟨env, envRes, ran⟩ := bind_eq_ok ran
  obtain ⟨included, incRes, ran⟩ := bind_eq_ok ran
  obtain ⟨out, procRes, ran⟩ := bind_eq_ok ran
  have procOk := toResult_eq_ok procRes
  obtain ⟨computedRoot, rootOk, ran⟩ := bind_eq_ok ran
  obtain ⟨encodedLogs, _, ran⟩ := bind_eq_ok ran
  obtain ⟨computedAccounts, _, ran⟩ := bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ran
  obtain ⟨tracer, traced⟩ := trace_of_processed env _ included tx procOk
  obtain ⟨root, rootEq, parsedRoot⟩ := rootOf_eq_ok rootOk
  refine ⟨fork, (eip3155Lines fork (.ofRun out tracer) root).map objectLine,
    root, out.messageOutput, ?_, rootEq, ?_⟩
  · have tracedRes :
        toResult none (traceRun eip3155Config env
          { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } included tx) = .ok (out, tracer) := by
      simp [toResult, traced, Except.mapError]
    unfold traceEip3155Of
    simp only [decoded, preRes, envRes, incRes, tracedRes, rootOk, parsedRoot, bind_ok_eq]
    rfl
  · simp [eip3155Lines, eip3155SummaryFields, Rpc.TransactionTrace.ofRun]

end EthLib.Execution.Transactions.Exports
