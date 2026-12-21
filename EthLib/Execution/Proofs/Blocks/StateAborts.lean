module

public import EthLib.Execution.Proofs.Blocks.Failures
public import EthLib.Execution.Proofs.Transactions.StateAborts
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: before Hegotá, a block aborts only with an error of the state

A block aborts when a system call, a transaction or a read of a system contract aborts.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions (Transaction)

variable {fork : Fork}

/-! ## Failures that abort only with an error of the state -/

/-- Whether an error of a block, when it is an abort, is an abort with an error of the state. -/
private def StateAbort (e : BlockError) : Prop :=
  ∀ x, e = .aborted x → ∃ error, x = .state error

/-- An abort with an error of the state meets the property. -/
private theorem stateAbort_aborted {e : EvmError} (h : ∃ error, e = .state error) :
    StateAbort (.aborted e) :=
  fun _ hx => by cases hx; exact h

/-! ## The calls of a block -/

/-- The message of a system call has the numbers of its block, and the base fee as gas price.

So its numbers fit words when those of the block do. -/
private theorem wordsFit_systemMessage {env : BlockEnvironment fork} (target : Address)
    (data : ByteArray) (hwords : env.WordsFit) :
    WordsFit (systemMessage env target data).blockEnv (systemMessage env target data).txEnv := by
  refine ⟨hwords, ?_⟩
  simp only [systemMessage]
  split
  · exact hwords.2.2.2.1 _
  · exact Nat.two_pow_pos 256

/-- A system call aborts only with an error of the state. -/
private theorem systemCall_eq_error {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {e : EvmError} (hwords : env.WordsFit)
    (h : systemCall env block target data = .error e) : ∃ error, e = .state error := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact Transactions.processMessageCall_eq_error (wordsFit_systemMessage _ _ hwords) h
    · cases h

/-- A system call that joins a body aborts only with an error of the state. -/
private theorem systemCall_joinCall_eq_error {env : BlockEnvironment fork} {body : BodyState}
    {target : Address} {data : ByteArray} {e : EvmError}
    -- The words of the block environment fit.
    (hwords : env.WordsFit)
    -- The call to `target`, then the join of its state to the body, fails with `e`.
    (h : (do
      let out ← systemCall env body.blockState target data
      (body.joinCall out.postState).mapError EvmError.state : Except EvmError BodyState) =
        .error e) :
    -- The error is one of the state.
    ∃ error, e = .state error := by
  rcases Base.bind_eq_error h with h | ⟨out, -, h⟩
  · exact systemCall_eq_error hwords h
  · cases hj : body.joinCall out.postState with
    | error e' => rw [hj] at h; cases h; exact ⟨e', rfl⟩
    | ok _ => rw [hj] at h; cases h

/-- The system calls at the start of a block abort only with an error of the state. -/
private theorem startSystemCalls_eq_error {env : BlockEnvironment fork} {parentHash : Hash32}
    {body : BodyState} {e : EvmError} (hwords : env.WordsFit)
    (h : startSystemCalls env parentHash body = .error e) : ∃ error, e = .state error := by
  have second : ∀ mid : BodyState,
      (if Fork.pectra ≤ fork then do
        let out ← systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩
        Except.mapError EvmError.state (mid.joinCall out.postState)
      else pure mid) = .error e → ∃ error, e = .state error := by
    intro mid h
    split at h
    · exact systemCall_joinCall_eq_error hwords h
    · cases h
  rw [startSystemCalls_unfold] at h
  dsimp only at h
  split at h
  · rcases Base.bind_eq_error h with h | ⟨out, -, h⟩
    · exact systemCall_eq_error hwords h
    · rcases Base.bind_eq_error h with h | ⟨mid, hmid, h⟩
      · cases hj : body.joinCall out.postState with
        | error e' => rw [hj] at h; cases h; exact ⟨e', rfl⟩
        | ok _ => rw [hj] at h; cases h
      · exact second mid h
  · rcases Base.bind_eq_error h with h | ⟨mid, hmid, h⟩
    · cases h
    · cases hmid
      exact second _ h

/-! ## The body of a block -/

/-- The leaves of a block body abort only with errors of the state.

The numbers that the block pushes as words must fit them. -/
private theorem leaves (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (hwords : env.WordsFit) :
    BodyLeaves config env block StateAbort (fun _ => True) (fun _ => True) (fun _ => True) where
  plain _ ha _ _ _ x hx := absurd hx (ha x)
  dao _ _ _ _ _ h := by cases h
  start _ _ _ h := stateAbort_aborted (startSystemCalls_eq_error hwords h)
  inclusion _ _ _ _ _ _ _ h := by cases h
  -- A transaction that passes its inclusion check aborts only with an error of the state.
  frameRejected _ _ h := by cases h
  process _ _ _ _ included _ h :=
    stateAbort_aborted (Transactions.processTransaction_eq_error hwords included h)
  joinCall _ _ _ _ _ _ h := by cases h
  withdraw _ _ _ _ _ _ h := by cases h
  code _ _ _ _ h := stateAbort_aborted <| by
    obtain ⟨e, -, rfl⟩ := mapError_eq_error h
    exact ⟨e, rfl⟩
  -- A call to a request contract aborts only with an error of the state.
  call _ _ _ _ _ h := stateAbort_aborted (systemCall_eq_error hwords h)
  call_failed _ _ _ _ _ _ _ _ _ h := by cases h
  rewards _ _ _ _ _ h := by cases h

/-- The frame transactions of a block body abort only with errors of the state.

The numbers that the block pushes as words must fit them. -/
private theorem frameLeaves (env : BlockEnvironment fork) (block : Block fork Transaction)
    (hwords : env.WordsFit) :
    FrameLeaves env block StateAbort (fun _ => True) (fun _ => True) where
  inclusion _ _ _ _ _ _ _ _ _ h := by cases h
  invalid _ _ _ _ _ _ _ _ _ _ _ h := by cases h
  aborted _ _ _ _ _ _ hcheck _ he :=
    stateAbort_aborted (Transactions.processFrameTransaction_eq_error hwords hcheck he)
  out _ _ _ _ _ _ _ _ _ := trivial
  inv _ _ _ _ _ _ _ _ := trivial

/-! ## The body and the transition -/

/-- The body of a block aborts only with an error of the state.

The numbers that the block pushes as words must fit them. -/
theorem applyBody_aborted {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {e : EvmError}
    (hwords : env.WordsFit)
    (h : applyBody config env block start = .error (.aborted e)) :
    ∃ error, e = .state error :=
  (leaves config env block hwords).errorsMeet_applyBody
    (frameLeaves env block hwords) trivial _ h e rfl

/-- The transition of a block aborts only with an error of the state.

The numbers of the header that the block pushes as words must fit them. -/
theorem stateTransition_aborted {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {e : EvmError}
    (hwords : ∀ hashes, (blockEnvironment chain.config hashes block.header
        none chain.verifiers).WordsFit)
    (h : stateTransition chain block checkSeal = .error (.aborted e)) :
    ∃ error, e = .state error := by
  have meets : ErrorsMeet StateAbort (stateTransition chain block checkSeal) :=
    errorsMeet_stateTransition (fun _ ha _ x hx => absurd hx (ha x))
      fun hashes => (leaves _ _ _ (hwords hashes)).errorsMeet_applyBody
        (frameLeaves _ _ (hwords hashes)) trivial
  exact meets _ h e rfl

end EthLib.Execution.Blocks
