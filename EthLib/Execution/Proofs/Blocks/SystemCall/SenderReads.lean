module

public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Blocks.SystemCall

/-!
# Proofs: the first frame of a system call reads no account of its sender

A system call comes from `SYSTEM_ADDRESS`, yet the block access list must leave that address out.

The list holds it only when the address is itself accessed, by [EIP-7928][bal].

The first frame of a system call adds the read of its target, whose code it loads.

If that code names a delegate, the frame also adds the read of the delegate.

It adds no other read, so it never reads `SYSTEM_ADDRESS` unless that is the target or delegate.

From Glamsterdam the sender starts among the accessed addresses, yet it is not read.

The reads made once the frame runs are outside these results.

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (FirstFrame prepareFirstFrame)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The first frame of a system call reads what the state read, its target and its delegate. -/
theorem mem_accountReads_prepareFirstFrame_systemMessage
    -- The environment, the state before the call, its target and its data.
    {env : BlockEnvironment fork} {state : TransactionState} {target : Address}
    {data : ByteArray} {first : FirstFrame fork Meter}
    -- The first frame of the system message starts as `first`.
    (h : prepareFirstFrame (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      state (systemSubstate env target) [] ∅ = .ok first)
    -- Any address.
    (address : Address) :
    -- The state of `first` has read the address exactly when the state had read it already,
    address ∈ first.state.accountReads ↔ address ∈ state.accountReads ∨
      -- or it is the target,
      address = target ∨
      -- or the code of the target, in the state, names it as the delegate.
      ∃ code, state.getAccountCode target = .ok code ∧
        delegateOf (systemMessage env target data).txEnv target code = some address := by
  obtain ⟨run, rfl⟩ := Transactions.prepareFirstFrame_call_steps rfl h
  -- With no authorization, the fold keeps the state.
  have hdone : run.done.state = state := by
    have hok := run.doneOk
    simp only [Transactions.applyAuthorizations, List.foldlM_nil] at hok
    exact (congrArg Transactions.Delegations.state (Except.ok.inj hok)).symm
  -- A system message moves no ether, so the state before the read of the code is that state.
  have hstate : run.read = state := by
    rw [run.readOk, hdone]
    simp [systemMessage]
  -- The code of the run is the code of the target in that state.
  have hcode : state.getAccountCode target = .ok run.code := by
    have hok := run.codeOk
    simpa [hstate, TransactionState.getAccountCode] using hok
  -- The code that the state gives the target is that code.
  have hnamed : ∀ code, state.getAccountCode target = .ok code → code = run.code :=
    fun code hc => Except.ok.inj (hc.symm.trans hcode)
  refine run.result_of (P := fun first => address ∈ first.state.accountReads ↔ _)
    (fun none => ?_) (fun delegate _ named => ?_)
  -- Without a delegate, the frame adds the read of the target only.
  · simp only [FirstFrame.ofMeter, hstate, TransactionState.mem_accountReads_recordAccountRead]
    constructor
    · rintro (rfl | hmem)
      · exact .inr (.inl rfl)
      · exact .inl hmem
    · rintro (hmem | rfl | ⟨code, hc, hsome⟩)
      · exact .inr hmem
      · exact .inl rfl
      · rw [hnamed code hc, none] at hsome
        cases hsome
  -- With a delegate, the frame adds the reads of the target and of that delegate.
  · simp only [FirstFrame.ofMeter, hstate, TransactionState.mem_accountReads_recordAccountRead]
    constructor
    · rintro (rfl | rfl | hmem)
      · exact .inr (.inr ⟨run.code, hcode, named⟩)
      · exact .inr (.inl rfl)
      · exact .inl hmem
    · rintro (hmem | rfl | ⟨code, hc, hsome⟩)
      · exact .inr (.inr hmem)
      · exact .inr (.inl rfl)
      · rw [hnamed code hc, named] at hsome
        exact .inl (Option.some.inj hsome).symm

/-- The first frame of a system call on a block state never reads `SYSTEM_ADDRESS`.

It starts from the block state with no read recorded, as a system call does.

The target is another address, and its code names no delegate at `SYSTEM_ADDRESS`. -/
theorem system_address_not_mem_accountReads_prepareFirstFrame
    -- The environment, the block state, the target and the data of the call.
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {first : FirstFrame fork Meter}
    -- The target is not `SYSTEM_ADDRESS`.
    (htarget : target ≠ SYSTEM_ADDRESS)
    -- The code of the target in the block state names no delegate at `SYSTEM_ADDRESS`.
    (hdelegate : ∀ code, (TransactionState.ofBlock block).getAccountCode target = .ok code →
      delegateOf (systemMessage env target data).txEnv target code ≠ some SYSTEM_ADDRESS)
    -- The first frame of the system message, from the block state, starts as `first`.
    (h : prepareFirstFrame (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (TransactionState.ofBlock block) (systemSubstate env target) [] ∅ = .ok first) :
    -- The state of `first` has not read `SYSTEM_ADDRESS`.
    SYSTEM_ADDRESS ∉ first.state.accountReads := by
  rw [mem_accountReads_prepareFirstFrame_systemMessage h]
  rintro (hmem | heq | ⟨code, hcode, named⟩)
  -- The block state gives a transaction state that has read nothing.
  · simp [TransactionState.ofBlock] at hmem
  · exact htarget heq.symm
  · exact hdelegate code hcode named

end EthLib.Execution.Blocks
