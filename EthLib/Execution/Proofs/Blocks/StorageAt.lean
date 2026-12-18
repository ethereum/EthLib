module

public import EthLib.Execution.Blocks.SystemCall
public import EthLib.Execution.Proofs.Transactions.StorageAt
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: a system call keeps the storage of an account it does not read

A system call of a block runs one message from the system address, as a transaction does.

So it keeps or wipes the storage of an account, unless it reads the account.

When no frame of its message runs at the account, it keeps it, or wipes it from an empty account.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions (keptOrRead_processMessageCall)
open EthLib.Execution.State.TransactionState (KeptOrWipedEmpty)

variable {fork : Fork} {address : Address}

/-- A system call keeps or wipes the storage of `address`, unless it reads the account.

Every frame at `address` runs from a state that has read the account. -/
theorem keptOrRead_systemCall {env : BlockEnvironment fork} {block : State.BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out) :
    KeptOrRead address (.ofBlock block) out.postState := by
  -- The message of the call runs at its target.
  have recipient : ∀ to, (systemMessage env target data).target = some to →
      to = (systemMessage env target data).currentTarget := fun _ hto => (Option.some.inj hto).symm
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact keptOrRead_processMessageCall recipient hcall
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact keptOrRead_processMessageCall recipient hcall

/-- A system call keeps the storage of `address`, or wipes it from an account empty at its start.

No frame of its message may run at `address`.

An account empty at the end was empty at the start.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

It runs with the gas meter of its fork. -/
theorem keptOrWipedEmpty_systemCall_of_away {env : BlockEnvironment fork}
    -- The block state, the target and data of the call, and its output.
    {block : State.BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call from the block state succeeds with the output `out`.
    (h : systemCall env block target data = .ok out)
    -- Before Glamsterdam, no frame of the message runs at `address`, with the meter of those forks.
    (away : fork < .glamsterdam → Transactions.CallAway (Meter := Nat) address env.chainId.toNat
      (systemMessage env target data) (.ofBlock block) (systemSubstate env target) [] ∅)
    -- From Glamsterdam, no frame of the message runs at `address`, with the meter of state gas.
    (awayState : .glamsterdam ≤ fork → Transactions.CallAway (Meter := StateGasMeter) address
      env.chainId.toNat (systemMessage env target data) (.ofBlock block) (systemSubstate env target)
      [] ∅)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) :
    -- The account keeps its storage or was empty and is wiped, and ends empty only if it was empty.
    KeptOrWipedEmpty address (.ofBlock block) out.postState := by
  -- The message of the call moves no value, creates nothing and has no authorization.
  have funded : SenderHasNonce address (systemMessage env target data) (.ofBlock block) :=
    fun _ hv _ => absurd (by simp [systemMessage]) hv
  have creates : (systemMessage env target data).target = none →
      (systemMessage env target data).codeAddress = none := fun hn => by
    simp [systemMessage] at hn
  have codeless : Transactions.CodelessAtZero address (.ofBlock block) [] := fun _ ha => by
    simp at ha
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (Transactions.keptOrWipedEmpty_processMessageCall_of_away hcall (awayState hglam) funded
      creates codeless (fun _ => rfl) nonempty).1
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (Transactions.keptOrWipedEmpty_processMessageCall_of_away hcall
      (away (Nat.lt_of_not_le hglam)) funded creates codeless (fun _ => rfl) nonempty).1

end EthLib.Execution.Blocks
