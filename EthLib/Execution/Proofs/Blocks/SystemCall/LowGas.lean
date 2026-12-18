module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
public import EthLib.Execution.Proofs.Evm.Logic.LessGas

/-!
# Proofs: a call that gets a root or a hash, with any gas

A call from an address other than the system address reads a system contract and writes nothing.

With any gas, a run either returns the word that the contract describes or ends with an error.

The message that runs such a frame rolls its state back when the frame ends with an error.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {bound : Nat}
  {runChild : MessageRunner fork Nat bound} {evm stopped : Evm fork Nat}

/-- Before Glamsterdam, no frame runs in the pure context of a proof frame. -/
private theorem pure_of_lt_glamsterdam (hglam : fork < .glamsterdam) :
    message.txEnv.pure = false := by
  simp only [TransactionEnvironment.pure, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl fun h => absurd (Nat.lt_of_lt_of_le hglam (Nat.le_trans (by decide) h))
    (Nat.lt_irrefl _)

/-! ## The beacon roots contract -/

/-- A call from another address, with any gas, that ends with no error gets its root. -/
theorem BeaconRoots.get_of_runFrame
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The fork is BPO5 or earlier, so a frame counts its gas as one number, as the proof steps do.
    (hglam : fork < .glamsterdam)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The frame `evm` starts the code of the contract at byte 0, with an empty stack and memory.
    (start : At BeaconRoots.CODE message 0 [] .empty gas state substate returnData evm)
    -- The gas that the frame holds is at most `bound`.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The run of the frame stops in the frame `stopped`.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped)
    -- The stopped frame has no error.
    (hok : stopped.error = none) :
    -- The frame returns the root stored for the input; its state reads as the start state.
    Answer state (BeaconRoots.getRoot (storageOf state message.currentTarget) message.calldata)
      stopped :=
  -- The theorem with fixed gas asks for 5,100 gas, which covers every path of EIP-4788.
  SpecG.low (specG_get (gas := gas + 5100) hfork hcaller hsize (Nat.le_add_left _ _)
    (pure_of_lt_glamsterdam hglam)) (start.addGas 5100) within hrun hok

/-! ## The history storage contract -/

/-- A call from another address, with any gas, that ends with no error gets its hash. -/
theorem HistoryStorage.get_of_runFrame
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The fork is BPO5 or earlier, so a frame counts its gas as one number, as the proof steps do.
    (hglam : fork < .glamsterdam)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The block number is at least 1.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The block number is less than `2^256`.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The frame `evm` starts the code of the contract at byte 0, with an empty stack and memory.
    (start : At HistoryStorage.CODE message 0 [] .empty gas state substate returnData evm)
    -- The gas that the frame holds is at most `bound`.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The run of the frame stops in the frame `stopped`.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped)
    -- The stopped frame has no error.
    (hok : stopped.error = none) :
    -- The frame returns the hash stored for the input; its state reads as the start state.
    Answer state (HistoryStorage.getHash message.blockEnv.number
      (storageOf state message.currentTarget) message.calldata) stopped :=
  -- The theorem with fixed gas asks for 5,000 gas, which covers every path of EIP-2935.
  SpecG.low (specG_get (gas := gas + 5000) hfork hcaller hnumber hbound hsize
    (Nat.le_add_left _ _) (pure_of_lt_glamsterdam hglam)) (start.addGas 5000) within hrun hok

end EthLib.Execution.Blocks
