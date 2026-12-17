module

public import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
public import EthLib.Execution.Proofs.Transactions.Depth

/-!
# Proofs: from Fusaka, a frame of a transaction steps with at most 2,941,344 bytes of memory

The rules are the cap of `2^24` gas of [EIP-7825][eip7825] and the price `C_mem` of memory.

That price is in Appendix H.1 of the [Yellow Paper][yp].

Derived here: before each step, a frame has at most 2,941,344 bytes of memory.

A charge of gas and memory for a range past that, not empty, then runs out of gas.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)

variable {σ : Type}

/-- From Fusaka, a run that succeeds keeps an invariant kept by steps, message ends and refunds. -/
theorem processTransactionWith_inv_of_fusaka_memory {fork : Fork}
    -- The fork is Fusaka or later.
    (hfork : .fusaka ≤ fork)
    -- An invariant of the state that the run records.
    (inv : σ → Prop)
    -- The change that each event of the run makes to that state.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps `inv` from a frame at depth at most 501 with at most 2,941,344 bytes of memory.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 501 → evm.memory.size ≤ 2941344 →
      -- There, a charge of gas and memory for a range past that, not empty, runs out of gas.
      (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 → 2941344 < r.1.toNat + r.2.toNat →
        chargeGasAndMemory evm cost ranges = .error .outOfGas) →
      inv s → inv (f (.step evm result) s))
    -- The end of each child frame keeps `inv`.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- The inputs of the run of the transaction.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The change that the refund of the authorizations makes to the recorded state.
    (authorize : Nat → σ → σ)
    -- That change keeps `inv` at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The message gets at most `2^24` execution gas, as each valid transaction gives it.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ TX_MAX_GAS_LIMIT)
    -- The invariant holds at the state `s` where the run starts.
    {s : σ} (start : inv s)
    -- The output of the run and the recorded state at its end.
    {r : TransactionOutput × σ}
    -- The run that records each event and each refund succeeds from `s` with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The invariant holds at the end.
    inv r.2 :=
  processTransactionWith_inv_of_fusaka hfork inv f
    (fun evm result s depth held start => keeps evm result s depth
      -- The price of the memory of the frame is at most its potential, which is at most `2^24`.
      (size_le_of_memoryGasCost_le_txMax (Nat.le_trans (memoryGasCost_le_framePotential evm) held))
      (fun _ _ _ hr hne past => chargeGasAndMemory_eq_error_of_txMax hr hne held past) start)
    ends env block included tx precompiles lifted authorize authorizes gas start run

end EthLib.Execution.Transactions
