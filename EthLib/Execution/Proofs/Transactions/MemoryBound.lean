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

/-- From Fusaka, a frame of a transaction has at most 2,941,344 bytes of memory before each step.

There, a charge of gas and memory for a range past that, not empty, halts the frame out of gas.

The transaction must give its message at most `2^24` execution gas, as each valid one does.

A run that succeeds keeps an invariant that such steps, the ends of messages and refunds keep. -/
theorem processTransactionWith_inv_of_fusaka_memory {fork : Fork} (hfork : .fusaka ≤ fork)
    (inv : σ → Prop)
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 501 → evm.memory.size ≤ 2941344 →
      (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 → 2941344 < r.1.toNat + r.2.toNat →
        chargeGasAndMemory evm cost ranges = .error .outOfGas) →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    (authorize : Nat → σ → σ) (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ TX_MAX_GAS_LIMIT)
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    inv r.2 :=
  processTransactionWith_inv_of_fusaka hfork inv f
    (fun evm result s depth held start => keeps evm result s depth
      -- The price of the memory of the frame is at most its potential, which is at most `2^24`.
      (size_le_of_memoryGasCost_le_txMax (Nat.le_trans (memoryGasCost_le_framePotential evm) held))
      (fun _ _ _ hr hne past => chargeGasAndMemory_eq_error_of_txMax hr hne held past) start)
    ends env block included tx precompiles lifted authorize authorizes gas start run

end EthLib.Execution.Transactions
