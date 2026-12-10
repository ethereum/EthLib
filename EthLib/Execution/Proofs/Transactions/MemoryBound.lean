module

public import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
public import EthLib.Execution.Proofs.Transactions.Depth

/-!
# Proofs: from Fusaka, no frame of a transaction has more than 2,941,344 bytes of memory

The rule is the cap of `2^24` gas on a transaction of [EIP-7825][eip7825], with the price of memory.

Derived here: each frame holds at most that gas with the price of its memory, which bounds the size.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)

variable {σ : Type}

/-- From Fusaka, no frame of a transaction that runs code has more than 2,941,344 bytes of memory.

A charge for a range of memory that is not empty and ends past that halts the frame out of gas.

The transaction must give its message at most `2^24` execution gas, as each valid one does.

A run that succeeds then keeps an invariant that needs to hold only at such frames.

The record must keep it at the end of every message too.

The record of the refund of the authorizations must keep it at any refund. -/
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
      (size_le_of_memoryGasCost_le_txMax (Nat.le_trans (Nat.le_add_left _ _) held))
      (fun _ _ _ hr hne past => chargeGasAndMemory_eq_error_of_txMax hr hne held past) start)
    ends env block included tx precompiles lifted authorize authorizes gas start run

end EthLib.Execution.Transactions
