module

public import EthLib.Execution.Blocks.ApplyAccessList
public import EthLib.Execution.Blocks.Transition

/-!
# `Blocks.TransactionsFromAccessList`

The transactions of a block, each run alone on the state that a block access list gives before it.

A block has such a list from Glamsterdam.

[EIP-7928][eip7928] names parallel transaction validation as a use of the list.

EthLib chooses this model of it, since the EIP gives no algorithm for parallel runs.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#abstract
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- Run each transaction of a block alone, on the state that the list `bal` gives before it.

EthLib chooses this model, since EIP-7928 gives no algorithm for parallel runs.

The list is a claim, applied without a check to the state `pre` before the block.

No run reads a write of another one, but the check of the gas left goes from run to run. -/
def applyTransactionsFromAccessList {fork : Fork} (env : BlockEnvironment fork) (pre : State)
    (bal : BlockAccessList) (body : BodyState) (transactions : List Transaction) :
    Except BlockError (BodyOutput fork) :=
  transactions.zipIdx.foldlM
    (fun before (tx, index) =>
      -- EIP-7928 gives the transaction at index `i` the position `i + 1`.
      --
      -- So the changes up to the position `i` are those before it.
      let state := applyAccessList pre (bal.upTo (UInt32.ofNat index))
      -- The gas, receipts, logs, results and recorded changes so far come from the runs before.
      let body := { before.body with
        blockState := { preState := state, accountWrites := ∅, storageWrites := ∅
                        codeWrites := ∅, storageClears := ∅ } }
      applyTransaction env index { before with body } tx)
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }

end EthLib.Execution.Blocks
