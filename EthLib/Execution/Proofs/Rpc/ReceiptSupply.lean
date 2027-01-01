module

public import EthLib.Execution.Proofs.Blocks.Burn
public import EthLib.Execution.Proofs.Rpc.Receipt
import EthLib.Execution.Proofs.Blocks.ExcessBlobGas

/-!
# Proofs: the change in ether supply from the receipt objects of a block

The receipt objects of a block give its burned fees, by [EIP-1559][e1559] and [EIP-4844][e4844].

From Glamsterdam, the header gas can differ from the gas that pays them, by [EIP-7778][e7778].

The supply then changes by exactly the created wei and those fees, by [EIP-8246][e8246].

[e1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[e4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[e7778]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7778.md#specification
[e8246]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Execution.Blocks

/-- The fees in wei that the receipt objects `infos` of the block `r` burn.

It is their gas used at the base fee per gas of the block, 0 before London, plus their blob fees. -/
def BlockRecord.receiptBurnedWei (r : BlockRecord) (infos : List ReceiptInfo) : Nat :=
  (infos.map (·.gasUsed)).sum * r.baseFee +
    (infos.map fun info => (info.blob.map fun (used, price) => used * price).getD 0).sum

namespace ChainView

/-- In a valid view, take a canonical block after the lowest.

The fees that its receipt objects burn, less the wei that it creates, bound the fall in supply.

Before Glamsterdam, SELFDESTRUCT burns and deleted balances can lower the supply further.

From Glamsterdam, the bound is exact. -/
theorem Valid.supply_add_receiptBurnedWei {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with or without the seal check.
    (hv : v.Valid checkSeal) {i : Nat}
    -- The block is canonical and comes after the lowest block in the view.
    (hi : i + 1 < v.canonical.length)
    -- The block gives these receipt objects.
    {infos : List ReceiptInfo} (h : v.canonical[i + 1].receiptInfos v.config = .ok infos) :
    -- The supply after plus the burned fees is at most the supply before plus the created wei.
    v.canonical[i + 1].postState.supply + v.canonical[i + 1].receiptBurnedWei infos ≤
        v.canonical[i].postState.supply + createdWei v.canonical[i + 1].block ∧
      -- From Glamsterdam, the two are equal.
      (.glamsterdam ≤ v.canonical[i + 1].fork →
        v.canonical[i + 1].postState.supply + v.canonical[i + 1].receiptBurnedWei infos =
          v.canonical[i].postState.supply + createdWei v.canonical[i + 1].block) := by
  obtain ⟨transition, result, body, receipts, -⟩ := hv.follows i hi
  obtain ⟨hashes, output, losses, history, run, certificate, supply⟩ :=
    stateTransition_supply_eq transition
  obtain ⟨_, hashEq, runEq, -⟩ := runBody_eq_ok.mp body
  cases Except.ok.inj (hashEq.symm.trans history)
  have sameReceipts : output.receipts = v.canonical[i + 1].receipts := by
    rw [← Except.ok.inj (runEq.symm.trans run)]
    exact receipts
  obtain ⟨txRun, out⟩ := applyBody_steps run
  rw [out] at sameReceipts
  -- The receipt gas adds up to the cumulative gas of the run.
  have gas : (infos.map (·.gasUsed)).sum = txRun.txs.cumulativeGasUsed := by
    rw [hv.sum_gasUsed hi h, BlockRecord.map_cumulativeGasUsed_receiptInfos h, ← sameReceipts]
    -- The goal names the run through its result, so state the lemma before closing it.
    have last := applyTransactions_last_cumulativeGasUsed txRun.txsOk
    exact last
  -- The receipt blob fees are the blob gas of the run at the blob gas price of the block.
  have blobs : (infos.map fun info =>
      (info.blob.map fun (used, price) => used * price).getD 0).sum =
      txRun.txs.gas.blob * v.canonical[i + 1].blobGasPrice v.config := by
    rw [BlockRecord.sum_blobFee_receiptInfos h, BlockRecord.sum_blobGasUsed_receiptInfos h,
      ← sum_calculateTotalBlobGas, ← applyTransactions_blob_eq_sum txRun.txsOk]
  rw [out, burnedWei] at supply
  have combined : v.canonical[i + 1].postState.supply + v.canonical[i + 1].receiptBurnedWei infos +
      losses.total = v.canonical[i].postState.supply + createdWei v.canonical[i + 1].block := by
    rw [BlockRecord.receiptBurnedWei, gas, blobs]
    exact supply
  refine ⟨by omega, fun glamsterdam => ?_⟩
  -- From Glamsterdam, the losses beside the burned fees are 0, by EIP-8246.
  rwa [certificate.total_eq_zero_of_glamsterdam glamsterdam, Nat.add_zero] at combined

end ChainView

end EthLib.Execution.Rpc
