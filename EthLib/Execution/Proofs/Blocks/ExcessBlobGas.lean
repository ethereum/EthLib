module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Validity
public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Fees.BlobBaseFee
import EthLib.Execution.Proofs.Transactions.BlobGas

/-!
# Proofs: the excess blob gas along a chain of headers

From Dencun, a header has the excess blob gas that its parent gives under its blob schedule.

A parent within the maximum of that blob schedule raises it at most `GAS_PER_BLOB * (max - target)`.

So along headers that each pass the header check, the excess grows at most that much per header.

Along blocks that pass their transitions, the same holds when no blob maximum falls.

A block that passes its transition records the blob gas of its versioned hashes.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees
open EthLib.Execution.Fees.BlobBaseFee (chainBlobSchedule)

/-- A bound on the rise of the excess blob gas over `k` headers, under their blob schedules.

Header `i + 1` adds `GAS_PER_BLOB * (max - target)` of its own blob schedule. -/
def excessBlobGasGrowth {forks : Nat → Fork} (dencun : ∀ i, .dencun ≤ forks i)
    (blobSchedules : (i : Nat) → Since .dencun (forks i) BlobSchedule) (k : Nat) : Nat :=
  ((List.range k).map fun i =>
    GAS_PER_BLOB *
      ((blobSchedules (i + 1) (dencun (i + 1))).max.toNat -
        (blobSchedules (i + 1) (dencun (i + 1))).target.toNat)).sum

/-- One more header adds the bound of its own blob schedule. -/
theorem excessBlobGasGrowth_succ {forks : Nat → Fork} (dencun : ∀ i, .dencun ≤ forks i)
    (blobSchedules : (i : Nat) → Since .dencun (forks i) BlobSchedule) (k : Nat) :
    excessBlobGasGrowth dencun blobSchedules (k + 1) =
      excessBlobGasGrowth dencun blobSchedules k + GAS_PER_BLOB *
        ((blobSchedules (k + 1) (dencun (k + 1))).max.toNat -
          (blobSchedules (k + 1) (dencun (k + 1))).target.toNat) := by
  simp [excessBlobGasGrowth, List.range_succ]

/-- Along valid headers from Dencun, the excess grows by at most the bounds of the children. -/
theorem excessBlobGas_le_of_checkHeaderWithoutSeal {forks : Nat → Fork} {k : Nat}
    -- Up to header `k`, the fork of each header is at or after that of the header before it.
    (mono : ∀ i < k, forks i ≤ forks (i + 1))
    -- Every header is from Dencun.
    (dencun : ∀ i, .dencun ≤ forks i)
    -- The headers, and a blob schedule for each of them.
    {headers : (i : Nat) → Header (forks i)}
    {blobSchedules : (i : Nat) → Since .dencun (forks i) BlobSchedule}
    -- Header `i + 1` passes the header check against header `i`, under its own blob schedule.
    (valid : ∀ i (hi : i < k),
      checkHeaderWithoutSeal (mono i hi) (headers i) (headers (i + 1))
        (blobSchedules (i + 1)) = .ok ())
    -- Each parent uses at most the blob gas of the maximum of its child's blob schedule.
    (used : ∀ i < k, ((headers i).blobGasUsed (dencun i)).toNat ≤
      GAS_PER_BLOB * (blobSchedules (i + 1) (dencun (i + 1))).max.toNat) :
    -- The excess of header `k` is at most that of header 0 plus the bounds of headers 1 to `k`.
    ((headers k).excessBlobGas (dencun k)).toNat ≤
      ((headers 0).excessBlobGas (dencun 0)).toNat +
        excessBlobGasGrowth dencun blobSchedules k := by
  induction k with
  | zero => simp [excessBlobGasGrowth]
  | succ k ih =>
    have hk := valid k (Nat.lt_succ_self k)
    have hLondon : .london ≤ forks k := Nat.le_trans (by decide) (dencun k)
    have hExcess := excessBlobGas_of_checkHeaderWithoutSeal hLondon (dencun (k + 1)) hk
    have hUsed := used k (Nat.lt_succ_self k)
    -- The parent's excess and blob gas used are its fields, since it is from Dencun.
    have hStep : ((headers (k + 1)).excessBlobGas (dencun (k + 1))).toNat ≤
        ((headers k).excessBlobGas (dencun k)).toNat +
          GAS_PER_BLOB * ((blobSchedules (k + 1) (dencun (k + 1))).max.toNat -
            (blobSchedules (k + 1) (dencun (k + 1))).target.toNat) := by
      rw [hExcess]
      simp only [expectedExcessBlobGas, parentExcessBlobGas, parentBlobGasUsed, dencun k,
        ↓reduceDIte]
      exact BlobBaseFee.calcExcessBlobGas_le _ _ hUsed
    rw [excessBlobGasGrowth_succ]
    have := ih (fun i hi => mono i (Nat.lt_succ_of_lt hi))
      (fun i hi => valid i (Nat.lt_succ_of_lt hi)) (fun i hi => used i (Nat.lt_succ_of_lt hi))
    omega

/-- Under one blob schedule throughout, `k` headers add at most `k` times its bound.

The bound is `GAS_PER_BLOB * (max - target)` of that blob schedule. -/
theorem excessBlobGasGrowth_of_eq {forks : Nat → Fork} {dencun : ∀ i, .dencun ≤ forks i}
    {blobSchedules : (i : Nat) → Since .dencun (forks i) BlobSchedule} {blobSchedule : BlobSchedule}
    {k : Nat} (same : ∀ i, 0 < i → i ≤ k → blobSchedules i (dencun i) = blobSchedule) :
    excessBlobGasGrowth dencun blobSchedules k =
      k * (GAS_PER_BLOB * (blobSchedule.max.toNat - blobSchedule.target.toNat)) := by
  induction k with
  | zero => simp [excessBlobGasGrowth]
  | succ k ih =>
    rw [excessBlobGasGrowth_succ, ih (fun i h1 h2 => same i h1 (Nat.le_succ_of_le h2)),
      same (k + 1) (Nat.succ_pos k) (Nat.le_refl _), Nat.succ_mul]

/-- From Dencun, a block that passes its transition uses at most the blob gas of its blob schedule.

That blob schedule is the one its chain gives the block, and the bound is `GAS_PER_BLOB * max`. -/
theorem blobGasUsed_le_of_stateTransition {fork : Fork} (h : .dencun ≤ fork)
    {chain : BlockChain} {block : Block fork Transactions.Transaction} {checkSeal : Bool}
    {post : State.State} (applied : stateTransition chain block checkSeal = .ok post) :
    (block.header.blobGasUsed h).toNat ≤ GAS_PER_BLOB *
      (chainBlobSchedule chain.config fork block.header.number
        block.header.timestamp.toNat h).max.toNat := by
  obtain ⟨transitionRun, -⟩ := stateTransition_steps applied
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp transitionRun.bodyOk
  obtain ⟨bodyRun, hOutput⟩ := applyBody_steps hApply
  -- The blob gas of the header is that of the output, whose gas counts are its transactions'.
  rw [← blobGasUsed_of_outputChecks h transitionRun.outputChecksOk, hOutput]
  have := applyTransactions_blob_le bodyRun.txsOk
  simpa [Transactions.maxBlobGasPerBlock, h, blockEnvironment] using this

/-- The blob gas of the transactions of a block is `GAS_PER_BLOB` for each versioned hash.

Repeated hashes count, as in [Gas accounting][e4844-gas] of EIP-4844.

[e4844-gas]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting -/
theorem sum_calculateTotalBlobGas {fork : Fork} (block : Block fork Transactions.Transaction) :
    (block.transactions.map Transactions.calculateTotalBlobGas).sum =
      GAS_PER_BLOB * block.blobVersionedHashes.length := by
  have hCharge : Transactions.calculateTotalBlobGas =
      (fun tx : Transactions.Transaction => GAS_PER_BLOB * tx.blobHashes.length) :=
    funext Transactions.calculateTotalBlobGas_eq_mul_length
  rw [hCharge, sum_map_mul_left, Block.blobVersionedHashes, List.length_flatMap]

/-- From Dencun, a block that passes its transition records the blob gas of its versioned hashes.

It is `GAS_PER_BLOB` for each versioned hash of its transactions, repeats included.

Source: [Gas accounting][e4844-gas] and [Execution layer validation][e4844-el] in EIP-4844.

[e4844-gas]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[e4844-el]: https://eips.ethereum.org/EIPS/eip-4844#execution-layer-validation -/
theorem blobGasUsed_eq_of_stateTransition {fork : Fork} (hFork : .dencun ≤ fork)
    {chain : BlockChain} {block : Block fork Transactions.Transaction} {checkSeal : Bool}
    {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    (block.header.blobGasUsed hFork).toNat =
      GAS_PER_BLOB * block.blobVersionedHashes.length := by
  obtain ⟨transitionRun, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp transitionRun.bodyOk
  obtain ⟨bodyRun, hOutput⟩ := applyBody_steps hApply
  -- The output checks equate the header field with the gas accumulated during the transactions.
  rw [← blobGasUsed_of_outputChecks hFork transitionRun.outputChecksOk, hOutput,
    show bodyRun.result.gas = bodyRun.txs.gas from rfl, applyTransactions_blob_eq_sum bodyRun.txsOk,
    sum_calculateTotalBlobGas]

/-- A block that passes its transition on the chain after its parent passes the header check.

The check is against the parent, under the blob schedule that the chain gives the block. -/
private theorem checkHeaderWithoutSeal_of_addBlock {fork parentFork : Fork} {chain : BlockChain}
    {parent : Block parentFork Transactions.Transaction} {post : State.State}
    {block : Block fork Transactions.Transaction} {checkSeal : Bool} {post' : State.State}
    (applied : stateTransition (chain.addBlock parent post) block checkSeal = .ok post') :
    ∃ hFork : parentFork ≤ fork, checkHeaderWithoutSeal hFork parent.header block.header
      (chainBlobSchedule chain.config fork block.header.number
        block.header.timestamp.toNat) = .ok () := by
  obtain ⟨run, -⟩ := stateTransition_steps applied
  obtain ⟨p, hp, hFork, hc⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hp
  subst hp
  exact ⟨hFork, hc⟩

/-- Along blocks that follow each other on a chain, the configuration stays the same. -/
private theorem config_eq_of_next {forks : Nat → Fork}
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {k : Nat}
    (next : ∀ i < k, chains (i + 1) = (chains i).addBlock (blocks i) (posts i)) :
    ∀ i ≤ k, (chains i).config = (chains 0).config := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [next i hi, ← ih (Nat.le_of_lt hi)]
    rfl

/-- Along blocks from Dencun that pass their transitions, the excess grows by at most the bounds. -/
theorem excessBlobGas_le_of_stateTransition {forks : Nat → Fork}
    -- Every block is from Dencun.
    (dencun : ∀ i, .dencun ≤ forks i)
    -- The blocks, the chain before each block, the state after it, and the seal flag.
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {checkSeal : Bool} {k : Nat}
    -- Up to block `k`, each block runs on the chain after the block before it.
    (next : ∀ i < k, chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- Up to block `k`, each block passes its transition on its chain, with that state after it.
    (applied : ∀ i ≤ k, stateTransition (chains i) (blocks i) checkSeal = .ok (posts i))
    -- No block has a lower blob maximum than its parent, under the blob schedules of the chain.
    (grows : ∀ i < k,
      (chainBlobSchedule (chains 0).config (forks i) (blocks i).header.number
        (blocks i).header.timestamp.toNat (dencun i)).max ≤
      (chainBlobSchedule (chains 0).config (forks (i + 1)) (blocks (i + 1)).header.number
        (blocks (i + 1)).header.timestamp.toNat (dencun (i + 1))).max) :
    -- The excess of block `k` is at most that of block 0 plus the bounds of blocks 1 to `k`.
    ((blocks k).header.excessBlobGas (dencun k)).toNat ≤
      ((blocks 0).header.excessBlobGas (dencun 0)).toNat +
        -- The bound of block `i + 1` is that of the blob schedule that the chain gives it.
        excessBlobGasGrowth dencun (fun i => chainBlobSchedule (chains 0).config (forks i)
          (blocks i).header.number (blocks i).header.timestamp.toNat) k := by
  have hConfig := config_eq_of_next next
  -- Each step gives the header check of block `i + 1` against block `i`.
  have step : ∀ i (hi : i < k), ∃ hFork : forks i ≤ forks (i + 1),
      checkHeaderWithoutSeal hFork (blocks i).header (blocks (i + 1)).header
        (chainBlobSchedule (chains 0).config (forks (i + 1)) (blocks (i + 1)).header.number
          (blocks (i + 1)).header.timestamp.toNat) = .ok () := by
    intro i hi
    have h := applied (i + 1) hi
    rw [next i hi] at h
    rw [← hConfig i (Nat.le_of_lt hi)]
    exact checkHeaderWithoutSeal_of_addBlock h
  have used : ∀ i < k, ((blocks i).header.blobGasUsed (dencun i)).toNat ≤
      GAS_PER_BLOB * (chainBlobSchedule (chains 0).config (forks (i + 1))
        (blocks (i + 1)).header.number (blocks (i + 1)).header.timestamp.toNat
        (dencun (i + 1))).max.toNat := by
    intro i hi
    have h1 := blobGasUsed_le_of_stateTransition (dencun i) (applied i (Nat.le_of_lt hi))
    rw [hConfig i (Nat.le_of_lt hi)] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp (grows i hi)))
  exact excessBlobGas_le_of_checkHeaderWithoutSeal (headers := fun i => (blocks i).header)
    (blobSchedules := fun i => chainBlobSchedule (chains 0).config (forks i)
      (blocks i).header.number (blocks i).header.timestamp.toNat)
    (fun i hi => (step i hi).1) dencun (fun i hi => (step i hi).2) used

end EthLib.Execution.Blocks
