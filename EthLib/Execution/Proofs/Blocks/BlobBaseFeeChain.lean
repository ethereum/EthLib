module

public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
import EthLib.Execution.Proofs.Transactions.BlobGas
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FrameInclusion

/-!
# Proofs: the blob base fee along a run of blocks

From Dencun, each block of a run that passes its transition has a blob base fee below `2^256`.

It needs a first block with such a fee, and each block at the blob schedule of its fork.

Only a block with a blob raises the excess, and its sender must hold the blob price in a balance.

Source: [EIP-4844][eip-4844], §Gas accounting, the blob base fee of a block from its excess.

The excess follows [EIP-7918][eip-7918], and the blob schedules [EIP-7892][eip-7892].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#functions
[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration
-/

public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-! ## The excess of the next block -/

/-- The excess at which the fee reaches `2^256` does not fall from one fork to a later one. -/
private theorem overflowExcess_mono {fork next : Fork} (h : .dencun ≤ fork) (hn : .dencun ≤ next)
    (le : fork ≤ next) :
    blobBaseFeeOverflowExcess fork h ≤ blobBaseFeeOverflowExcess next hn := by
  unfold blobBaseFeeOverflowExcess
  split_ifs <;> first | decide | exact absurd (Nat.le_trans ‹_› le) ‹_›

/-- Every mainnet blob schedule has at most 21 blobs per block.

21 is the maximum of BPO2 in [EIP-8135][eip-8135], the largest of the mainnet blob schedules.

[eip-8135]: https://eips.ethereum.org/EIPS/eip-8135#bpo2-parameters -/
private theorem blobSchedule_max_le {fork : Fork} (h : .dencun ≤ fork) :
    (blobSchedule fork h).max.toNat ≤ 21 := by
  unfold blobSchedule
  split_ifs <;> decide

/-- A fee whose blob costs less than `2^256` leaves room for 21 blobs below the threshold. -/
private theorem add_lt_overflowExcess_of_paid {fork : Fork} (h : .dencun ≤ fork) {e : Nat}
    (paid : GAS_PER_BLOB * getBaseFeePerBlobGas (blobSchedule fork h) e < 2 ^ 256) :
    e + GAS_PER_BLOB * 21 < blobBaseFeeOverflowExcess fork h := by
  -- From 21 blobs below the threshold on, the fee is at least `2^239`.
  --
  -- So a blob costs at least `2^256`.
  have key (s : BlobSchedule) (t : Nat)
      (reach : 2 ^ 239 ≤ getBaseFeePerBlobGas s (t - GAS_PER_BLOB * 21))
      (ht : GAS_PER_BLOB * 21 ≤ t)
      (paid : GAS_PER_BLOB * getBaseFeePerBlobGas s e < 2 ^ 256) : e + GAS_PER_BLOB * 21 < t := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hm := getBaseFeePerBlobGas_mono s (show t - GAS_PER_BLOB * 21 ≤ e by omega)
    have hmul := Nat.mul_le_mul_left GAS_PER_BLOB (Nat.le_trans reach hm)
    have hpow : GAS_PER_BLOB * 2 ^ 239 = 2 ^ 256 := by
      show 2 ^ 17 * 2 ^ 239 = 2 ^ 256
      rw [← Nat.pow_add]
    omega
  unfold blobSchedule at paid
  unfold blobBaseFeeOverflowExcess
  split_ifs at paid ⊢ <;> exact key _ _ (by decide +kernel) (by decide) paid

/-! ## Payment -/

/-- From Dencun, a block that uses blob gas holds a transaction with a blob. -/
private theorem exists_blob_of_blobGasUsed_pos {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : .dencun ≤ fork)
    (ht : stateTransition chain block checkSeal = .ok post)
    (pos : 0 < (block.header.blobGasUsed h).toNat) :
    ∃ tx ∈ block.transactions, 0 < tx.blobHashes.length := by
  rw [blobGasUsed_eq_of_stateTransition h ht] at pos
  by_contra hc
  simp only [not_exists, not_and, Nat.not_lt, Nat.le_zero, List.length_eq_zero_iff] at hc
  simp [Block.blobVersionedHashes, List.flatMap_eq_nil_iff.mpr hc] at pos

/-- Each transaction of a body that runs passes the checks of its inclusion, by its type. -/
private theorem applyTransactions_checkAnyInclusion {fork : Fork} {env : Evm.BlockEnvironment fork}
    -- The body starts at `body`, runs `transactions` and gives `output`.
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The transactions run in order from `body`.
    (h : applyTransactions env body transactions = .ok output) :
    -- Each transaction of the list passes one of the two kinds of checks.
    ∀ tx ∈ transactions,
      -- A frame transaction passes the checks of EIP-8141 on some state.
      (∃ frame, tx = .frame frame ∧ ∃ used state included,
        Transactions.checkFrameInclusion env.chainId env used state frame = .ok included) ∨
      -- Any other passes the checks of one call on some state.
      ∃ used state included,
        Transactions.checkInclusion env.chainId env used state tx = .ok included := by
  intro tx htx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htx
  obtain ⟨-, hSteps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨before, next, -, hNext, -⟩ := hSteps i hi
  rcases applyBodyTransaction_cases hNext with ⟨-, hNext⟩ | ⟨frame, hf, -, hApply⟩
  · obtain ⟨txRun, -⟩ := applyTransaction_steps hNext
    exact .inr ⟨_, _, txRun.included, txRun.includedOk⟩
  · obtain ⟨included, -, hIncluded, -⟩ := applyFrameTransaction_eq_ok hApply
    exact .inl ⟨frame, hf, _, _, included, hIncluded⟩

/-- From Dencun, one blob of a block that uses blob gas costs less than `2^256`.

The sender of a blob holds its price in a balance below `2^256`.

It holds under any blob schedule of the chain. -/
theorem stateTransition_gasPerBlob_mul_blobBaseFee_lt_two_pow_256 {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block is from Dencun.
    (h : .dencun ≤ fork)
    -- It passes its transition.
    (ht : stateTransition chain block checkSeal = .ok post)
    -- It uses blob gas.
    (pos : 0 < (block.header.blobGasUsed h).toNat) :
    -- One blob costs less than `2^256`, at the blob schedule that the chain gives the block.
    GAS_PER_BLOB * getBaseFeePerBlobGas
        (chainBlobSchedule chain.config fork block.header.number block.header.timestamp.toNat h)
        (block.header.excessBlobGas h).toNat < 2 ^ 256 := by
  obtain ⟨tx, htx, hlen⟩ := exists_blob_of_blobGasUsed_pos h ht pos
  obtain ⟨run, -⟩ := stateTransition_steps ht
  obtain ⟨hashes, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  -- One blob costs at most what the transaction pays for its blobs.
  have hBlob : GAS_PER_BLOB ≤ Transactions.calculateTotalBlobGas tx := by
    rw [Transactions.calculateTotalBlobGas_eq_mul_length]
    exact Nat.le_mul_of_pos_right _ hlen
  -- The price that the check reads is the fee at the excess and the blob schedule of the block.
  have hPrice : Transactions.blobGasPriceOf
      (blockEnvironment chain.config hashes block.header none chain.verifiers) =
        getBaseFeePerBlobGas (chainBlobSchedule chain.config fork block.header.number
          block.header.timestamp.toNat h) (block.header.excessBlobGas h).toNat :=
    (dite_eq_left h).trans rfl
  rw [← hPrice]
  have hm := Nat.mul_le_mul_right (Transactions.blobGasPriceOf
    (blockEnvironment chain.config hashes block.header none chain.verifiers)) hBlob
  suffices Transactions.calculateTotalBlobGas tx * Transactions.blobGasPriceOf
      (blockEnvironment chain.config hashes block.header none chain.verifiers) < 2 ^ 256 by
    omega
  rcases applyTransactions_checkAnyInclusion hTxs tx htx with
    ⟨frame, rfl, _, _, included, hIncluded⟩ | ⟨_, state, included, hIncluded⟩
  · -- A frame transaction has a maximum fee below `2^128`, which covers its blob fee.
    have hMax := Transactions.checkFrameTransaction_maxFee_lt
      (Transactions.checkFrameInclusion_eq_ok_iff.mp hIncluded).1
    have hFees := Transactions.checkFrameInclusion_frameFees hIncluded
    unfold Transactions.frameFees Transactions.requiredMaxFee Transactions.frameBlobGas at hFees
    dsimp only at hFees
    split at hFees
    · cases hFees
    · omega
  · -- The sender holds the blob fee of the transaction in a balance below `2^256`.
    have hPaid := Transactions.checkInclusion_no_overdraw hIncluded
    have hGas : included.blobGasUsed = Transactions.calculateTotalBlobGas tx := by
      obtain ⟨r, hr⟩ := Transactions.checkInclusion_steps hIncluded
      rw [hr]
    have hBalance := BitVec.isLt (state.getAccount included.sender).balance
    rw [hGas] at hPaid
    omega

/-! ## Along a run -/

/-- The excess that a parent before Dencun gives is 0. -/
private theorem expectedExcessBlobGas_of_before {parentFork fork : Fork}
    (hLondon : .london ≤ parentFork)
    (h : .dencun ≤ fork) (parent : Header parentFork) (s : Since .dencun fork BlobSchedule)
    (before : ¬ .dencun ≤ parentFork) : expectedExcessBlobGas hLondon h parent s = 0 := by
  have he : parentExcessBlobGas parent = 0 := dite_eq_right before
  have hu : parentBlobGasUsed parent = 0 := dite_eq_right before
  show calcExcessBlobGas fork (s h) (parentExcessBlobGas parent) (parentBlobGasUsed parent)
    (parent.baseFeePerGas hLondon) = 0
  have hc := calcExcessBlobGas_le_add (fork := fork) (blobSchedule := s h)
    (parentExcessBlobGas parent) (parentBlobGasUsed parent) (parent.baseFeePerGas hLondon)
  rw [he, hu] at hc ⊢
  exact Nat.le_zero.mp hc

/-- A block that passes its transition gives the next block a fee below `2^256`.

The next block is at the same fork or a later one. -/
private theorem stateTransition_expectedBlobBaseFee_lt {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block passes its transition.
    (ht : stateTransition chain block checkSeal = .ok post)
    -- It has the blob schedule of its fork.
    (forkBlobSchedule : chainBlobSchedule chain.config fork block.header.number
      block.header.timestamp.toNat = blobSchedule fork)
    -- Its blob base fee is below `2^256`.
    (fee : ∀ h : .dencun ≤ fork,
      getBaseFeePerBlobGas (blobSchedule fork h) (block.header.excessBlobGas h).toNat < 2 ^ 256)
    -- It is from London.
    (hLondon : .london ≤ fork) {next : Fork}
    -- The next block is from Dencun.
    (hn : .dencun ≤ next)
    -- The next block is not at an earlier fork.
    (le : fork ≤ next) :
    -- The fee that the block gives the next one is below `2^256` too.
    getBaseFeePerBlobGas (blobSchedule next hn)
      (expectedExcessBlobGas hLondon hn block.header (blobSchedule next)) < 2 ^ 256 := by
  rw [getBaseFeePerBlobGas_blobSchedule_lt_iff]
  by_cases hd : .dencun ≤ fork
  · -- The parent's excess and blob gas are its fields.
    have hc := calcExcessBlobGas_le_add (fork := next) (blobSchedule := blobSchedule next hn)
      (parentExcessBlobGas block.header) (parentBlobGasUsed block.header)
      (block.header.baseFeePerGas hLondon)
    have he : parentExcessBlobGas block.header = (block.header.excessBlobGas hd).toNat :=
      dite_eq_left hd
    have hu : parentBlobGasUsed block.header = (block.header.blobGasUsed hd).toNat :=
      dite_eq_left hd
    rw [he, hu] at hc
    have hmono := overflowExcess_mono hd hn le
    have hFee := (getBaseFeePerBlobGas_blobSchedule_lt_iff hd _).mp (fee hd)
    show calcExcessBlobGas next (blobSchedule next hn) (parentExcessBlobGas block.header)
      (parentBlobGasUsed block.header) (block.header.baseFeePerGas hLondon) < _
    rw [he, hu]
    rcases Nat.eq_zero_or_pos (block.header.blobGasUsed hd).toNat with hz | hpos
    · rw [hz] at hc ⊢
      omega
    · -- A block that uses blob gas paid for it, so its excess is 21 blobs below the threshold.
      have hp := stateTransition_gasPerBlob_mul_blobBaseFee_lt_two_pow_256 hd ht hpos
      rw [forkBlobSchedule] at hp
      have hm := add_lt_overflowExcess_of_paid hd hp
      have hused := blobGasUsed_le_of_stateTransition hd ht
      rw [forkBlobSchedule] at hused
      have hmax := Nat.mul_le_mul_left GAS_PER_BLOB (blobSchedule_max_le hd)
      omega
  · -- A parent before Dencun gives an excess of 0, below the threshold of every fork.
    rw [expectedExcessBlobGas_of_before hLondon hn block.header _ hd]
    have hmono := overflowExcess_mono (fork := .dencun) (Nat.le_refl _) hn hn
    have h0 : blobBaseFeeOverflowExcess .dencun (Nat.le_refl _) = 592398316 := rfl
    omega

/-- From Dencun, every block of a run that passes its transition has a blob base fee below `2^256`.

The first block must have one, and each block the blob schedule of its fork. -/
theorem ChainRun.blobBaseFee_lt_two_pow_256 {chain : BlockChain}
    -- A run of blocks on the chain, each of which passes its transition.
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    -- Each block of the run has the blob schedule of its fork, as on mainnet, Hoodi and Sepolia.
    --
    -- Another one can raise the excess faster.
    --
    -- It can also lower the excess at which the fee reaches `2^256`.
    (forkBlobSchedule : ∀ (i : Nat) (fork : Fork) (block : Block fork Transaction),
      blocks[i]? = some ⟨fork, block⟩ →
      chainBlobSchedule chain.config fork block.header.number block.header.timestamp.toNat =
        blobSchedule fork)
    -- The first block has a blob base fee below `2^256`, when it is from Dencun.
    --
    -- A genesis can set any excess, so this stays a premise; a first block before Dencun meets it.
    (first : ∀ (fork : Fork) (block : Block fork Transaction), blocks[0]? = some ⟨fork, block⟩ →
      ∀ h : .dencun ≤ fork,
        getBaseFeePerBlobGas (blobSchedule fork h) (block.header.excessBlobGas h).toNat < 2 ^ 256)
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    -- Take any block of the run.
    (hAt : blocks[i]? = some ⟨fork, block⟩)
    -- The block is from Dencun.
    (h : .dencun ≤ fork) :
    -- Its blob base fee is below `2^256`.
    getBaseFeePerBlobGas (blobSchedule fork h) (block.header.excessBlobGas h).toNat <
      2 ^ 256 := by
  induction run generalizing i with
  | nil => simp at hAt
  | @cons chain f0 b0 post rest checkSeal transition tail ih =>
    have forkBlobSchedule0 := forkBlobSchedule 0 f0 b0 rfl
    have fee0 := first f0 b0 rfl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      exact fee0 h
    | succ j =>
      simp only [List.getElem?_cons_succ] at hAt
      refine ih (fun k f b hk => forkBlobSchedule (k + 1) f b hk) (fun f1 b1 h1 hd => ?_) hAt
      -- The second block reads the excess that the first passes on.
      cases tail with
      | nil => simp at h1
      | @cons _ f2 b2 post2 rest2 seal2 step1 tail2 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at h1
        obtain ⟨hf, hb⟩ := h1
        subst hf
        have hb' := eq_of_heq hb
        subst hb'
        have forkBlobSchedule1 := forkBlobSchedule 1 f2 b2 rfl
        obtain ⟨run1, -⟩ := stateTransition_steps step1
        obtain ⟨parent, hp, hFork, hc⟩ := checkBlock_checkHeaderWithoutSeal run1.checksOk
        rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hp
        subst hp
        have hParis : .paris ≤ f2 := Nat.le_trans (by decide) hd
        have hLondon := (checkHeaderWithoutSeal_eq_ok_iff.mp hc).1 hParis
        rw [excessBlobGas_of_checkHeaderWithoutSeal hLondon hd hc,
          getBaseFeePerBlobGas_blobSchedule_lt_iff]
        have hs :=
          stateTransition_expectedBlobBaseFee_lt transition forkBlobSchedule0 fee0 hLondon hd hFork
        rw [getBaseFeePerBlobGas_blobSchedule_lt_iff] at hs
        rw [show (chain.addBlock b0 post).config = chain.config from rfl,
          forkBlobSchedule1]
        exact hs

end EthLib.Execution.Blocks
