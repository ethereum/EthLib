module

public import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: the blob base fee along a run of blocks

From Dencun, each block of a run that passes its transition has a blob base fee below `2^256`.

It needs a first block with such a fee, and the blob schedule of each fork.

Only a block with a blob raises the fee, and the sender of the blob holds its price in a balance.

Source: [EIP-4844][eip4844], the blob base fee of a block from its excess blob gas.

[eip4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
-/

public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-! ## The excess of the next block -/

/-- The excess that a parent gives is at most its excess plus its blob gas. -/
private theorem calcExcessBlobGas_le_add (fork : Fork) (s : BlobSchedule) (e u f : Nat) :
    calcExcessBlobGas fork s e u f ≤ e + u := by
  by_cases hReserve : fork ≥ .fusaka ∧ BelowReserve s e f
  · rcases Nat.lt_or_ge (e + u) (GAS_PER_BLOB * s.target.toNat) with hlt | hge
    · rw [calcExcessBlobGas_of_lt _ hlt]
      exact Nat.zero_le _
    · rw [calcExcessBlobGas_of_below hReserve.1 hge hReserve.2]
      apply Nat.add_le_add_left
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm s.max.toNat u]
      exact Nat.mul_le_mul_left u (Nat.sub_le _ _)
  · rw [calcExcessBlobGas_eq_sub hReserve]
    omega

/-- The threshold of a fork, as its value. -/
private theorem overflowExcess_eq {fork : Fork} (h : .dencun ≤ fork) :
    blobBaseFeeOverflowExcess fork h =
      if fork ≥ .bpo2 then 2073394371
      else if fork ≥ .bpo1 then 1480995878
      else if fork ≥ .pectra then 888597562
      else 592398316 := rfl

/-- The threshold does not fall from one fork to a later one. -/
private theorem overflowExcess_mono {fork next : Fork} (h : .dencun ≤ fork) (hn : .dencun ≤ next)
    (le : fork ≤ next) :
    blobBaseFeeOverflowExcess fork h ≤ blobBaseFeeOverflowExcess next hn := by
  rw [overflowExcess_eq, overflowExcess_eq]
  by_cases n2 : next ≥ .bpo2
  · rw [ite_eq_left n2]
    by_cases f2 : fork ≥ .bpo2
    · rw [ite_eq_left f2]
    rw [ite_eq_right f2]
    by_cases f1 : fork ≥ .bpo1
    · rw [ite_eq_left f1]; decide
    rw [ite_eq_right f1]
    by_cases fp : fork ≥ .pectra
    · rw [ite_eq_left fp]; decide
    rw [ite_eq_right fp]; decide
  rw [ite_eq_right n2, ite_eq_right (fun f2 : fork ≥ .bpo2 => n2 (Nat.le_trans f2 le))]
  by_cases n1 : next ≥ .bpo1
  · rw [ite_eq_left n1]
    by_cases f1 : fork ≥ .bpo1
    · rw [ite_eq_left f1]
    rw [ite_eq_right f1]
    by_cases fp : fork ≥ .pectra
    · rw [ite_eq_left fp]; decide
    rw [ite_eq_right fp]; decide
  rw [ite_eq_right n1, ite_eq_right (fun f1 : fork ≥ .bpo1 => n1 (Nat.le_trans f1 le))]
  by_cases np : next ≥ .pectra
  · rw [ite_eq_left np]
    by_cases fp : fork ≥ .pectra
    · rw [ite_eq_left fp]
    rw [ite_eq_right fp]; decide
  rw [ite_eq_right np, ite_eq_right (fun fp : fork ≥ .pectra => np (Nat.le_trans fp le))]

/-- Every mainnet blob schedule has at most 21 blobs per block. -/
private theorem blobSchedule_max_le {fork : Fork} (h : .dencun ≤ fork) :
    (blobSchedule fork h).max.toNat ≤ 21 := by
  unfold blobSchedule
  by_cases h2 : fork ≥ .bpo2
  · simp only [h2, ↓reduceIte]; decide
  by_cases h1 : fork ≥ .bpo1
  · simp only [h2, h1, ↓reduceIte]; decide
  by_cases hp : fork ≥ .pectra
  · simp only [h2, h1, hp, ↓reduceIte]; decide
  simp only [h2, h1, hp, ↓reduceIte]; decide

/-- A fee whose blob costs less than `2^256` leaves room for a full block below the threshold. -/
private theorem add_lt_overflowExcess_of_paid {fork : Fork} (h : .dencun ≤ fork) {e : Nat}
    (paid : GAS_PER_BLOB * getBaseFeePerBlobGas (blobSchedule fork h) e < 2 ^ 256) :
    e + GAS_PER_BLOB * 21 < blobBaseFeeOverflowExcess fork h := by
  -- From `threshold - GAS_PER_BLOB * 21` on, the fee is at least `2^239`, so a blob costs `2^256`.
  have key (s : BlobSchedule) (low t : Nat) (reach : 2 ^ 239 ≤ getBaseFeePerBlobGas s low)
      (ht : low + GAS_PER_BLOB * 21 = t)
      (paid : GAS_PER_BLOB * getBaseFeePerBlobGas s e < 2 ^ 256) : e + GAS_PER_BLOB * 21 < t := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hm := getBaseFeePerBlobGas_mono s (show low ≤ e by omega)
    have hmul := Nat.mul_le_mul_left GAS_PER_BLOB (Nat.le_trans reach hm)
    have hpow : GAS_PER_BLOB * 2 ^ 239 = 2 ^ 256 := by
      show 2 ^ 17 * 2 ^ 239 = 2 ^ 256
      rw [← Nat.pow_add]
    omega
  unfold blobSchedule at paid
  rw [overflowExcess_eq]
  by_cases h2 : fork ≥ .bpo2
  · simp only [h2, ↓reduceIte] at paid ⊢
    exact key _ (2073394371 - GAS_PER_BLOB * 21) _ (by decide +kernel) (by decide) paid
  by_cases h1 : fork ≥ .bpo1
  · simp only [h2, h1, ↓reduceIte] at paid ⊢
    exact key _ (1480995878 - GAS_PER_BLOB * 21) _ (by decide +kernel) (by decide) paid
  by_cases hp : fork ≥ .pectra
  · simp only [h2, h1, hp, ↓reduceIte] at paid ⊢
    exact key _ (888597562 - GAS_PER_BLOB * 21) _ (by decide +kernel) (by decide) paid
  simp only [h2, h1, hp, ↓reduceIte] at paid ⊢
  exact key _ (592398316 - GAS_PER_BLOB * 21) _ (by decide +kernel) (by decide) paid

/-! ## Payment -/

/-- From Dencun, a block that uses blob gas holds a transaction with a blob. -/
private theorem exists_blob_of_blobGasUsed_pos {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : .dencun ≤ fork)
    (ht : stateTransition chain block checkSeal = .ok post)
    (pos : 0 < (block.header.blobGasUsed h).toNat) :
    ∃ tx ∈ block.transactions, 0 < tx.blobHashes.length := by
  rw [blobGasUsed_eq_of_stateTransition h ht] at pos
  have hne : block.transactions.flatMap Transaction.blobHashes ≠ [] := by
    intro he
    have hz : block.blobVersionedHashes = [] := he
    rw [hz, List.length_nil, Nat.mul_zero] at pos
    exact Nat.lt_irrefl 0 pos
  refine Classical.byContradiction fun hc => hne (List.flatMap_eq_nil_iff.mpr fun x hx => ?_)
  refine List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos fun hp => hc ⟨x, hx, hp⟩)

/-- From Dencun, one blob of a block that uses blob gas costs less than `2^256`.

The sender of a blob holds its price in a balance below `2^256`.

It holds under any blob schedule of the chain. -/
theorem stateTransition_gasPerBlob_mul_blobBaseFee_lt {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block is from Dencun.
    (h : .dencun ≤ fork)
    -- It passes its transition.
    (ht : stateTransition chain block checkSeal = .ok post)
    -- It uses blob gas.
    (pos : 0 < (block.header.blobGasUsed h).toNat) :
    -- The fee is the one at the blob schedule that the chain gives the block.
    GAS_PER_BLOB * getBaseFeePerBlobGas
        (chainBlobSchedule chain.config fork block.header.number block.header.timestamp.toNat h)
        (block.header.excessBlobGas h).toNat < 2 ^ 256 := by
  obtain ⟨tx, htx, hlen⟩ := exists_blob_of_blobGasUsed_pos h ht pos
  obtain ⟨run, -⟩ := stateTransition_steps ht
  obtain ⟨hashes, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  obtain ⟨_, state, included, hIncluded⟩ := applyTransactions_checkInclusion hTxs tx htx
  -- The sender holds the blob fee of the transaction in a balance below `2^256`.
  have hPaid := Transactions.checkInclusion_no_overdraw hIncluded
  have hGas : included.blobGasUsed = Transactions.calculateTotalBlobGas tx := by
    obtain ⟨r, hr⟩ := Transactions.checkInclusion_steps hIncluded
    rw [hr]
  have hBalance := BitVec.isLt (state.getAccount included.sender).balance
  rw [hGas] at hPaid
  -- One blob costs at most what the transaction pays for its blobs.
  have hBlob : GAS_PER_BLOB ≤ Transactions.calculateTotalBlobGas tx := by
    have : Transactions.calculateTotalBlobGas tx = GAS_PER_BLOB * tx.blobHashes.length := by
      cases tx <;> rfl
    rw [this]
    exact Nat.le_mul_of_pos_right _ hlen
  -- The price that the check reads is the fee at the excess and the blob schedule of the block.
  have hPrice : Transactions.blobGasPriceOf
      (blockEnvironment chain.config hashes block.header) =
        getBaseFeePerBlobGas (chainBlobSchedule chain.config fork block.header.number
          block.header.timestamp.toNat h) (block.header.excessBlobGas h).toNat :=
    (dite_eq_left h).trans rfl
  rw [← hPrice]
  have hm := Nat.mul_le_mul_right (Transactions.blobGasPriceOf
    (blockEnvironment chain.config hashes block.header)) hBlob
  omega

/-! ## Along a run -/

/-- The excess that a parent before Dencun gives is 0. -/
private theorem expectedExcessBlobGas_of_before {parentFork fork : Fork}
    (hLondon : .london ≤ parentFork)
    (h : .dencun ≤ fork) (parent : Header parentFork) (s : Since .dencun fork BlobSchedule)
    (before : ¬ .dencun ≤ parentFork) : expectedExcessBlobGas hLondon h parent s = 0 := by
  have hc := calcExcessBlobGas_le_add fork (s h) (parentExcessBlobGas parent)
    (parentBlobGasUsed parent) (parent.baseFeePerGas hLondon)
  have he : parentExcessBlobGas parent = 0 := dite_eq_right before
  have hu : parentBlobGasUsed parent = 0 := dite_eq_right before
  rw [he, hu] at hc
  show calcExcessBlobGas fork (s h) (parentExcessBlobGas parent) (parentBlobGasUsed parent)
    (parent.baseFeePerGas hLondon) = 0
  rw [he, hu]
  exact Nat.le_zero.mp hc

/-- A block of a run passes on an excess below the threshold of any later fork. -/
private theorem stateTransition_expectedBlobBaseFee_lt {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block passes its transition.
    (ht : stateTransition chain block checkSeal = .ok post)
    -- It has the blob schedule of its fork.
    (own : chain.config.blobScheduleAt block.header.number block.header.timestamp.toNat = none)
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
    have hc := calcExcessBlobGas_le_add next (blobSchedule next hn)
      (parentExcessBlobGas block.header) (parentBlobGasUsed block.header)
      (block.header.baseFeePerGas hLondon)
    have he : parentExcessBlobGas block.header = (block.header.excessBlobGas hd).toNat :=
      dite_eq_left hd
    have hu : parentBlobGasUsed block.header = (block.header.blobGasUsed hd).toNat :=
      dite_eq_left hd
    rw [he, hu] at hc
    have hmono := overflowExcess_mono hd hn le
    have hown := (getBaseFeePerBlobGas_blobSchedule_lt_iff hd _).mp (fee hd)
    show calcExcessBlobGas next (blobSchedule next hn) (parentExcessBlobGas block.header)
      (parentBlobGasUsed block.header) (block.header.baseFeePerGas hLondon) < _
    rw [he, hu]
    rcases Nat.eq_zero_or_pos (block.header.blobGasUsed hd).toNat with hz | hpos
    · rw [hz] at hc ⊢
      omega
    · -- A block that uses blob gas paid for it, so its excess is a full block below the threshold.
      have hp := stateTransition_gasPerBlob_mul_blobBaseFee_lt hd ht hpos
      rw [chainBlobSchedule_of_none own] at hp
      have hm := add_lt_overflowExcess_of_paid hd hp
      have hused := blobGasUsed_le_of_stateTransition hd ht
      rw [chainBlobSchedule_of_none own] at hused
      have hmax := Nat.mul_le_mul_left GAS_PER_BLOB (blobSchedule_max_le hd)
      omega
  · rw [expectedExcessBlobGas_of_before hLondon hn block.header _ hd]
    have hmono := overflowExcess_mono (fork := .dencun) (Nat.le_refl _) hn hn
    have h0 : blobBaseFeeOverflowExcess .dencun (Nat.le_refl _) = 592398316 := rfl
    omega

/-- From Dencun, every block of a run that passes its transition has a blob base fee below `2^256`.

The first block must have one, and a genesis can set any excess, so that stays a premise.

A run whose first block is before Dencun meets it, as only a block from Dencun has the fee. -/
theorem ChainRun.blobBaseFee_lt_two_pow_256 {chain : BlockChain}
    -- A run of blocks on the chain, each of which passes its transition.
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    -- No block of the run has a blob schedule that the chain sets itself.
    (own : ∀ (i : Nat) (fork : Fork) (block : Block fork Transaction),
      blocks[i]? = some ⟨fork, block⟩ →
      chain.config.blobScheduleAt block.header.number block.header.timestamp.toNat = none)
    -- The first block has a blob base fee below `2^256`, when it is from Dencun.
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
    have own0 := own 0 f0 b0 rfl
    have fee0 := first f0 b0 rfl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      exact fee0 h
    | succ j =>
      simp only [List.getElem?_cons_succ] at hAt
      refine ih (fun k f b hk => own (k + 1) f b hk) (fun f1 b1 h1 hd => ?_) hAt
      -- The second block reads the excess that the first passes on.
      cases tail with
      | nil => simp at h1
      | @cons _ f2 b2 post2 rest2 seal2 step1 tail2 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at h1
        obtain ⟨hf, hb⟩ := h1
        subst hf
        have hb' := eq_of_heq hb
        subst hb'
        have own1 := own 1 f2 b2 rfl
        obtain ⟨run1, -⟩ := stateTransition_steps step1
        obtain ⟨parent, hp, hFork, hc⟩ := checkBlock_checkHeaderWithoutSeal run1.checksOk
        rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hp
        subst hp
        have hParis : .paris ≤ f2 := Nat.le_trans (by decide) hd
        have hLondon := (checkHeaderWithoutSeal_eq_ok_iff.mp hc).1 hParis
        rw [excessBlobGas_of_checkHeaderWithoutSeal hLondon hd hc,
          getBaseFeePerBlobGas_blobSchedule_lt_iff]
        have hs := stateTransition_expectedBlobBaseFee_lt transition own0 fee0 hLondon hd hFork
        rw [getBaseFeePerBlobGas_blobSchedule_lt_iff] at hs
        rw [show (chain.addBlock b0 post).config = chain.config from rfl,
          chainBlobSchedule_of_none own1]
        exact hs

end EthLib.Execution.Blocks
