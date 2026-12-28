-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
public import EthLib.Execution.Proofs.Blocks.Supply

/-!
# Proofs: the blob fees burned along a run of blocks bound its excess blob gas

Along blocks from Dencun that pass their transitions, the supply pays for every blob fee.

Those fees bound the excess blob gas of a block, whatever the number of blocks before it.

With `F` the update fraction of the block, its excess is at most `45.02 * F` plus the fees over
100 ETH.

So an excess of `46 * F` needs about `98 * F` ETH of past blob fees, over 300M ETH on mainnet.

Below that budget the blob base fee stays below `e^46` wei, about 95 ETH per unit of blob gas.

The fee is `fake_exponential` of [EIP-4844][e4844] §Gas accounting, the excess follows
[EIP-7918][e7918], and the blob schedules [EIP-7892][e7892].

[e4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[e7918]: https://eips.ethereum.org/EIPS/eip-7918#functions
[e7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution
open EthLib.Execution.Fees.BlobBaseFee

/-! ## The blob schedules of successive blocks -/

/-- The blob schedule `next` of a block can follow `prev`, the schedule of its parent.

The fraction and the max do not fall, and the max is at most twice the target.

One block then adds at most half its blob gas, and at most an eighth of the fraction. -/
def BlobScheduleStep (prev next : BlobSchedule) : Prop :=
  prev.baseFeeUpdateFraction ≤ next.baseFeeUpdateFraction ∧ prev.max.toNat ≤ next.max.toNat ∧
    next.max.toNat ≤ 2 * next.target.toNat ∧
    8 * GAS_PER_BLOB * (next.max.toNat - next.target.toNat) ≤ next.baseFeeUpdateFraction

/-- The blob schedules of the forks, which mainnet, Hoodi and Sepolia use, can follow each other.

This holds from any fork to the same or a later one. -/
theorem blobScheduleStep_blobSchedule {prev next : Fork} (hPrev : .dencun ≤ prev)
    (hNext : .dencun ≤ next) (le : prev ≤ next) :
    BlobScheduleStep (blobSchedule prev hPrev) (blobSchedule next hNext) := by
  unfold BlobScheduleStep blobSchedule
  repeat' split
  all_goals first | decide | exact absurd (Nat.le_trans ‹_› le) ‹_›

/-! ## A lower bound on the blob base fee -/

/-- Term `n` of the series of `e^(p / 8)`, rounded down at every step. -/
private def fakeExponentialLowerTerm (p : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => fakeExponentialLowerTerm p n * p / (8 * (n + 1))

/-- The sum of the first `n` rounded terms, before the scaling by the update fraction. -/
private def fakeExponentialLowerSum (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => fakeExponentialLowerSum p n + fakeExponentialLowerTerm p n

/-- Rounding before the scaling by `F` gives a lower bound, even though the fee rounds too. -/
private theorem fakeExponentialLowerTerm_mul_le_accum {F e p : Nat} (pos : 0 < F)
    (ratio : p * F ≤ 8 * e) (n : Nat) : fakeExponentialLowerTerm p n * F ≤ accum 1 e F n := by
  induction n with
  | zero => simp [fakeExponentialLowerTerm, accum]
  | succ n ih =>
    rw [accum, Nat.le_div_iff_mul_le (Nat.mul_pos pos (Nat.succ_pos _))]
    have ht : fakeExponentialLowerTerm p (n + 1) * (8 * (n + 1)) ≤
        fakeExponentialLowerTerm p n * p :=
      Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_right (c := 8) _ (by decide)
    calc
      _ = fakeExponentialLowerTerm p (n + 1) * (8 * (n + 1)) * F * F := by
        rw [Nat.succ_eq_add_one]
        ac_rfl
      _ ≤ fakeExponentialLowerTerm p n * p * F * F :=
        Nat.mul_le_mul_right F (Nat.mul_le_mul_right F ht)
      _ = fakeExponentialLowerTerm p n * F * (p * F) := by ac_rfl
      _ ≤ accum 1 e F n * (8 * e) := Nat.mul_le_mul ih ratio
      _ = _ := by ac_rfl

/-- The sums of the rounded terms bound the scaled partial sums from below. -/
private theorem fakeExponentialLowerSum_mul_le_partialSum {F e p : Nat} (pos : 0 < F)
    (ratio : p * F ≤ 8 * e) (n : Nat) :
    fakeExponentialLowerSum p n * F ≤ partialSum 1 e F n := by
  induction n with
  | zero => simp [fakeExponentialLowerSum, partialSum]
  | succ n ih =>
    rw [fakeExponentialLowerSum, partialSum, Nat.add_mul]
    exact Nat.add_le_add ih (fakeExponentialLowerTerm_mul_le_accum pos ratio n)

/-- From an excess of `p / 8` times the fraction, the blob base fee is at least each lower sum. -/
private theorem le_getBaseFeePerBlobGas_of_lowerSum (s : BlobSchedule) (e : Nat) {p cost n : Nat}
    (cert : cost ≤ fakeExponentialLowerSum p n) (ratio : p * s.baseFeeUpdateFraction ≤ 8 * e) :
    cost ≤ getBaseFeePerBlobGas s e := by
  let F := s.baseFeeUpdateFraction
  have pos : 0 < F := s.baseFeeUpdateFraction_pos
  have h : fakeExponentialFuel 1 e F ≤ max n (fakeExponentialFuel 1 e F) + 1 :=
    Nat.le_succ_of_le (Nat.le_max_right _ _)
  unfold getBaseFeePerBlobGas MIN_BASE_FEE_PER_BLOB_GAS
  rw [fakeExponential_eq_partialSum (accum_eq_zero_of_fuel_le h), Nat.le_div_iff_mul_le pos]
  refine Nat.le_trans (Nat.mul_le_mul_right F cert) ?_
  exact Nat.le_trans (fakeExponentialLowerSum_mul_le_partialSum pos ratio n)
    (partialSum_le_of_le (Nat.le_max_left _ _))

/-- From `355 / 8` times the fraction, the fee is at least 18 ETH per unit of blob gas. -/
private theorem le_fakeExponentialLowerSum_355 :
    18 * 10 ^ 18 ≤ fakeExponentialLowerSum 355 64 := by decide

/-- From `359 / 8` times the fraction, the fee is at least 30 ETH per unit of blob gas. -/
private theorem le_fakeExponentialLowerSum_359 :
    30 * 10 ^ 18 ≤ fakeExponentialLowerSum 359 64 := by decide

/-- From `363 / 8` times the fraction, the fee is at least 50 ETH per unit of blob gas. -/
private theorem le_fakeExponentialLowerSum_363 :
    50 * 10 ^ 18 ≤ fakeExponentialLowerSum 363 64 := by decide

/-! ## A potential that the blob fees pay for -/

/-- Three bands of weight 18, 12 and 20 ETH, from an excess of `44.5`, `45` and `45.5` times `F`.

Each band counts twice the excess above its threshold, so the potential is 0 up to `44.5 * F`.

Above `45.5 * F` it is `100 * e - 4502 * F`. -/
private def blobPotential (e F : Nat) : Nat :=
  18 * (2 * e - 89 * F) + 12 * (2 * e - 90 * F) + 20 * (2 * e - 91 * F)

/-- One band rises by at most its weight times the blob gas used of the parent. -/
private theorem band_step {e F x H u : Nat} (grows : F ≤ H) (half : 2 * x ≤ 2 * e + u)
    (r t : Nat) :
    t * (2 * x - r * H) ≤ t * (2 * e - r * F) + u * (if r * H < 2 * x then t else 0) := by
  split
  · rw [Nat.mul_comm u t, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left r grows
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]
    exact Nat.zero_le _

/-- The sum of the weights of the bands that the child reaches. -/
private def bandWeight (x H : Nat) : Nat :=
  (if 89 * H < 2 * x then 18 else 0) + (if 90 * H < 2 * x then 12 else 0) +
    (if 91 * H < 2 * x then 20 else 0)

/-- The weight of the bands that the child reaches, in ETH, is at most the fee of the parent. -/
private theorem bandWeight_mul_le_getBaseFeePerBlobGas (s : BlobSchedule) (e x H : Nat)
    (grows : s.baseFeeUpdateFraction ≤ H) (rise : 8 * x ≤ 8 * e + H) :
    bandWeight x H * 10 ^ 18 ≤ getBaseFeePerBlobGas s e := by
  unfold bandWeight
  by_cases top : 91 * H < 2 * x
  · rw [ite_eq_left top, ite_eq_left (show 90 * H < 2 * x by omega),
      ite_eq_left (show 89 * H < 2 * x by omega)]
    exact le_getBaseFeePerBlobGas_of_lowerSum s e le_fakeExponentialLowerSum_363 (by omega)
  rw [ite_eq_right top]
  by_cases mid : 90 * H < 2 * x
  · rw [ite_eq_left mid, ite_eq_left (show 89 * H < 2 * x by omega)]
    exact le_getBaseFeePerBlobGas_of_lowerSum s e le_fakeExponentialLowerSum_359 (by omega)
  rw [ite_eq_right mid]
  split
  · exact le_getBaseFeePerBlobGas_of_lowerSum s e le_fakeExponentialLowerSum_355 (by omega)
  · exact Nat.zero_le _

/-- The blob fees of one block pay for the rise of the potential to its child. -/
private theorem blobPotential_step (s : BlobSchedule) (e u x H : Nat)
    (grows : s.baseFeeUpdateFraction ≤ H) (half : 2 * x ≤ 2 * e + u)
    (rise : 8 * x ≤ 8 * e + H) :
    blobPotential x H * 10 ^ 18 ≤ blobPotential e s.baseFeeUpdateFraction * 10 ^ 18 +
      u * getBaseFeePerBlobGas s e := by
  have h := band_step grows half
  have hp : blobPotential x H ≤ blobPotential e s.baseFeeUpdateFraction + u * bandWeight x H := by
    unfold blobPotential bandWeight
    rw [Nat.mul_add u, Nat.mul_add u]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (h 89 18) (h 90 12)) (h 91 20)) ?_
    exact Nat.le_of_eq (by ac_rfl)
  have hmul := Nat.mul_le_mul_right (10 ^ 18) hp
  rw [Nat.add_mul, Nat.mul_assoc u] at hmul
  exact Nat.le_trans hmul (Nat.add_le_add_left
    (Nat.mul_le_mul_left u (bandWeight_mul_le_getBaseFeePerBlobGas s e x H grows rise)) _)

/-- If each step pays for the rise of the potential, the payments up to `k` cover it at `k`. -/
private theorem blobPotential_le_sum {F e w : Nat → Nat} {k : Nat}
    -- The potential starts at 0.
    (start : 2 * e 0 ≤ 89 * F 0)
    -- Each step pays for the rise of the potential.
    (step : ∀ i < k, blobPotential (e (i + 1)) (F (i + 1)) * 10 ^ 18 ≤
      blobPotential (e i) (F i) * 10 ^ 18 + w i) :
    blobPotential (e k) (F k) * 10 ^ 18 ≤ ((List.range k).map w).sum := by
  induction k with
  | zero =>
    simp [blobPotential]
    omega
  | succ i ih =>
    have hP := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    exact Nat.le_trans (step i (Nat.lt_succ_self i)) (Nat.add_le_add_right hP _)

/-! ## One step of the excess -/

/-- When the reserve binds, at most half the blob gas used adds to the excess. -/
private theorem reserve_le_half (u M T : Nat) (pos : 0 < M) (ratio : M ≤ 2 * T) :
    2 * (u * (M - T) / M) ≤ u := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  calc
    _ ≤ 2 * (u * (M - T)) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
    _ = u * (2 * (M - T)) := by ac_rfl
    _ ≤ u * M := Nat.mul_le_mul_left u (by omega)

/-- One step adds at most half the blob gas used, and at most an eighth of the fraction. -/
private theorem calcExcessBlobGas_rise_le {f : Fork} {s : BlobSchedule} {e u x base : Nat}
    (eqn : x = calcExcessBlobGas f s e u base)
    (cap : u ≤ GAS_PER_BLOB * s.max.toNat) (ratio : s.max.toNat ≤ 2 * s.target.toNat)
    (small : 8 * GAS_PER_BLOB * (s.max.toNat - s.target.toNat) ≤ s.baseFeeUpdateFraction) :
    2 * x ≤ 2 * e + u ∧ 8 * x ≤ 8 * e + s.baseFeeUpdateFraction := by
  subst x
  constructor
  · have h := Nat.mul_le_mul_left GAS_PER_BLOB ratio
    rw [Nat.mul_left_comm GAS_PER_BLOB 2] at h
    have hq := reserve_le_half u _ _ (UInt64.lt_iff_toNat_lt.mp s.max_pos) ratio
    unfold calcExcessBlobGas
    dsimp only
    split
    · omega
    · split <;> omega
  · have h := calcExcessBlobGas_le (fork := f) (blobSchedule := s) e base cap
    rw [Nat.mul_assoc] at small
    omega

/-! ## Along a run of blocks -/

/-- Along blocks from Dencun, the supply pays for the blob fees, beside the ether they create. -/
theorem supply_add_blobBurn_le_of_run {forks : Nat → Fork}
    -- Every block is from Dencun.
    (dencun : ∀ i, .dencun ≤ forks i)
    -- The blocks, the chain before each block, the state after it, and the seal flags.
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Before block `k`, each block runs on the chain after the block before it.
    (next : ∀ i < k, chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- Before block `k`, each block passes its transition on its chain, with that state after it.
    (applied : ∀ i < k, stateTransition (chains i) (blocks i) (seals i) = .ok (posts i)) :
    -- Each block reads the blob schedule that the chain gives its number and time.
    let s := fun i => chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
      (blocks i).header.timestamp.toNat (dencun i)
    -- The blob fees of the blocks before `k`, at their own blob base fees.
    let burn := ((List.range k).map fun i =>
      ((blocks i).header.blobGasUsed (dencun i)).toNat *
        getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat).sum
    -- The ether that the blocks before `k` create.
    let created := ((List.range k).map fun i => createdWei (blocks i)).sum
    -- The supply at `k` plus those fees is at most the first supply plus the created ether.
    (chains k).state.supply + burn ≤ (chains 0).state.supply + created := by
  intro s
  induction k with
  | zero => simp
  | succ i ih =>
    have hS := ih (fun j hj => next j (Nat.lt_succ_of_lt hj))
      (fun j hj => applied j (Nat.lt_succ_of_lt hj))
    have hL : (chains (i + 1)).state.supply + ((blocks i).header.blobGasUsed (dencun i)).toNat *
          getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat ≤
        (chains i).state.supply + createdWei (blocks i) := by
      rw [next i (Nat.lt_succ_self i)]
      exact stateTransition_supply_add_blobFee_le (dencun i) (applied i (Nat.lt_succ_self i))
    dsimp only at hS ⊢
    simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    omega

/-- Along blocks from Dencun, the excess of block `k` is at most `45.02 * F` plus fees / 100 ETH.

`F` is the update fraction of block `k`, and the fees are the blob fees of the blocks before it. -/
theorem excessBlobGas_le_of_blobBurn {forks : Nat → Fork}
    -- Every block is from Dencun.
    (dencun : ∀ i, .dencun ≤ forks i)
    -- The blocks, the chain before each block, the state after it, and the seal flags.
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Before block `k`, each block runs on the chain after the block before it.
    (next : ∀ i < k, chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- Up to block `k`, each block passes its transition on its chain, with that state after it.
    (applied : ∀ i ≤ k, stateTransition (chains i) (blocks i) (seals i) = .ok (posts i))
    -- The excess of the first block is at most `44.5` times its update fraction.
    (start : 2 * ((blocks 0).header.excessBlobGas (dencun 0)).toNat ≤
      89 * (chainBlobSchedule (chains 0).config (forks 0) (blocks 0).header.number
        (blocks 0).header.timestamp.toNat (dencun 0)).baseFeeUpdateFraction)
    -- Up to block `k`, the blob schedule of each block can follow that of its parent.
    (step : ∀ i < k, BlobScheduleStep
      (chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
        (blocks i).header.timestamp.toNat (dencun i))
      (chainBlobSchedule (chains (i + 1)).config (forks (i + 1)) (blocks (i + 1)).header.number
        (blocks (i + 1)).header.timestamp.toNat (dencun (i + 1)))) :
    -- Each block reads the blob schedule that the chain gives its number and time.
    let s := fun i => chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
      (blocks i).header.timestamp.toNat (dencun i)
    -- The blob fees of the blocks before `k`, at their own blob base fees.
    let burn := ((List.range k).map fun i =>
      ((blocks i).header.blobGasUsed (dencun i)).toNat *
        getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat).sum
    -- The excess of block `k`, times 100, is at most `4502 * F` plus those fees in ETH.
    100 * ((blocks k).header.excessBlobGas (dencun k)).toNat ≤
      4502 * (s k).baseFeeUpdateFraction + burn / 10 ^ 18 := by
  intro s burn
  have hP : blobPotential ((blocks k).header.excessBlobGas (dencun k)).toNat
      (s k).baseFeeUpdateFraction * 10 ^ 18 ≤ burn := by
    refine blobPotential_le_sum (F := fun i => (s i).baseFeeUpdateFraction)
      (e := fun i => ((blocks i).header.excessBlobGas (dencun i)).toNat) start fun i hi => ?_
    obtain ⟨hF, hM, hT, hG⟩ := step i hi
    have parent := applied i (Nat.le_of_lt hi)
    have child := applied (i + 1) hi
    rw [next i hi] at child
    -- The child computes its excess from the parent, under its own blob schedule.
    obtain ⟨hFork, hc⟩ := checkHeaderWithoutSeal_of_addBlock child
    have he := excessBlobGas_of_checkHeaderWithoutSeal (Nat.le_trans (by decide) (dencun i))
      (dencun (i + 1)) hc
    simp only [expectedExcessBlobGas, parentExcessBlobGas, parentBlobGasUsed,
      dite_eq_left (dencun i)] at he
    have hu : ((blocks i).header.blobGasUsed (dencun i)).toNat ≤
        GAS_PER_BLOB * (s (i + 1)).max.toNat :=
      Nat.le_trans (blobGasUsed_le_of_stateTransition (dencun i) parent)
        (Nat.mul_le_mul_left _ hM)
    have hx : ((blocks (i + 1)).header.excessBlobGas (dencun (i + 1))).toNat =
        calcExcessBlobGas (forks (i + 1)) (s (i + 1))
          ((blocks i).header.excessBlobGas (dencun i)).toNat
          ((blocks i).header.blobGasUsed (dencun i)).toNat
          ((blocks i).header.baseFeePerGas (Nat.le_trans (by decide) (dencun i))) := by
      unfold s
      rw [next i hi]
      exact he
    obtain ⟨half, rise⟩ := calcExcessBlobGas_rise_le hx hu hT hG
    exact blobPotential_step (s i) _ _ _ _ hF half rise
  have hW : blobPotential ((blocks k).header.excessBlobGas (dencun k)).toNat
      (s k).baseFeeUpdateFraction ≤ burn / 10 ^ 18 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr hP
  unfold blobPotential at hW
  omega

/-- Along blocks from Dencun, a supply budget keeps the excess of block `k` below `46 * F`.

`F` is the update fraction of block `k`; at that excess the blob base fee is about 95 ETH. -/
theorem excessBlobGas_lt_of_supply_budget {forks : Nat → Fork}
    -- Every block is from Dencun.
    (dencun : ∀ i, .dencun ≤ forks i)
    -- The blocks, the chain before each block, the state after it, and the seal flags.
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Before block `k`, each block runs on the chain after the block before it.
    (next : ∀ i < k, chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- Up to block `k`, each block passes its transition on its chain, with that state after it.
    (applied : ∀ i ≤ k, stateTransition (chains i) (blocks i) (seals i) = .ok (posts i))
    -- The excess of the first block is at most `44.5` times its update fraction.
    (start : 2 * ((blocks 0).header.excessBlobGas (dencun 0)).toNat ≤
      89 * (chainBlobSchedule (chains 0).config (forks 0) (blocks 0).header.number
        (blocks 0).header.timestamp.toNat (dencun 0)).baseFeeUpdateFraction)
    -- Up to block `k`, the blob schedule of each block can follow that of its parent.
    (step : ∀ i < k, BlobScheduleStep
      (chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
        (blocks i).header.timestamp.toNat (dencun i))
      (chainBlobSchedule (chains (i + 1)).config (forks (i + 1)) (blocks (i + 1)).header.number
        (blocks (i + 1)).header.timestamp.toNat (dencun (i + 1))))
    -- The first supply plus the created ether is below the supply at `k` plus `98 * F` ETH.
    --
    -- The consensus layer sets the withdrawals, so this is an assumption, met by any real supply.
    (budget : (chains 0).state.supply + ((List.range k).map fun i => createdWei (blocks i)).sum <
      (chains k).state.supply +
        98 * 10 ^ 18 * (chainBlobSchedule (chains k).config (forks k) (blocks k).header.number
          (blocks k).header.timestamp.toNat (dencun k)).baseFeeUpdateFraction) :
    -- The excess of block `k` is below `46` times its update fraction.
    ((blocks k).header.excessBlobGas (dencun k)).toNat <
      46 * (chainBlobSchedule (chains k).config (forks k) (blocks k).header.number
        (blocks k).header.timestamp.toNat (dencun k)).baseFeeUpdateFraction := by
  have hS := supply_add_blobBurn_le_of_run dencun next fun i hi => applied i (Nat.le_of_lt hi)
  have hE := excessBlobGas_le_of_blobBurn dencun next applied start step
  dsimp only at hS hE
  omega

end EthLib.Execution.Blocks
