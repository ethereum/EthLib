-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Blocks.ExcessBlobGas
public import EthLib.Execution.Proofs.Blocks.Supply

/-!
# Proofs: cumulative blob fee burn bounds excess blob gas across schedule changes

Along executed blocks from Dencun, burned blob fees bound excess blob gas without block count.

When the opening supply and created ether stay within the burn budget, excess stays below `46 * F`.

See [EIP-4844][e4844] and [EIP-7918][e7918].

[e4844]: https://eips.ethereum.org/EIPS/eip-4844
[e7918]: https://eips.ethereum.org/EIPS/eip-7918
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution
open EthLib.Execution.Fees.BlobBaseFee

/-- One term of the fee series at the ratio `p / 8`, rounded down at every step. -/
private def blobBurnTerm (p : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => blobBurnTerm p n * p / (8 * (n + 1))

/-- The sum of the first `n` terms, before scaling by the update fraction. -/
private def blobBurnLowerSum (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => blobBurnLowerSum p n + blobBurnTerm p n

/-- Rounding before scaling by `F` gives a lower bound even when the fee loop also rounds. -/
private theorem blobBurnTerm_mul_le_accum {F e p : Nat} (pos : 0 < F) (ratio : p * F ≤ 8 * e)
    (n : Nat) : blobBurnTerm p n * F ≤ accum 1 e F n := by
  induction n with
  | zero => simp [blobBurnTerm, accum]
  | succ n ih =>
    rw [accum, Nat.le_div_iff_mul_le (Nat.mul_pos pos (Nat.succ_pos _))]
    have ht : blobBurnTerm p (n + 1) * (8 * (n + 1)) ≤ blobBurnTerm p n * p :=
      Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_right (c := 8) _ (by decide)
    calc
      _ = blobBurnTerm p (n + 1) * (8 * (n + 1)) * F * F := by
        rw [Nat.succ_eq_add_one]
        ac_rfl
      _ ≤ blobBurnTerm p n * p * F * F := Nat.mul_le_mul_right F (Nat.mul_le_mul_right F ht)
      _ = blobBurnTerm p n * F * (p * F) := by ac_rfl
      _ ≤ accum 1 e F n * (8 * e) := Nat.mul_le_mul ih ratio
      _ = _ := by ac_rfl

/-- Partial sums of rounded terms bound the scaled `partialSum` from below. -/
private theorem blobBurnLowerSum_mul_le_partialSum {F e p : Nat} (pos : 0 < F)
    (ratio : p * F ≤ 8 * e) (n : Nat) :
    blobBurnLowerSum p n * F ≤ partialSum 1 e F n := by
  induction n with
  | zero => simp [blobBurnLowerSum, partialSum]
  | succ n ih =>
    rw [blobBurnLowerSum, partialSum, Nat.add_mul]
    exact Nat.add_le_add ih (blobBurnTerm_mul_le_accum pos ratio n)

/-- A certified lower sum bounds the blob base fee at `e`. -/
private theorem le_blobPrice (s : BlobSchedule) (e : Nat) {p cost n : Nat}
    (cert : cost ≤ blobBurnLowerSum p n) (ratio : p * s.baseFeeUpdateFraction ≤ 8 * e) :
    cost ≤ getBaseFeePerBlobGas s e := by
  let F := s.baseFeeUpdateFraction
  have pos : 0 < F := s.baseFeeUpdateFraction_pos
  have h : fakeExponentialFuel 1 e F ≤ max n (fakeExponentialFuel 1 e F) + 1 :=
    Nat.le_succ_of_le (Nat.le_max_right _ _)
  unfold getBaseFeePerBlobGas MIN_BASE_FEE_PER_BLOB_GAS
  rw [fakeExponential_eq_partialSum (accum_eq_zero_of_fuel_le h), Nat.le_div_iff_mul_le pos]
  refine Nat.le_trans (Nat.mul_le_mul_right F cert) ?_
  exact Nat.le_trans (blobBurnLowerSum_mul_le_partialSum pos ratio n)
    (partialSum_le_of_le (Nat.le_max_left _ _))

/-- At ratio `355 / 8`, 64 terms exceed `18` ETH. -/
private theorem le_blobBurnLowerSum_355 : 18 * 10 ^ 18 ≤ blobBurnLowerSum 355 64 := by decide

/-- At ratio `359 / 8`, 64 terms exceed `30` ETH. -/
private theorem le_blobBurnLowerSum_359 : 30 * 10 ^ 18 ≤ blobBurnLowerSum 359 64 := by decide

/-- At ratio `363 / 8`, 64 terms exceed `50` ETH. -/
private theorem le_blobBurnLowerSum_363 : 50 * 10 ^ 18 ≤ blobBurnLowerSum 363 64 := by decide

/-- Each band charges only the part of twice the excess above its own threshold. -/
private def blobPotential (e F : Nat) : Nat :=
  18 * (2 * e - 89 * F) + 12 * (2 * e - 90 * F) + 20 * (2 * e - 91 * F)

/-- One band rises by at most its weight times the parent blob gas used. -/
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

/-- The sum of the weights of the bands that are positive in the child. -/
private def bandWeight (x H : Nat) : Nat :=
  (if 89 * H < 2 * x then 18 else 0) + (if 90 * H < 2 * x then 12 else 0) +
    (if 91 * H < 2 * x then 20 else 0)

/-- The active band weight in ETH is at most the parent blob base fee. -/
private theorem bandWeight_le_price (s : BlobSchedule) (e x H : Nat)
    (grows : s.baseFeeUpdateFraction ≤ H) (rise : 8 * x ≤ 8 * e + H) :
    bandWeight x H * 10 ^ 18 ≤ getBaseFeePerBlobGas s e := by
  unfold bandWeight
  by_cases top : 91 * H < 2 * x
  · rw [ite_eq_left top, ite_eq_left (show 90 * H < 2 * x by omega),
      ite_eq_left (show 89 * H < 2 * x by omega)]
    exact le_blobPrice s e le_blobBurnLowerSum_363 (by omega)
  rw [ite_eq_right top]
  by_cases mid : 90 * H < 2 * x
  · rw [ite_eq_left mid, ite_eq_left (show 89 * H < 2 * x by omega)]
    exact le_blobPrice s e le_blobBurnLowerSum_359 (by omega)
  rw [ite_eq_right mid]
  split
  · exact le_blobPrice s e le_blobBurnLowerSum_355 (by omega)
  · exact Nat.zero_le _

/-- One block step pays for any rise in `blobPotential` from its burned blob fees. -/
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
  exact Nat.le_trans hmul
    (Nat.add_le_add_left (Nat.mul_le_mul_left u (bandWeight_le_price s e x H grows rise)) _)

/-- Inductively track cumulative supply and potential along a prefix of blocks. -/
private theorem prefix_bounds {S F e w a : Nat → Nat} {k j : Nat}
    -- The initial potential is zero.
    (start : 2 * e 0 ≤ 89 * F 0)
    -- Each step pays for both the supply drop and any potential rise.
    (step : ∀ i, i < k → S (i + 1) + w i ≤ S i + a i ∧
      blobPotential (e (i + 1)) (F (i + 1)) * 10 ^ 18 ≤
        blobPotential (e i) (F i) * 10 ^ 18 + w i)
    -- Stop at block `j` within the prefix.
    (hj : j ≤ k) :
    -- Cumulative supply plus burns fits the opening supply plus created wei.
    S j + ((List.range j).map w).sum ≤ S 0 + ((List.range j).map a).sum ∧
      -- Cumulative burns cover the potential at block `j`.
      blobPotential (e j) (F j) * 10 ^ 18 ≤ ((List.range j).map w).sum := by
  induction j with
  | zero =>
    simp [blobPotential]
    omega
  | succ i ih =>
    obtain ⟨hS, hP⟩ := ih (Nat.le_of_lt hj)
    obtain ⟨hL, hC⟩ := step i hj
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    exact ⟨by omega, Nat.le_trans hC (Nat.add_le_add_right hP _)⟩

/-- One executed block burns at least its blob fee against the change in supply. -/
private theorem supply_add_blobBurn_le {f : Fork} (d : .dencun ≤ f)
    {b : Block f Transactions.Transaction} {c : BlockChain} {p : State.State} {z : Bool}
    (h : stateTransition c b z = .ok p) :
    p.supply + (b.header.blobGasUsed d).toNat * getBaseFeePerBlobGas
      (chainBlobSchedule c.config f b.header.number b.header.timestamp.toNat d)
      (b.header.excessBlobGas d).toNat ≤ c.state.supply + createdWei b := by
  obtain ⟨hashes, output, hHashes, hOutput, hle⟩ := stateTransition_supply_le h
  obtain ⟨tr, _⟩ := stateTransition_steps h
  obtain ⟨hashes', hHashes', hOutput', _⟩ := runBody_eq_ok.mp tr.bodyOk
  cases Except.ok.inj (hHashes'.symm.trans hHashes)
  have checks := tr.outputChecksOk
  rw [Except.ok.inj (hOutput'.symm.trans hOutput)] at checks
  apply Nat.le_trans _ hle
  apply Nat.add_le_add_left
  unfold burnedWei
  rw [blobGasUsed_of_outputChecks d checks, Transactions.blobGasPriceOf, dite_eq_left d]
  exact Nat.le_add_left _ _

/-- A child block after `addBlock` computes its excess blob gas from the parent header. -/
private theorem excess_of_addBlock {f g : Fork}
    -- Both parent and child forks have blob gas fields.
    (d : .dencun ≤ f) (q : .dencun ≤ g)
    {b : Block f Transactions.Transaction} {a : Block g Transactions.Transaction}
    {c : BlockChain} {p y : State.State} {z : Bool}
    -- The child passes its transition on the chain after the parent.
    (h : stateTransition (c.addBlock b p) a z = .ok y) :
    -- The child's excess blob gas matches `calcExcessBlobGas` under its own schedule.
    (a.header.excessBlobGas q).toNat = calcExcessBlobGas g
      (chainBlobSchedule c.config g a.header.number a.header.timestamp.toNat q)
      (b.header.excessBlobGas d).toNat (b.header.blobGasUsed d).toNat
      (b.header.baseFeePerGas (Nat.le_trans (by decide) d)) := by
  obtain ⟨tr, _⟩ := stateTransition_steps h
  obtain ⟨parent, hp, _, hc⟩ := checkBlock_checkHeaderWithoutSeal tr.checksOk
  rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hp
  subst hp
  have he := excessBlobGas_of_checkHeaderWithoutSeal (Nat.le_trans (by decide) d) q hc
  simp only [expectedExcessBlobGas, parentExcessBlobGas, parentBlobGasUsed, dite_eq_left d] at he
  exact he

/-- When the reserve binds, at most half the blob gas used can add to the excess. -/
private theorem reserve_le_half (u M T : Nat) (pos : 0 < M) (ratio : M ≤ 2 * T) :
    2 * (u * (M - T) / M) ≤ u := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  calc
    _ ≤ 2 * (u * (M - T)) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
    _ = u * (2 * (M - T)) := by ac_rfl
    _ ≤ u * M := Nat.mul_le_mul_left u (by omega)

/-- Each excess-blob-gas step obeys both the half-usage and eighth-fraction bounds. -/
private theorem excess_step {f : Fork} {s : BlobSchedule} {e u x base : Nat}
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

/-- Combined supply and potential bounds along a run of executed blocks. -/
private theorem run_potential_bounds {forks : Nat → Fork}
    -- Every block is from Dencun or later.
    (dencun : ∀ i, .dencun ≤ forks i)
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Each block extends the chain with its post-state.
    (link : ∀ i, i < k → chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- The transitions succeed through block `k`.
    (run : ∀ i, i ≤ k → stateTransition (chains i) (blocks i) (seals i) = .ok (posts i))
    -- The first block starts at or below the first potential band.
    (start : 2 * ((blocks 0).header.excessBlobGas (dencun 0)).toNat ≤
      89 * (chainBlobSchedule (chains 0).config (forks 0) (blocks 0).header.number
        (blocks 0).header.timestamp.toNat (dencun 0)).baseFeeUpdateFraction)
    -- Successive schedules do not shrink the fraction or max, and bound each single-block rise.
    (shape : ∀ i, i < k →
      let s0 := chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
        (blocks i).header.timestamp.toNat (dencun i)
      let s1 := chainBlobSchedule (chains (i + 1)).config (forks (i + 1))
        (blocks (i + 1)).header.number (blocks (i + 1)).header.timestamp.toNat (dencun (i + 1))
      s0.baseFeeUpdateFraction ≤ s1.baseFeeUpdateFraction ∧
      s0.max.toNat ≤ s1.max.toNat ∧
      s1.max.toNat ≤ 2 * s1.target.toNat ∧
      8 * GAS_PER_BLOB * (s1.max.toNat - s1.target.toNat) ≤ s1.baseFeeUpdateFraction)
    -- Stop at block `j` within the run.
    {j : Nat} (hj : j ≤ k) :
    -- Read each schedule at the number and time of the block that uses it.
    let s := fun i => chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
      (blocks i).header.timestamp.toNat (dencun i)
    -- Sum blob fees burned and ether created over blocks strictly before `j`.
    let burn := ((List.range j).map fun i =>
      ((blocks i).header.blobGasUsed (dencun i)).toNat *
        getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat).sum
    let created := ((List.range j).map fun i => createdWei (blocks i)).sum
    -- Cumulative supply plus burns fits opening supply plus creation.
    (chains j).state.supply + burn ≤ (chains 0).state.supply + created ∧
      -- Cumulative burns cover the potential at block `j`.
      blobPotential ((blocks j).header.excessBlobGas (dencun j)).toNat
        (s j).baseFeeUpdateFraction * 10 ^ 18 ≤ burn := by
  intro s burn created
  refine prefix_bounds
    (S := fun i => (chains i).state.supply)
    (e := fun i => ((blocks i).header.excessBlobGas (dencun i)).toNat)
    (F := fun i => (s i).baseFeeUpdateFraction)
    (w := fun i => ((blocks i).header.blobGasUsed (dencun i)).toNat *
      getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat)
    (a := fun i => createdWei (blocks i))
    start ?_ hj
  intro i hi
  have parent := run i (Nat.le_of_lt hi)
  have child := run (i + 1) hi
  rw [link i hi] at child
  obtain ⟨hF, hM, hT, hG⟩ := shape i hi
  constructor
  · rw [link i hi]
    exact supply_add_blobBurn_le (dencun i) parent
  · have hc : ((blocks i).header.blobGasUsed (dencun i)).toNat ≤
        GAS_PER_BLOB * (s (i + 1)).max.toNat :=
      Nat.le_trans (blobGasUsed_le_of_stateTransition (dencun i) parent)
        (Nat.mul_le_mul_left _ hM)
    have he : ((blocks (i + 1)).header.excessBlobGas (dencun (i + 1))).toNat =
        calcExcessBlobGas (forks (i + 1)) (s (i + 1))
          ((blocks i).header.excessBlobGas (dencun i)).toNat
          ((blocks i).header.blobGasUsed (dencun i)).toNat
          ((blocks i).header.baseFeePerGas (Nat.le_trans (by decide) (dencun i))) := by
      unfold s
      rw [link i hi]
      exact excess_of_addBlock (c := chains i) (b := blocks i) (p := posts i)
        (a := blocks (i + 1)) (z := seals (i + 1)) (y := posts (i + 1))
        (dencun i) (dencun (i + 1)) child
    obtain ⟨half, rise⟩ := excess_step he hc hT hG
    exact blobPotential_step (s i) _ _ _ _ hF half rise

/-- Along executed blocks from Dencun, supply accounts for at least the cumulative blob fees. -/
theorem supply_add_blobBurn_le_of_run {forks : Nat → Fork}
    -- Every block is from Dencun or later.
    (dencun : ∀ i, .dencun ≤ forks i)
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Each block extends the chain with its post-state.
    (link : ∀ i, i < k → chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- The transitions succeed through block `k`.
    (run : ∀ i, i ≤ k → stateTransition (chains i) (blocks i) (seals i) = .ok (posts i))
    -- Stop at block `j` within the run.
    {j : Nat} (hj : j ≤ k) :
    -- Read each schedule at the number and time of the block that uses it.
    let s := fun i => chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
      (blocks i).header.timestamp.toNat (dencun i)
    -- Sum blob fees burned and ether created over blocks strictly before `j`.
    let burn := ((List.range j).map fun i =>
      ((blocks i).header.blobGasUsed (dencun i)).toNat *
        getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat).sum
    let created := ((List.range j).map fun i => createdWei (blocks i)).sum
    -- The supply at `j` plus burned blob fees is at most the opening supply plus created ether.
    (chains j).state.supply + burn ≤ (chains 0).state.supply + created := by
  intro s
  induction j with
  | zero => simp
  | succ i ih =>
    have hS := ih (Nat.le_of_lt hj)
    have hL : (chains (i + 1)).state.supply +
        ((blocks i).header.blobGasUsed (dencun i)).toNat *
          getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat ≤
        (chains i).state.supply + createdWei (blocks i) := by
      rw [link i hj]
      exact supply_add_blobBurn_le (dencun i) (run i (Nat.le_of_lt hj))
    dsimp only at hS ⊢
    simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    omega

/-- Past blob fees bound excess blob gas across schedule changes without counting blocks. -/
theorem excessBlobGas_le_of_blobBurn {forks : Nat → Fork}
    -- Every block is from Dencun or later.
    (dencun : ∀ i, .dencun ≤ forks i)
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Each block extends the chain with its post-state.
    (link : ∀ i, i < k → chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- The transitions succeed through block `k`.
    (run : ∀ i, i ≤ k → stateTransition (chains i) (blocks i) (seals i) = .ok (posts i))
    -- The first block starts at or below the first potential band.
    (start : 2 * ((blocks 0).header.excessBlobGas (dencun 0)).toNat ≤
      89 * (chainBlobSchedule (chains 0).config (forks 0) (blocks 0).header.number
        (blocks 0).header.timestamp.toNat (dencun 0)).baseFeeUpdateFraction)
    -- Successive schedules do not shrink the fraction or max, and bound each single-block rise.
    (shape : ∀ i, i < k →
      let s0 := chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
        (blocks i).header.timestamp.toNat (dencun i)
      let s1 := chainBlobSchedule (chains (i + 1)).config (forks (i + 1))
        (blocks (i + 1)).header.number (blocks (i + 1)).header.timestamp.toNat (dencun (i + 1))
      s0.baseFeeUpdateFraction ≤ s1.baseFeeUpdateFraction ∧
      s0.max.toNat ≤ s1.max.toNat ∧
      s1.max.toNat ≤ 2 * s1.target.toNat ∧
      8 * GAS_PER_BLOB * (s1.max.toNat - s1.target.toNat) ≤ s1.baseFeeUpdateFraction)
    -- Stop at block `j` within the run.
    {j : Nat} (hj : j ≤ k) :
    -- Read each schedule at the number and time of the block that uses it.
    let s := fun i => chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
      (blocks i).header.timestamp.toNat (dencun i)
    let burn := ((List.range j).map fun i =>
      ((blocks i).header.blobGasUsed (dencun i)).toNat *
        getBaseFeePerBlobGas (s i) ((blocks i).header.excessBlobGas (dencun i)).toNat).sum
    -- Excess blob gas at block `j` is bounded by the update fraction and cumulative blob burn.
    100 * ((blocks j).header.excessBlobGas (dencun j)).toNat ≤
      4502 * (s j).baseFeeUpdateFraction + burn / 10 ^ 18 := by
  intro s burn
  have hP := (run_potential_bounds dencun link run start shape hj).2
  have hW : blobPotential ((blocks j).header.excessBlobGas (dencun j)).toNat
      (s j).baseFeeUpdateFraction ≤ burn / 10 ^ 18 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr hP
  unfold blobPotential at hW
  omega

/-- A supply budget on cumulative blob burn keeps excess blob gas below `46 * F`. -/
theorem excessBlobGas_lt_of_supply_budget {forks : Nat → Fork}
    -- Every block is from Dencun or later.
    (dencun : ∀ i, .dencun ≤ forks i)
    {blocks : (i : Nat) → Block (forks i) Transactions.Transaction}
    {chains : Nat → BlockChain} {posts : Nat → State.State} {seals : Nat → Bool} {k : Nat}
    -- Each block extends the chain with its post-state.
    (link : ∀ i, i < k → chains (i + 1) = (chains i).addBlock (blocks i) (posts i))
    -- The transitions succeed through block `k`.
    (run : ∀ i, i ≤ k → stateTransition (chains i) (blocks i) (seals i) = .ok (posts i))
    -- The first block starts at or below the first potential band.
    (start : 2 * ((blocks 0).header.excessBlobGas (dencun 0)).toNat ≤
      89 * (chainBlobSchedule (chains 0).config (forks 0) (blocks 0).header.number
        (blocks 0).header.timestamp.toNat (dencun 0)).baseFeeUpdateFraction)
    -- Successive schedules do not shrink the fraction or max, and bound each single-block rise.
    (shape : ∀ i, i < k →
      let s0 := chainBlobSchedule (chains i).config (forks i) (blocks i).header.number
        (blocks i).header.timestamp.toNat (dencun i)
      let s1 := chainBlobSchedule (chains (i + 1)).config (forks (i + 1))
        (blocks (i + 1)).header.number (blocks (i + 1)).header.timestamp.toNat (dencun (i + 1))
      s0.baseFeeUpdateFraction ≤ s1.baseFeeUpdateFraction ∧
      s0.max.toNat ≤ s1.max.toNat ∧
      s1.max.toNat ≤ 2 * s1.target.toNat ∧
      8 * GAS_PER_BLOB * (s1.max.toNat - s1.target.toNat) ≤ s1.baseFeeUpdateFraction)
    -- Stop at block `j` within the run.
    {j : Nat} (hj : j ≤ k)
    -- Opening supply plus created ether stays below the burn budget at `j`.
    (budget : (chains 0).state.supply + ((List.range j).map fun i => createdWei (blocks i)).sum <
      (chains j).state.supply +
        98 * 10 ^ 18 * (chainBlobSchedule (chains j).config (forks j) (blocks j).header.number
          (blocks j).header.timestamp.toNat (dencun j)).baseFeeUpdateFraction) :
    -- Excess blob gas at block `j` stays strictly below `46` times its update fraction.
    ((blocks j).header.excessBlobGas (dencun j)).toNat <
      46 * (chainBlobSchedule (chains j).config (forks j) (blocks j).header.number
        (blocks j).header.timestamp.toNat (dencun j)).baseFeeUpdateFraction := by
  obtain ⟨hS, hP⟩ := run_potential_bounds dencun link run start shape hj
  dsimp only at hS hP
  have hW : blobPotential ((blocks j).header.excessBlobGas (dencun j)).toNat
      (chainBlobSchedule (chains j).config (forks j) (blocks j).header.number
        (blocks j).header.timestamp.toNat (dencun j)).baseFeeUpdateFraction ≤
      (((List.range j).map fun i =>
        ((blocks i).header.blobGasUsed (dencun i)).toNat *
          getBaseFeePerBlobGas (chainBlobSchedule (chains i).config (forks i)
            (blocks i).header.number (blocks i).header.timestamp.toNat (dencun i))
            ((blocks i).header.excessBlobGas (dencun i)).toNat).sum) / 10 ^ 18 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr hP
  unfold blobPotential at hW
  omega

end EthLib.Execution.Blocks
