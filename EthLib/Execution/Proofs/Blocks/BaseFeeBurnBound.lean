-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.Supply
import EthLib.Execution.Proofs.Blocks.BaseFeeBound
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Fees.BaseFee
import EthLib.Execution.Proofs.Fees.GasLimit

/-!
# Proofs: a high base fee burns ether along any run from London on

Over any accepted run of blocks from London on, burned ether pays for half of each block's gas.

The bound holds up to one starting potential term and 17 wei per weighted gas.

Sources: [EIP-1559][e1559], [EIP-3529][e3529] (refund cap), [EIP-8037][e8037] (state gas).

[e1559]: https://eips.ethereum.org/EIPS/eip-1559
[e3529]: https://eips.ethereum.org/EIPS/eip-3529
[e8037]: https://eips.ethereum.org/EIPS/eip-8037
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Fees EthLib.Execution.Fees.BaseFee
open EthLib.Execution.Fees.GasLimit EthLib.Execution.State
open EthLib.Execution.Transactions (Transaction checkInclusion_steps)

/-- The base fee of a forked block, or zero before London. -/
def blockEntryBaseFee (entry : (fork : Fork) × Block fork Transaction) : Nat :=
  if london : .london ≤ entry.1 then entry.2.header.baseFeePerGas london else 0

/-- At London or later, `blockEntryBaseFee` returns the header's base fee. -/
private theorem blockEntryBaseFee_eq {fork : Fork} {block : Block fork Transaction}
    (london : .london ≤ fork) :
    blockEntryBaseFee ⟨fork, block⟩ = block.header.baseFeePerGas london :=
  dite_eq_left london

/-- Five times the gas limit before Glamsterdam, or four times from Glamsterdam onward. -/
def blockEntryFeeWeight (entry : (fork : Fork) × Block fork Transaction) : Nat :=
  (if entry.1 < .glamsterdam then 5 else 4) * entry.2.header.gasLimit

/-- One block's burn pays for its gas target at its base fee plus the fee potential change. -/
private theorem fee_step (l u b : Nat) (hl : 2 ≤ l) :
    l / 2 * b + 8 * (l / 2) * calculateBaseFeePerGas l u b ≤
      b * u + 8 * (l / 2) * b + 8 * (l / 2) := by
  have ht : 0 < l / 2 := by omega
  rcases Nat.lt_trichotomy u (l / 2) with h | h | h
  · rw [calculateBaseFeePerGas_of_lt b h]
    simp only [show ELASTICITY_MULTIPLIER = 2 from rfl,
      show BASE_FEE_MAX_CHANGE_DENOMINATOR = 8 from rfl]
    generalize l / 2 = t at ht h ⊢
    obtain ⟨d, e⟩ : ∃ d, t = u + d := ⟨t - u, by omega⟩
    rw [show t - u = d by omega]
    have k : b * d < 8 * t * (b * d / t / 8 + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 8 t]
      exact Nat.lt_mul_div_succ _ (by omega)
    have le : b * d / t / 8 ≤ b := by
      refine Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_of_le_mul ?_)
      rw [Nat.mul_comm t b]
      exact Nat.mul_le_mul_left _ (by omega)
    have f : t * b = b * u + b * d := by rw [e, Nat.add_mul, Nat.mul_comm u, Nat.mul_comm d]
    generalize b * d / t / 8 = q at k le ⊢
    obtain ⟨r, rfl⟩ : ∃ r, b = q + r := ⟨b - q, by omega⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_add (8 * t) q r, f]
    rw [Nat.mul_add] at k
    omega
  · rw [calculateBaseFeePerGas_of_eq b h, h, Nat.mul_comm b]
    omega
  · rw [calculateBaseFeePerGas_of_gt b h]
    simp only [show ELASTICITY_MULTIPLIER = 2 from rfl,
      show BASE_FEE_MAX_CHANGE_DENOMINATOR = 8 from rfl]
    generalize l / 2 = t at ht h ⊢
    obtain ⟨d, rfl⟩ : ∃ d, u = t + d := ⟨u - t, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have k : 8 * t * (b * d / t / 8) ≤ b * d := by
      calc 8 * t * (b * d / t / 8) = t * (b * d / t / 8 * 8) := by ac_rfl
        _ ≤ t * (b * d / t) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ b * d := Nat.mul_div_le _ _
    have m : 8 * t * max (b * d / t / 8) 1 ≤ b * d + 8 * t := by
      rcases Nat.le_total (b * d / t / 8) 1 with h | h
      · rw [Nat.max_eq_right h]; omega
      · rw [Nat.max_eq_left h]; omega
    rw [Nat.mul_add, Nat.mul_add b, Nat.mul_comm b t]
    omega

/-- A block within its gas limit raises the base fee by at most slightly over one eighth. -/
private theorem fee_rise (l u b : Nat) (hl : 5000 ≤ l) (hu : u ≤ l) :
    20000 * calculateBaseFeePerGas l u b ≤ 22501 * b + 20000 := by
  have h := calculateBaseFeePerGas_le_of_le_gasLimit b hu
  simp only [show ELASTICITY_MULTIPLIER = 2 from rfl,
    show BASE_FEE_MAX_CHANGE_DENOMINATOR = 8 from rfl] at h
  have d : b / (l / 2) ≤ b / 2500 := Nat.div_le_div_left (by omega) (by omega)
  omega

/-- Potential inequality accounting for the child's gas limit changing by up to 1/1024. -/
private theorem limit_step (l l' u b : Nat) (hl : 5000 ≤ l) (hu : u ≤ l)
    (h : checkGasLimit l' l = true) :
    63 * (l * b) + 512 * (l' * calculateBaseFeePerGas l u b) ≤
      128 * (b * u) + 512 * (l * b) + 1071 * l := by
  have c := fee_step l u b (by omega)
  have up := fee_rise l u b hl hu
  have g := ((checkGasLimit_iff _ _).mp h).1
  generalize calculateBaseFeePerGas l u b = n at *
  obtain ⟨t, r, rfl, hr⟩ : ∃ t r, l = 2 * t + r ∧ r ≤ 1 := ⟨l / 2, l % 2, by omega, by omega⟩
  rw [show (2 * t + r) / 2 = t by omega] at c
  have a := Nat.mul_le_mul_right n (show 1024 * l' ≤ 1025 * (2 * t + 1) by omega)
  have p := Nat.mul_le_mul_left t up
  have tb : 2499 * b ≤ t * b := Nat.mul_le_mul_right b (by omega)
  have rb : r * b ≤ b := by simpa using Nat.mul_le_mul_right b hr
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, Nat.one_mul] at a c p ⊢
  rw [Nat.mul_left_comm t 20000 n, Nat.mul_left_comm t 22501 b] at p
  omega

/-- Numerator in fifths of the guaranteed base-fee burn share for a fork. -/
private abbrev share (fork : Fork) : Nat := if fork < .glamsterdam then 5 else 4

/-- The guaranteed burn share does not increase across fork upgrades. -/
private theorem share_le {f g : Fork} (h : f ≤ g) : share g ≤ share f := by
  dsimp only [share]
  split
  · rename_i a
    have b : f < Fork.glamsterdam := Nat.lt_of_le_of_lt h a
    simp [b]
  · split <;> omega

/-- Each accepted block burns at least its fork's share of base fee times gas used from supply. -/
private theorem burn_step {chain : BlockChain} {fork : Fork} {block : Block fork Transaction}
    {sealed : Bool} {post : State} (london : .london ≤ fork)
    (h : stateTransition chain block sealed = .ok post) :
    share fork * (block.header.baseFeePerGas london * block.header.gasUsed) + 5 * post.supply ≤
      5 * (chain.state.supply + createdWei block) := by
  obtain ⟨hashes, output, hHashes, hOutput, hle⟩ := stateTransition_supply_le h
  by_cases early : fork < .glamsterdam
  · obtain ⟨hashes, -, hle⟩ := stateTransition_supply_le_of_lt_glamsterdam early h
    have burn : block.header.gasUsed * block.header.baseFeePerGas london ≤
        headerBurnedWei (blockEnvironment chain.config hashes block.header) block.header := by
      simp only [headerBurnedWei, EthLib.Execution.Transactions.baseFeeOf, london, ↓reduceDIte]
      exact Nat.le_add_right _ _
    simp only [share, early, ↓reduceIte]
    rw [Nat.mul_comm (block.header.baseFeePerGas london)]
    omega
  · obtain ⟨run, -⟩ := stateTransition_steps h
    obtain ⟨hashes', hHashes', hOutput', -⟩ := runBody_eq_ok.mp run.bodyOk
    cases Except.ok.inj (hHashes'.symm.trans hHashes)
    have checks := run.outputChecksOk
    rw [Except.ok.inj (hOutput'.symm.trans hOutput)] at checks
    obtain ⟨bodyRun, rfl⟩ := applyBody_steps hOutput
    have bound := applyTransactions_gas_le_cumulativeGasUsed bodyRun.txsOk
    have used : block.header.gasUsed = bodyRun.result.gas.gasUsed :=
      (of_outputChecks checks).1.symm
    simp only [burnedWei, EthLib.Execution.Transactions.baseFeeOf, london, ↓reduceDIte,
      blockEnvironment] at hle
    have burn : post.supply + bodyRun.txs.cumulativeGasUsed * block.header.baseFeePerGas london ≤
        chain.state.supply + createdWei block :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hle
    have gas : 4 * block.header.gasUsed ≤ 5 * bodyRun.txs.cumulativeGasUsed := by
      rw [used]
      show 4 * max bodyRun.txs.gas.execution bodyRun.txs.gas.state ≤ _
      omega
    have paid := Nat.mul_le_mul_right (block.header.baseFeePerGas london) gas
    simp only [share, early, ↓reduceIte]
    rw [Nat.mul_comm (block.header.baseFeePerGas london)]
    simp only [Nat.mul_assoc] at paid
    omega

/-- Extract gas-limit, gas-used, fork-order, and base-fee rules from a valid block transition. -/
private theorem header_step {chain : BlockChain} {fork : Fork} {block : Block fork Transaction}
    {sealed : Bool} {post : State}
    -- The block is at London or later.
    (london : .london ≤ fork)
    -- The state transition accepts the block.
    (h : stateTransition chain block sealed = .ok post) :
    -- The gas limit meets the floor, gas used fits the limit, and parent links match EIP-1559.
    5000 ≤ block.header.gasLimit ∧ block.header.gasUsed ≤ block.header.gasLimit ∧
      ∀ parent, chain.recent.getLast? = some parent → ∀ old : .london ≤ parent.fork,
        parent.fork ≤ fork ∧ checkGasLimit block.header.gasLimit parent.header.gasLimit = true ∧
        block.header.baseFeePerGas london = calculateBaseFeePerGas parent.header.gasLimit
          parent.header.gasUsed (parent.header.baseFeePerGas old) := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, last, le, head⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, limit, fee, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp head
  refine ⟨((checkGasLimit_iff _ _).mp limit).2.2, used, fun other last' old => ?_⟩
  cases last.symm.trans last'
  rw [checkGasLimitAcross_of_london_le old] at limit
  refine ⟨le, limit, (fee london).trans ?_⟩
  exact (dite_eq_left old).trans rfl

/-- An accepted block has a fork at least as late as the previous block on the chain. -/
private theorem fork_step {chain : BlockChain} {fork : Fork} {block : Block fork Transaction}
    {sealed : Bool} {post : State} (h : stateTransition chain block sealed = .ok post) :
    ∀ parent, chain.recent.getLast? = some parent → parent.fork ≤ fork := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, last, le, -⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  intro other last'
  cases last.symm.trans last'
  exact le

/-- One-step potential inequality linking two consecutive accepted blocks. -/
private theorem potential_step {chain : BlockChain} {fork next : Fork}
    {block : Block fork Transaction} {child : Block next Transaction}
    {sealed sealed' : Bool} {post post' : State}
    -- Both consecutive blocks are at London or later.
    (london : .london ≤ fork) (later : .london ≤ next)
    -- The first block is accepted by the state transition.
    (h : stateTransition chain block sealed = .ok post)
    -- The child block is accepted on top of the first block.
    (h' : stateTransition (chain.addBlock block post) child sealed' = .ok post') :
    -- Weighted base fee, next potential, and post-supply fit within prior supply and potential.
    63 * (share fork * block.header.gasLimit * block.header.baseFeePerGas london) +
        512 * (share next * child.header.gasLimit * child.header.baseFeePerGas later) +
        640 * post.supply ≤
      640 * (chain.state.supply + createdWei block) +
        512 * (share fork * block.header.gasLimit * block.header.baseFeePerGas london) +
        1071 * (share fork * block.header.gasLimit) := by
  obtain ⟨floor, used, -⟩ := header_step london h
  obtain ⟨-, -, link⟩ := header_step later h'
  obtain ⟨le, limit, fee⟩ := link _ (BlockChain.addBlock_getLast? ..) london
  have burn := burn_step london h
  have step := limit_step _ _ _ (block.header.baseFeePerGas london) floor used limit
  dsimp only at le fee
  rw [← fee] at step
  have less := Nat.mul_le_mul_right
    (child.header.gasLimit * child.header.baseFeePerGas later) (share_le le)
  have step := Nat.mul_le_mul_left (share fork) step
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (share fork)] at step burn less ⊢
  omega

/-- Telescope one step with the tail bound. -/
private theorem join_step {a b c d e m m' s s' w w' : Nat}
    (step : 63 * a + 512 * b + 640 * s' ≤ 640 * (s + m) + 512 * a + 1071 * w)
    (bound : 63 * c + 449 * d + 640 * e ≤ 640 * (s' + m') + 512 * b + 1071 * w') :
    63 * (a + c) + 449 * d + 640 * e ≤ 640 * (s + (m + m')) + 512 * a + 1071 * (w + w') := by
  omega

/-- Filtered blocks with base fee at least `cap` contribute at least `cap` times their weight. -/
private theorem cap_le (cap : Nat) :
    ∀ blocks : List ((fork : Fork) × Block fork Transaction),
      cap * ((blocks.filter fun e => cap ≤ blockEntryBaseFee e).map blockEntryFeeWeight).sum ≤
        (blocks.map fun e => blockEntryFeeWeight e * blockEntryBaseFee e).sum := by
  intro blocks
  induction blocks with
  | nil => exact Nat.le_refl _
  | cons first rest ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases high : cap ≤ blockEntryBaseFee first
    · rw [List.filter_cons_of_pos (p := fun e => decide (cap ≤ blockEntryBaseFee e))
          (decide_eq_true high),
        List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_comm cap (blockEntryFeeWeight first)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ high) ih
    · rw [List.filter_cons_of_neg (p := fun e => decide (cap ≤ blockEntryBaseFee e))
        (fun h => high (of_decide_eq_true h))]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- An accepted block contains no transaction with max fee below its base fee. -/
private theorem fee_covers {chain : BlockChain} {fork : Fork} {block : Block fork Transaction}
    {sealed : Bool} {post : State} (h : stateTransition chain block sealed = .ok post)
    {tx : Transaction} (member : tx ∈ block.transactions) :
    blockEntryBaseFee ⟨fork, block⟩ ≤ tx.maxFeePerGas := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, -, body, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨bodyRun, -⟩ := applyBody_steps body
  obtain ⟨used, state, included, passed⟩ := applyTransactions_checkInclusion bodyRun.txsOk tx member
  obtain ⟨checks, -⟩ := checkInclusion_steps passed
  exact checks.baseFeeOk

/-- Along any accepted run from London on, supply pays for each block's weighted base fee.

Up to one starting potential term and 17 wei per weighted gas, supply bounds the weighted fees. -/
theorem ChainRunTo.baseFeeBurn_le {chain last : BlockChain}
    {first : (fork : Fork) × Block fork Transaction}
    {rest : List ((fork : Fork) × Block fork Transaction)}
    -- Each block in the run passes the full state transition.
    (run : ChainRunTo chain (first :: rest) last)
    -- The first block is at London or later; later blocks may cross any upgrades.
    (london : .london ≤ first.1) :
    -- Weighted base-fee sum, closing potential, and ending supply fit within available ether.
    63 * ((first :: rest).map fun e => blockEntryFeeWeight e * blockEntryBaseFee e).sum +
        449 * (blockEntryFeeWeight (rest.getLastD first) *
          blockEntryBaseFee (rest.getLastD first)) +
        640 * last.state.supply ≤
      640 * (chain.state.supply + ((first :: rest).map fun e => createdWei e.2).sum) +
        512 * (blockEntryFeeWeight first * blockEntryBaseFee first) +
        1071 * ((first :: rest).map blockEntryFeeWeight).sum := by
  revert first chain
  induction rest with
  | nil =>
    intro chain first run london
    cases run with
    | cons sealed h tail =>
      cases tail
      have burn := burn_step london h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getLastD_nil,
        Nat.add_zero]
      dsimp only [BlockChain.addBlock] at burn ⊢
      omega
  | cons second rest ih =>
    intro chain first run london
    rw [List.getLastD_cons, List.map_cons, List.sum_cons, List.map_cons (l := second :: rest),
      List.sum_cons, List.map_cons (l := second :: rest), List.sum_cons]
    cases run with
    | cons sealed h tail =>
      have bound := ih tail
      cases tail with
      | cons sealed' h' tail =>
        have later := Nat.le_trans london
          (fork_step h' _ (BlockChain.addBlock_getLast? ..))
        have bound := bound later
        have step := potential_step london later h h'
        rw [← blockEntryBaseFee_eq (block := _) london, ← blockEntryBaseFee_eq later] at step
        exact join_step step bound

/-- Blocks in a London-onward run whose base fee meets a cap cost ether at that cap.

Choosing the cap one above a transaction's max fee bounds the ether needed to price it out. -/
theorem ChainRunTo.baseFeeBurn_filter_le {chain last : BlockChain}
    {first : (fork : Fork) × Block fork Transaction}
    {rest : List ((fork : Fork) × Block fork Transaction)}
    -- Each block in the run passes the full state transition.
    (run : ChainRunTo chain (first :: rest) last)
    -- The first block is at London or later; later blocks may cross any upgrades.
    (london : .london ≤ first.1)
    -- Any base-fee threshold.
    (cap : Nat) :
    -- The weighted sum of blocks with base fee at least `cap`, times `cap`, fits within supply.
    63 * (cap * (((first :: rest).filter fun e => cap ≤ blockEntryBaseFee e).map
          blockEntryFeeWeight).sum) +
        640 * last.state.supply ≤
      640 * (chain.state.supply + ((first :: rest).map fun e => createdWei e.2).sum) +
        512 * (blockEntryFeeWeight first * blockEntryBaseFee first) +
        1071 * ((first :: rest).map blockEntryFeeWeight).sum := by
  have all := run.baseFeeBurn_le london
  have filtered := cap_le cap (first :: rest)
  omega

/-- Every transaction included in an accepted run has max fee at least the block base fee. -/
theorem ChainRunTo.baseFee_le_maxFeePerGas {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each block in the run passes the full state transition.
    (run : ChainRunTo chain blocks last)
    -- Any block entry in the run.
    {entry : (fork : Fork) × Block fork Transaction} (member : entry ∈ blocks)
    -- Any transaction included in that block.
    {tx : Transaction} (txMem : tx ∈ entry.2.transactions) :
    -- Its maximum fee per gas covers the block's base fee.
    blockEntryBaseFee entry ≤ tx.maxFeePerGas := by
  induction run with
  | nil => cases member
  | cons sealed h tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact fee_covers h txMem
    · exact ih member

end EthLib.Execution.Blocks
