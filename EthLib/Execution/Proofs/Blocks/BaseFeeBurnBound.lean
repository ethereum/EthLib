module

public import EthLib.Execution.Proofs.Blocks.BaseFeeBound
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Fees.GasLimit

/-!
# Proofs: a run of blocks from London burns ether for its base fees

Along blocks from London that pass their transitions, the burn covers the weighted base fees.

A potential of 8 times the gas target at the base fee pays for the blocks below their target.

Sources: [EIP-1559][eip1559], [EIP-3529][eip3529], [EIP-7778][eip7778], [EIP-8037][eip8037].

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[eip3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
[eip7778]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7778.md#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees.BaseFee
open EthLib.Execution.Fees.GasLimit (checkGasLimit checkGasLimit_iff)
open EthLib.Execution.Fees.GasLimit (checkGasLimitAcross_of_london_le)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- The base fee of a block with its fork, or zero before London. -/
def blockEntryBaseFee (entry : (fork : Fork) × Block fork Transaction) : Nat :=
  if london : .london ≤ entry.1 then entry.2.header.baseFeePerGas london else 0

/-- From London, the base fee of a block with its fork is the base fee of its header. -/
private theorem blockEntryBaseFee_eq {fork : Fork} {block : Block fork Transaction}
    (london : .london ≤ fork) :
    blockEntryBaseFee ⟨fork, block⟩ = block.header.baseFeePerGas london :=
  dite_eq_left london

/-- The weight of a block: 5 times its gas limit before Glamsterdam, or 4 times from it.

From Glamsterdam the gas used counts the refund, capped at a fifth, so the burn covers 4/5 of it. -/
def blockEntryFeeWeight (entry : (fork : Fork) × Block fork Transaction) : Nat :=
  (if entry.1 < .glamsterdam then 5 else 4) * entry.2.header.gasLimit

/-- A block pays its target at its base fee, plus the change of the potential, with its gas used.

Here `l` is the gas limit, `u` the gas used and `b` the base fee. -/
private theorem calculateBaseFeePerGas_potential_le (l u b : Nat) (hl : 2 ≤ l) :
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

/-- A block within a gas limit of at least 5000 raises the base fee by at most `1/8 + 1/20000`. -/
private theorem calculateBaseFeePerGas_rise_le (l u b : Nat) (hl : 5000 ≤ l) (hu : u ≤ l) :
    20000 * calculateBaseFeePerGas l u b ≤ 22501 * b + 20000 := by
  have h := calculateBaseFeePerGas_le_of_le_gasLimit b hu
  simp only [show ELASTICITY_MULTIPLIER = 2 from rfl,
    show BASE_FEE_MAX_CHANGE_DENOMINATOR = 8 from rfl] at h
  have d : b / (l / 2) ≤ b / 2500 := Nat.div_le_div_left (by omega) (by omega)
  omega

/-- The step of the potential holds when the child's gas limit `l'` moves by under 1/1024. -/
private theorem potential_le_of_checkGasLimit (l l' u b : Nat) (hl : 5000 ≤ l) (hu : u ≤ l)
    (h : checkGasLimit l' l = true) :
    63 * (l * b) + 512 * (l' * calculateBaseFeePerGas l u b) ≤
      128 * (b * u) + 512 * (l * b) + 1071 * l := by
  have c := calculateBaseFeePerGas_potential_le l u b (by omega)
  have up := calculateBaseFeePerGas_rise_le l u b hl hu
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

/-- The burn share of a fork in fifths: the factor of the gas limit in the weight of a block. -/
private abbrev burnShare (fork : Fork) : Nat := if fork < .glamsterdam then 5 else 4

/-- The burn share does not grow at a later fork. -/
private theorem burnShare_anti {f g : Fork} (h : f ≤ g) : burnShare g ≤ burnShare f := by
  dsimp only [burnShare]
  split
  · rename_i a
    have b : f < Fork.glamsterdam := Nat.lt_of_le_of_lt h a
    simp [b]
  · split <;> omega

/-- From London, a block burns its share of its gas used at its base fee, in fifths.

That burn and the supply after the block fit in the supply before it and what it creates. -/
private theorem stateTransition_burnShare_le {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (london : .london ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    burnShare fork * (block.header.baseFeePerGas london * block.header.gasUsed) +
        5 * post.supply ≤
      5 * (chain.state.supply + createdWei block) := by
  by_cases early : fork < .glamsterdam
  · have burn := stateTransition_baseFeeBurn_add_supply_le_of_lt_glamsterdam london early h
    simp only [burnShare, early, ↓reduceIte]
    omega
  · have burn := stateTransition_baseFeeBurn_add_supply_le_five_fourths london h
    simp only [burnShare, early, ↓reduceIte]
    omega

/-- A block that passes its transition after a London block has that block as its parent.

Its fork is the same or later, and its gas limit passes the check against the parent's.

From London, its base fee is the one that the parent gives. -/
private theorem stateTransition_parent_of_addBlock {chain : BlockChain} {fork next : Fork}
    {block : Block fork Transaction} {child : Block next Transaction}
    {checkSeal : Bool} {post post' : State}
    -- The parent is from London.
    (london : .london ≤ fork)
    -- The child passes its transition on the chain after the parent.
    (h : stateTransition (chain.addBlock block post) child checkSeal = .ok post') :
    -- The child's fork is the same or later.
    fork ≤ next ∧
      -- Its gas limit passes the check against the parent's.
      checkGasLimit child.header.gasLimit block.header.gasLimit = true ∧
      -- Its base fee is the one that the parent gives.
      ∀ later : .london ≤ next, child.header.baseFeePerGas later =
        calculateBaseFeePerGas block.header.gasLimit block.header.gasUsed
          (block.header.baseFeePerGas london) := by
  obtain ⟨parent, last, le, limit⟩ := stateTransition_checkGasLimitAcross h
  rw [BlockChain.addBlock_getLast?, Option.some.injEq] at last
  subst last
  dsimp only at le limit
  rw [checkGasLimitAcross_of_london_le london] at limit
  exact ⟨le, limit, fun later =>
    (stateTransition_baseFee_eq later h BlockChain.addBlock_getLast?).trans
      ((dite_eq_left london).trans rfl)⟩

/-- Two consecutive blocks from London that pass their transitions pay for one step.

The burn of the first block pays for its weighted base fee and the rise of the potential. -/
private theorem stateTransition_potential_le {chain : BlockChain} {fork next : Fork}
    {block : Block fork Transaction} {child : Block next Transaction}
    {checkSeal checkSeal' : Bool} {post post' : State}
    -- Both blocks are from London.
    (london : .london ≤ fork) (later : .london ≤ next)
    -- The first block passes its transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The child passes its transition on the chain after the first block.
    (h' : stateTransition (chain.addBlock block post) child checkSeal' = .ok post') :
    -- The weighted base fee, the next potential and the supply after fit in the terms before.
    63 * (burnShare fork * block.header.gasLimit * block.header.baseFeePerGas london) +
        512 * (burnShare next * child.header.gasLimit * child.header.baseFeePerGas later) +
        640 * post.supply ≤
      640 * (chain.state.supply + createdWei block) +
        512 * (burnShare fork * block.header.gasLimit * block.header.baseFeePerGas london) +
        1071 * (burnShare fork * block.header.gasLimit) := by
  obtain ⟨le, limit, fee⟩ := stateTransition_parent_of_addBlock london h'
  have burn := stateTransition_burnShare_le london h
  have step := potential_le_of_checkGasLimit _ _ _ (block.header.baseFeePerGas london)
    (stateTransition_limitMinimum_le_gasLimit h) (stateTransition_gasUsed_le h) limit
  rw [← fee later] at step
  have less := Nat.mul_le_mul_right
    (child.header.gasLimit * child.header.baseFeePerGas later) (burnShare_anti le)
  have step := Nat.mul_le_mul_left (burnShare fork) step
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (burnShare fork)] at step burn less ⊢
  omega

/-- One step and the bound on the rest of the run give the bound on the whole run. -/
private theorem potential_bound_cons {a b c d e m m' s s' w w' : Nat}
    (step : 63 * a + 512 * b + 640 * s' ≤ 640 * (s + m) + 512 * a + 1071 * w)
    (bound : 63 * c + 449 * d + 640 * e ≤ 640 * (s' + m') + 512 * b + 1071 * w') :
    63 * (a + c) + 449 * d + 640 * e ≤ 640 * (s + (m + m')) + 512 * a + 1071 * (w + w') := by
  omega

/-- Along blocks from London that pass their transitions, the supply falls with the base fees.

The ether taken out of it is at least the base fees, each weighted by its block's gas limit.

Each counts `63 / 640` of its weight, about 10 or 8 gas targets, less 17 wei per unit. -/
theorem ChainRunTo.baseFeeBurn_le {chain last : BlockChain}
    {first : (fork : Fork) × Block fork Transaction}
    {rest : List ((fork : Fork) × Block fork Transaction)}
    -- Each block of the run passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain (first :: rest) last)
    -- The first block is from London; the later blocks may cross any fork.
    (london : .london ≤ first.1) :
    -- The weighted base fees, 63 times.
    63 * ((first :: rest).map fun e => blockEntryFeeWeight e * blockEntryBaseFee e).sum +
        -- The potential of the last block, 449 times.
        449 * (blockEntryFeeWeight (rest.getLastD first) *
          blockEntryBaseFee (rest.getLastD first)) +
        -- The supply after the run, 640 times.
        640 * last.state.supply ≤
      -- The supply before the run and the ether that the blocks create, 640 times.
      640 * (chain.state.supply + ((first :: rest).map fun e => createdWei e.2).sum) +
        -- The potential of the first block, 512 times.
        512 * (blockEntryFeeWeight first * blockEntryBaseFee first) +
        -- The weights of the blocks, 1071 times.
        1071 * ((first :: rest).map blockEntryFeeWeight).sum := by
  revert first chain
  induction rest with
  | nil =>
    intro chain first run london
    cases run with
    | cons checkSeal h tail =>
      cases tail
      have burn := stateTransition_burnShare_le london h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getLastD_nil,
        Nat.add_zero]
      dsimp only [BlockChain.addBlock] at burn ⊢
      omega
  | cons second rest ih =>
    intro chain first run london
    rw [List.getLastD_cons, List.map_cons, List.sum_cons, List.map_cons (l := second :: rest),
      List.sum_cons, List.map_cons (l := second :: rest), List.sum_cons]
    cases run with
    | cons checkSeal h tail =>
      have bound := ih tail
      cases tail with
      | cons checkSeal' h' tail =>
        have later := Nat.le_trans london (stateTransition_parent_of_addBlock london h').1
        have step := stateTransition_potential_le london later h h'
        rw [← blockEntryBaseFee_eq (block := _) london, ← blockEntryBaseFee_eq later] at step
        exact potential_bound_cons step (bound later)

end EthLib.Execution.Blocks
