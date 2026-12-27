module

public import EthLib.Execution.Rpc.Simulate.Blocks
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Blocks.Codes
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Rpc.Simulate
public import EthLib.Execution.Proofs.Transactions.Overrides
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.StateGas
public import EthLib.Execution.Proofs.Transactions.Unsigned
import EthLib.Base.Proofs.ChainConfig.Basic
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Blocks.Header
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the blocks of `eth_simulateV1`

The simulated blocks, gap blocks included, follow the base block one by one, each at its own fork.

Their parent hashes link them when the view holds the hash of each header.

Without validation, a block whose base fee is not overridden has a base fee of 0.

With validation, no overrides and signed calls, a block from Paris on passes the checks of a block.

It then agrees with the state transition.

That transition may still fail at a sender with code.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions

/-- From Glamsterdam, `withoutSlot` drops exactly the slot, the last item of a header. -/
theorem withoutSlot_toItem {fork : Fork} (header : Header fork) (hf : .glamsterdam ≤ fork) :
    -- The item of the header is a list of items `fs`, then the item of its slot.
    ∃ fs, Serialization.Rlp.Codec.toItem header =
        .list (fs ++ [Serialization.Rlp.Codec.toItem (header.slotNumber hf)]) ∧
      -- Without its slot, the item is the list `fs`.
      withoutSlot (Serialization.Rlp.Codec.toItem header) = .list fs := by
  have hs : Serialization.Rlp.Item.ofSince header.slotNumber =
      [Serialization.Rlp.Codec.toItem (header.slotNumber hf)] := by
    simp [Serialization.Rlp.Item.ofSince, hf]
  rw [Header.toItem_eq, hs]
  exact ⟨_, rfl, by simp only [withoutSlot, List.dropLast_concat]⟩

/-- A header with a slot, or from before Glamsterdam, keeps the hash of a real header. -/
theorem simulatedHash_of_hash {fork : Fork} {slot : Bool} {header : Header fork}
    (h : slot = true ∨ fork < .glamsterdam) : simulatedHash slot header = header.hash := by
  simp only [simulatedHash]
  rw [ite_eq_left h]

/-- A simulated block unfolded into its parent, its header, its hash and the chain after it. -/
private theorem simulateBlock_spec {chain chain' : BlockChain} {base : RecentBlock} {fork : Fork}
    -- Take the number, the time, the gas budgets, the request, the mode and the block.
    {number time budget budget' : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {b : SimulatedBlock}
    -- Simulating the block on `chain` succeeds with the chain `chain'`, the budget left and `b`.
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b)) :
    -- The chain ends with a block `parent`.
    ∃ parent parentHash, chain.recent.getLast? = some parent ∧
      -- The header of `parent` has the hash `parentHash`, without a slot when the base has none.
      simulatedHash (decide (.glamsterdam ≤ base.fork)) parent.header = .ok parentHash ∧
      -- There are a body result, transactions, withdrawals, a hash, a chain and senders.
      ∃ (result : BodyResult fork) (txs : List Transaction)
        (ws : Since .shapella fork (List Withdrawal)) (hash : Hash32)
        (c : BlockChain) (senders : List Address),
        -- The simulated header, filled from the result of the body, has the hash `hash`.
        simulatedHash (decide (.glamsterdam ≤ base.fork))
          (fillHeader (simulatedHeader chain.config fork base parent parentHash number time
            request.blockOverrides validation) result.output result.roots) = .ok hash ∧
        -- The block `b` holds that header with `txs` and `ws`, `hash`, the result and `senders`.
        b = ⟨{ fork := fork
               block := ⟨fillHeader (simulatedHeader chain.config fork base parent parentHash
                 number time request.blockOverrides validation) result.output result.roots,
                 txs, [], ws⟩
               hash := hash
               postState := result.postState
               receipts := result.output.receipts
               logs := result.output.logs }, decide (.glamsterdam ≤ base.fork), senders,
               result.output.transactionResults⟩ ∧
        -- The chain `chain'` is `c` with that block and the post-state added.
        chain' = c.addBlock (⟨fillHeader (simulatedHeader chain.config fork base parent parentHash
          number time request.blockOverrides validation) result.output result.roots, txs, [], ws⟩ :
          Block fork Transaction) result.postState := by
  simp only [simulateBlock] at h
  split at h
  · rename_i parent hP
    simp only [bind_ok_iff, mapError_ok_iff] at h
    obtain ⟨-, -, ph, hph, -, -, -, -, -, -, calls, -, res, -, hash, hh, hEq⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨rfl, -, rfl⟩ := hEq
    exact ⟨parent, ph, hP, hph, res, _, _, hash, _, _, hh, rfl, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A simulated block has an excess blob gas below `2^64`, which its parent gives it. -/
private theorem simulateBlock_excess_lt {chain chain' : BlockChain} {base parent : RecentBlock}
    {fork : Fork} {number time budget budget' : Nat} {request : BlockStateCall}
    {validation precompileCode : Bool} {b : SimulatedBlock}
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b))
    (hParent : chain.recent.getLast? = some parent) :
    childExcessBlobGas chain.config fork parent.header number time < 2 ^ 64 := by
  simp only [simulateBlock, hParent, bind_ok_iff, mapError_ok_iff] at h
  obtain ⟨_, hens, -⟩ := h
  exact ensure_ok_iff.mp hens

/-- A simulated block fails with an internal error if its parent gives an excess of `2^64` or more.

No header holds such an excess. -/
theorem simulateBlock_eq_error_of_excess {chain : BlockChain} {base parent : RecentBlock}
    {fork : Fork} {number time budget : Nat} {request : BlockStateCall}
    {validation precompileCode : Bool}
    (hParent : chain.recent.getLast? = some parent)
    (big : 2 ^ 64 ≤ childExcessBlobGas chain.config fork parent.header number time) :
    simulateBlock chain base fork number time request validation precompileCode budget =
      .error (callInternalError "the excess blob gas is 2^64 or more") := by
  simp [simulateBlock, hParent, ensure, Nat.not_lt.mpr big, bind, Except.bind]

/-- A simulated block follows the last block of its chain, at the number that it is given. -/
theorem simulateBlock_links {chain chain' : BlockChain} {base : RecentBlock} {fork : Fork}
    -- Take the number, the time, the gas budgets, the request, the mode and the block.
    {number time budget budget' : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {b : SimulatedBlock}
    -- Simulating the block on `chain` succeeds with the chain `chain'`, the budget left and `b`.
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b)) :
    -- The chain ends with a block `parent`.
    (∃ parent, chain.recent.getLast? = some parent ∧
      -- The parent hash of the block is the hash of the header of `parent`, with a slot or not.
      simulatedHash b.slot parent.header = .ok b.record.block.header.parentHash) ∧
    -- The block has a slot exactly when the base block is from Glamsterdam.
    b.slot = decide (.glamsterdam ≤ base.fork) ∧
    -- The block has the number that it is given.
    b.record.block.header.number = number ∧
    -- Its hash is the hash of its own header, with a slot or not.
    simulatedHash b.slot b.record.block.header = .ok b.record.hash ∧
    -- The chain after it ends with it.
    chain'.recent.getLast? = some b.record.recent := by
  obtain ⟨parent, ph, hP, hph, res, txs, ws, hash, c, senders, hh, rfl, rfl⟩ :=
    simulateBlock_spec h
  refine ⟨⟨parent, hP, hph⟩, rfl, rfl, hh, ?_⟩
  simp [BlockChain.addBlock, List.getLast?_drop, BlockRecord.recent]
  omega

/-- A simulated block without a slot holds the slot 0, which SLOTNUM reads. -/
theorem simulateBlock_slotNumber_of_not_slot {chain chain' : BlockChain} {base : RecentBlock}
    -- Take the fork, the number, the time, the gas budgets, the request, the mode and the block.
    {fork : Fork} {number time budget budget' : Nat} {request : BlockStateCall}
    {validation precompileCode : Bool} {b : SimulatedBlock}
    -- Simulating the block on `chain` succeeds with the chain `chain'`, the budget left and `b`.
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b))
    -- The block has no slot.
    (hSlot : b.slot = false) :
    -- At Glamsterdam or later, its header holds the slot 0.
    ∀ hf, b.record.block.header.slotNumber hf = 0 := by
  obtain ⟨parent, ph, hP, hph, res, txs, ws, hash, c, senders, hh, rfl, rfl⟩ :=
    simulateBlock_spec h
  have hBase : ¬ .glamsterdam ≤ base.fork := by simpa using hSlot
  intro hf
  simp [fillHeader, simulatedHeader, hBase]

/-- Without validation, a simulated block whose base fee is not overridden has a base fee of 0. -/
theorem simulateBlock_baseFee {chain chain' : BlockChain} {base : RecentBlock} {fork : Fork}
    {number time budget budget' : Nat} {request : BlockStateCall} {precompileCode : Bool}
    {b : SimulatedBlock}
    (h : simulateBlock chain base fork number time request false precompileCode budget =
      .ok (chain', budget', b))
    (hNone : request.blockOverrides.baseFeePerGas = none) (hLondon : .london ≤ b.record.fork) :
    b.record.block.header.baseFeePerGas hLondon = 0 := by
  obtain ⟨parent, ph, hP, hph, res, txs, ws, hash, c, senders, hh, rfl, rfl⟩ :=
    simulateBlock_spec h
  simp [fillHeader, simulatedHeader, hNone]

/-- Without validation, BASEFEE reads 0 in a simulated block whose base fee is not overridden. -/
theorem simulateBlock_environment_baseFee {chain chain' : BlockChain} {base : RecentBlock}
    -- Take the fork, the number, the time, the gas budgets, the request and the block.
    {fork : Fork} {number time budget budget' : Nat} {request : BlockStateCall}
    {precompileCode : Bool} {b : SimulatedBlock}
    -- Simulating the block without validation succeeds with the chain `chain'` and `b`.
    (h : simulateBlock chain base fork number time request false precompileCode budget =
      .ok (chain', budget', b))
    -- The request does not override the base fee.
    (hNone : request.blockOverrides.baseFeePerGas = none)
    -- The block is at London or later.
    (hLondon : .london ≤ b.record.fork)
    -- Take a chain configuration, the recent hashes and the blob gas price of the environment.
    (config : ChainConfig) (hashes : List Hash32) (blobGasPrice : Option Nat) :
    -- The environment of its header, whose base fee BASEFEE reads, has a base fee of 0.
    (blockEnvironment config hashes b.record.block.header blobGasPrice).baseFeePerGas hLondon =
      0 :=
  -- The body of the block runs in that environment.
  simulateBlock_baseFee h hNone hLondon

/-- A block simulated without calls has no transactions. -/
theorem simulateBlock_transactions {chain chain' : BlockChain} {base : RecentBlock} {fork : Fork}
    {number time budget budget' : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {b : SimulatedBlock}
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b))
    (hCalls : request.calls = []) : b.record.block.transactions = [] := by
  simp only [simulateBlock] at h
  split at h
  · simp only [bind_ok_iff, mapError_ok_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, filled, hFill, _, -, _, -, hEq⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨-, -, rfl⟩ := hEq
    simp only [fillCalls, bind, Except.bind, pure, Except.pure, hCalls, List.zipIdx_nil,
      List.foldlM_nil, Except.ok.injEq] at hFill
    subst hFill
    rfl
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A plan holds the planned blocks of the request after its base block, in order, with forks. -/
private theorem planSimulate_spec {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    -- Take the choices of the node and the plan.
    {choices : SimulateChoices} {plan : SimulatePlan}
    -- Planning the simulation gives `plan`.
    (h : v.planSimulate payload p choices = .ok plan) :
    -- The plan holds the planned blocks of the request after its base block.
    plan.blocks.map Prod.fst = planBlocks choices.blockTime plan.base.block.header.number
      plan.base.block.header.timestamp.toNat payload.blockStateCalls ∧
    -- They pass the order check.
    checkOrder choices.blockTime plan.base.block.header.number
      plan.base.block.header.timestamp.toNat (planBlocks choices.blockTime
        plan.base.block.header.number plan.base.block.header.timestamp.toNat
        payload.blockStateCalls) = .ok () ∧
    -- Each has the fork that is active at its number and time.
    ∀ x ∈ plan.blocks, v.config.activeFork x.1.number x.1.time = some x.2 := by
  simp only [ChainView.planSimulate] at h
  obtain ⟨r, -, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i base
    obtain ⟨-, h⟩ := bind_unit_ok_iff.mp h
    obtain ⟨hOrder, h⟩ := bind_unit_ok_iff.mp h
    obtain ⟨blocks, hBlocks, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨map_of_mapM_ok (fun x y hxy => ?_) hBlocks |>.trans (List.map_id' _), hOrder,
      fun y hy => ?_⟩
    · split at hxy
      · obtain ⟨-, hxy⟩ := bind_unit_ok_iff.mp hxy
        simp only [pure, Except.pure, Except.ok.injEq] at hxy
        subst hxy
        rfl
      · simp [throw, throwThe, MonadExceptOf.throw] at hxy
    · obtain ⟨x, -, hxy⟩ := mapM_ok_mem hBlocks y hy
      split at hxy
      · rename_i fork hFork
        obtain ⟨-, hxy⟩ := bind_unit_ok_iff.mp hxy
        simp only [pure, Except.pure, Except.ok.injEq] at hxy
        subst hxy
        exact hFork
      · simp [throw, throwThe, MonadExceptOf.throw] at hxy
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The forks of the blocks in a plan never decrease along the list. -/
theorem planSimulate_forks_pairwise {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    -- Take the choices of the node and the plan.
    {choices : SimulateChoices} {plan : SimulatePlan}
    -- Planning the simulation gives `plan`.
    (h : v.planSimulate payload p choices = .ok plan) :
    -- Every later block of the plan has a fork at or after each earlier block.
    plan.blocks.Pairwise (fun a b => a.2 ≤ b.2) := by
  obtain ⟨hMap, hOrder, hFork⟩ := planSimulate_spec h
  have hPair : (plan.blocks.map Prod.fst).Pairwise
      (fun a b => a.number < b.number ∧ a.time < b.time) := by
    rw [hMap]
    exact pairwise_of_checkOrder hOrder
  rw [List.pairwise_map] at hPair
  refine hPair.imp_of_mem fun {a b} ma mb increasing => ?_
  obtain ⟨later, same, lower⟩ := ChainConfig.activeFork_mono (hFork a ma)
    (Nat.le_of_lt increasing.1) (Nat.le_of_lt increasing.2)
  rw [hFork b mb, Option.some.injEq] at same
  exact same ▸ lower

/-- Each block of a plan has a fork no earlier than the given fork.

The given fork must be the active fork of the header of the base block. -/
theorem planSimulate_fork_le {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices} {plan : SimulatePlan} {fork : Fork}
    (h : v.planSimulate payload p choices = .ok plan)
    (hBase : v.config.activeFork plan.base.block.header.number
      plan.base.block.header.timestamp.toNat = some fork) :
    ∀ x ∈ plan.blocks, fork ≤ x.2 := by
  intro x hx
  obtain ⟨hMap, hOrder, hFork⟩ := planSimulate_spec h
  have hPlanned : x.1 ∈ planBlocks choices.blockTime plan.base.block.header.number
      plan.base.block.header.timestamp.toNat payload.blockStateCalls := by
    rw [← hMap]
    exact List.mem_map_of_mem hx
  obtain ⟨hNumber, hTime⟩ := lt_of_checkOrder hOrder x.1 hPlanned
  obtain ⟨later, hLater, hle⟩ :=
    ChainConfig.activeFork_mono hBase (Nat.le_of_lt hNumber) (Nat.le_of_lt hTime)
  rw [hFork x hx, Option.some.injEq] at hLater
  subst hLater
  exact hle

/-- Each block of the request in a plan has a number and a time below `2^64`, as an override.

So a default time past `2^64 - 1` makes no plan. -/
theorem planSimulate_lt_two_pow {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices} {plan : SimulatePlan}
    (h : v.planSimulate payload p choices = .ok plan) :
    ∀ x ∈ plan.blocks, x.1.number < 2 ^ 64 ∧ x.1.time < 2 ^ 64 := by
  intro x hx
  obtain ⟨hMap, hOrder, -⟩ := planSimulate_spec h
  refine lt_two_pow_of_checkOrder hOrder x.1 ?_
  rw [← hMap]
  exact List.mem_map_of_mem hx

/-- A property that each gap block keeps holds after them, and the number grows by the gap. -/
private theorem gaps_invariant {config : ChainConfig} {base : RecentBlock} {validation : Bool}
    -- Take a property of a step.
    (Q : SimulateStep → Prop)
    -- An empty block simulated at the next number after a step with `Q` keeps `Q`.
    (gapStep : ∀ (t : SimulateStep) fork n time chain budget blk, Q t → n = t.number + 1 →
      simulateBlock t.chain base fork n time {} validation t.precompileCode t.budget =
        .ok (chain, budget, blk) →
      Q { chain, budget, number := n, time, blocks := t.blocks ++ [blk],
          precompileCode := t.precompileCode })
    -- Take the number before the gap, and the time of each gap block.
    (N : Nat) (T : Nat → Nat) :
    -- Take `g` gap blocks and a step `s` that has `Q` and the number `N`.
    ∀ (g : Nat) (s s' : SimulateStep), Q s → s.number = N →
      -- The gap blocks at the numbers `N + 1 + k` and the times `T k` run from `s` to `s'`.
      ((List.range g).map fun k => (N + 1 + k, T k)).foldlM (init := s)
        (fun (s : SimulateStep) (number, time) => do
          let some fork := config.activeFork number time
            | throw (callInternalError "no fork for the block")
          let (chain, budget, block) ←
            simulateBlock s.chain base fork number time {} validation s.precompileCode s.budget
          return ({ s with chain, budget, number, time, blocks := s.blocks ++ [block] } :
            SimulateStep)) = .ok s' →
      -- The step `s'` has `Q`.
      Q s' ∧
      -- Its number is `N + g`.
      s'.number = N + g := by
  intro g
  induction g with
  | zero =>
    intro s s' hs hN h
    simp only [List.range_zero, List.map_nil, List.foldlM_nil, pure, Except.pure,
      Except.ok.injEq] at h
    subst h
    exact ⟨hs, hN⟩
  | succ g ih =>
    intro s s' hs hN h
    rw [List.range_succ, List.map_append, List.foldlM_append] at h
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    obtain ⟨hQ, hNum⟩ := ih s mid hs hN hMid
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure] at h
    split at h
    · obtain ⟨x, hBlk, h⟩ := bind_ok_iff.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨gapStep mid _ _ _ x.1 x.2.1 x.2.2 hQ (by omega) hBlk, by simp only; omega⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A property that each gap block and the planned block keep holds after the next step. -/
private theorem simulateNextBlock_invariant {config : ChainConfig} {base : RecentBlock}
    -- Take the validation flag, the block time, a property of a step and two steps.
    {validation : Bool} {blockTime : Nat} (Q : SimulateStep → Prop) {s s' : SimulateStep}
    -- Take the planned block and its fork.
    {b : PlannedBlock} {fork : Fork}
    -- An empty block simulated at the next number after a step with `Q` keeps `Q`.
    (gapStep : ∀ (t : SimulateStep) fork n time chain budget blk, Q t → n = t.number + 1 →
      simulateBlock t.chain base fork n time {} validation t.precompileCode t.budget =
        .ok (chain, budget, blk) →
      Q { chain, budget, number := n, time, blocks := t.blocks ++ [blk],
          precompileCode := t.precompileCode })
    -- The planned block keeps `Q` after a step with `Q` at the number of `s` plus the gap.
    (plannedStep : ∀ (t : SimulateStep) chain budget blk, Q t → t.number = s.number + b.gap →
      simulateBlock t.chain base fork b.number b.time b.request validation t.precompileCode
        t.budget =
        .ok (chain, budget, blk) →
      Q { chain, budget, number := b.number, time := b.time, blocks := t.blocks ++ [blk],
          precompileCode := t.precompileCode || setsPrecompileCode b.request.stateOverrides })
    -- The step `s` has `Q`.
    (hs : Q s)
    -- The next step from `s` with the planned block `b` at `fork` gives `s'`.
    (h : SimulateStep.simulateNextBlock config base validation blockTime s (b, fork) = .ok s') :
    -- The step `s'` has `Q`.
    Q s' := by
  simp only [SimulateStep.simulateNextBlock] at h
  obtain ⟨t, hGaps, h⟩ := bind_ok_iff.mp h
  obtain ⟨hQ, hNum⟩ := gaps_invariant Q gapStep s.number _ b.gap s t hs rfl hGaps
  obtain ⟨x, hBlk, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact plannedStep t x.1 x.2.1 x.2.2 hQ hNum hBlk

/-- After the next step, the last block has the number of the planned block. -/
private theorem simulateNextBlock_number {config : ChainConfig} {base : RecentBlock}
    {validation : Bool} {blockTime : Nat} {s s' : SimulateStep} {b : PlannedBlock} {fork : Fork}
    (h : SimulateStep.simulateNextBlock config base validation blockTime s (b, fork) = .ok s') :
    s'.number = b.number := by
  simp only [SimulateStep.simulateNextBlock] at h
  obtain ⟨t, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨x, -, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rfl

/-- The links of the blocks so far after a base block, kept when one more block is simulated. -/
private theorem links_snoc {N0 : Nat} {H0 : Hash32} {t : SimulateStep} {base : RecentBlock}
    -- The fork, number, time and request of the new block, the mode, and what it gives.
    {fork : Fork} {n time : Nat} {request : BlockStateCall} {validation precompileCode : Bool}
    {chain : BlockChain} {budget : Nat} {blk : SimulatedBlock} {code : Bool}
    -- The step `t` holds the links of its blocks after a base block of number `N0` and hash `H0`.
    (hQ :
      -- The number of `t` is `N0` plus the count of its blocks.
      t.number = N0 + t.blocks.length ∧
      -- The block at index `i`, from 0, has the number `N0 + i + 1`.
      (∀ i (hi : i < t.blocks.length), t.blocks[i].record.block.header.number = N0 + i + 1) ∧
      -- The first block has the parent hash `H0`.
      (∀ b ∈ t.blocks.head?, b.record.block.header.parentHash = H0) ∧
      -- Each other block has the hash of the one before as parent hash.
      (∀ i (hi : i + 1 < t.blocks.length),
        t.blocks[i + 1].record.block.header.parentHash = t.blocks[i].record.hash) ∧
      -- The hash of each block is the hash of its header, with a slot or not.
      (∀ b ∈ t.blocks, simulatedHash b.slot b.record.block.header = .ok b.record.hash) ∧
      -- The chain of `t` ends with a block whose header hash is that of the last block, else `H0`.
      (∃ r, t.chain.recent.getLast? = some r ∧
        simulatedHash (decide (.glamsterdam ≤ base.fork)) r.header =
          .ok ((t.blocks.getLast?.map (·.record.hash)).getD H0)) ∧
      -- Each block has a slot exactly when the base block is from Glamsterdam.
      (∀ b ∈ t.blocks, b.slot = decide (.glamsterdam ≤ base.fork)))
    -- The new block has the number after that of `t`.
    (hn : n = t.number + 1)
    -- Simulating it on the chain of `t` succeeds with `chain`, `budget` and the block `blk`.
    (hBlk : simulateBlock t.chain base fork n time request validation precompileCode t.budget =
      .ok (chain, budget, blk)) :
    -- The step `u` adds `blk` to the blocks of `t`.
    let u : SimulateStep :=
      { chain, budget, number := n, time, blocks := t.blocks ++ [blk], precompileCode := code }
    -- The number of `u` is `N0` plus the count of its blocks.
    u.number = N0 + u.blocks.length ∧
      -- The block at index `i`, from 0, has the number `N0 + i + 1`.
      (∀ i (hi : i < u.blocks.length), u.blocks[i].record.block.header.number = N0 + i + 1) ∧
      -- The first block has the parent hash `H0`.
      (∀ b ∈ u.blocks.head?, b.record.block.header.parentHash = H0) ∧
      -- Each other block has the hash of the one before as parent hash.
      (∀ i (hi : i + 1 < u.blocks.length),
        u.blocks[i + 1].record.block.header.parentHash = u.blocks[i].record.hash) ∧
      -- The hash of each block is the hash of its header, with a slot or not.
      (∀ b ∈ u.blocks, simulatedHash b.slot b.record.block.header = .ok b.record.hash) ∧
      -- The chain of `u` ends with a block whose header hash is that of the last block, else `H0`.
      (∃ r, u.chain.recent.getLast? = some r ∧
        simulatedHash (decide (.glamsterdam ≤ base.fork)) r.header =
          .ok ((u.blocks.getLast?.map (·.record.hash)).getD H0)) ∧
      -- Each block has a slot exactly when the base block is from Glamsterdam.
      (∀ b ∈ u.blocks, b.slot = decide (.glamsterdam ≤ base.fork)) := by
  obtain ⟨hNum, hNums, hHead, hLinks, hHashes, ⟨r, hr, hrHash⟩, hSlots⟩ := hQ
  obtain ⟨⟨parent, hParent, hParentHash⟩, hSlot, hBlkNum, hBlkHash, hLast⟩ :=
    simulateBlock_links hBlk
  rw [hr, Option.some.injEq] at hParent
  subst hParent
  rw [hSlot, hrHash, Except.ok.injEq] at hParentHash
  intro u
  refine ⟨by simp [u]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [u, List.length_append, List.length_singleton] at hi ⊢
    by_cases hlt : i < t.blocks.length
    · rw [List.getElem_append_left hlt]
      exact hNums i hlt
    · obtain rfl : i = t.blocks.length := by omega
      rw [List.getElem_concat_length rfl, hBlkNum]
      omega
  · intro b hb
    simp only [u] at hb
    cases hB : t.blocks with
    | nil =>
      rw [hB] at hb
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      simp [hB] at hParentHash
      exact hParentHash.symm
    | cons c cs =>
      rw [hB] at hb hHead
      simp only [List.cons_append, List.head?_cons] at hb hHead
      exact hHead b hb
  · intro i hi
    simp only [u, List.length_append, List.length_singleton] at hi ⊢
    by_cases hlt : i + 1 < t.blocks.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      exact hLinks i hlt
    · have hi' : i + 1 = t.blocks.length := by omega
      have hget : t.blocks.getLast? = some t.blocks[i] := by
        rw [List.getLast?_eq_getElem?]
        simp [← hi']
      rw [hget] at hParentHash
      simp only [Option.map_some, Option.getD_some] at hParentHash
      rw [List.getElem_append_left (show i < t.blocks.length by omega)]
      rw [List.getElem_concat_length hi']
      exact hParentHash.symm
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hHashes b hb
    · rw [List.mem_singleton] at hb
      exact hb ▸ hBlkHash
  · refine ⟨blk.record.recent, hLast, ?_⟩
    simp only [u, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
      Option.getD_some]
    exact hSlot ▸ hBlkHash
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hSlots b hb
    · rw [List.mem_singleton] at hb
      exact hb ▸ hSlot

/-- The simulated blocks, gap blocks included, follow the base block of the plan one by one. -/
theorem simulateBlocks_links {v : ChainView}
    -- The view must hold the hash of the header of each canonical block, as a valid view does.
    (hHash : ∀ r ∈ v.canonical, r.block.header.hash = .ok r.hash) {payload : SimulatePayload}
    -- Take the block parameter, the choices of the node, the plan and the blocks.
    {p : BlockParam} {choices : SimulateChoices}
    {plan : SimulatePlan} {blocks : List SimulatedBlock}
    -- Planning the simulation gives `plan`.
    (hPlan : v.planSimulate payload p choices = .ok plan)
    -- Simulating the blocks gives `blocks`.
    (h : v.simulateBlocks payload p choices = .ok blocks) :
    -- There is one block for each planned block and each gap block before it.
    blocks.length = PlannedBlock.count (plan.blocks.map Prod.fst) ∧
    -- The block at index `i`, from 0, has the number of the base block plus `i + 1`.
    (∀ i (hi : i < blocks.length),
      blocks[i].record.block.header.number = plan.base.block.header.number + i + 1) ∧
    -- The first has the hash of the base block as parent hash.
    (∀ b ∈ blocks.head?, b.record.block.header.parentHash = plan.base.hash) ∧
    -- Each other has the hash of the one before.
    (∀ i (hi : i + 1 < blocks.length),
      blocks[i + 1].record.block.header.parentHash = blocks[i].record.hash) ∧
    -- The hash of each block is the hash of its header, without the slot of a block without one.
    (∀ b ∈ blocks, simulatedHash b.slot b.record.block.header = .ok b.record.hash) ∧
    -- The base block is the canonical block at some index `i`, found by its hash.
    (∃ i : Fin v.canonical.length, v.canonical.findFinIdx? (·.hash == plan.base.hash) = some i ∧
      -- Each block has a slot exactly when that canonical block is from Glamsterdam.
      ∀ b ∈ blocks, b.slot = decide (.glamsterdam ≤ v.canonical[i].fork)) := by
  simp only [ChainView.simulateBlocks] at h
  obtain ⟨plan', hPlan', h⟩ := bind_ok_iff.mp h
  rw [hPlan, Except.ok.injEq] at hPlan'
  subst hPlan'
  split at h
  · rename_i i hi
    obtain ⟨s, hFold, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    let N0 := plan.base.block.header.number
    let H0 := plan.base.hash
    let Q : SimulateStep → Prop := fun t =>
      t.number = N0 + t.blocks.length ∧
      (∀ i (hi : i < t.blocks.length), t.blocks[i].record.block.header.number = N0 + i + 1) ∧
      (∀ b ∈ t.blocks.head?, b.record.block.header.parentHash = H0) ∧
      (∀ i (hi : i + 1 < t.blocks.length),
        t.blocks[i + 1].record.block.header.parentHash = t.blocks[i].record.hash) ∧
      (∀ b ∈ t.blocks, simulatedHash b.slot b.record.block.header = .ok b.record.hash) ∧
      (∃ r, t.chain.recent.getLast? = some r ∧
        simulatedHash (decide (.glamsterdam ≤ v.canonical[i].recent.fork)) r.header =
          .ok ((t.blocks.getLast?.map (·.record.hash)).getD H0)) ∧
      (∀ b ∈ t.blocks, b.slot = decide (.glamsterdam ≤ v.canonical[i].recent.fork))
    suffices hAll : ∀ (L : List (PlannedBlock × Fork)) (num time : Nat)
        (cs : List BlockStateCall) (t t' : SimulateStep),
        L.map Prod.fst = planBlocks choices.blockTime num time cs →
        checkOrder choices.blockTime num time (planBlocks choices.blockTime num time cs) =
          .ok () →
        Q t → t.number = num →
        L.foldlM (SimulateStep.simulateNextBlock v.config v.canonical[i].recent
          payload.validation choices.blockTime) t = .ok t' →
        Q t' ∧ t'.number = num + PlannedBlock.count (L.map Prod.fst) by
      have hBase : v.canonical[i].hash = plan.base.hash := by
        have := (List.findFinIdx?_eq_some_iff.mp hi).1
        simpa using this
      have hStart : Q ⟨v.chainAt i i.2, choices.gasCap, plan.base.block.header.number,
          plan.base.block.header.timestamp.toNat, [], false⟩ := by
        refine ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hb => by simp at hb,
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hb => absurd hb List.not_mem_nil,
          ⟨v.canonical[i].recent, ?_, ?_⟩, fun _ hb => absurd hb List.not_mem_nil⟩
        · show (v.history ++ (v.canonical.take (i + 1)).map BlockRecord.recent).getLast? = _
          rw [List.take_succ_eq_append_getElem i.2, List.map_append, List.map_singleton,
            ← List.append_assoc, List.getLast?_concat]
          rfl
        · show simulatedHash _ v.canonical[i].block.header = .ok plan.base.hash
          -- The base keeps its hash: it has a slot, or it is from before Glamsterdam.
          rw [simulatedHash_of_hash, ← hBase]
          · exact hHash v.canonical[i] (List.getElem_mem _)
          · by_cases hg : .glamsterdam ≤ v.canonical[i].fork
            · exact .inl (decide_eq_true hg)
            · exact .inr (Nat.lt_of_not_le hg)
      obtain ⟨⟨hLen, hNums, hHead, hLinks, hHashes, -, hSlots⟩, hCount⟩ :=
        hAll plan.blocks _ _ _ _ s (planSimulate_spec hPlan).1 (planSimulate_spec hPlan).2.1
          hStart rfl hFold
      exact ⟨by omega, hNums, hHead, hLinks, hHashes, i, hi, hSlots⟩
    intro L
    induction L with
    | nil =>
      intro num time cs t t' _ _ ht hNum hL
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hL
      subst hL
      exact ⟨ht, by simp [PlannedBlock.count, hNum]⟩
    | cons x L ih =>
      intro num time cs t t' hMap hOrder ht hNum hL
      cases cs with
      | nil => simp [planBlocks] at hMap
      | cons c cs =>
        simp only [planBlocks, List.map_cons, List.cons.injEq] at hMap hOrder
        obtain ⟨hx, hMap⟩ := hMap
        rw [checkOrder] at hOrder
        obtain ⟨h1, hOrder⟩ := bind_unit_ok_iff.mp hOrder
        obtain ⟨-, hOrder⟩ := bind_unit_ok_iff.mp hOrder
        obtain ⟨-, hOrder⟩ := bind_unit_ok_iff.mp hOrder
        obtain ⟨-, hOrder⟩ := bind_unit_ok_iff.mp hOrder
        rw [ensure_ok_iff] at h1
        rw [List.foldlM_cons] at hL
        obtain ⟨mid, hMid, hRest⟩ := bind_ok_iff.mp hL
        obtain ⟨b, fork⟩ := x
        simp only at hx
        subst hx
        have hQmid : Q mid := simulateNextBlock_invariant Q
          (fun u _ _ _ _ _ _ hu hn hBlk => links_snoc hu hn hBlk)
          (fun u _ _ _ hu hu' hBlk => links_snoc hu (by simp only at hu' h1 ⊢; omega) hBlk)
          ht hMid
        obtain ⟨hQ', hNum'⟩ :=
          ih _ _ cs mid t' hMap hOrder hQmid (simulateNextBlock_number hMid) hRest
        refine ⟨hQ', ?_⟩
        simp only [PlannedBlock.count, List.map_cons, List.sum_cons] at hNum' ⊢
        simp only at h1
        omega
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A property holds for each block of a simulation, gap blocks included. -/
theorem simulateBlocks_forall {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    -- Take the choices of the node, the blocks and a property of a simulated block.
    {choices : SimulateChoices} {blocks : List SimulatedBlock} (P : SimulatedBlock → Prop)
    -- Simulating the blocks gives `blocks`.
    (h : v.simulateBlocks payload p choices = .ok blocks)
    -- Each block simulated from any base block with an empty request, as a gap block is, has it.
    (gap : ∀ plan, v.planSimulate payload p choices = .ok plan →
      ∀ base chain fork number time code budget chain' budget' b, simulateBlock chain base fork
        number time {} payload.validation code budget = .ok (chain', budget', b) → P b)
    -- Each block of the plan, simulated from any base block at its fork with its request, has it.
    (planned : ∀ plan, v.planSimulate payload p choices = .ok plan → ∀ x ∈ plan.blocks,
      ∀ base chain code budget chain' budget' b, simulateBlock chain base x.2 x.1.number
        x.1.time x.1.request payload.validation code budget = .ok (chain', budget', b) → P b) :
    -- Each block of `blocks` has the property.
    ∀ b ∈ blocks, P b := by
  simp only [ChainView.simulateBlocks] at h
  obtain ⟨plan, hPlan, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i i _
    obtain ⟨s, hFold, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    let Q : SimulateStep → Prop := fun s => ∀ b ∈ s.blocks, P b
    suffices ∀ (L : List (PlannedBlock × Fork)) (t t' : SimulateStep),
        (∀ x ∈ L, x ∈ plan.blocks) → Q t →
        L.foldlM (SimulateStep.simulateNextBlock v.config v.canonical[i].recent payload.validation
          choices.blockTime) t = .ok t' → Q t' from
      this plan.blocks _ s (fun _ hx => hx) (fun _ hb => absurd hb List.not_mem_nil) hFold
    intro L
    induction L with
    | nil =>
      intro t t' _ ht hL
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hL
      exact hL ▸ ht
    | cons x L ih =>
      intro t t' hx ht hL
      rw [List.foldlM_cons] at hL
      obtain ⟨mid, hMid, hRest⟩ := bind_ok_iff.mp hL
      refine ih mid t' (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ?_ hRest
      obtain ⟨b, fork⟩ := x
      refine simulateNextBlock_invariant Q ?_ ?_ ht hMid
      · intro u fork n time chain budget blk hu _ hBlk c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hu c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact gap plan hPlan _ _ _ _ _ _ _ _ _ _ hBlk
      · intro u chain budget blk hu _ hBlk c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hu c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact planned plan hPlan _ (hx _ List.mem_cons_self) _ _ _ _ _ _ _ hBlk
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- With validation off, every block whose base fee is not overridden has a base fee of 0. -/
theorem simulateBlocks_baseFee {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    -- Take the choices of the node, the plan and the blocks.
    {choices : SimulateChoices} {plan : SimulatePlan} {blocks : List SimulatedBlock}
    -- Planning the simulation gives `plan`.
    (hPlan : v.planSimulate payload p choices = .ok plan)
    -- Simulating the blocks gives `blocks`.
    (h : v.simulateBlocks payload p choices = .ok blocks)
    -- The payload turns validation off.
    (hOff : payload.validation = false) :
    -- Take a block `b` of `blocks`.
    ∀ b ∈ blocks,
      -- No planned block at the number of `b`, whose overrides `b` takes, overrides the base fee.
      (∀ x ∈ plan.blocks, x.1.number = b.record.block.header.number →
        x.1.request.blockOverrides.baseFeePerGas = none) →
      -- From London, `b` has a base fee of 0, whatever the base fee of the block before it.
      ∀ hLondon : .london ≤ b.record.fork, b.record.block.header.baseFeePerGas hLondon = 0 := by
  -- A caller shows the hypothesis for a gap block: no planned block has its number.
  refine simulateBlocks_forall _ h ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hBlk _ hLondon
    rw [hOff] at hBlk
    exact simulateBlock_baseFee hBlk rfl hLondon
  · intro plan' hPlan' x hx _ _ _ _ _ _ _ hBlk hNone hLondon
    rw [hPlan, Except.ok.injEq] at hPlan'
    subst hPlan'
    have hNum := (simulateBlock_links hBlk).2.2.1
    rw [hOff] at hBlk
    exact simulateBlock_baseFee hBlk (hNone x hx hNum.symm) hLondon

/-- Each block of a simulation, gap blocks included, is a simulated block at its own fork.

Each block runs on some chain, with the validation of the payload. -/
theorem simulateBlocks_mem_exists {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices} {blocks : List SimulatedBlock}
    (h : v.simulateBlocks payload p choices = .ok blocks) :
    ∀ b ∈ blocks, ∃ chain base number time request code budget chain' budget',
      simulateBlock chain base b.record.fork number time request payload.validation code budget =
        .ok (chain', budget', b) := by
  have step : ∀ chain base fork number time request code budget chain' budget' b,
      simulateBlock chain base fork number time request payload.validation code budget =
        .ok (chain', budget', b) →
      ∃ chain base number time request code budget chain' budget',
        simulateBlock chain base b.record.fork number time request payload.validation code
          budget = .ok (chain', budget', b) := by
    intro _ _ _ _ _ _ _ _ _ _ _ hBlk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := simulateBlock_spec hBlk
    exact ⟨_, _, _, _, _, _, _, _, _, hBlk⟩
  exact simulateBlocks_forall _ h
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hBlk => step _ _ _ _ _ _ _ _ _ _ _ hBlk)
    fun _ _ _ _ _ _ _ _ _ _ _ hBlk => step _ _ _ _ _ _ _ _ _ _ _ hBlk

/-- Each block of a simulation, gap blocks included, is from Glamsterdam or has no transactions.

It needs each block of the plan to be from Glamsterdam or to have no calls. -/
theorem simulateBlocks_glamsterdam_le_or_nil {v : ChainView} {payload : SimulatePayload}
    {p : BlockParam} {choices : SimulateChoices}
    (hCalls : ∀ plan, v.planSimulate payload p choices = .ok plan →
      ∀ x ∈ plan.blocks, .glamsterdam ≤ x.2 ∨ x.1.request.calls = []) :
    ∀ blocks, v.simulateBlocks payload p choices = .ok blocks →
      ∀ b ∈ blocks, .glamsterdam ≤ b.record.fork ∨ b.record.block.transactions = [] := by
  intro blocks h
  refine simulateBlocks_forall _ h (fun _ _ _ _ _ _ _ _ _ _ _ _ hBlk =>
    .inr (simulateBlock_transactions hBlk rfl)) ?_
  intro plan hPlan x hx _ _ _ _ _ _ _ hBlk
  rcases hCalls plan hPlan x hx with hFork | hNil
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := simulateBlock_spec hBlk
    exact .inl hFork
  · exact .inr (simulateBlock_transactions hBlk hNil)

/-! ## No sender with code stops a simulated call -/

/-- A call whose sender is given never fails for the code of its sender.

The overrides give the sender at the index of the call, as a simulation does.

The rule on the code of a sender then never runs. -/
theorem applyTransaction_ne_senderNotEoa {fork : Fork} {env : Evm.BlockEnvironment fork}
    {index : Nat} {before : BodyOutput fork} {tx : Transaction} {overrides : BodyOverrides}
    {sender : Address} (hs : overrides.senders index = some sender) (i : Nat)
    (address : Address) :
    applyTransaction env index before tx overrides ≠
      .error (.invalidTransaction i (.senderNotEoa address)) := by
  rw [applyTransaction_unfold]
  rw [hs]
  cases hc : checkInclusion env.chainId env before.gas (.ofBlock before.block) tx (some sender)
      overrides.lifted with
  | error e =>
    -- The check fails with its own error, which is never the rule on the code of the sender.
    simp only [Except.mapError, bind, Except.bind, ne_eq, Except.error.injEq,
      BlockError.invalidTransaction.injEq, not_and]
    rintro - rfl
    exact checkInclusion_ne_senderNotEoa address hc
  | ok included =>
    -- Past the check, every failure is an abort, a state error or a trie error.
    intro h
    simp only [Except.mapError, bind, Except.bind] at h
    cases hp : processTransaction env before.block included tx overrides.precompiles
        overrides.lifted with
    | error e' => simp [hp] at h
    | ok out =>
      simp only [hp] at h
      cases hj :
          (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall out.state with
      | error e' => simp only [hj] at h; simp at h
      | ok body =>
        simp only [hj] at h
        split at h
        · simp [pure, Except.pure] at h
        · cases hr : State.stateRoot Cryptography.Hash.Keccak.keccak256
              body.blockState.applyChanges <;>
            simp [hr, Functor.map, Except.map, pure, Except.pure] at h

/-- The calls from index `n` on never fail for the code of a sender, when each has its sender. -/
private theorem foldlM_ne_senderNotEoa {fork : Fork} {env : Evm.BlockEnvironment fork}
    {overrides : BodyOverrides} (i : Nat) (address : Address) :
    ∀ (txs : List Transaction) (n : Nat) (init : BodyOutput fork),
    (∀ j, n ≤ j → j < n + txs.length → ∃ sender, overrides.senders j = some sender) →
    (txs.zipIdx n).foldlM (fun before (tx, index) => applyTransaction env index before tx overrides)
      init ≠ .error (.invalidTransaction i (.senderNotEoa address))
  | [], _, _, _ => nofun
  | tx :: rest, n, init, hs => by
    obtain ⟨sender, hSender⟩ := hs n (Nat.le_refl n) (by simp)
    simp only [List.zipIdx_cons, List.foldlM_cons, bind, Except.bind]
    cases hStep : applyTransaction env n init tx overrides with
    | error e =>
      rintro ⟨⟩
      exact applyTransaction_ne_senderNotEoa hSender i address hStep
    | ok mid =>
      exact foldlM_ne_senderNotEoa i address rest (n + 1) mid fun j hj hlt =>
        hs j (by omega) (by simp at hlt ⊢; omega)

/-- The calls of a body never fail for the code of a sender, when each call has its sender.

A simulated block runs its body with the sender of each of its calls. -/
theorem applyTransactions_ne_senderNotEoa {fork : Fork} {env : Evm.BlockEnvironment fork}
    {body : BodyState} {txs : List Transaction} {overrides : BodyOverrides}
    (hs : ∀ j < txs.length, ∃ sender, overrides.senders j = some sender) (i : Nat)
    (address : Address) :
    applyTransactions env body txs overrides ≠
      .error (.invalidTransaction i (.senderNotEoa address)) := by
  rw [applyTransactions_unfold]
  exact foldlM_ne_senderNotEoa i address txs 0 _ fun j _ hj => hs j (by simpa using hj)

/-! ## Agreement with the state transition -/

/-- A recovered sender passes the checks of a given sender, then the rule on its code. -/
private theorem checkSender_signed {fork : Fork} {state : State.TransactionState}
    -- The sender, the transaction, and whether the nonce check is skipped.
    {sender : Address} {tx : Transaction} {skip : Bool} :
    -- The check of a sender that a signature names is the following.
    checkSender fork state sender tx true skip = (do
      -- First the check of a sender that no signature names.
      checkSender fork state sender tx false skip
      -- Then the code of the sender, else the error that the state misses that code.
      let code ← (state.getAccountCode sender).mapError fun _ =>
        InclusionError.missingCode (state.getAccount sender).codeHash
      -- Then a sender with code fails, unless from Pectra its code is a valid delegation.
      failIf ((state.getAccount sender).codeHash ≠ State.EMPTY_CODE_HASH ∧
        !(fork ≥ .pectra ∧ Evm.isValidDelegation code)) (.senderNotEoa sender)) := by
  cases skip <;> simp [checkSender, bind_assoc]

/-- A check that recovers the sender is the check with that sender given, then the code rule. -/
private theorem checkInclusion_none_eq {fork : Fork} {chainId : UInt64}
    -- Take the environment, gas used, state, transaction, its sender and the lifted rules.
    {env : Evm.BlockEnvironment fork} {used : BlockGas} {state : State.TransactionState}
    {tx : Transaction} {sender : Address} {lifted : LiftedRules}
    -- The transaction signs no chain, or the chain `chainId`.
    (hChain : checkChainId fork chainId tx = .ok ())
    -- Its signature gives the sender `sender`.
    (hSender : recoverSender fork tx = .ok sender) :
    -- The check that recovers the sender is the following.
    checkInclusion chainId env used state tx none lifted = (do
      -- First it runs the check with `sender` given.
      let inc ← checkInclusion chainId env used state tx (some sender) lifted
      -- Then the code of the sender, else the error that the state misses that code.
      let code ← (state.getAccountCode sender).mapError fun _ =>
        InclusionError.missingCode (state.getAccount sender).codeHash
      -- Then a sender with code fails, unless from Pectra its code is a valid delegation.
      failIf ((state.getAccount sender).codeHash ≠ State.EMPTY_CODE_HASH ∧
        !(fork ≥ .pectra ∧ Evm.isValidDelegation code)) (.senderNotEoa sender)
      -- Then it returns the result of the check with `sender` given.
      pure inc) := by
  have hOk : (Except.ok () : Except InclusionError Unit) = pure () := rfl
  have hOkSender : (Except.ok sender : Except InclusionError Address) = pure sender := rfl
  unfold checkInclusion
  by_cases hg : fork ≥ .glamsterdam <;>
    simp [hg, hChain, hSender, Except.mapError, checkSender_signed, bind_assoc] <;>
    simp only [hOk, hOkSender, pure_bind, ite_self]

/-- When the check with the sender given passes, the real check agrees, or the code rule fails. -/
private theorem checkInclusion_none_of_some {fork : Fork} {chainId : UInt64}
    -- Take the environment, gas used, state, transaction, its sender and the lifted rules.
    {env : Evm.BlockEnvironment fork} {used : BlockGas} {state : State.TransactionState}
    {tx : Transaction} {sender : Address} {lifted : LiftedRules} {inc : Included}
    -- The transaction signs no chain, or the chain `chainId`.
    (hChain : checkChainId fork chainId tx = .ok ())
    -- Its signature gives the sender `sender`.
    (hSender : recoverSender fork tx = .ok sender)
    -- The check with `sender` given passes with `inc`.
    (h : checkInclusion chainId env used state tx (some sender) lifted = .ok inc) :
    -- The check that recovers the sender passes with `inc` too.
    checkInclusion chainId env used state tx none lifted = .ok inc ∨
      -- Or it fails with an error `e`.
      ∃ e, checkInclusion chainId env used state tx none lifted = .error e ∧
        -- That error is a sender with code, or a code that the state misses.
        (e = .senderNotEoa sender ∨ ∃ codeHash, e = .missingCode codeHash) := by
  rw [checkInclusion_none_eq hChain hSender, h]
  cases hc : state.getAccountCode sender with
  | error _ =>
    exact Or.inr ⟨.missingCode (state.getAccount sender).codeHash,
      by simp [Except.mapError, bind, Except.bind], Or.inr ⟨_, rfl⟩⟩
  | ok code =>
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure, failIf]
    by_cases hr : decide ((state.getAccount sender).codeHash ≠ State.EMPTY_CODE_HASH ∧
        (!decide (fork ≥ Fork.pectra ∧ Evm.isValidDelegation code = true)) = true) = true
    · simp only [hr, ↓reduceIte]
      exact Or.inr ⟨_, rfl, Or.inl rfl⟩
    · simp only [hr]
      exact Or.inl rfl

/-- A transaction that enters a simulated body enters a real one alike, or fails on sender code. -/
private theorem applyTransaction_signed {fork : Fork} {env : Evm.BlockEnvironment fork}
    -- Take the index, the outputs before and after, the transaction, its sender and the overrides.
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction} {sender : Address}
    {overrides : BodyOverrides}
    -- The simulation gives the sender `sender` at the index.
    (hs : overrides.senders index = some sender)
    -- It keeps each precompile.
    (hp : overrides.precompiles = some)
    -- It lifts only the cap on the gas limit of a transaction.
    (hl : overrides.lifted = { totalGasCap := true })
    -- The transaction signs no chain, or the chain `env.chainId`.
    (hChain : checkChainId fork env.chainId tx = .ok ())
    -- Its signature gives the sender `sender`.
    (hSender : recoverSender fork tx = .ok sender)
    -- Its gas limit is at most `2^32 - 1`.
    (hGas : tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT)
    -- The transaction without its signature enters the simulated body, which gives `after`.
    (h : applyTransaction env index before tx.unsigned overrides = .ok after) :
    -- The signed transaction enters the real body and gives `after` too.
    applyTransaction env index before tx = .ok after ∨
      -- Or it fails at the index with an error `e`.
      ∃ e, applyTransaction env index before tx = .error (.invalidTransaction index e) ∧
        -- That error is a sender with code, or a code that the state misses.
        (e = .senderNotEoa sender ∨ ∃ codeHash, e = .missingCode codeHash) := by
  rw [applyTransaction_unfold] at h ⊢
  rw [hs, hl, hp, checkInclusion_unsigned, checkInclusion_totalGasCap hGas] at h
  simp only [processTransaction_totalGasCap, processTransaction_unsigned,
    Transaction.type_unsigned] at h
  dsimp only
  cases hc : checkInclusion env.chainId env before.gas (.ofBlock before.block) tx (some sender) with
  | error e => simp [hc, Except.mapError, bind, Except.bind] at h
  | ok inc =>
    rw [hc] at h
    rcases checkInclusion_none_of_some hChain hSender hc with hEq | ⟨e, hEq, hP⟩
    · rw [hEq]
      exact Or.inl h
    · rw [hEq]
      exact Or.inr ⟨e, rfl, hP⟩

/-- Transactions that enter a simulated body enter a real one alike, or one fails on sender code. -/
private theorem foldlM_signed {fork : Fork} {env : Evm.BlockEnvironment fork}
    -- Take the overrides of the simulated body.
    {overrides : BodyOverrides} :
    -- The transactions, the first index `n`, and the outputs at the start and at the end.
    ∀ (txs : List Transaction) (n : Nat) (init out : BodyOutput fork),
    -- Each transaction, indexed from `n`, runs signed as unsigned, or fails on the sender's code.
    (∀ tx index, (tx, index) ∈ txs.zipIdx n → ∀ before after,
      applyTransaction env index before tx.unsigned overrides = .ok after →
      applyTransaction env index before tx = .ok after ∨
        ∃ e, applyTransaction env index before tx = .error (.invalidTransaction index e) ∧
          ((∃ s, overrides.senders index = some s ∧ e = .senderNotEoa s)
            ∨ ∃ codeHash, e = .missingCode codeHash)) →
    -- The transactions without their signatures run in the simulated body from `init` to `out`.
    ((txs.map Transaction.unsigned).zipIdx n).foldlM
      (fun before (tx, index) => applyTransaction env index before tx overrides) init = .ok out →
    -- The signed transactions run in the real body from `init` to `out` too.
    (txs.zipIdx n).foldlM (fun before (tx, index) => applyTransaction env index before tx) init =
        .ok out ∨
      -- Or the real run fails at an index `i` with an error `e`.
      ∃ i e, (txs.zipIdx n).foldlM
          (fun before (tx, index) => applyTransaction env index before tx) init =
          .error (.invalidTransaction i e) ∧
        -- That error is a sender with code that the simulation gives, or a code that is missing.
        ((∃ s, overrides.senders i = some s ∧ e = .senderNotEoa s)
          ∨ ∃ codeHash, e = .missingCode codeHash)
  | [], _, _, _, _, h => Or.inl h
  | tx :: txs, n, init, out, hStep, h => by
    simp only [List.map_cons, List.zipIdx_cons, List.foldlM_cons] at h ⊢
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    rcases hStep tx n List.mem_cons_self init mid hMid with hEq | ⟨e, hEq, hP⟩
    · rw [hEq]
      exact foldlM_signed txs (n + 1) mid out
        (fun tx index hm => hStep tx index (List.mem_cons_of_mem _ hm)) h
    · rw [hEq]
      exact Or.inr ⟨n, e, rfl, hP⟩

/-- A simulated body whose transactions agree with the real ones agrees with the real body. -/
private theorem applyBody_signed {fork : Fork} {config : ChainConfig}
    -- Take the environment, header, transactions, withdrawals, start state, overrides and output.
    {env : Evm.BlockEnvironment fork} {header : Header fork} {txs : List Transaction}
    {ws : Since .shapella fork (List Withdrawal)} {start : State.BlockState}
    {overrides : BodyOverrides} {output : BlockOutput fork}
    -- The simulation keeps the cap on the items of the block access list, as a real body does.
    (hCap : overrides.enforceItemCap = true)
    -- From each body state, the signed transactions run as unsigned, or one fails on sender code.
    (hT : ∀ body out, applyTransactions env body (txs.map Transaction.unsigned) overrides =
      .ok out → applyTransactions env body txs = .ok out ∨
        ∃ i e, applyTransactions env body txs = .error (.invalidTransaction i e) ∧
          ((∃ s, overrides.senders i = some s ∧ e = .senderNotEoa s)
            ∨ ∃ codeHash, e = .missingCode codeHash))
    -- The simulated body with the unsigned transactions gives `output`.
    (h : applyBody config env ⟨header, txs.map Transaction.unsigned, [], ws⟩ start overrides =
      .ok output) :
    -- The real body with the signed transactions gives `output` too.
    applyBody config env ⟨header, txs, [], ws⟩ start = .ok output ∨
      -- Or it fails at a transaction `i` with an error `e`.
      ∃ i e, applyBody config env ⟨header, txs, [], ws⟩ start = .error (.invalidTransaction i e) ∧
        -- That error is a sender with code that the simulation gives, or a code that is missing.
        ((∃ s, overrides.senders i = some s ∧ e = .senderNotEoa s)
          ∨ ∃ codeHash, e = .missingCode codeHash) := by
  rw [applyBody_unfold] at h ⊢
  rw [hCap] at h
  obtain ⟨state, hState, h⟩ := bind_ok_iff.mp h
  obtain ⟨body, hBody, h⟩ := bind_ok_iff.mp h
  obtain ⟨out, hOut, h⟩ := bind_ok_iff.mp h
  rw [List.length_map] at h
  rcases hT body out hOut with hEq | ⟨i, e, hEq, hP⟩
  · left
    simp only [hState, hBody, hEq, bind, Except.bind]
    exact h
  · right
    refine ⟨i, e, ?_, hP⟩
    simp only [hState, hBody, hEq, bind, Except.bind]

/-- Other transactions with the root `root` give the roots of an output with that root. -/
private theorem outputRoots_of_transactionsRoot {fork : Fork} {txs txs' : List Transaction}
    {ws : Since .shapella fork (List Withdrawal)} {output : BlockOutput fork}
    {post : State.State} {roots : OutputRoots} {root : Hash32}
    (h : outputRoots txs' ws output post = .ok roots) (hRoot : transactionsRoot txs = .ok root) :
    outputRoots txs ws output post = .ok { roots with transactionsRoot := root } := by
  have hTx : (transactionsRoot txs).mapError BlockError.trie = .ok root := by
    rw [hRoot]
    rfl
  rw [outputRoots_unfold] at h ⊢
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨postRoot, hPost, h⟩ := bind_ok_iff.mp h
  obtain ⟨receiptRoot, hReceipt, h⟩ := bind_ok_iff.mp h
  obtain ⟨withdrawalRoot, hWithdrawal, h⟩ := bind_ok_iff.mp h
  cases h
  simp only [hTx, hPost, hReceipt, hWithdrawal, bind, Except.bind, pure, Except.pure]

/-- Dropping the signature keeps the gas limit. -/
private theorem Transaction.gas_unsigned (tx : Transaction) : tx.unsigned.gas = tx.gas := by
  cases tx <;> rfl

/-- A check with the sender given that succeeds passes the validity rules and the gas rules. -/
private theorem checkInclusion_some_ok {fork : Fork} {chainId : UInt64}
    {env : Evm.BlockEnvironment fork} {used : BlockGas} {state : State.TransactionState}
    {tx : Transaction} {sender : Address} {inc : Included}
    (h : checkInclusion chainId env used state tx (some sender) = .ok inc) :
    validateTransaction fork inc.sender tx = .ok inc.intrinsicGas ∧
      checkBlockGas env used tx = .ok () := by
  unfold checkInclusion at h
  by_cases hg : fork ≥ .glamsterdam
  · simp only [hg, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, -, _, rfl, _, hv, ⟨⟩, hb, _, -, _, rfl, _, -, _, -, rfl⟩ := h
    exact ⟨mapError_ok_iff.mp hv, hb⟩
  · simp only [hg, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, hv, ⟨⟩, hb, _, -, _, rfl, _, -, _, -, _, rfl, _, -, _, -, rfl⟩ := h
    refine ⟨?_, hb⟩
    rw [validateTransaction_sender_of_lt_glamsterdam (Nat.lt_of_not_le hg) _ default]
    exact mapError_ok_iff.mp hv

/-- The flag of precompiles over delegations leaves the check of inclusion unchanged. -/
private theorem checkInclusion_precompilesOverDelegations {fork : Fork} {chainId : UInt64}
    {env : Evm.BlockEnvironment fork} {used : BlockGas} {state : State.TransactionState}
    {tx : Transaction} {known : Option Address} (overDelegations : Bool) :
    checkInclusion chainId env used state tx known
        { totalGasCap := true, precompilesOverDelegations := overDelegations } =
      checkInclusion chainId env used state tx known { totalGasCap := true } :=
  rfl

/-- Lifting the cap at `2^32 - 1` leaves a run with precompiles over delegations unchanged. -/
private theorem processTransaction_totalGasCap_overDelegations {fork : Fork}
    {env : Evm.BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {tx : Transaction} {precompiles : Address → Option Address} (overDelegations : Bool) :
    processTransaction env block included tx precompiles
        { totalGasCap := true, precompilesOverDelegations := overDelegations } =
      processTransaction env block included tx precompiles
        { precompilesOverDelegations := overDelegations } :=
  rfl

/-- A step of a simulated body keeps its execution gas and its state gas within the gas limit. -/
private theorem applyTransaction_simulated_gas {fork : Fork} {env : Evm.BlockEnvironment fork}
    -- Take the index, the outputs before and after, the transaction, its sender and the overrides.
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction} {sender : Address}
    {overrides : BodyOverrides} {overDelegations : Bool}
    -- The step has the sender `sender` given.
    (hs : overrides.senders index = some sender)
    -- It keeps each precompile.
    (hp : overrides.precompiles = some)
    -- It lifts only the gas limit cap of a transaction, and may run precompiles over delegations.
    (hl : overrides.lifted = { totalGasCap := true, precompilesOverDelegations := overDelegations })
    -- The gas limit of its transaction is at most `2^32 - 1`.
    (hGas : tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT)
    -- The execution gas before the step is at most the gas limit of the block.
    (hExecution : before.gas.execution ≤ env.gasLimit)
    -- The state gas before the step is at most the gas limit of the block.
    (hState : before.gas.state ≤ env.gasLimit)
    -- The step succeeds with `after`.
    (h : applyTransaction env index before tx overrides = .ok after) :
    -- The execution gas after the step is at most the gas limit.
    after.gas.execution ≤ env.gasLimit ∧
    -- The state gas after the step is at most the gas limit.
    after.gas.state ≤ env.gasLimit := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  have hIncluded := txRun.includedOk
  -- The simulation gives the sender, and lifts only the cap on gas, which the transaction meets.
  rw [hs, hl, checkInclusion_precompilesOverDelegations, checkInclusion_totalGasCap hGas]
    at hIncluded
  have hRun := txRun.outOk
  -- The simulation lifts only the cap on gas, and keeps each precompile.
  rw [hl, hp, processTransaction_totalGasCap_overDelegations] at hRun
  obtain ⟨hValid, hBlock⟩ := checkInclusion_some_ok hIncluded
  obtain ⟨hFits, hStateFits, -⟩ := checkBlockGas_ok_iff.mp hBlock
  -- The gas counts after the run are those before it, with those of the run added.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  dsimp only
  by_cases hGlam : .glamsterdam ≤ fork
  · have h1 := processTransaction_blockGas_execution_le_of_glamsterdam hGlam hValid hRun
    have h2 := processTransaction_blockGas_state_le_of_glamsterdam hGlam hRun
    have h3 := hStateFits hGlam
    constructor <;> omega
  · have hlt := Nat.lt_of_not_le hGlam
    rw [executionCapacity_of_lt hlt] at hFits
    have h1 := processTransaction_blockGas_execution_le_of_lt hlt
      (validateTransaction_ok hValid).2.1 hRun
    have h2 := processTransaction_blockGas_state_of_lt hlt hRun
    constructor <;> omega

/-- A simulated body keeps its execution gas and its state gas within the gas limit.

Each transaction has its sender given, and has a gas limit of at most `2^32 - 1`.

The body keeps each precompile and lifts only the cap on gas. -/
private theorem applyTransactions_simulated_gas {fork : Fork} {env : Evm.BlockEnvironment fork}
    {body : BodyState} {txs : List Transaction} {overrides : BodyOverrides}
    {out : BodyOutput fork} {overDelegations : Bool}
    -- Each transaction has its sender given.
    (hs : ∀ i < txs.length, ∃ sender, overrides.senders i = some sender)
    -- The body keeps each precompile.
    (hp : overrides.precompiles = some)
    -- It lifts only the cap on gas, and may run precompiles over delegations.
    (hl : overrides.lifted = { totalGasCap := true, precompilesOverDelegations := overDelegations })
    -- Each gas limit is at most `2^32 - 1`.
    (hGas : ∀ tx ∈ txs, tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT)
    -- The transactions run in the body to `out`.
    (h : applyTransactions env body txs overrides = .ok out) :
    -- The execution gas and the state gas of `out` are within the gas limit.
    out.gas.execution ≤ env.gasLimit ∧ out.gas.state ≤ env.gasLimit := by
  rw [applyTransactions_unfold] at h
  refine foldlM_ok_invariant_of_mem (fun before : BodyOutput fork =>
    before.gas.execution ≤ env.gasLimit ∧ before.gas.state ≤ env.gasLimit) ?_
    ⟨Nat.zero_le _, Nat.zero_le _⟩ h
  rintro before ⟨tx, index⟩ after hm ⟨hE, hS⟩ hStep
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hm
  obtain ⟨sender, hSender⟩ := hs index hi
  have hMem : tx ∈ txs := by
    rw [hx]
    exact List.getElem_mem hi
  exact applyTransaction_simulated_gas hSender hp hl (hGas tx hMem) hE hS hStep

/-- With validation and no overrides, a simulated block runs its calls under its default header. -/
private theorem simulateBlock_valid_header {chain chain' : BlockChain} {base : RecentBlock}
    -- Take the fork, the number, the time, the gas budgets, the calls and the block.
    {fork : Fork} {number time budget budget' : Nat} {calls : List GenericTransaction}
    {precompileCode : Bool} {b : SimulatedBlock}
    -- Simulating `calls` without overrides and with validation succeeds with `chain'` and `b`.
    (h : simulateBlock chain base fork number time { calls } true precompileCode budget =
      .ok (chain', budget', b)) :
    -- There are a parent, its hash, the filled calls with their senders, a result and a hash.
    ∃ (parent : RecentBlock) (parentHash : Hash32) (filled : List (Transaction × Address))
      (result : BodyResult fork) (hash : Hash32),
      -- The default header follows the last block `parent` of the chain.
      chain.recent.getLast? = some parent ∧
      -- The header of `parent` has the hash `parentHash`, the parent hash of the default header.
      simulatedHash (decide (.glamsterdam ≤ base.fork)) parent.header = .ok parentHash ∧
      -- With the senders, all precompiles and only the gas cap lifted, the body gives `result`.
      --
      -- BLOCKHASH reads `parentHash` for the parent where it differs from the hash of its header.
      --
      -- After a block set code at a precompile address, a precompile runs over a delegation.
      runBody chain ⟨simulatedHeader chain.config fork base parent parentHash number time {} true,
          filled.map (·.1), [], fun _ => []⟩
        { senders := ((filled.map (·.2))[·]?), precompiles := some,
          lifted := { totalGasCap := true, precompilesOverDelegations := precompileCode }
          parentHash := if decide (.glamsterdam ≤ base.fork) = true ∨ parent.fork < .glamsterdam
            then none else some parentHash } = .ok result ∧
      -- The block `b` holds the filled header, the calls, `hash`, the result and the senders.
      b = ⟨{ fork := fork
             block := ⟨fillHeader (simulatedHeader chain.config fork base parent parentHash number
               time {} true) result.output result.roots, filled.map (·.1), [], fun _ => []⟩
             hash := hash
             postState := result.postState
             receipts := result.output.receipts
             logs := result.output.logs }, decide (.glamsterdam ≤ base.fork), filled.map (·.2),
             result.output.transactionResults⟩ := by
  have hState : overrideState fork chain.state [] = chain.state := by
    simp [overrideState, applyOverrides]
  have hMoves : simulatedPrecompiles [] = some := by
    funext a
    rfl
  simp only [simulateBlock] at h
  split at h
  · rename_i parent hP
    simp only [bind_ok_iff, mapError_ok_iff] at h
    obtain ⟨_, -, parentHash, hph, _, -, _, -, _, -, filled, -, result, hResult, hash, -, hEq⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨-, -, rfl⟩ := hEq
    rw [hState, hMoves] at hResult
    exact ⟨parent, parentHash, filled.1, result, hash, hP, hph, hResult, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- From Paris on, a block without ommers that fits the size limit passes its checks. -/
private theorem checkBlock_of_checkHeaderWithoutSeal {fork : Fork} {config : ChainConfig}
    -- Take the recent blocks, the block and its parent.
    {recent : List RecentBlock} {block : Block fork Transaction} {parent : RecentBlock}
    -- The block fits the size limit.
    (hSize : (do validateBlockSize (← bodyItems block)) = .ok ())
    -- Its parent is the last recent block.
    (hParent : recent.getLast? = some parent)
    -- The parent is at a fork no later than its own.
    (hFork : parent.fork ≤ fork)
    -- The block is at Paris or later.
    (hParis : .paris ≤ fork)
    -- Its header passes the checks against that parent, under the blob schedule of the chain.
    (hHeader : checkHeaderWithoutSeal hFork parent.header block.header
      (Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
        block.header.timestamp.toNat) = .ok ())
    -- The block has no ommers.
    (hOmmers : block.ommers = []) :
    -- The block passes its checks, without the seal.
    checkBlock config false recent block = .ok () := by
  obtain ⟨items, hItems, hValid⟩ := bind_ok_iff.mp hSize
  have hNot : ¬fork < .paris := Nat.not_lt.mpr hParis
  simp only [checkBlock, hItems, hValid, hParent, hFork, ↓reduceDIte, Bool.false_eq_true,
    ↓reduceIte, hHeader, daoExtraDataValid, hNot, hOmmers, List.isEmpty_nil, bind, Except.bind]
  rfl

/-- With validation and no overrides, a simulated block passes the checks of a block.

Its calls must then be signed. -/
theorem checkBlock_simulateBlock {chain chain' : BlockChain} {base parent : RecentBlock}
    -- Take the fork, number, time, gas budgets, calls, the block and its signed form.
    {fork : Fork} {number time budget budget' : Nat} {calls : List GenericTransaction}
    {precompileCode : Bool} {b : SimulatedBlock} {txs : List Transaction} {root : Hash32}
    -- Simulating `calls` without overrides and with validation succeeds with `chain'` and `b`.
    (h : simulateBlock chain base fork number time { calls } true precompileCode budget =
      .ok (chain', budget', b))
    -- The parent must be the last block of the chain.
    (hParent : chain.recent.getLast? = some parent)
    -- The parent keeps the hash of a real header: the block has a slot, or the parent is older.
    (hSlot : b.slot = true ∨ parent.fork < .glamsterdam)
    -- The parent is from London on.
    (hLondon : .london ≤ parent.fork)
    -- The parent is at a fork no later than the block's.
    (hParentFork : parent.fork ≤ fork)
    -- The block is from Paris on.
    (hParis : .paris ≤ fork)
    -- The block is one number above the parent.
    (hNumber : number = parent.header.number + 1)
    -- The block is later in time than the parent.
    (hTime : parent.header.timestamp.toNat < time)
    -- Its time fits the 256 bits of the header.
    (hTimeBits : time < 2 ^ 256)
    -- The parent's gas limit must be at least 5,000, the least that the gas limit rule allows.
    (hGasLimit : Fees.GasLimit.LIMIT_MINIMUM ≤ parent.header.gasLimit)
    -- Each transaction that the block takes is the signed form of a call.
    (hUnsigned : txs.map Transaction.unsigned = b.record.block.transactions)
    -- Each transaction has a gas limit of at most `2^32 - 1`.
    (hGas : ∀ tx ∈ txs, tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT)
    -- The block, with any transactions root, must fit the size limit.
    (hSize : (do validateBlockSize (← bodyItems (b.withTransactions txs root))) = .ok ()) :
    -- The block with `txs` and `root` passes the checks of a block, without the seal.
    checkBlock chain.config false chain.recent (b.withTransactions txs root) = .ok () := by
  rw [(simulateBlock_links h).2.1] at hSlot
  obtain ⟨parent', parentHash, filled, result, hash, hP, hph, hRun, rfl⟩ :=
    simulateBlock_valid_header h
  rw [hParent, Option.some.injEq] at hP
  subst hP
  -- The parent hash is the hash of the header of the parent.
  rw [simulatedHash_of_hash hSlot] at hph
  have hUsed : result.output.gas.gasUsed ≤ parent.header.gasLimit := by
    have hU : txs.map Transaction.unsigned = filled.map (·.1) := hUnsigned
    rw [runBody_unfold] at hRun
    obtain ⟨hashes, -, hRun⟩ := bind_ok_iff.mp hRun
    obtain ⟨output, hOutput, hRun⟩ := bind_ok_iff.mp hRun
    obtain ⟨roots, -, hRun⟩ := bind_ok_iff.mp hRun
    cases hRun
    obtain ⟨-, body, out, -, -, hTxs, hOut⟩ := applyBody_toBodyOutput hOutput
    have hGasEq : output.gas = out.gas := (congrArg BodyOutput.gas hOut).trans rfl
    have hs : ∀ i < (filled.map (·.1)).length,
        ∃ sender, (filled.map (·.2))[i]? = some sender := fun i hi =>
      ⟨_, List.getElem?_eq_getElem (by simpa using hi)⟩
    have hGas' : ∀ tx ∈ filled.map (·.1),
        tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT := by
      intro tx hm
      rw [← hU, List.mem_map] at hm
      obtain ⟨t, ht, rfl⟩ := hm
      rw [Transaction.gas_unsigned]
      exact hGas t ht
    obtain ⟨hE, hS⟩ := applyTransactions_simulated_gas hs rfl rfl hGas' hTxs
    dsimp only
    rw [hGasEq, BlockGas.gasUsed]
    exact Nat.max_le.mpr ⟨hE, hS⟩
  refine checkBlock_of_checkHeaderWithoutSeal hSize hParent hParentFork hParis ?_ rfl
  rw [checkHeaderWithoutSeal_eq_ok_iff]
  dsimp only [SimulatedBlock.withTransactions, fillHeader, simulatedHeader]
  have hT : (BitVec.ofNat 256 time).toNat = time := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTimeBits]
  refine ⟨fun _ => hLondon, by omega, fun hD hL => ?_, hUsed, ?_, fun _ => rfl,
    by rw [hT]; exact hTime, hNumber, by simp, fun h => absurd h (Nat.not_lt.mpr hParis),
    fun _ => ⟨by simp only [ge_iff_le, hParis, ↓reduceIte], rfl, rfl⟩, hph⟩
  · -- The simulation checked that the excess that the parent gives fits 64 bits.
    have hle := simulateBlock_excess_lt h hParent
    have hx : childExcessBlobGas chain.config fork parent.header number time =
        expectedExcessBlobGas hL hD parent.header
          (Fees.BlobBaseFee.chainBlobSchedule chain.config fork number time) := by
      simp only [childExcessBlobGas, hD, hL, ↓reduceDIte]
    rw [hx] at hle
    simp only [hT, hx]
    exact UInt64.toNat_ofNat_of_lt' hle
  · have hNot : ¬(parent.fork < .london ∧ .london ≤ fork) := fun h => absurd hLondon
      (Nat.not_le.mpr h.1)
    simp only [Option.getD_none, Fees.GasLimit.checkGasLimitAcross,
      Fees.GasLimit.parentGasLimitForCheck, hNot, ↓reduceIte, Fees.GasLimit.checkGasLimit,
      Fees.GasLimit.LIMIT_ADJUSTMENT_FACTOR, Fees.GasLimit.LIMIT_MINIMUM, Bool.and_eq_true,
      decide_eq_true_eq]
    simp only [Fees.GasLimit.LIMIT_MINIMUM] at hGasLimit
    exact ⟨by omega, decide_eq_true hGasLimit⟩

/-- When a block passes its checks and its body fails, its transition fails with that error. -/
private theorem stateTransition_of_runBody_error {fork : Fork} {chain : BlockChain}
    -- The block, whether the seal is checked, and an error.
    {block : Block fork Transaction} {checkSeal : Bool} {e : BlockError}
    -- The fork is the active fork at the number and time of the block.
    (hActive :
      chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork)
    -- The block passes its checks.
    (hCheck : checkBlock chain.config checkSeal chain.recent block = .ok ())
    -- The run of its body fails with `e`.
    (hBody : runBody chain block = .error e) :
    -- The transition of the block fails with `e`.
    stateTransition chain block checkSeal = .error e := by
  simp only [stateTransition_unfold, hActive, ↓reduceIte, hCheck, hBody, bind, Except.bind]

/-- A simulated block agrees with the state transition, or a sender has code or lacks it. -/
private theorem stateTransition_of_simulateBlock_or {chain chain' : BlockChain} {base : RecentBlock}
    -- Take the fork, number, time, gas budgets, calls, the block and its signed form.
    {fork : Fork} {number time budget budget' : Nat} {calls : List GenericTransaction}
    {b : SimulatedBlock} {txs : List Transaction} {root : Hash32}
    -- Simulating `calls` without overrides and with validation succeeds with `chain'` and `b`.
    --
    -- No earlier block of the request set code at a precompile address.
    (h : simulateBlock chain base fork number time { calls } true false budget =
      .ok (chain', budget', b))
    -- The fork must be the active fork at the number and time of the block.
    (hFork : chain.config.activeFork b.record.block.header.number
      b.record.block.header.timestamp.toNat = some b.record.fork)
    -- The calls must be the transactions without their signatures.
    (hUnsigned : txs.map Transaction.unsigned = b.record.block.transactions)
    -- Each signature must give the sender of its call, and sign no chain or the config's chain.
    (hSenders : ∀ p ∈ txs.zip b.senders, recoverSender b.record.fork p.1 = .ok p.2 ∧
      checkChainId b.record.fork chain.config.chainId p.1 = .ok ())
    -- Each gas limit must be at most `2^32 - 1`.
    (hGas : ∀ tx ∈ txs, tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT)
    -- The blob gas must fit the 64 bits of the header.
    (hBlob : (txs.map Transactions.calculateTotalBlobGas).sum < 2 ^ 64)
    -- The root is that of the signed transactions.
    (hRoot : transactionsRoot txs = .ok root)
    -- The block with those transactions and that root passes the checks of a block.
    (hCheck : checkBlock chain.config false chain.recent (b.withTransactions txs root) = .ok ())
    -- The parent must be the last block of the chain.
    {parent : RecentBlock} (hParent : chain.recent.getLast? = some parent)
    -- The parent keeps the hash of a real header: the block has a slot, or the parent is older.
    (hSlot : b.slot = true ∨ parent.fork < .glamsterdam) :
    -- The transition succeeds with the state after the simulated block.
    stateTransition chain (b.withTransactions txs root) false = .ok b.record.postState ∨
      -- Or it fails at a transaction `i` with an error `e`.
      ∃ i e, stateTransition chain (b.withTransactions txs root) false =
          .error (.invalidTransaction i e) ∧
        -- That error is a sender with code that the block records, or a code that is missing.
        ((∃ s, b.senders[i]? = some s ∧ e = .senderNotEoa s)
          ∨ ∃ codeHash, e = .missingCode codeHash) := by
  -- Unlike the theorem below, this one takes the block check itself, and no codes of the state.
  rw [(simulateBlock_links h).2.1] at hSlot
  obtain ⟨parent', parentHash, filled, result, hash, hP, -, hRun, rfl⟩ :=
    simulateBlock_valid_header h
  rw [hParent, Option.some.injEq] at hP
  subst hP
  -- BLOCKHASH reads the hash of the header of the parent, as in a real block.
  rw [ite_eq_left hSlot] at hRun
  dsimp only at hFork hUnsigned hSenders hCheck ⊢
  -- Name the default header, the header that the block runs under.
  generalize simulatedHeader chain.config fork base parent parentHash number time {} true =
    header at hRun hFork hCheck ⊢
  have hLen : (filled.map (·.2)).length = txs.length := by
    have := congrArg List.length hUnsigned
    simp only [List.length_map] at this ⊢
    omega
  rw [← hUnsigned] at hRun
  rw [runBody_unfold] at hRun
  obtain ⟨hashes, hHashes, hRun⟩ := bind_ok_iff.mp hRun
  obtain ⟨output, hOutput, hRun⟩ := bind_ok_iff.mp hRun
  obtain ⟨roots, hRoots, hRun⟩ := bind_ok_iff.mp hRun
  cases hRun
  dsimp only at hOutput hRoots
  have hTxs : ∀ body out, applyTransactions (blockEnvironment chain.config hashes header) body
      (txs.map Transaction.unsigned)
      { senders := ((filled.map (·.2))[·]?), lifted := { totalGasCap := true } } = .ok out →
      applyTransactions (blockEnvironment chain.config hashes header) body txs = .ok out ∨
        ∃ i e, applyTransactions (blockEnvironment chain.config hashes header) body txs =
            .error (.invalidTransaction i e) ∧
          ((∃ s, (filled.map (·.2))[i]? = some s ∧ e = .senderNotEoa s)
            ∨ ∃ codeHash, e = .missingCode codeHash) := by
    intro body out hT
    refine foldlM_signed txs 0 _ out (fun tx index hm before after hA => ?_) hT
    obtain ⟨hi, hx⟩ := List.mem_zipIdx' hm
    rw [hx] at hA ⊢
    have hi' : index < (filled.map (·.2)).length := hLen ▸ hi
    have hp : (txs[index], (filled.map (·.2))[index]) ∈ txs.zip (filled.map (·.2)) := by
      have := List.getElem_mem (l := txs.zip (filled.map (·.2))) (n := index)
        (by simp only [List.length_zip, List.length_map] at hi' ⊢; omega)
      simpa only [List.getElem_zip] using this
    obtain ⟨hS, hC⟩ := hSenders _ hp
    have hs : (filled.map (·.2))[index]? = some (filled.map (·.2))[index] :=
      List.getElem?_eq_getElem hi'
    rcases applyTransaction_signed hs rfl rfl hC hS (hGas _ (List.getElem_mem hi)) hA with
      hEq | ⟨e, hEq, hP⟩
    · exact Or.inl hEq
    · refine Or.inr ⟨e, hEq, ?_⟩
      rcases hP with rfl | hP
      · exact Or.inl ⟨_, hs, rfl⟩
      · exact Or.inr hP
  rcases applyBody_signed rfl hTxs hOutput with hReal | ⟨i, e, hErr, hP⟩
  · left
    have hBody : runBody chain (⟨header, txs, [], fun _ => []⟩ : Block fork Transaction) =
        .ok ⟨output, { roots with transactionsRoot := root }⟩ := by
      rw [runBody_unfold]
      simp only [BodyOverrides.blockHashes_default, hHashes, hReal,
        outputRoots_of_transactionsRoot hRoots hRoot, bind, Except.bind, pure, Except.pure]
    obtain ⟨run, hOutput⟩ := applyBody_steps hReal
    have hb : output.gas.blob < 2 ^ 64 := by
      -- The gas counts of the output are those of its transactions.
      rw [hOutput, show run.result.gas = run.txs.gas from rfl,
        applyTransactions_blob_eq_sum run.txsOk]
      exact hBlob
    have hw : .shapella ≤ fork → roots.withdrawalsRoot.isSome := fun hs => by
      obtain ⟨r, -, hr⟩ := outputRoots_withdrawals hs hRoots
      simp [hr]
    have ha : .glamsterdam ≤ fork → output.accessListHash.isSome := fun hg => by
      obtain ⟨v, hv, -⟩ := applyBody_accessListHash hReal hg
      simp [hv]
    exact stateTransition_of_runBody (result := ⟨output, { roots with transactionsRoot := root }⟩)
      hFork hCheck (Eq.trans rfl hBody)
      (outputChecks_fillHeader (header := header) (roots := { roots with transactionsRoot := root })
        hb hw ha)
  · right
    refine ⟨i, e, ?_, hP⟩
    have hBody : runBody chain (⟨header, txs, [], fun _ => []⟩ : Block fork Transaction) =
        .error (.invalidTransaction i e) := by
      rw [runBody_unfold]
      simp only [BodyOverrides.blockHashes_default, hHashes, hErr, bind, Except.bind]
    exact stateTransition_of_runBody_error hFork hCheck (Eq.trans rfl hBody)

/-- Without overrides, a validated block agrees with the transition, but for [EIP-3607][eip].

This holds only after a parent with the hash of a real header.

[eip]: https://eips.ethereum.org/EIPS/eip-3607#specification -/
theorem stateTransition_of_simulateBlock {chain chain' : BlockChain} {base : RecentBlock}
    -- Take the fork, number, time, gas budgets, calls, the block and its signed form.
    {fork : Fork} {number time budget budget' : Nat} {calls : List GenericTransaction}
    {precompileCode : Bool} {b : SimulatedBlock} {txs : List Transaction} {root : Hash32}
    -- Simulating `calls` without overrides and with validation succeeds with `chain'` and `b`.
    (h : simulateBlock chain base fork number time { calls } true precompileCode budget =
      .ok (chain', budget', b))
    -- No earlier block of the request set code at a precompile address.
    --
    -- After one did, a precompile runs over a delegation there, which a block never does.
    (hNoPrecompileCode : precompileCode = false)
    -- The fork must be the active fork at the number and time of the block.
    (hFork : chain.config.activeFork b.record.block.header.number
      b.record.block.header.timestamp.toNat = some b.record.fork)
    -- The calls must be the transactions without their signatures.
    (hUnsigned : txs.map Transaction.unsigned = b.record.block.transactions)
    -- Each signature must give the sender of its call, and sign no chain or the config's chain.
    (hSenders : ∀ p ∈ txs.zip b.senders, recoverSender b.record.fork p.1 = .ok p.2 ∧
      checkChainId b.record.fork chain.config.chainId p.1 = .ok ())
    -- Each gas limit must be at most `2^32 - 1`, the cap from Glamsterdam that a simulation lifts.
    (hGas : ∀ tx ∈ txs, tx.gas.toNat ≤ Evm.GasCosts.TX_MAX_TOTAL_GAS_LIMIT)
    -- The blob gas must fit the 64 bits of the header; a chain's large blob schedule allows more.
    (hBlob : (txs.map Transactions.calculateTotalBlobGas).sum < 2 ^ 64)
    -- The root is that of the signed transactions.
    (hRoot : transactionsRoot txs = .ok root)
    -- The parent must be the last block of the chain.
    {parent : RecentBlock} (hParent : chain.recent.getLast? = some parent)
    -- The parent keeps the hash of a real header: the block has a slot, or the parent is older.
    (hSlot : b.slot = true ∨ parent.fork < .glamsterdam)
    -- The parent is from London on.
    (hLondon : .london ≤ parent.fork)
    -- The parent is at a fork no later than the block's.
    (hParentFork : parent.fork ≤ fork)
    -- The block is from Paris on.
    (hParis : .paris ≤ fork)
    -- The block is one number above the parent.
    (hNumber : number = parent.header.number + 1)
    -- The block is later in time than the parent.
    (hTime : parent.header.timestamp.toNat < time)
    -- Its time fits the 256 bits of the header.
    (hTimeBits : time < 2 ^ 256)
    -- The parent's gas limit must be at least 5,000, the least that the gas limit rule allows.
    (hGasLimit : Fees.GasLimit.LIMIT_MINIMUM ≤ parent.header.gasLimit)
    -- The block with those transactions and root must fit the size limit, which signatures change.
    (hSize : (do validateBlockSize (← bodyItems (b.withTransactions txs root))) = .ok ())
    -- The state must hold the code of each of its accounts.
    (available : chain.state.HasCodes) :
    -- The transition succeeds with the state after the simulated block.
    stateTransition chain (b.withTransactions txs root) false = .ok b.record.postState ∨
      -- Or the simulated block records the sender `s` of the call at index `i`.
      ∃ i s, b.senders[i]? = some s ∧
        -- The transition fails there as `s` has code, by EIP-3607, which the simulation skips.
        stateTransition chain (b.withTransactions txs root) false =
          .error (.invalidTransaction i (.senderNotEoa s)) := by
  subst hNoPrecompileCode
  have hCheck := checkBlock_simulateBlock h hParent hSlot hLondon hParentFork hParis hNumber hTime
    hTimeBits hGasLimit hUnsigned hGas hSize
  -- The block with those transactions has the gas used, roots and logs Bloom of the simulated one.
  rcases stateTransition_of_simulateBlock_or h hFork hUnsigned hSenders hGas hBlob hRoot
    hCheck hParent hSlot with ok | ⟨i, e, he, hE⟩
  · exact .inl ok
  · rcases hE with ⟨s, hs, rfl⟩ | ⟨c, rfl⟩
    · exact .inr ⟨i, s, hs, he⟩
    · exact absurd he (stateTransition_ne_invalidTransaction_missingCode _ _ _ available i c)

/-! ## The overrides of zero slots -/

section ZeroSlots

open EthLib.Execution.State (State EMPTY_ACCOUNT)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- A fold removes the account and the storage of an address that start empty. -/
private theorem foldl_drops {α : Type} {a : Address} (F : State → Address × α → State)
    -- An entry of another address leaves the account and the storage of `a`.
    (keep : ∀ s x, x.1 ≠ a →
      (F s x).accounts[a]? = s.accounts[a]? ∧ (F s x).storage[a]? = s.storage[a]?)
    -- No entry restores an account or a storage of `a` that is gone.
    (stay : ∀ s x, s.accounts[a]? = none → s.storage[a]? = none →
      (F s x).accounts[a]? = none ∧ (F s x).storage[a]? = none)
    -- An entry of `a` removes the empty account and the empty storage of `a`.
    (drop : ∀ s x, x.1 = a → s.accounts[a]? = some EMPTY_ACCOUNT → s.storage[a]? = some ∅ →
      (F s x).accounts[a]? = none ∧ (F s x).storage[a]? = none)
    -- Take the entries of the fold.
    (l : List (Address × α))
    -- Some entry names `a`.
    (hl : a ∈ l.map (·.1))
    -- Take the state at the start.
    (s : State)
    -- The account of `a` starts empty.
    (h0 : s.accounts[a]? = some EMPTY_ACCOUNT)
    -- The storage of `a` starts empty.
    (h1 : s.storage[a]? = some ∅) :
    -- After the fold, `a` has no account.
    (l.foldl F s).accounts[a]? = none ∧
    -- After the fold, `a` has no storage.
    (l.foldl F s).storage[a]? = none := by
  -- Once dropped, the entries stay out for the rest of the fold.
  have out : ∀ (l : List (Address × α)) (s : State), s.accounts[a]? = none →
      s.storage[a]? = none →
      (l.foldl F s).accounts[a]? = none ∧ (l.foldl F s).storage[a]? = none := by
    intro l
    induction l with
    | nil => exact fun s h0 h1 => ⟨h0, h1⟩
    | cons x l ih =>
      intro s h0 h1
      obtain ⟨k0, k1⟩ := stay s x h0 h1
      exact ih _ k0 k1
  induction l generalizing s with
  | nil => simp at hl
  | cons x l ih =>
    rw [List.foldl_cons]
    by_cases hx : x.1 = a
    · obtain ⟨k0, k1⟩ := drop s x hx h0 h1
      exact out l _ k0 k1
    · obtain ⟨k0, k1⟩ := keep s x hx
      have hl' : a ∈ l.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with hl | hl
        · exact absurd hl.symm hx
        · exact hl
      exact ih hl' _ (k0.trans h0) (k1.trans h1)

/-- From Spurious Dragon, an override of only zero slots creates no account and no storage. -/
theorem overrideState_zero_slots {fork : Fork}
    -- The fork is Spurious Dragon or later.
    (hf : .spuriousDragon ≤ fork)
    -- Take the state before and the overrides of the block.
    {before : State}
    {overrides : List (Address × AccountOverride)}
    -- The overrides name each address at most once.
    (hnodup : (overrides.map (·.1)).Nodup)
    -- Take the address `a` and its override `o`.
    {a : Address} {o : AccountOverride}
    -- The override `o` of `a` is among the overrides.
    (hmem : (a, o) ∈ overrides)
    -- The address has no account before.
    (hacc : before.accounts[a]? = none)
    -- The override sets no nonce, or a zero nonce.
    (hn : o.nonce.getD 0 = 0)
    -- It sets no balance, or a zero balance.
    (hb : o.balance.getD 0 = 0)
    -- Any code that it sets has the hash of the empty code.
    (hc : ∀ c ∈ o.code, keccak256 c = State.EMPTY_CODE_HASH)
    -- Take the slots of the override.
    {slots : List (Bytes32 × U256)}
    -- The slots come from `state`, or from `stateDiff` over an empty storage.
    (hs : o.storage = some (.full slots) ∨
      o.storage = some (.diff slots) ∧ before.storage.getD a ∅ = ∅)
    -- Each slot is set to zero.
    (hz : ∀ p ∈ slots, p.2 = 0) :
    -- After the overrides, `a` has no account.
    (overrideState fork before overrides).accounts[a]? = none ∧
      -- After the overrides, `a` has no storage.
      (overrideState fork before overrides).storage[a]? = none := by
  -- The override of the address alone creates the empty account, with the empty storage.
  obtain ⟨st, hst, happly⟩ :
      ∃ st, o.storage = some st ∧ st.apply (before.storage.getD a ∅) = ∅ := by
    rcases hs with h | ⟨h, he⟩
    · exact ⟨_, h, StorageOverride.apply_full_zero_slots hz _⟩
    -- Over the empty storage, `stateDiff` writes as `state` does.
    · exact ⟨_, h, by rw [he]; exact StorageOverride.apply_full_zero_slots hz ∅⟩
  have hchg : o.changesState = true := by simp [AccountOverride.changesState, hst]
  obtain ⟨m0, m1⟩ := applyOverrides_mem_maps before hnodup hmem
  have h0 : (applyOverrides before overrides).accounts[a]? = some EMPTY_ACCOUNT := by
    rw [m0]
    have hcode : (o.code.map keccak256).getD State.EMPTY_CODE_HASH = State.EMPTY_CODE_HASH := by
      cases hco : o.code with
      | none => rfl
      | some c => exact hc c hco
    simp only [applyAccountOverride, hchg, ite_true, State.getAccountOptional, hacc,
      Option.getD_none, Std.ExtTreeMap.getElem?_insert_self]
    cases hno : o.nonce <;> cases hba : o.balance <;> simp_all [EMPTY_ACCOUNT]
  have h1 : (applyOverrides before overrides).storage[a]? = some ∅ := by
    rw [m1]
    simp [applyAccountOverride, hchg, hst, happly]
  unfold overrideState
  dsimp only
  split
  next hlt => exact absurd hlt (Std.not_lt.mpr hf)
  refine foldl_drops _ ?_ ?_ ?_ overrides (List.mem_map_of_mem hmem) _ h0 h1
  -- An entry of another address keeps the account and the storage of this one.
  · rintro s ⟨a', o'⟩ ha'
    dsimp only at ha' ⊢
    split
    · split
      · simp [Std.ExtTreeMap.getElem?_erase, ha']
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  -- No entry brings back an account or a storage that is gone.
  · rintro s ⟨a', o'⟩ hs0 hs1
    dsimp only
    split
    · split
      · simp [Std.ExtTreeMap.getElem?_erase, hs0, hs1]
      · exact ⟨hs0, hs1⟩
    · exact ⟨hs0, hs1⟩
  -- The entry of this address removes the empty account that it created.
  · rintro s ⟨a', o'⟩ ha' hs0 hs1
    dsimp only at ha' ⊢
    subst ha'
    simp [hacc, hs0, hs1, EMPTY_ACCOUNT, Std.ExtTreeMap.getD_eq_getD_getElem?]

end ZeroSlots

section Replay

/-- One accepted call of a block appends the transaction it ran, and charges the gas it used.

The call runs from the sender that it names, or from the zero address. -/
private theorem fillCall_step {fork : Fork} {env : Evm.BlockEnvironment fork}
    {validation precompileCode : Bool}
    {precompiles : Address → Option Address} {before after : BodyOutput fork}
    {filled out : List (Transaction × Address)} {budget remaining : Nat}
    {call : GenericTransaction} {index : Nat}
    -- The call fills, runs and is charged, with the output, the pairs and the budget after it.
    (ok : fillCall env validation precompileCode precompiles (before, filled, budget)
      (call, index) = .ok (after, out, remaining)) :
    -- One pair of a transaction and the sender of the call is appended.
    ∃ tx, out = filled ++ [(tx, call.sender.getD (Vector.replicate 20 0))] ∧
      -- That transaction, from that sender, runs under the hash guard to the output after.
      applyTransactionWith hashGuardedBody env index before tx
        { senders := fun _ => some (call.sender.getD (Vector.replicate 20 0)), precompiles
          lifted := simulateLifted validation precompileCode } = .ok after ∧
      -- The budget falls by exactly the gas that the receipts gain.
      remaining + after.cumulativeGasUsed = budget + before.cumulativeGasUsed := by
  unfold fillCall at ok
  dsimp only at ok
  -- With validation, a check of the named gas comes first, and it changes nothing else.
  have tail : ∀ tx? : Except Serialization.JsonRpc.RpcError Transaction, ∀ sender : Address,
      (do
        let tx ← tx?
        let ran ← (applyTransactionWith hashGuardedBody env index before tx
          { senders := fun _ => some sender, precompiles
            lifted := simulateLifted validation precompileCode }).mapError simulateBlockError
        ensure (ran.cumulativeGasUsed - before.cumulativeGasUsed ≤ budget)
          (clientLimitExceeded.toRpcError (some "gas budget exceeded"))
        return (ran, filled ++ [(tx, sender)],
          budget - (ran.cumulativeGasUsed - before.cumulativeGasUsed))) =
        .ok (after, out, remaining) →
      ∃ tx, out = filled ++ [(tx, sender)] ∧
        applyTransactionWith hashGuardedBody env index before tx
          { senders := fun _ => some sender, precompiles,
            lifted := simulateLifted validation precompileCode } =
          .ok after ∧
        remaining + after.cumulativeGasUsed = budget + before.cumulativeGasUsed := by
    intro tx? sender h
    obtain ⟨tx, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨ran, applied, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, fits, h⟩ := bind_ok_iff.mp h
    have success := mapError_ok_iff.mp applied
    have grows := applyTransactionWith_cumulativeGasUsed_le success
    have bound := ensure_ok_iff.mp fits
    cases h
    exact ⟨tx, rfl, success, by omega⟩
  split at ok
  · obtain ⟨_, _, h⟩ := bind_ok_iff.mp ok
    exact tail _ _ h
  · exact tail _ _ ok

/-- Fill the calls from position `index` on, after earlier pairs that already replay.

Then all the pairs replay, and the budget plus the gas of the receipts keeps its value. -/
private theorem fillCall_foldlM_replay {fork : Fork} {env : Evm.BlockEnvironment fork}
    {validation precompileCode : Bool} {precompiles : Address → Option Address}
    {initial : BodyOutput fork}
    {total : Nat} (calls : List GenericTransaction) (index : Nat) (before : BodyOutput fork)
    (front : List (Transaction × Address)) (budget : Nat)
    (final : BodyOutput fork × List (Transaction × Address) × Nat)
    -- The earlier pairs replay from `initial` to the output `before`.
    (replayed : front.zipIdx.foldlM (fun before entry =>
        applyTransactionWith hashGuardedBody env entry.2 before entry.1.1
          { senders := fun _ => some entry.1.2, precompiles,
            lifted := simulateLifted validation precompileCode })
        initial = .ok before)
    -- The next call is at the position after the earlier pairs.
    (frontLength : front.length = index)
    -- The budget plus the gas of the receipts is `total`.
    (balance : budget + before.cumulativeGasUsed = total)
    -- Filling the calls from there succeeds with `final`.
    (ran : (calls.zipIdx index).foldlM (fillCall env validation precompileCode precompiles)
      (before, front, budget) = .ok final) :
    -- All the pairs replay from `initial` to the final output.
    final.2.1.zipIdx.foldlM (fun before entry =>
        applyTransactionWith hashGuardedBody env entry.2 before entry.1.1
          { senders := fun _ => some entry.1.2, precompiles,
            lifted := simulateLifted validation precompileCode })
        initial = .ok final.1 ∧
      -- The budget left plus the final gas of the receipts is still `total`.
      final.2.2 + final.1.cumulativeGasUsed = total := by
  induction calls generalizing before index front budget with
  | nil =>
    simp only [List.zipIdx_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst final
    exact ⟨replayed, balance⟩
  | cons call calls ih =>
    rw [List.zipIdx_cons, List.foldlM_cons] at ran
    obtain ⟨⟨after, out, remaining⟩, stepped, continued⟩ := bind_ok_iff.mp ran
    obtain ⟨tx, rfl, applied, charged⟩ := fillCall_step stepped
    have extended :
        (front ++ [(tx, call.sender.getD (Vector.replicate 20 0))]).zipIdx.foldlM
          (fun before entry => applyTransactionWith hashGuardedBody env entry.2 before entry.1.1
            { senders := fun _ => some entry.1.2, precompiles
              lifted := simulateLifted validation precompileCode })
          initial = .ok after := by
      simp only [List.zipIdx_append, List.foldlM_append, replayed, Nat.zero_add, frontLength,
        List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, bind, Except.bind,
        pure, Except.pure, applied]
    exact ih (index + 1) after _ remaining extended (by simp [frontLength])
      (charged.trans balance) continued

/-- Of its overrides, a transaction step reads only its sender, the precompiles and lifted rules. -/
private theorem applyTransactionWith_congr_overrides {fork : Fork}
    {obs : BodyObserver (Except Evm.EvmError) (Except BlockError) fork}
    {env : Evm.BlockEnvironment fork} {index : Nat} {before : BodyOutput fork}
    {tx : Transaction} {overrides overrides' : BodyOverrides}
    -- Both give the same sender at the index of the step.
    (sender : overrides.senders index = overrides'.senders index)
    -- Both keep the same precompiles.
    (same : overrides.precompiles = overrides'.precompiles)
    -- Both lift the same rules.
    (lifted : overrides.lifted = overrides'.lifted) :
    -- The step gives the same result under both.
    applyTransactionWith obs env index before tx overrides =
      applyTransactionWith obs env index before tx overrides' := by
  unfold applyTransactionWith
  rw [sender, same, lifted]

/-- The calls of a block, once filled, run as a body under the hash guard.

The budget falls by exactly the gas of the receipts of that run. -/
theorem fillCalls_replay {fork : Fork} {env : Evm.BlockEnvironment fork}
    {validation precompileCode : Bool}
    {precompiles : Address → Option Address} {body : BodyState} {budget remaining : Nat}
    {calls : List GenericTransaction} {filled : List (Transaction × Address)}
    -- Filling the calls succeeds with the pairs `filled` and the budget left `remaining`.
    (ok : fillCalls env validation precompileCode precompiles body budget calls =
      .ok (filled, remaining)) :
    -- Some output ends the run of the filled transactions.
    ∃ out : BodyOutput fork,
      -- They run from `body`, each from its filled sender, with the overrides of the block run.
      applyTransactionsWith hashGuardedBody env body (filled.map (·.1))
        { senders := ((filled.map (·.2))[·]?), precompiles,
          lifted := simulateLifted validation precompileCode, enforceItemCap := validation } =
          .ok out ∧
      -- The budget left plus the gas of the receipts of `out` is the budget before the calls.
      remaining + out.cumulativeGasUsed = budget := by
  unfold fillCalls at ok
  obtain ⟨⟨out, actual, left⟩, ran, returned⟩ := bind_ok_iff.mp ok
  cases returned
  obtain ⟨replayed, balance⟩ := fillCall_foldlM_replay calls 0 _ [] budget
    (out, filled, remaining) rfl rfl (Nat.add_zero budget) ran
  refine ⟨out, ?_, balance⟩
  rw [← replayed]
  unfold applyTransactionsWith
  rw [List.zipIdx_map, List.foldlM_map]
  refine foldlM_congr_mem _ _ fun entry mem before => ?_
  obtain ⟨⟨tx, sender⟩, index⟩ := entry
  obtain ⟨bound, pair⟩ := List.mem_zipIdx' mem
  -- The sender at the index of the step is the sender of its pair.
  have senderAt : (filled.map (·.2))[index]? = some sender := by
    simp [bound, ← pair]
  exact applyTransactionWith_congr_overrides senderAt rfl rfl

end Replay

/-! ## No sender at the greatest nonce passes a simulated call -/

/-- A call whose sender has the nonce `2^64 - 1` in the state it runs on fails.

That state follows the overrides, the system calls and the earlier calls of the block.

By EIP-2681, the notes of the method ("Nonce limit") end the simulation on such a call.

A call that names no sender runs from the zero address. -/
theorem fillCall_ne_ok_of_nonce_eq_max {fork : Fork} {env : Evm.BlockEnvironment fork}
    -- Take the validation choice and the moves of precompiles.
    {validation precompileCode : Bool} {precompiles : Address → Option Address}
    -- Take the output of the block so far, the filled pairs and the gas budget left.
    {before : BodyOutput fork} {filled : List (Transaction × Address)} {budget : Nat}
    -- Take the call, its index and a result.
    {call : GenericTransaction} {index : Nat}
    {result : BodyOutput fork × List (Transaction × Address) × Nat}
    -- The sender of the call, or the zero address, has the nonce `2^64 - 1` where the call runs.
    (hnonce : ((State.TransactionState.ofBlock before.block).getAccount
        (call.sender.getD (Vector.replicate 20 0))).nonce = State.MAX_NONCE) :
    -- The call gives no result.
    fillCall env validation precompileCode precompiles (before, filled, budget) (call, index) ≠
      .ok result := by
  obtain ⟨after, out, remaining⟩ := result
  intro ok
  -- The call ran as a transaction from that sender, so it passed the check of inclusion.
  obtain ⟨tx, -, applied, -⟩ := fillCall_step ok
  unfold applyTransactionWith at applied
  obtain ⟨inc, checked, -⟩ := bind_ok_iff.mp applied
  rw [liftExcept_except] at checked
  have checked := mapError_ok_iff.mp checked
  -- That check keeps the given sender, and rejects a sender at the greatest nonce.
  have ne := checkInclusion_sender_nonce_ne checked
  rw [checkInclusion_sender_of_some checked] at ne
  exact ne hnonce

/-- The state just before call `j` of block `i` of the request.

It exists when call `j` exists and every step before it succeeds.

Position `i` counts the blocks of the request only, not the gap blocks. -/
def ChainView.simulateCallState (v : ChainView) (payload : SimulatePayload) (p : BlockParam)
    (choices : SimulateChoices) (i j : Nat) : Option State.TransactionState := do
  -- Start at the canonical base of the plan for the whole request.
  let plan ← (v.planSimulate payload p choices).toOption
  let k ← v.canonical.findFinIdx? (·.hash == plan.base.hash)
  let start : SimulateStep :=
    { chain := v.chainAt k k.2, budget := choices.gasCap
      number := plan.base.block.header.number, time := plan.base.block.header.timestamp.toNat
      blocks := [] }
  -- Count requested blocks only.
  --
  -- Each earlier step runs its gap blocks too.
  let (b, fork) ← plan.blocks[i]?
  let _ ← b.request.calls[j]?
  let s ← ((plan.blocks.take i).foldlM
    (SimulateStep.simulateNextBlock v.config v.canonical[k].recent payload.validation
      choices.blockTime) start).toOption
  -- Run the gap before this block at the active fork of each missing height.
  let gaps := (List.range b.gap).map fun n =>
    (s.number + 1 + n, s.time + choices.blockTime * (n + 1))
  let t ← (gaps.foldlM (init := s) fun (s : SimulateStep) (number, time) => do
    let some fork := v.config.activeFork number time
      | throw (callInternalError "no fork for the block")
    let (chain, budget, block) ←
      simulateBlock s.chain v.canonical[k].recent fork number time {} payload.validation
        s.precompileCode s.budget
    return ({ s with chain, budget, number, time, blocks := s.blocks ++ [block] } :
      SimulateStep)).toOption
  -- Prepare the block on the resulting chain, including overrides and system calls.
  let chain := t.chain
  let parent ← chain.recent.getLast?
  guard (childExcessBlobGas chain.config fork parent.header b.number b.time < 2 ^ 64)
  -- The block has a slot exactly when the base has one, and its parent hash follows.
  let slot := decide (.glamsterdam ≤ v.canonical[k].recent.fork)
  let parentHash ← (simulatedHash slot parent.header).toOption
  let lastHash := if slot ∨ parent.fork < .glamsterdam then none else some parentHash
  let o := b.request.blockOverrides
  let header := simulatedHeader chain.config fork v.canonical[k].recent parent parentHash
    b.number b.time o payload.validation
  let overrides := b.request.stateOverrides
  let hashes ← (recentHashes chain.recent).toOption
  let blockHashes := ({ parentHash := lastHash } : BodyOverrides).blockHashes hashes
  let env := blockEnvironment chain.config blockHashes header o.blobBaseFee
  let state ← (daoTransfer chain.config fork b.number
    { preState := overrideState fork chain.state overrides, accountWrites := ∅
      storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }).toOption
  let body ← (startSystemCalls env parentHash (.init state)).toOption
  -- Stop before the selected call.
  --
  -- It need not succeed.
  let before ← ((b.request.calls.zipIdx.take j).foldlM
    (fillCall env payload.validation t.precompileCode (simulatedPrecompiles overrides))
    ({ body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
       transactionResults := [] }, [], t.budget)).toOption
  return State.TransactionState.ofBlock before.1.block

/-- A successful fold runs the step at `i` on the state left by the first `i` steps. -/
private theorem foldlM_step_at {α β ε : Type} {g : β → α → Except ε β}
    {xs : List α} {i : Nat} {x : α} {start done : β}
    (entry : xs[i]? = some x) (ok : xs.foldlM g start = .ok done) :
    ∃ before after, (xs.take i).foldlM g start = .ok before ∧ g before x = .ok after := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp entry
  rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, List.foldlM_append] at ok
  obtain ⟨before, earlier, rest⟩ := bind_ok_iff.mp ok
  rw [List.foldlM_cons] at rest
  obtain ⟨after, step, -⟩ := bind_ok_iff.mp rest
  exact ⟨before, after, earlier, step⟩

/-- A successful simulation reaches each call with its sender below the greatest nonce. -/
theorem simulate_nonce_lt {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices} {result : Lean.Json}
    -- Select a block and a call by their positions in the request.
    {i j : Nat} {request : BlockStateCall} {call : GenericTransaction}
    -- Position `i` counts only the blocks in the request.
    (blockAt : payload.blockStateCalls[i]? = some request)
    -- Its call at position `j` is the one to check.
    (callAt : request.calls[j]? = some call)
    -- The whole method succeeds, with or without validation.
    (ok : v.simulate payload p choices = .ok result) :
    -- The successful prefix gives the state just before the call.
    ∃ state, v.simulateCallState payload p choices i j = some state ∧
      -- An omitted sender means the zero address.
      (state.getAccount (call.sender.getD (Vector.replicate 20 0))).nonce < State.MAX_NONCE := by
  unfold ChainView.simulate at ok
  obtain ⟨blocks, ran, -⟩ := bind_ok_iff.mp ok
  unfold ChainView.simulateBlocks at ran
  obtain ⟨plan, planned, ran⟩ := bind_ok_iff.mp ran
  -- Planning preserves the position of each request, even across gaps.
  rw [← planBlocks_request choices.blockTime plan.base.block.header.number
    plan.base.block.header.timestamp.toNat payload.blockStateCalls,
    ← (planSimulate_spec planned).1, List.getElem?_map, List.getElem?_map] at blockAt
  obtain ⟨_, atBlock, rfl⟩ := Option.map_eq_some_iff.mp blockAt
  obtain ⟨⟨b, fork⟩, atPlan, rfl⟩ := Option.map_eq_some_iff.mp atBlock
  split at ran
  · rename_i k baseAt
    -- Split the fold of blocks at the requested block and run its gap.
    obtain ⟨_, folded, -⟩ := bind_ok_iff.mp ran
    obtain ⟨s, _, earlier, step⟩ := foldlM_step_at atPlan folded
    simp only [SimulateStep.simulateNextBlock] at step
    obtain ⟨t, gaps, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, block, -⟩ := bind_ok_iff.mp step
    unfold simulateBlock at block
    split at block
    · rename_i parent last
      simp only [bind_ok_iff, mapError_ok_iff] at block
      obtain ⟨_, excess, ph, hash, hashes, recent, state, dao, body, system, _, calls, -⟩ := block
      have bound := ensure_ok_iff.mp excess
      -- The indexed call runs on the output of exactly the earlier calls.
      unfold fillCalls at calls
      obtain ⟨_, filled, -⟩ := bind_ok_iff.mp calls
      have atIndex : b.request.calls.zipIdx[j]? = some (call, j) := by
        simp only [List.getElem?_zipIdx, callAt, Option.map_some, Nat.zero_add]
      obtain ⟨⟨before, pairs, budget⟩, _, prior, applied⟩ := foldlM_step_at atIndex filled
      refine ⟨State.TransactionState.ofBlock before.block, ?_, ?_⟩
      -- The prefix uses the same chain, block setup and call budget as the method.
      · simp only [ChainView.simulateCallState, planned, baseAt, atPlan, callAt, earlier,
          Except.toOption, Option.bind_eq_bind, Option.bind_some]
        -- Unfold the matching on the active fork in the two gap folds.
        erw [gaps]
        simp only [last, bound, hash, recent, dao, system, prior,
          guard, ite_true, Option.pure_def, Option.bind_some]
      · apply UInt64.lt_of_le_of_ne
        · rw [UInt64.le_iff_toNat_le, State.MAX_NONCE_toNat]
          exact Nat.le_sub_one_of_lt (UInt64.toNat_lt _)
        · exact fun h => fillCall_ne_ok_of_nonce_eq_max h applied
    · simp [throw, throwThe, MonadExceptOf.throw] at block
  · simp [throw, throwThe, MonadExceptOf.throw] at ran

/-- A sender at the greatest nonce ends the whole simulation with an error in either mode. -/
theorem simulate_eq_error_of_nonce_eq_max {v : ChainView} {payload : SimulatePayload}
    {p : BlockParam} {choices : SimulateChoices}
    -- Select a block and a call by their positions in the request.
    {i j : Nat} {request : BlockStateCall} {call : GenericTransaction}
    -- Position `i` counts only the blocks in the request.
    (blockAt : payload.blockStateCalls[i]? = some request)
    -- Its call at position `j` is the one to check.
    (callAt : request.calls[j]? = some call)
    {state : State.TransactionState}
    -- Planning, the earlier blocks and gaps, the start of this block and the earlier calls succeed.
    (reached : v.simulateCallState payload p choices i j = some state)
    -- The sender, or the zero address by default, has the greatest nonce in that state.
    (hnonce : (state.getAccount (call.sender.getD (Vector.replicate 20 0))).nonce =
      State.MAX_NONCE) :
    -- The method returns an error instead of a list of blocks.
    ∃ e, v.simulate payload p choices = .error e := by
  cases ok : v.simulate payload p choices with
  | error e => exact ⟨e, rfl⟩
  | ok result =>
    obtain ⟨_, h, lt⟩ := simulate_nonce_lt blockAt callAt ok
    rw [reached, Option.some.injEq] at h
    subst h
    exact absurd hnonce (UInt64.ne_of_lt lt)

end EthLib.Execution.Rpc
