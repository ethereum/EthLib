module

public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Engine.Proofs.ExecutionEngine
public import EthLib.Execution.Proofs.Blocks.Supply

/-!
# Proofs: combined consensus and execution ether supply bound

From Electra to Fulu, both supplies and the burned fees rise by at most deposits and reward bounds.

The withdrawals cancel: the execution layer creates in wei the Gwei that consensus takes out.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base EthLib.Base.Uint64 EthLib.Consensus
open EthLib.Execution.Blocks EthLib.Execution.State EthLib.Execution.Transactions

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From Electra to Fulu, the wei that the block of a beacon payload creates is its withdrawals. -/
theorem createdWei_of_payloadBlock
    -- The fork is Electra or Fulu.
    (range : .pectra ≤ fork ∧ fork < .glamsterdam)
    -- A chain configuration, a beacon block body, its parent root and its request lists.
    {chainConfig : ChainConfig}
    {body : BeaconBlockBody preset fork}
    {root : Since .dencun fork Root}
    {requests : Since .pectra fork (List ByteArray)}
    -- A fork of the execution layer and a block at that fork.
    {executionFork : Fork}
    {block : Block executionFork EthLib.Execution.Transactions.Transaction}
    -- The execution block is built from the consensus payload.
    (made : payloadBlock chainConfig (body.executionPayload
      ⟨Nat.le_trans (by decide) range.1, range.2⟩) root requests = some ⟨executionFork, block⟩) :
    -- The wei created in execution equals the consensus withdrawals of the payload in wei.
    createdWei block = payloadWithdrawalAmount body range * GWEI_TO_WEI := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) range.1
  obtain ⟨-, -, -, -, -, _, _, _, _, -, -, givenOk, -, -, -⟩ := payloadBlock_eq_some_iff.mp made
  -- The request lists are present, so the execution fork is Pectra or later, past Paris.
  have later : .pectra ≤ executionFork := by
    simp only [sinceValue, range.1, ↓reduceDIte, Json.sinceOfOption] at givenOk
    split at givenOk
    · assumption
    · cases givenOk
  have shapella : Fork.shapella ≤ executionFork := Nat.le_trans (by decide) later
  have paris : Fork.paris ≤ executionFork := Nat.le_trans (by decide) later
  unfold createdWei rewardWei
  rw [dite_eq_left shapella, ite_eq_left paris, withdrawals_of_payloadBlock capella shapella made,
    Nat.add_zero]
  unfold withdrawnWei payloadWithdrawalAmount
  generalize ((body.executionPayload ⟨Nat.le_trans (by decide) range.1, range.2⟩).withdrawals
    capella).data.toList = items
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons, List.sum_cons, executionWithdrawal, Nat.add_mul]
    rw [ih]

/-- One slot step from Electra to Fulu adds at most one epoch issuance at an epoch boundary. -/
private theorem advanceSlotAcross_supply_le {forked next : ForkedBeaconState preset}
    -- The starting state is at Electra or Fulu.
    (range : .pectra ≤ forked.fork ∧ forked.fork < .glamsterdam)
    -- The effective balance increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Advancing one slot takes `forked` to `next`.
    (computed : advanceSlotAcross config checks forked = .ok next)
    -- The effective balance sum fits in 64 bits.
    (summed : effectiveBalanceSum forked.state < 2 ^ 64)
    -- At an epoch boundary, participation matches and signers stay within active stake.
    --
    -- No theorem derives the signer bound, so the run assumes it.
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ParticipationMatches forked.state ∧
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive cached)
    {active : Gwei}
    -- The total active balance of `forked.state` is `active`.
    (activeOk : getTotalActiveBalance forked.state = .ok active) :
    -- The consensus supply grows by at most one epoch issuance when ending an epoch.
    balanceSum next.state + pendingDepositSum next.state ≤
      balanceSum forked.state + pendingDepositSum forked.state +
        (if (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then
          preset.epochIssuance active.toNat else 0) := by
  simp only [advanceSlotAcross, bind_ok_iff] at computed
  obtain ⟨middle, advanced, upgraded⟩ := computed
  -- A fork upgrade does not raise the consensus supply.
  have crossed := (processUpgrades_supply_le upgraded).1
  refine crossed.trans ?_
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have same : balanceSum run.cached = balanceSum forked.state ∧
      pendingDepositSum run.cached = pendingDepositSum forked.state ∧
      effectiveBalanceSum run.cached = effectiveBalanceSum forked.state := by
    rw [cached]
    exact ⟨rfl, rfl, rfl⟩
  have totalOk : getTotalActiveBalance run.cached = .ok active := by
    rw [cached]
    exact activeOk
  have altair : Fork.altair ≤ forked.fork := Nat.le_trans (by decide) range.1
  have within := BeaconState.registryWithinLimit_of_lt range.2 run.cached
  show balanceSum run.epoched + pendingDepositSum run.epoched ≤ _
  -- Only the last slot of an epoch runs the epoch processing.
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨boundary, epoch⟩ | ⟨-, epoch⟩
  · have ends : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      rw [← run.next_toNat, ← UInt64.toNat_mod, boundary]
      rfl
    rw [ite_eq_left ends, ← same.1, ← same.2.1]
    have matched : ParticipationMatches run.cached := by
      rw [cached]
      exact (signers ends).1
    have limited := (signers ends).2 _ run.cachedOk
    choose indices listed inside using
      fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
        getUnslashedParticipatingIndices_exists_ok within altair flagIndex.val.toUInt64
          (flagIndex_lt_eight flagIndex) (Or.inl rfl) matched
    choose balance weighed _ using
      fun flagIndex => getTotalBalance_exists_ok (inside flagIndex)
        (by rw [same.2.2]; exact summed)
    exact processEpoch_supply_le altair within increment perIncrement totalOk
      (fun flagIndex => ⟨_, listed flagIndex, weighed flagIndex⟩)
      (fun flagIndex => (limited _ totalOk).2 altair flagIndex _ _ (listed flagIndex)
        (weighed flagIndex)) epoch
  · rw [epoch, same.1, same.2.1]
    exact Nat.le_add_right _ _

/-- From Electra to Fulu, both supplies plus burned fees rise over a run by at most `added`. -/
theorem combined_supply_le
    -- The effective balance increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The run length, the beacon states, the execution chains, and the added and burned amounts.
    {n : Nat} {forked : Nat → ForkedBeaconState preset} {chains : Nat → BlockChain}
    {added burned : Nat → Nat}
    -- Each step starts at Electra or Fulu, and is a slot advance or a block on both layers.
    --
    -- Before Electra, the consensus bound with the withdrawals added back is not stated.
    --
    -- From Gloas, by EIP-7732, the payload leaves the beacon block and builders hold ether.
    (steps : ∀ k < n,
      ∃ (range : .pectra ≤ (forked k).fork ∧ (forked k).fork < .glamsterdam),
      -- A slot step advances the consensus state, keeps the execution chain and burns nothing.
      (advanceSlotAcross config checks (forked k) = .ok (forked (k + 1)) ∧
        chains (k + 1) = chains k ∧ burned k = 0 ∧
        -- The effective balance sum fits in 64 bits.
        effectiveBalanceSum (forked k).state < 2 ^ 64 ∧
        -- At an epoch boundary, participation matches and signers stay within active stake.
    --
    -- No theorem derives the signer bound, so the run assumes it.
        (((forked k).state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
          ParticipationMatches (forked k).state ∧
          ∀ cached, processSlot (forked k).state = .ok cached →
            SignersWithinActive cached) ∧
        -- The step adds one epoch issuance at an epoch boundary, and nothing otherwise.
        ∃ active, getTotalActiveBalance (forked k).state = .ok active ∧
          added k = if ((forked k).state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then
            preset.epochIssuance active.toNat else 0) ∨
      -- A block step applies a signed block with the engine of the execution chain.
      ∃ (after : BeaconState preset (forked k).fork)
        (signed : SignedBeaconBlock preset (forked k).fork),
        forked (k + 1) = ⟨(forked k).fork, after⟩ ∧
        applySignedBlock config checks (executionEngine (chains k)) (forked k).state signed true =
          .ok after ∧
        -- The execution block of its payload takes the execution state to the next one.
        (∃ (root : Since .dencun (forked k).fork Root)
          (requests : Since .pectra (forked k).fork (List ByteArray)) (executionFork : Fork)
          (block : Block executionFork EthLib.Execution.Transactions.Transaction)
          (hashes : List Hash32) (output : BlockOutput executionFork),
          payloadBlock (chains k).config (signed.message.body.executionPayload
            ⟨Nat.le_trans (by decide) range.1, range.2⟩) root requests =
              some ⟨executionFork, block⟩ ∧
          EthLib.Execution.Blocks.stateTransition (chains k) block (checkSeal := false) =
            .ok (chains (k + 1)).state ∧
          -- The step burns the fees of the body that the transition runs.
          recentHashes (chains k).recent = .ok hashes ∧
          applyBody (chains k).config (blockEnvironment (chains k).config hashes block.header)
            block
            { preState := (chains k).state
              accountWrites := ∅
              storageWrites := ∅
              codeWrites := ∅
              storageClears := ∅ } = .ok output ∧
          burned k = burnedWei (blockEnvironment (chains k).config hashes block.header)
            output.toBodyOutput) ∧
        -- The step adds the deposits of the block, counted again on the consensus layer.
        --
        -- It adds the bound on the slashing rewards.
        added k = blockDepositAmount signed.message.body +
          (slashedBalanceSum after - slashedBalanceSum (forked k).state) /
            (parameters preset (forked k).fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
          -- The rise of the flag weight over 448, and the bound on the sync aggregate rewards.
          --
          -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
          --
          -- The formula: Altair beacon chain specification, `process_attestation`.
          --
          -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
          (flagRewardWeight preset (blockPerIncrement preset (forked k).state) after -
            flagRewardWeight preset (blockPerIncrement preset (forked k).state)
              (forked k).state) / 448 +
          syncRewardCap preset (forked k).state) :
    -- Both supplies in wei plus the burned fees end at most `added` in wei above where they start.
    --
    -- The last state may be at Gloas after an upgrade, and its builder balances are not counted.
    (chains n).state.supply +
        (balanceSum (forked n).state + pendingDepositSum (forked n).state) * GWEI_TO_WEI +
        ((List.range n).map burned).sum ≤
      (chains 0).state.supply +
        (balanceSum (forked 0).state + pendingDepositSum (forked 0).state) * GWEI_TO_WEI +
        ((List.range n).map added).sum * GWEI_TO_WEI := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih fun k inside => steps k (Nat.lt_succ_of_lt inside)
    obtain ⟨range, step⟩ := steps n (Nat.lt_succ_self n)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_mul] at before ⊢
    rcases step with ⟨moved, same, unburned, summed, signers, active, activeOk, most⟩ |
      ⟨after, signed, reached, applied, ⟨root, requests, executionFork, block, hashes, output,
        made, ran, recent, body, fees⟩, most⟩
    · have one := advanceSlotAcross_supply_le range increment perIncrement moved summed signers
        activeOk
      rw [← most] at one
      have scaled := Nat.mul_le_mul_right GWEI_TO_WEI one
      simp only [Nat.add_mul] at scaled
      rw [same, unburned]
      omega
    · obtain ⟨run, same⟩ := applySignedBlock_steps applied
      have one := processBlock_supply_add_withdrawals_le range run.processedOk
      rw [show run.processed = after from same.symm] at one
      obtain ⟨hashes', output', recent', body', grown⟩ := stateTransition_supply_le ran
      -- The transition runs the same body, so its burned fees are those of the step.
      cases recent.symm.trans recent'
      cases body.symm.trans body'
      -- The created wei are the payload withdrawals, which the consensus bound adds back.
      rw [← fees, createdWei_of_payloadBlock range made] at grown
      have scaled := Nat.mul_le_mul_right GWEI_TO_WEI one
      rw [reached, most]
      simp only [Nat.add_mul] at scaled ⊢
      omega

end EthLib.Engine
