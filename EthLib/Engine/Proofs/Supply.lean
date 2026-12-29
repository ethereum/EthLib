module

public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Engine.Proofs.Block
public import EthLib.Engine.Proofs.ExecutionEngine
public import EthLib.Execution.Proofs.Blocks.Supply
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: combined consensus and execution ether supply bound

From Electra to Fulu, total ether across both layers grows by at most deposits and rewards.

In particular, every execution withdrawal is debited in full from consensus validator balances.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EthLib.Engine
open EthLib.Execution.Blocks EthLib.Execution.State EthLib.Execution.Transactions

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The execution wei created by a beacon payload equals its consensus withdrawal sum in wei. -/
theorem createdWei_of_payloadBlock
    -- The fork is Electra or Fulu.
    (range : .pectra ≤ fork ∧ fork < .glamsterdam)
    {chainConfig : ChainConfig}
    {body : BeaconBlockBody preset fork}
    {root : Since .dencun fork Root}
    {requests : Since .pectra fork (List ByteArray)}
    {executionFork : Fork}
    {block : Block executionFork EthLib.Execution.Transactions.Transaction}
    -- The execution block is built from the consensus payload.
    (made : payloadBlock chainConfig (body.executionPayload
      ⟨Nat.le_trans (by decide) range.1, range.2⟩) root requests = some ⟨executionFork, block⟩) :
    -- The wei created in execution equals the consensus withdrawals of the payload in wei.
    createdWei block = payloadWithdrawalAmount body range * GWEI_TO_WEI := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) range.1
  obtain ⟨any, structured, -, -, read, _, given, _, _, readOk, -, givenOk, -, -, built⟩ :=
    payloadBlock_eq_some_iff.mp made
  have later : .pectra ≤ executionFork := by
    simp only [sinceValue, range.1, ↓reduceDIte, Json.sinceOfOption] at givenOk
    split at givenOk
    · assumption
    · cases givenOk
  have shapella : Fork.shapella ≤ executionFork := Nat.le_trans (by decide) later
  have paris : Fork.paris ≤ executionFork := Nat.le_trans (by decide) later
  have listed : any.withdrawals = some
      (((body.executionPayload ⟨Nat.le_trans (by decide) range.1, range.2⟩).withdrawals
        capella).data.toList.map executionWithdrawal) := by
    unfold anyPayloadOf at structured
    split at structured
    · cases structured
      simp [sinceValue, capella]
    · cases structured
  have carried := (sinceValue_of_atFork readOk).1
  rw [listed] at carried
  simp only [sinceValue, dite_eq_left shapella, Option.some.injEq] at carried
  have same : block.withdrawals = read.withdrawals := by
    simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked, bind_ok_iff, pure,
      Except.pure, Except.ok.injEq] at built
    obtain ⟨_, ⟨_, -, _, -, _, -, _, -, rfl⟩, _, -, rfl⟩ := built
    rfl
  unfold createdWei rewardWei
  rw [dite_eq_left shapella, ite_eq_left paris, same, carried, Nat.add_zero]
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
          (by revert flagIndex; decide) (Or.inl rfl) matched
    choose balance weighed _ using
      fun flagIndex => getTotalBalance_exists_ok (inside flagIndex)
        (by rw [same.2.2]; exact summed)
    exact processEpoch_supply_le altair within increment perIncrement totalOk
      (fun flagIndex => ⟨_, listed flagIndex, weighed flagIndex⟩)
      (fun flagIndex => (limited _ totalOk).2 altair flagIndex _ _ (listed flagIndex)
        (weighed flagIndex)) epoch
  · rw [epoch, same.1, same.2.1]
    exact Nat.le_add_right _ _

/-- Total ether across both layers plus burned fees grows by at most deposits and rewards. -/
theorem combined_supply_le
    -- The effective balance increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {n : Nat} {forked : Nat → ForkedBeaconState preset} {chains : Nat → BlockChain}
    {added burned : Nat → Nat}
    -- Each step is either a slot advance or an accepted block across both layers.
    (steps : ∀ k < n,
      ∃ (range : .pectra ≤ (forked k).fork ∧ (forked k).fork < .glamsterdam),
      (advanceSlotAcross config checks (forked k) = .ok (forked (k + 1)) ∧
        chains (k + 1) = chains k ∧ burned k = 0 ∧
        effectiveBalanceSum (forked k).state < 2 ^ 64 ∧
        (((forked k).state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
          ParticipationMatches (forked k).state ∧
          ∀ cached, processSlot (forked k).state = .ok cached →
            SignersWithinActive cached) ∧
        ∃ active, getTotalActiveBalance (forked k).state = .ok active ∧
          added k = if ((forked k).state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then
            preset.epochIssuance active.toNat else 0) ∨
      ∃ (after : BeaconState preset (forked k).fork)
        (signed : SignedBeaconBlock preset (forked k).fork),
        forked (k + 1) = ⟨(forked k).fork, after⟩ ∧
        applySignedBlock config checks (executionEngine (chains k)) (forked k).state signed true =
          .ok after ∧
        (∃ (root : Since .dencun (forked k).fork Root)
          (requests : Since .pectra (forked k).fork (List ByteArray)) (executionFork : Fork)
          (block : Block executionFork EthLib.Execution.Transactions.Transaction)
          (hashes : List Hash32) (output : BlockOutput executionFork),
          payloadBlock (chains k).config (signed.message.body.executionPayload
            ⟨Nat.le_trans (by decide) range.1, range.2⟩) root requests =
              some ⟨executionFork, block⟩ ∧
          EthLib.Execution.Blocks.stateTransition (chains k) block (checkSeal := false) =
            .ok (chains (k + 1)).state ∧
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
        added k = blockDepositAmount signed.message.body +
          (slashedBalanceSum after - slashedBalanceSum (forked k).state) /
            (parameters preset (forked k).fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
          (flagRewardWeight preset (blockPerIncrement preset (forked k).state) after -
            flagRewardWeight preset (blockPerIncrement preset (forked k).state)
              (forked k).state) / 448 +
          syncRewardCap preset (forked k).state) :
    -- Combined execution and consensus supply plus burned fees stay within the reward bound.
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
      cases recent.symm.trans recent'
      cases body.symm.trans body'
      rw [← fees, createdWei_of_payloadBlock range made] at grown
      have scaled := Nat.mul_le_mul_right GWEI_TO_WEI one
      rw [reached, most]
      simp only [Nat.add_mul] at scaled ⊢
      omega

end EthLib.Engine
