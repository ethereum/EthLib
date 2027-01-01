-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Transition.Upgrade
public import EthLib.Consensus.Transition.ParentPayload
public import EthLib.Consensus.Proofs.Transition.OnForkSchedule
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload

/-!
# Proofs: pending deposits across the upgrade to Heze

From Heze, a deposit to a new key with BLS credentials creates no validator ([EIP-8365]).

The Heze beacon chain specification, §Modified `apply_pending_deposit`, exempts pre-fork ones.

EIP-8365 rejects such a deposit too; EthLib follows the specification.

[EIP-8365]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8365.md#deposit-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A deposit queued before the fork -/

/-- Raising a balance commutes with the upgrade to Heze, errors included. -/
private theorem increaseBalance_upgradeHezeFields {state : BeaconState preset .glamsterdam}
    {index : ValidatorIndex} {amount : Gwei} :
    increaseBalance (upgradeHezeFields config state) index amount =
      (increaseBalance state index amount).map (upgradeHezeFields config) := by
  simp only [increaseBalance, getBalance, BeaconState.setBalance, bind, Except.bind]
  simp only [(upgradeHezeFields_lists (config := config) state).2.1]
  cases state.balances.data[index.toNat]? with
  | none => rfl
  | some balance =>
    dsimp only
    generalize liftArith (Uint64.addChecked balance amount) = raised
    cases raised with
    | error => rfl
    | ok raised =>
      by_cases inside : index.toNat < state.balances.data.size
      · simp only [inside, dite_true, Except.map]
        rfl
      · simp only [inside, dite_false, Except.map]

/-- Setting or appending an entry commutes with moving a rooted list from Gloas to Heze. -/
private theorem setOrAppendRooted_carryRooted {α : Type} [SszType α] {limit : Nat}
    (list : RootedForkList .glamsterdam .glamsterdam α limit none) (index : UInt64) (value : α) :
    setOrAppendRooted (carryRooted (post := .heze) (by decide) list) index value =
      (setOrAppendRooted list index value).map (carryRooted (by decide)) := by
  -- Both forks are past the switch, so they share the limit, and the move keeps the elements.
  have limitSame : forkLimit .glamsterdam .heze limit none =
      forkLimit .glamsterdam .glamsterdam limit none := rfl
  have dataSame : (carryRooted (post := .heze) (by decide) list).data = list.data := rfl
  unfold setOrAppendRooted
  simp only [limitSame, dataSame]
  by_cases last : index.toNat = list.data.size
  · by_cases fits :
        withinBound (forkLimit .glamsterdam .glamsterdam limit none) (list.data.size + 1) = true
    · simp only [ite_eq_left last, dite_eq_left fits]
      exact congrArg Except.ok (RootedForkList.ext rfl)
    · simp only [ite_eq_left last, dite_eq_right fits]
      rfl
  · by_cases inside : index.toNat < list.data.size
    · simp only [ite_eq_right last, dite_eq_left inside]
      exact congrArg Except.ok (RootedForkList.ext rfl)
    · simp only [ite_eq_right last, dite_eq_right inside]
      rfl

/-- Setting or appending an entry commutes with moving a list from Gloas to Heze. -/
private theorem setOrAppendList_castPastSwitch {α : Type} {limit : Nat} {progressive : Option Nat}
    (list : ForkList .glamsterdam .glamsterdam α limit progressive) (index : UInt64) (value : α) :
    setOrAppendList (list.castPastSwitch (fork' := .heze) (by decide) (by decide)) index value =
      (setOrAppendList list index value).map (·.castPastSwitch (by decide) (by decide)) := by
  -- Both forks are past the switch, so they share the limit, and the move keeps the elements.
  have limitSame : forkLimit .glamsterdam .heze limit progressive =
      forkLimit .glamsterdam .glamsterdam limit progressive := rfl
  have dataSame :
      (list.castPastSwitch (fork' := .heze) (by decide) (by decide)).data = list.data := rfl
  unfold setOrAppendList appendWithinLimit
  simp only [limitSame, dataSame]
  by_cases last : index.toNat = list.data.size
  · by_cases fits : withinBound (forkLimit .glamsterdam .glamsterdam limit progressive)
        (list.data.size + 1) = true
    · simp only [ite_eq_left last, dite_eq_left fits]
      rfl
    · simp only [ite_eq_left last, dite_eq_right fits]
      rfl
  · by_cases inside : index.toNat < list.data.size
    · simp only [ite_eq_right last, dite_eq_left inside]
      rfl
    · simp only [ite_eq_right last, dite_eq_right inside]
      rfl

/-- Adding a validator commutes with the upgrade to Heze, errors included. -/
private theorem addValidatorToRegistry_upgradeHezeFields {state : BeaconState preset .glamsterdam}
    {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei} :
    addValidatorToRegistry (upgradeHezeFields config state) pubkey withdrawalCredentials amount =
      (addValidatorToRegistry state pubkey withdrawalCredentials amount).map
        (upgradeHezeFields config) := by
  have altair : Fork.altair ≤ .glamsterdam := by decide
  have altair' : Fork.altair ≤ .heze := by decide
  -- The upgrade keeps the registry, the balances, the flags and the scores, as lists of Heze.
  have validators : (upgradeHezeFields config state).validators =
      carryRooted (by decide) state.validators := rfl
  have balances : (upgradeHezeFields config state).balances =
      state.balances.castPastSwitch (by decide) (by decide) := rfl
  have previous : (upgradeHezeFields config state).previousEpochParticipation altair' =
      (state.previousEpochParticipation altair).castPastSwitch (by decide) (by decide) := rfl
  have current : (upgradeHezeFields config state).currentEpochParticipation altair' =
      (state.currentEpochParticipation altair).castPastSwitch (by decide) (by decide) := rfl
  have scores : (upgradeHezeFields config state).inactivityScores altair' =
      (state.inactivityScores altair).castPastSwitch (by decide) (by decide) := rfl
  -- The index of the new validator, and the validator itself, are those of Gloas.
  have index : getIndexForNewValidator (upgradeHezeFields config state) =
      getIndexForNewValidator state := rfl
  have validator : getValidatorFromDeposit preset .heze pubkey withdrawalCredentials amount =
      getValidatorFromDeposit preset .glamsterdam pubkey withdrawalCredentials amount := rfl
  simp only [addValidatorToRegistry, altair, altair', dite_true, addValidatorToRegistryAltair,
    validators, balances, previous, current, scores, index, validator,
    setOrAppendRooted_carryRooted, setOrAppendList_castPastSwitch]
  -- Each step fails on both sides with the same error, or succeeds with related values.
  simp only [bind, Except.bind, Except.map, liftAccessor, Except.mapError]
  cases getIndexForNewValidator state with
  | error => rfl
  | ok index =>
    dsimp only
    cases liftArith
        (getValidatorFromDeposit preset .glamsterdam pubkey withdrawalCredentials amount) with
    | error => rfl
    | ok validator =>
      dsimp only
      cases setOrAppendRooted state.validators index validator with
      | error => rfl
      | ok validators =>
        dsimp only
        cases setOrAppendList state.balances index amount with
        | error => rfl
        | ok balances =>
          dsimp only
          cases setOrAppendList (state.previousEpochParticipation altair) index 0 with
          | error => rfl
          | ok previous =>
            dsimp only
            cases setOrAppendList (state.currentEpochParticipation altair) index 0 with
            | error => rfl
            | ok current =>
              dsimp only
              cases setOrAppendList (state.inactivityScores altair) index 0 with
              | error => rfl
              | ok scores => rfl

/-- A deposit queued before the Heze fork epoch has the same outcome before and after the upgrade.

It states the reason that the specification gives for exempting such a deposit.

The upgrade to Heze returns exactly this upgraded state. -/
theorem applyPendingDeposit_upgradeHezeFields {state : BeaconState preset .glamsterdam}
    {deposit : PendingDeposit}
    -- The deposit was queued at a slot before the Heze fork epoch.
    (preFork : computeEpochAtSlot preset deposit.slot < config.HEZE_FORK_EPOCH) :
    -- On the upgraded state it gives the upgraded result of the Gloas state, or the same error.
    applyPendingDeposit config checks (upgradeHezeFields config state) deposit =
      (applyPendingDeposit config checks state deposit).map (upgradeHezeFields config) := by
  have notPostFork : ¬config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset deposit.slot :=
    UInt64.not_le.mpr preFork
  have notHeze : ¬Fork.heze ≤ .glamsterdam := by decide
  unfold applyPendingDeposit
  simp only [(upgradeHezeFields_lists (config := config) state).1]
  cases state.validators.data.findIdx? (·.pubkey == deposit.pubkey) with
  | none =>
    -- A new key: neither side skips the deposit.
    simp only [notPostFork, notHeze, and_false, ↓reduceIte]
    -- The domain of the signature does not depend on the fork, so it decides alike on both sides.
    cases isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
      deposit.amount deposit.signature with
    | error => rfl
    | ok valid =>
      cases valid
      · rfl
      · exact addValidatorToRegistry_upgradeHezeFields
  | some position =>
    -- A known key: both sides raise the same balance.
    simp only [liftAccessor, bind, Except.bind, Except.mapError, Except.map]
    cases liftArith (Uint64.ofNatChecked position) with
    | error => rfl
    | ok index =>
      dsimp only
      rw [increaseBalance_upgradeHezeFields]
      cases increaseBalance state index deposit.amount <;> rfl

/-! ## Deposits that requests queue -/

/-- From Electra, deposit requests queue one deposit each, in order, at the slot of the state. -/
theorem pendingDeposits_foldlM_processDepositRequest {fork : Fork} {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork} {requests : List DepositRequest}
    -- The requests, in order, take `state` to `after`.
    (computed : requests.foldlM (processDepositRequest · electra ·) state = .ok after) :
    -- The pending deposits gain one deposit per request, with its fields and the slot of `state`.
    (after.pendingDeposits electra).data.toList = (state.pendingDeposits electra).data.toList ++
      requests.map fun request =>
        { pubkey := request.pubkey, withdrawalCredentials := request.withdrawalCredentials
          amount := request.amount, signature := request.signature, slot := state.slot } := by
  induction requests generalizing state with
  | nil =>
    cases computed
    simp
  | cons request rest more =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp computed
    obtain ⟨run, rfl⟩ := processDepositRequest_ok nextOk
    -- The first request appends its deposit and keeps the slot, then the others follow.
    rw [more restOk]
    simp [run.pendingOk]

/-- From Gloas, the deposit requests of a full parent queue deposits at the slot of the state. -/
theorem pendingDeposits_slot_of_processParentExecutionPayload {fork : Fork}
    -- The fork is Gloas or later, with two states and the body of a block.
    {gloas : .glamsterdam ≤ fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    -- The bid of the block builds on the block hash of the parent bid, so the parent is full.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    -- The block processes the payload of its parent and takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The payment of the parent settles, then its deposit requests run.
    ∃ settled deposited, settleParentPayment state gloas = .ok settled ∧
      (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      -- Each deposit that those requests queue carries the slot of the state.
      ∀ deposit ∈ (deposited.pendingDeposits (Nat.le_trans (by decide) gloas)).data.toList.drop
          (settled.pendingDeposits (Nat.le_trans (by decide) gloas)).data.size,
        deposit.slot = state.slot := by
  rcases processParentExecutionPayload_ok computed with ⟨empty, -⟩ | ⟨-, settled, deposited, steps⟩
  · exact absurd full empty
  -- The payment and the deposit requests are the first two steps of a full parent.
  simp only [exists_and_left] at steps
  obtain ⟨settledOk, depositsOk, -⟩ := steps
  refine ⟨settled, deposited, settledOk, depositsOk, fun deposit queued => ?_⟩
  rw [pendingDeposits_foldlM_processDepositRequest depositsOk, ← Array.length_toList,
    List.drop_left] at queued
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp queued
  -- Settling the payment keeps the slot.
  rw [settleParentPayment_eq settledOk]

/-- From Heze, applying a full parent's deposit with BLS credentials to a new key changes nothing.

This holds whatever the slot of the parent. -/
theorem applyPendingDeposit_eq_of_processParentExecutionPayload {fork : Fork}
    -- The fork is Gloas or later, with two states and the body of a block.
    {gloas : .glamsterdam ≤ fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    -- The fork is Heze or later.
    (heze : .heze ≤ fork)
    -- The state of the block is on the fork schedule, so at the Heze fork epoch or later.
    (scheduled : OnForkSchedule config ⟨fork, state⟩)
    -- The bid of the block builds on the block hash of the parent bid, so the parent is full.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    -- The block processes the payload of its parent and takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The payment of the parent settles, then its deposit requests run.
    ∃ settled deposited, settleParentPayment state gloas = .ok settled ∧
      (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      -- Each deposit that those requests queue, if it has BLS credentials,
      ∀ deposit ∈ (deposited.pendingDeposits (Nat.le_trans (by decide) gloas)).data.toList.drop
          (settled.pendingDeposits (Nat.le_trans (by decide) gloas)).data.size,
        deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] →
        -- leaves unchanged, when applied, a state where no validator has its key.
        ∀ target : BeaconState preset fork,
          target.validators.data.findIdx? (·.pubkey == deposit.pubkey) = none →
          applyPendingDeposit config checks target deposit = .ok target := by
  -- The fork is Heze, the last one, so the slot of the state is in the Heze fork epoch or later.
  have isHeze : fork = .heze := by cases fork <;> first | rfl | exact absurd heze (by decide)
  subst isHeze
  have postFork := (Config.consensusForkAtEpoch_eq_heze_iff _).mp scheduled.symm
  obtain ⟨settled, deposited, settledOk, depositsOk, slots⟩ :=
    pendingDeposits_slot_of_processParentExecutionPayload full computed
  -- The queued deposit carries the slot of the state, so the rule of Heze skips it.
  exact ⟨settled, deposited, settledOk, depositsOk, fun deposit queued bls _ new =>
    applyPendingDeposit_of_blsCredentials (by decide) new bls (slots deposit queued ▸ postFork)⟩

end EthLib.Consensus
