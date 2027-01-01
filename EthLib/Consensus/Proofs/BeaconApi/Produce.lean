module

public import EthLib.Consensus.BeaconApi.Produce
public import EthLib.Consensus.Proofs.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.BuilderApi
public import EthLib.Consensus.Proofs.BuilderApi.GloasBid
import EthLib.Consensus.Proofs.Gossip.Bid

/-!
# Proofs: the value of a produced block

The consensus value of a block is the total of its block rewards, at 10^9 Wei per Gwei.

Under the hypotheses of the block rewards, it is the rise of the proposer's balance in Wei.

That rise is over the operations and the sync aggregate of the block.

Through Fulu, a factor of zero keeps the local payload.

From Gloas, a chosen bid fits the proposer, is accepted, weighs most and beats the local payload.

No bid is chosen exactly when no such bid beats the local payload, so it wins a tie.

Changing an execution payment that reaches its cap to another at or above it keeps the choice.

The weight of a bid fits in 128 bits.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {state : BeaconState preset fork}

/-- The consensus value of a block is the total of its block rewards, in Wei. -/
theorem consensusBlockValue_ok_iff {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork} {value : Nat} :
    consensusBlockValue config checks engine state block = .ok value ↔
      ∃ rewards, blockRewards config checks engine state block = .ok rewards ∧
        value = rewards.total.toNat * GWEI_TO_WEI := by
  unfold consensusBlockValue
  cases blockRewards config checks engine state block with
  | error error => simp [bind, Except.bind]
  | ok rewards =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    exact ⟨fun valued => ⟨rewards, rfl, valued.symm⟩, fun ⟨_, same, valued⟩ => by
      cases same
      exact valued.symm⟩

/-- The consensus value of a block is the rise of the proposer's balance, in Wei. -/
theorem consensusBlockValue_balance {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork} {value : Nat}
    {after : BeaconState preset fork} {validator : Validator}
    -- The mixes must span more than the seed lookahead plus two epochs, as on mainnet and minimal.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The block applies to the state and gives the state `after`.
    (applied : processBlock config checks engine state block = .ok after)
    -- The consensus value of the block is `value`.
    (valued : consensusBlockValue config checks engine state block = .ok value)
    -- The proposer of the block is the validator `validator`.
    (found : state.validators.data[block.proposerIndex.toNat]? = some validator)
    -- The proposer must have a balance.
    (held : block.proposerIndex.toNat < state.balances.data.size)
    -- No proposer slashing of the block slashes the proposer.
    (unslashedByProposers : ∀ slashing ∈ block.body.proposerSlashings.data,
      slashing.signedHeader1.message.proposerIndex ≠ block.proposerIndex)
    -- No attester slashing of the block slashes the proposer.
    (unslashedByAttesters : ∀ slashing ∈ block.body.attesterSlashings.data,
      block.proposerIndex ∉ slashingIndices slashing)
    -- Before Electra, no deposit of the block may carry the proposer's key.
    (undeposited : ∀ before : fork < .pectra,
      ∀ deposit ∈ (block.body.deposits (Nat.lt_trans before (by decide))).data,
        deposit.data.pubkey ≠ validator.pubkey)
    -- From Electra to Fulu, no consolidation request of the block may come from the proposer's key.
    (unswitched : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
      ∀ request ∈ (block.body.executionRequests electra).consolidations.data,
        request.sourcePubkey ≠ validator.pubkey)
    -- From Altair, the proposer's key holds no seat in the current sync committee.
    (unseated : ∀ altair : .altair ≤ fork,
      validator.pubkey ∉ (state.currentSyncCommittee altair).value.pubkeys.toList) :
    -- The state that the operations of the block read is `start`.
    ∃ start balance final, stateBeforeOperations config checks engine state block = .ok start ∧
      -- The proposer has the balance `balance` in it.
      start.balances.data[block.proposerIndex.toNat]? = some balance ∧
      -- The proposer has the balance `final` after the block.
      after.balances.data[block.proposerIndex.toNat]? = some final ∧
      -- Over the operations and the sync aggregate, the balance rises by the value, in Wei.
      final.toNat * GWEI_TO_WEI = balance.toNat * GWEI_TO_WEI + value := by
  obtain ⟨rewards, answered, rfl⟩ := consensusBlockValue_ok_iff.mp valued
  obtain ⟨start, balance, final, startOk, balanceOk, finalOk, risen⟩ :=
    blockRewards_balance apart applied answered found held unslashedByProposers
      unslashedByAttesters undeposited unswitched unseated
  exact ⟨start, balance, final, startOk, balanceOk, finalOk, by rw [risen, Nat.add_mul]⟩

/-- Through Fulu, with a factor of zero the node returns its local payload. -/
theorem preferLocalV3_zero (localValue builderValue : Nat) :
    preferLocalV3 localValue builderValue 0 = true := by
  simp [preferLocalV3]

/-- The capped value of a bid is below 2^64. -/
private theorem cappedBidValue_lt (bid : CandidateBid) : cappedBidValue bid < 2 ^ 64 := by
  have : UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
  unfold cappedBidValue
  omega

/-- The weight of a bid fits in 128 bits. -/
theorem bidWeight_lt (bid : CandidateBid) : bidWeight bid < 2 ^ 128 := by
  have factor := bid.terms.builderBoostFactor.toNat_lt
  have value := cappedBidValue_lt bid
  unfold bidWeight
  calc bid.terms.builderBoostFactor.toNat * cappedBidValue bid
      < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' factor value
    _ = 2 ^ 128 := by rw [← Nat.pow_add]

/-- The heaviest bid of a list is a member of it. -/
private theorem heaviestBid_mem : ∀ {l : List CandidateBid} {bid : CandidateBid},
    heaviestBid l = some bid → bid ∈ l
  | [], _, h => by simp [heaviestBid] at h
  | b :: rest, bid, h => by
    unfold heaviestBid at h
    cases hr : heaviestBid rest with
    | none => rw [hr] at h; cases h; simp
    | some o =>
      simp only [hr] at h
      have := heaviestBid_mem hr
      by_cases w : bidWeight o ≤ bidWeight b
      · simp only [w, ite_true] at h; cases h; simp
      · simp only [w, ite_false] at h; cases h; simp [this]

/-- The heaviest bid of a list is none exactly when the list is empty. -/
theorem heaviestBid_eq_none_iff : ∀ {l : List CandidateBid},
    heaviestBid l = none ↔ l = []
  | [] => by simp [heaviestBid]
  | b :: rest => by
    unfold heaviestBid
    cases hr : heaviestBid rest with
    | none => simp [heaviestBid_eq_none_iff.mp hr]
    | some o =>
      simp only
      by_cases w : bidWeight o ≤ bidWeight b <;> simp [w]

/-- The heaviest bid of a list weighs at least each member. -/
private theorem heaviestBid_max : ∀ {l : List CandidateBid} {bid : CandidateBid},
    heaviestBid l = some bid → ∀ other ∈ l, bidWeight other ≤ bidWeight bid
  | [], _, h, _, _ => by simp [heaviestBid] at h
  | b :: rest, bid, h, other, listed => by
    unfold heaviestBid at h
    cases hr : heaviestBid rest with
    | none =>
      rw [hr] at h; cases h
      have := heaviestBid_eq_none_iff.mp hr
      subst this
      simp at listed; subst listed; exact Nat.le_refl _
    | some o =>
      simp only [hr] at h
      have ih := heaviestBid_max hr
      rcases List.mem_cons.mp listed with rfl | inRest
      · by_cases w : bidWeight o ≤ bidWeight other
        · simp only [w, ite_true] at h; cases h; exact Nat.le_refl _
        · simp only [w, ite_false] at h; cases h; omega
      · have := ih other inRest
        by_cases w : bidWeight o ≤ bidWeight b
        · simp only [w, ite_true] at h; cases h; omega
        · simp only [w, ite_false] at h; cases h; exact this

/-- A bid heavier than every earlier one and at least as heavy as every later one is heaviest. -/
private theorem heaviestBid_eq_of_first_max (pre : List CandidateBid) (bid : CandidateBid)
    (post : List CandidateBid)
    (before : ∀ other ∈ pre, bidWeight other < bidWeight bid)
    (after : ∀ other ∈ post, bidWeight other ≤ bidWeight bid) :
    heaviestBid (pre ++ bid :: post) = some bid := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    unfold heaviestBid
    cases hr : heaviestBid post with
    | none => rfl
    | some other =>
      simp only [after other (heaviestBid_mem hr), ite_true]
  | cons a rest ih =>
    simp only [List.cons_append]
    unfold heaviestBid
    have hrest := ih (fun other mem => before other (List.mem_cons_of_mem a mem))
    rw [hrest]
    have ha : bidWeight a < bidWeight bid := before a List.mem_cons_self
    simp only [Nat.not_le.mpr ha, ite_false]

/-- The heaviest bid of a list is the first one of largest weight, which is EthLib's tie-break. -/
theorem heaviestBid_eq_some_iff {l : List CandidateBid} {bid : CandidateBid} :
    heaviestBid l = some bid ↔
      ∃ pre post, l = pre ++ bid :: post ∧
        (∀ other ∈ pre, bidWeight other < bidWeight bid) ∧
        (∀ other ∈ post, bidWeight other ≤ bidWeight bid) := by
  constructor
  · intro chosen
    induction l generalizing bid with
    | nil => simp [heaviestBid] at chosen
    | cons a rest ih =>
      unfold heaviestBid at chosen
      cases hr : heaviestBid rest with
      | none =>
        simp only [hr] at chosen
        cases chosen
        obtain rfl := heaviestBid_eq_none_iff.mp hr
        exact ⟨[], [], rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
      | some other =>
        simp only [hr] at chosen
        by_cases w : bidWeight other ≤ bidWeight a
        · simp only [w, ite_true] at chosen
          cases chosen
          refine ⟨[], rest, rfl, fun _ h => by simp at h, fun x mem => ?_⟩
          exact Nat.le_trans (heaviestBid_max hr x mem) w
        · simp only [w, ite_false] at chosen
          cases chosen
          obtain ⟨pre, post, split, before, after⟩ := ih hr
          refine ⟨a :: pre, post, by rw [split]; rfl, ?_, after⟩
          intro x mem
          rcases List.mem_cons.mp mem with rfl | inPre
          · omega
          · exact before x inPre
  · rintro ⟨pre, post, rfl, before, after⟩
    exact heaviestBid_eq_of_first_max pre bid post before after

/-- A map that keeps weights commutes with the heaviest bid. -/
private theorem heaviestBid_map {change : CandidateBid → CandidateBid}
    (weight : ∀ bid, bidWeight (change bid) = bidWeight bid) :
    ∀ l : List CandidateBid, heaviestBid (l.map change) = (heaviestBid l).map change
  | [] => by simp [heaviestBid]
  | b :: rest => by
    simp only [List.map_cons, heaviestBid]
    rw [heaviestBid_map weight rest]
    cases heaviestBid rest with
    | none => simp
    | some o =>
      simp only [Option.map_some, weight]
      split <;> simp

/-- A chosen bid is the heaviest of the accepted bids that fit, and beats the local value. -/
private theorem selectPayload_some {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid}
    (chosen : selectPayload feeRecipient targetGasLimit localValue bids = some bid) :
    heaviestBid ((bids.filter (bidEligible feeRecipient targetGasLimit)).filter bidAccepted) =
        some bid ∧
      100 * localValue < bidWeight bid * GWEI_TO_WEI := by
  -- The bids that compete: those that fit the proposer, then those that their terms accept.
  generalize competing : (bids.filter (bidEligible feeRecipient targetGasLimit)).filter
    bidAccepted = candidates
  have unfolded : selectPayload feeRecipient targetGasLimit localValue bids =
      (heaviestBid candidates).filter fun bid =>
        100 * localValue < bidWeight bid * GWEI_TO_WEI := by
    rw [← competing]
    rfl
  rw [unfolded] at chosen
  cases h : heaviestBid candidates with
  | none => simp [h] at chosen
  | some o =>
    simp only [h, Option.filter_some] at chosen
    split at chosen
    · rename_i hp
      cases chosen
      exact ⟨rfl, by simpa using hp⟩
    · simp at chosen

/-- The node keeps its local payload exactly when no accepted bid that fits weighs more. -/
private theorem selectPayload_eq_none_iff_mem_filter {feeRecipient : ExecutionAddress}
    {targetGasLimit : UInt64} {localValue : Nat} {bids : List CandidateBid} :
    selectPayload feeRecipient targetGasLimit localValue bids = none ↔
      ∀ bid ∈ bids.filter (bidEligible feeRecipient targetGasLimit), bidAccepted bid = true →
        bidWeight bid * GWEI_TO_WEI ≤ 100 * localValue := by
  -- The bids that fit the proposer, among which the node chooses.
  generalize eligible : bids.filter (bidEligible feeRecipient targetGasLimit) = fit
  have unfolded : selectPayload feeRecipient targetGasLimit localValue bids =
      (heaviestBid (fit.filter bidAccepted)).filter fun bid =>
        100 * localValue < bidWeight bid * GWEI_TO_WEI := by
    rw [← eligible]
    rfl
  rw [unfolded]
  constructor
  · intro none other listed accepted
    by_contra lt
    have lt : 100 * localValue < bidWeight other * GWEI_TO_WEI := by omega
    have inl := List.mem_filter.mpr ⟨listed, accepted⟩
    cases h : heaviestBid (fit.filter bidAccepted) with
    | none =>
      simp [heaviestBid_eq_none_iff] at h
      rw [h other listed] at accepted
      cases accepted
    | some o =>
      have le := heaviestBid_max h other inl
      have lt' : 100 * localValue < bidWeight o * GWEI_TO_WEI :=
        Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ le)
      simp [h] at none
      omega
  · intro all
    cases h : heaviestBid (fit.filter bidAccepted) with
    | none => simp
    | some o =>
      have mem := List.mem_filter.mp (heaviestBid_mem h)
      have := all o mem.1 mem.2
      simp only [Option.filter_some]
      simp [Nat.not_lt.mpr this]

/-- A bid fits exactly when it pays the proposer's fee recipient and its gas limit passes the step.
-/
theorem bidEligible_eq_true_iff {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {bid : CandidateBid} :
    bidEligible feeRecipient targetGasLimit bid = true ↔
      bid.feeRecipient = feeRecipient ∧
        isGasLimitTargetCompatible bid.parentGasLimit bid.gasLimit targetGasLimit = .ok true := by
  unfold bidEligible
  cases isGasLimitTargetCompatible bid.parentGasLimit bid.gasLimit targetGasLimit with
  | error e => simp
  | ok compatible => cases compatible <;> simp

/-- A chosen bid is in the list, fits the proposer, and its terms accept it. -/
theorem selectPayload_accepted {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid}
    (chosen : selectPayload feeRecipient targetGasLimit localValue bids = some bid) :
    bid ∈ bids ∧ bidEligible feeRecipient targetGasLimit bid = true ∧ bidAccepted bid = true := by
  obtain ⟨eligible, accepted⟩ :=
    List.mem_filter.mp (heaviestBid_mem (selectPayload_some chosen).1)
  obtain ⟨listed, fits⟩ := List.mem_filter.mp eligible
  exact ⟨listed, fits, accepted⟩

/-- A chosen bid pays the proposer's fee recipient.

Its gas limit is the step from that of its parent payload toward the proposer's target. -/
theorem selectPayload_eligible {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid}
    (chosen : selectPayload feeRecipient targetGasLimit localValue bids = some bid) :
    bid.feeRecipient = feeRecipient ∧
      isGasLimitTargetCompatible bid.parentGasLimit bid.gasLimit targetGasLimit = .ok true :=
  bidEligible_eq_true_iff.mp (selectPayload_accepted chosen).2.1

/-- A bid that does not fit the proposer is never chosen, whatever its weight. -/
theorem selectPayload_ne_of_bidEligible_eq_false {feeRecipient : ExecutionAddress}
    {targetGasLimit : UInt64} {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid}
    (unfit : bidEligible feeRecipient targetGasLimit bid = false) :
    selectPayload feeRecipient targetGasLimit localValue bids ≠ some bid := by
  intro chosen
  rw [(selectPayload_accepted chosen).2.1] at unfit
  cases unfit

/-- The choice among the bids of a list that fit the proposer is the choice among all of them. -/
theorem selectPayload_filter_bidEligible {feeRecipient : ExecutionAddress}
    {targetGasLimit : UInt64} {localValue : Nat} {bids : List CandidateBid} :
    selectPayload feeRecipient targetGasLimit localValue
        (bids.filter (bidEligible feeRecipient targetGasLimit)) =
      selectPayload feeRecipient targetGasLimit localValue bids := by
  simp only [selectPayload, List.filter_filter, Bool.and_self]

/-- When no bid of the list fits the proposer, the node keeps its local payload. -/
theorem selectPayload_eq_none_of_forall_bidEligible_eq_false {feeRecipient : ExecutionAddress}
    {targetGasLimit : UInt64} {localValue : Nat} {bids : List CandidateBid}
    (unfit : ∀ bid ∈ bids, bidEligible feeRecipient targetGasLimit bid = false) :
    selectPayload feeRecipient targetGasLimit localValue bids = none := by
  cases h : selectPayload feeRecipient targetGasLimit localValue bids with
  | none => rfl
  | some bid =>
    obtain ⟨listed, fits, -⟩ := selectPayload_accepted h
    rw [unfit bid listed] at fits
    cases fits

/-- A chosen bid weighs at least as much as each bid of the list that fits and is accepted. -/
theorem selectPayload_max {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid}
    (chosen : selectPayload feeRecipient targetGasLimit localValue bids = some bid)
    {other : CandidateBid} (listed : other ∈ bids)
    (fits : bidEligible feeRecipient targetGasLimit other = true)
    (accepted : bidAccepted other = true) :
    bidWeight other ≤ bidWeight bid := by
  exact heaviestBid_max (selectPayload_some chosen).1 other
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨listed, fits⟩, accepted⟩)

/-- A chosen bid weighs more than 100 times the local value, in Wei. -/
theorem selectPayload_beats_local {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid}
    (chosen : selectPayload feeRecipient targetGasLimit localValue bids = some bid) :
    100 * localValue < bidWeight bid * GWEI_TO_WEI :=
  (selectPayload_some chosen).2

/-- The node keeps its local payload exactly when no bid that fits and is accepted weighs more.

So the local payload wins a tie. -/
theorem selectPayload_eq_none_iff {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} :
    selectPayload feeRecipient targetGasLimit localValue bids = none ↔
      ∀ bid ∈ bids, bidEligible feeRecipient targetGasLimit bid = true →
        bidAccepted bid = true → bidWeight bid * GWEI_TO_WEI ≤ 100 * localValue := by
  rw [selectPayload_eq_none_iff_mem_filter]
  constructor
  · intro all bid listed fits accepted
    exact all bid (List.mem_filter.mpr ⟨listed, fits⟩) accepted
  · intro all bid eligible accepted
    obtain ⟨listed, fits⟩ := List.mem_filter.mp eligible
    exact all bid listed fits accepted

/-- The choice is the first heaviest accepted fitting bid, exactly when it beats the local value. -/
theorem selectPayload_eq_some_iff {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {bid : CandidateBid} :
    -- The bid is chosen exactly when the parts below hold.
    selectPayload feeRecipient targetGasLimit localValue bids = some bid ↔
      (∃ pre post,
        -- The bids that fit and that their terms accept are `pre`, then the bid, then `post`.
        (bids.filter (bidEligible feeRecipient targetGasLimit)).filter bidAccepted =
          pre ++ bid :: post ∧
        -- Every bid before it weighs strictly less.
        (∀ other ∈ pre, bidWeight other < bidWeight bid) ∧
        -- Every bid after it weighs at most as much.
        (∀ other ∈ post, bidWeight other ≤ bidWeight bid)) ∧
      -- It outweighs the local value, both in hundredths of a Wei, so the local payload wins a tie.
      100 * localValue < bidWeight bid * GWEI_TO_WEI := by
  constructor
  · intro chosen
    obtain ⟨heaviest, beats⟩ := selectPayload_some chosen
    exact ⟨heaviestBid_eq_some_iff.mp heaviest, beats⟩
  · rintro ⟨firstMax, beats⟩
    have heaviest := heaviestBid_eq_some_iff.mpr firstMax
    dsimp only [selectPayload]
    rw [heaviest]
    simp [Option.filter_some, beats]

/-- A change of bids that keeps their signers, terms, values and fit keeps the choice. -/
theorem selectPayload_map {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {change : CandidateBid → CandidateBid}
    -- The change keeps the signer of each bid.
    (signer : ∀ bid, (change bid).signer = bid.signer)
    -- It keeps the terms of each bid.
    (terms : ∀ bid, (change bid).terms = bid.terms)
    -- It keeps the value of each bid, with the execution payment counted up to its cap.
    (value : ∀ bid, cappedBidValue (change bid) = cappedBidValue bid)
    -- It keeps whether each bid fits the fee recipient and the target gas limit.
    (fits : ∀ bid, bidEligible feeRecipient targetGasLimit (change bid) =
      bidEligible feeRecipient targetGasLimit bid) :
    -- The choice among the changed bids is the change of the choice among the bids.
    selectPayload feeRecipient targetGasLimit localValue (bids.map change) =
      (selectPayload feeRecipient targetGasLimit localValue bids).map change := by
  have accepted : ∀ bid, bidAccepted (change bid) = bidAccepted bid := by
    intro bid
    simp [bidAccepted, signer, terms, value]
  have weight : ∀ bid, bidWeight (change bid) = bidWeight bid := by
    intro bid
    simp [bidWeight, terms, value]
  -- The change commutes with both filters, so it maps the bids that compete.
  have filt : ((bids.map change).filter (bidEligible feeRecipient targetGasLimit)).filter
        bidAccepted =
      ((bids.filter (bidEligible feeRecipient targetGasLimit)).filter bidAccepted).map change := by
    have fits' : bidEligible feeRecipient targetGasLimit ∘ change =
        bidEligible feeRecipient targetGasLimit := funext fits
    have accepted' : bidAccepted ∘ change = bidAccepted := funext accepted
    rw [List.filter_map, fits', List.filter_map, accepted']
  show (heaviestBid (((bids.map change).filter (bidEligible feeRecipient targetGasLimit)).filter
      bidAccepted)).filter _ = Option.map change ((heaviestBid
        ((bids.filter (bidEligible feeRecipient targetGasLimit)).filter bidAccepted)).filter _)
  rw [filt, heaviestBid_map weight]
  cases heaviestBid ((bids.filter (bidEligible feeRecipient targetGasLimit)).filter
      bidAccepted) with
  | none => simp
  | some o =>
    simp only [Option.map_some, Option.filter_some, weight]
    split <;> simp

/-- A bid that passes the proposer's checks gives a candidate fitting the preferences they read. -/
theorem bidEligible_ofBid_of_validateBid {config : Config} {checks : SignatureChecks}
    {store : Store preset fork}
    -- The store is from Gloas.
    {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32}
    {preferences : Slot × Root → Option ProposerPreferences} {parentGasLimit : UInt64}
    {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {terms : BidTerms} {bid : CandidateBid}
    {dependentRoot : Root} {known : ProposerPreferences}
    -- From Gloas, the bid passes the checks of the proposer, with the parent gas limit given.
    (valid : BuilderApi.validateBid config checks store state gloas parentHash preferences
      parentGasLimit parentRequests signed = .ok ())
    -- The dependent root of the shuffling, for the parent of the bid and the epoch of its slot.
    (root : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The preferences for the slot of the bid and that root, which exist once the checks pass.
    (found : preferences (signed.message.slot, dependentRoot) = some known)
    -- The candidate made from the bid takes the parent gas limit that the checks read.
    (candidate : CandidateBid.ofBid state gloas signed terms parentGasLimit = .ok bid) :
    -- The candidate pays the fee recipient and steps toward the target gas limit of `known`.
    bidEligible known.feeRecipient known.targetGasLimit bid = true := by
  obtain ⟨-, _, -, -, -, -, root', known', rootEq, foundEq, fee, -, -, -, -, -, gas, -, -⟩ :=
    BuilderApi.validateBid_ok_iff.mp valid
  -- The validation read the same dependent root, so the same preferences.
  obtain rfl : root' = dependentRoot := Except.ok.inj (rootEq.symm.trans root)
  obtain rfl : known' = known := Option.some.inj (foundEq.symm.trans found)
  -- The candidate copies the fee recipient and the gas limit of the bid.
  obtain ⟨builder, -, made⟩ := bind_ok_iff.mp candidate
  cases made
  exact bidEligible_eq_true_iff.mpr ⟨fee, gas⟩

/-- Under any terms, a gossip-accepted bid gives a candidate fitting the preferences gossip read. -/
theorem exists_bidEligible_of_validateExecutionPayloadBid_eq_accept
    -- The node's configuration, signature checks, seen messages and fork choice store.
    {config : Config} {checks : SignatureChecks} {seen : Seen} {store : Store preset fork}
    -- The store is from Gloas and the node receives a signed bid at the given time.
    {gloas : .glamsterdam ≤ fork} {signed : SignedExecutionPayloadBid preset fork}
    {currentTimeMs : UInt64}
    -- The terms to apply to the candidate.
    (terms : BidTerms)
    -- Gossip accepts the signed bid.
    (valid : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok .accept) :
    -- Gossip supplies the inputs to build the candidate and check its eligibility.
    ∃ state advanced dependentRoot preferences parentGasLimit bid,
      -- The store holds the state of the parent block.
      store.blockStates[signed.message.parentBlockRoot]? = some state ∧
      -- Processing the slots advances that state to the slot of the bid.
      processSlots config checks state signed.message.slot = .ok advanced ∧
      -- The dependent root is for the proposal epoch on the chain of the parent block.
      store.getShufflingDependentRoot signed.message.parentBlockRoot
        (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot ∧
      -- The node has the preferences for the slot and that root.
      seen.proposerPreferencesFor (signed.message.slot, dependentRoot) = some preferences ∧
      -- The gas limit comes from the verified payload with the parent hash.
      store.verifiedPayloadGasLimit gloas signed.message.parentBlockHash = some parentGasLimit ∧
      -- The candidate takes its signer from the advanced state and uses that gas limit.
      CandidateBid.ofBid advanced gloas signed terms parentGasLimit = .ok bid ∧
      -- It fits the fee recipient and the target gas limit of those preferences.
      bidEligible preferences.feeRecipient preferences.targetGasLimit bid = true := by
  obtain ⟨state, advanced, builder, held, slots, found, -⟩ :=
    builderMayExit_of_validateExecutionPayloadBid_eq_accept valid
  obtain ⟨dependentRoot, preferences, parentGasLimit, dependent, preferred, fee, payload, gas⟩ :=
    exists_proposerPreferences_of_validateExecutionPayloadBid_eq_accept valid
  refine ⟨state, advanced, dependentRoot, preferences, parentGasLimit, ?_⟩
  -- The registry entry that gossip checked supplies the signer of the candidate.
  rw [CandidateBid.ofBid, getBuilder_eq_ok_iff.mpr found]
  exact ⟨_, held, slots, dependent, preferred, payload, rfl, bidEligible_eq_true_iff.mpr ⟨fee, gas⟩⟩

/-- An execution payment at or above its cap counts as the cap, whatever its size. -/
theorem cappedBidValue_cap {bid : CandidateBid} {payment : Gwei}
    (above : bid.terms.maxExecutionPayment ≤ bid.executionPayment)
    (raised : bid.terms.maxExecutionPayment ≤ payment) :
    cappedBidValue { bid with executionPayment := payment } = cappedBidValue bid := by
  have a : bid.terms.maxExecutionPayment.toNat ≤ bid.executionPayment.toNat := above
  have r : bid.terms.maxExecutionPayment.toNat ≤ payment.toNat := raised
  simp only [cappedBidValue, builderBidValue]
  rw [Nat.min_eq_right a, Nat.min_eq_right r]

/-- Changing the execution payments that reach their caps keeps the choice. -/
theorem selectPayload_cap {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {localValue : Nat} {bids : List CandidateBid} {payment : CandidateBid → Gwei}
    -- Each new payment is at or above the cap of its bid, set by the terms of that bid.
    (raised : ∀ bid, bid.terms.maxExecutionPayment ≤ payment bid) :
    -- The change gives a new execution payment to each bid whose payment reaches its cap.
    let raise := fun bid : CandidateBid =>
      if bid.terms.maxExecutionPayment ≤ bid.executionPayment then
        { bid with executionPayment := payment bid }
      -- A bid whose payment is below its cap stays as it is.
      else bid
    -- The choice among the changed bids is the change of the choice among the bids.
    selectPayload feeRecipient targetGasLimit localValue (bids.map raise) =
      (selectPayload feeRecipient targetGasLimit localValue bids).map raise := by
  intro raise
  refine selectPayload_map (fun bid => ?_) (fun bid => ?_) (fun bid => ?_) (fun bid => ?_)
  · simp only [raise]; split <;> rfl
  · simp only [raise]; split <;> rfl
  · simp only [raise]
    split
    · rename_i h; exact cappedBidValue_cap h (raised bid)
    · rfl
  -- A new payment leaves the fee recipient and the two gas limits of a bid as they are.
  · simp only [raise]; split <;> rfl

/-- Under gossip terms, a bid is accepted exactly when its payments sum to at least the minimum bid.

Gossip validation also requires the execution payment to be zero. -/
theorem bidAccepted_iff_of_gossipTerms {config : BuilderConfig} {bid : CandidateBid}
    (gossip : bid.terms = config.gossipTerms) :
    bidAccepted bid = true ↔
      config.minBid.toNat ≤ bid.value.toNat + bid.executionPayment.toNat := by
  have maxEq : UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
  -- The minimum bid is below 2^64, so the cap of the sum at 2^64 - 1 never decides.
  have floor := config.minBid.toNat_lt
  simp only [bidAccepted, cappedBidValue, gossip, BuilderConfig.gossipTerms]
  simp [builderBidValue_max_cap, maxEq]
  omega

end EthLib.Consensus.BeaconApi
