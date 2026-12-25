module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Forall2
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.DataAvailability.Blob
public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.Proofs.Enr
public import EthLib.Consensus.Proofs.Containers.Requests
public import EthLib.Cryptography.Proofs.Xmss.Checks
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: what an honest proposer computes

It covers the Eth1 vote of a proposer before Heze, the pending deposits and the new state root.

It also covers the on-chain and sync aggregates, the execution requests and the custody requirement.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- Two errors with one code come from one constructor. -/
theorem ProposerError.code_injective (e₁ e₂ : ProposerError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- Each code is one more than the index of its constructor.
  have back : ∀ e : ProposerError, e.code.toNat - 1 = e.ctorIdx := by
    intro e
    cases e <;> rfl
  rw [← back e₁, ← back e₂, h]

/-! ## The Eth1 vote -/

/-- A vote that beats another has at least as many copies. -/
theorem count_le_of_beatsVote {votes : List Eth1Data} {vote best : Eth1Data}
    (beats : beatsVote votes vote best = true) : votes.count best ≤ votes.count vote := by
  simp only [beatsVote, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    at beats
  omega

/-- A vote that does not beat another has at most as many copies. -/
theorem count_le_of_not_beatsVote {votes : List Eth1Data} {vote best : Eth1Data}
    (beats : beatsVote votes vote best = false) : votes.count vote ≤ votes.count best := by
  simp only [beatsVote, Bool.or_eq_false_iff, decide_eq_false_iff_not] at beats
  omega

/-- The walk for the most voted vote ends on a vote of the list.

That vote has at least the copies of the vote it starts from, and of each vote it passes. -/
theorem foldl_beatsVote {votes : List Eth1Data} :
    ∀ (rest : List Eth1Data) (best : Eth1Data), best ∈ votes → (∀ vote ∈ rest, vote ∈ votes) →
      let last := rest.foldl (fun best vote => if beatsVote votes vote best then vote else best)
        best
      last ∈ votes ∧ votes.count best ≤ votes.count last ∧
        ∀ vote ∈ rest, votes.count vote ≤ votes.count last
  | [], best, member, _ => ⟨member, Nat.le_refl _, by simp⟩
  | vote :: rest, best, member, inside => by
    have voteMember := inside vote (by simp)
    -- One step keeps a vote of the list, with at least the copies of both votes it compares.
    have step : (if beatsVote votes vote best then vote else best) ∈ votes ∧
        votes.count best ≤ votes.count (if beatsVote votes vote best then vote else best) ∧
        votes.count vote ≤ votes.count (if beatsVote votes vote best then vote else best) := by
      cases beats : beatsVote votes vote best with
      | true => exact ⟨voteMember, count_le_of_beatsVote beats, Nat.le_refl _⟩
      | false => exact ⟨member, Nat.le_refl _, count_le_of_not_beatsVote beats⟩
    obtain ⟨member', bestLe, voteLe⟩ := step
    obtain ⟨lastMember, middleLe, restLe⟩ :=
      foldl_beatsVote rest _ member' fun other mem => inside other (by simp [mem])
    refine ⟨lastMember, Nat.le_trans bestLe middleLe, ?_⟩
    intro other mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_trans voteLe middleLe
    · exact restLe other mem

/-- The most voted vote of an empty list is the default. -/
theorem mostVoted_nil (default : Eth1Data) : mostVoted [] default = default := rfl

/-- The most voted vote of a nonempty list is in the list, and no vote has more copies there. -/
theorem mostVoted_spec {votes : List Eth1Data} (nonempty : votes ≠ []) (default : Eth1Data) :
    mostVoted votes default ∈ votes ∧
      ∀ vote ∈ votes, votes.count vote ≤ votes.count (mostVoted votes default) := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨member, firstLe, restLe⟩ :=
    foldl_beatsVote (votes := first :: rest) rest first (by simp) fun vote mem => by simp [mem]
  refine ⟨member, ?_⟩
  intro vote mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact firstLe
  · exact restLe vote mem

/-- A vote to consider is the Eth1 data of a candidate block of the chain with enough deposits. -/
theorem mem_votesToConsider_iff {Block : Type} {config : Config} {state : BeaconState preset fork}
    -- The fork is before Heze.
    {before : fork < .hegota} {timestamp : Block → UInt64} {getEth1Data : Block → Eth1Data}
    {periodStart : UInt64} :
    -- This holds for every chain of blocks and every list of votes.
    ∀ {eth1Chain : List Block} {votes : List Eth1Data},
      -- The votes to consider of the chain, from the start of the voting period, are `votes`.
      votesToConsider config state before timestamp getEth1Data periodStart eth1Chain =
        .ok votes →
      -- A vote is among them exactly when it is the Eth1 data of a block of the chain.
      ∀ vote, vote ∈ votes ↔ ∃ block ∈ eth1Chain, getEth1Data block = vote ∧
        -- That block is a candidate block for the voting period.
        isCandidateBlock config (timestamp block) periodStart = .ok true ∧
        -- The deposit count of the vote is at least that of the state.
        (state.eth1Data before).depositCount ≤ vote.depositCount
  | [], votes, made, vote => by
    simp only [votesToConsider, pure, Except.pure, Except.ok.injEq] at made
    subst made
    simp
  | block :: rest, votes, made, vote => by
    unfold votesToConsider at made
    obtain ⟨candidate, candidated, made⟩ := bind_ok_iff.mp made
    obtain ⟨others, othered, made⟩ := bind_ok_iff.mp made
    have tail := mem_votesToConsider_iff othered vote
    split at made
    · rename_i kept
      simp only [pure, Except.pure, Except.ok.injEq] at made
      subst made
      rw [List.mem_cons, tail]
      constructor
      · rintro (rfl | ⟨other, mem, rest⟩)
        · exact ⟨block, by simp, rfl, by rw [candidated, kept.1], kept.2⟩
        · exact ⟨other, by simp [mem], rest⟩
      · rintro ⟨other, mem, named, isCandidate, counted⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl named.symm
        · exact .inr ⟨other, mem, named, isCandidate, counted⟩
    · rename_i dropped
      simp only [pure, Except.pure, Except.ok.injEq] at made
      subst made
      rw [tail]
      constructor
      · rintro ⟨other, mem, rest⟩
        exact ⟨other, by simp [mem], rest⟩
      · rintro ⟨other, mem, named, isCandidate, counted⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [candidated, Except.ok.injEq] at isCandidate
          exact absurd ⟨isCandidate, named ▸ counted⟩ dropped
        · exact ⟨other, mem, named, isCandidate, counted⟩

/-- From Fulu, the vote is the data of the state, whatever the Eth1 chain. -/
theorem getEth1Vote_of_fulu {Block : Type} {config : Config} {state : BeaconState preset fork}
    {before : fork < .hegota} {timestamp : Block → UInt64} {getEth1Data : Block → Eth1Data}
    {eth1Chain : List Block} (fulu : .fusaka ≤ fork) :
    getEth1Vote config state before timestamp getEth1Data eth1Chain =
      .ok (state.eth1Data before) := by
  simp [getEth1Vote, fulu, pure, Except.pure]

/-- From Electra, once the deposits of the contract are all processed, the vote is the state's. -/
theorem getEth1Vote_of_done {Block : Type} {config : Config} {state : BeaconState preset fork}
    {before : fork < .hegota} {timestamp : Block → UInt64} {getEth1Data : Block → Eth1Data}
    {eth1Chain : List Block} (electra : .pectra ≤ fork)
    (done : state.eth1DepositIndex before = state.depositRequestsStartIndex ⟨electra, before⟩) :
    getEth1Vote config state before timestamp getEth1Data eth1Chain =
      .ok (state.eth1Data before) := by
  by_cases fulu : Fork.fusaka ≤ fork
  · exact getEth1Vote_of_fulu fulu
  · simp [getEth1Vote, fulu, electra, done, pure, Except.pure]

/-- Before Fulu, with deposits of the contract left, the vote is the most voted vote to consider.

With no vote of the state among the votes to consider, it is the last vote to consider.

Without a vote to consider, it is the data of the state. -/
theorem getEth1Vote_of_not_done {Block : Type} {config : Config}
    -- The fork is before Heze.
    {state : BeaconState preset fork} {before : fork < .hegota} {timestamp : Block → UInt64}
    {getEth1Data : Block → Eth1Data} {eth1Chain : List Block}
    -- The fork is before Fulu.
    (beforeFulu : fork < .fusaka)
    -- From Electra, the deposits of the contract are not all processed.
    (notDone : ∀ electra : .pectra ≤ fork,
      state.eth1DepositIndex before ≠ state.depositRequestsStartIndex ⟨electra, before⟩) :
    -- The vote reads the start of the voting period and the votes to consider from it.
    getEth1Vote config state before timestamp getEth1Data eth1Chain = (do
      let periodStart ← votingPeriodStartTime config state
      let votes ← votesToConsider config state before timestamp getEth1Data periodStart eth1Chain
      -- It is the most voted of the votes of the state that are votes to consider.
      return mostVoted ((state.eth1DataVotes before).data.toList.filter (· ∈ votes))
        -- With none, it is the last vote to consider, or the data of the state without one.
        (votes.getLast?.getD (state.eth1Data before))) := by
  have notFulu : ¬Fork.fusaka ≤ fork := fun fulu =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le beforeFulu fulu)
  unfold getEth1Vote
  by_cases electra : Fork.pectra ≤ fork
  · simp [notFulu, electra, notDone electra]
  · simp [notFulu, electra]

/-- The Eth1 vote is the data of the state, or the Eth1 data of a candidate block of the chain. -/
theorem getEth1Vote_eq_or_candidate {Block : Type} {config : Config}
    -- The fork is before Heze.
    {state : BeaconState preset fork} {before : fork < .hegota} {timestamp : Block → UInt64}
    {getEth1Data : Block → Eth1Data} {eth1Chain : List Block} {vote : Eth1Data}
    -- The Eth1 vote is `vote`.
    (voted : getEth1Vote config state before timestamp getEth1Data eth1Chain = .ok vote) :
    -- The vote is the Eth1 data of the state.
    vote = state.eth1Data before ∨ ∃ periodStart,
      -- Or the voting period starts at some time.
      votingPeriodStartTime config state = .ok periodStart ∧ ∃ block ∈ eth1Chain,
        -- The vote is the Eth1 data of a block of the chain.
        getEth1Data block = vote ∧
        -- That block is a candidate block for the voting period.
        isCandidateBlock config (timestamp block) periodStart = .ok true ∧
        -- The deposit count of the vote is at least that of the state.
        (state.eth1Data before).depositCount ≤ vote.depositCount := by
  by_cases fulu : Fork.fusaka ≤ fork
  · rw [getEth1Vote_of_fulu fulu, Except.ok.injEq] at voted
    exact .inl voted.symm
  by_cases done : ∃ electra : .pectra ≤ fork,
      state.eth1DepositIndex before = state.depositRequestsStartIndex ⟨electra, before⟩
  · obtain ⟨electra, done⟩ := done
    rw [getEth1Vote_of_done electra done, Except.ok.injEq] at voted
    exact .inl voted.symm
  · rw [getEth1Vote_of_not_done (Nat.lt_of_not_le fulu) (fun electra eq => done ⟨electra, eq⟩)]
      at voted
    obtain ⟨periodStart, started, voted⟩ := bind_ok_iff.mp voted
    obtain ⟨votes, considered, voted⟩ := bind_ok_iff.mp voted
    simp only [pure, Except.pure, Except.ok.injEq] at voted
    subst voted
    have mem := mem_votesToConsider_iff considered
    -- A vote of the state that counts is a vote to consider.
    have candidate : ∀ vote ∈ votes, ∃ block ∈ eth1Chain, getEth1Data block = vote ∧
        isCandidateBlock config (timestamp block) periodStart = .ok true ∧
        (state.eth1Data before).depositCount ≤ vote.depositCount := fun vote member =>
      (mem vote).mp member
    by_cases empty : (state.eth1DataVotes before).data.toList.filter (· ∈ votes) = []
    · rw [empty, mostVoted_nil]
      cases last : votes.getLast? with
      | none => exact .inl rfl
      | some final =>
        exact .inr ⟨periodStart, started, candidate final (List.mem_of_getLast? last)⟩
    · have member := (mostVoted_spec empty (votes.getLast?.getD (state.eth1Data before))).1
      exact .inr ⟨periodStart, started, candidate _ (by simpa using (List.mem_filter.mp member).2)⟩

/-- The Eth1 vote never has a smaller deposit count than the data of the state. -/
theorem depositCount_le_of_getEth1Vote {Block : Type} {config : Config}
    {state : BeaconState preset fork} {before : fork < .hegota} {timestamp : Block → UInt64}
    {getEth1Data : Block → Eth1Data} {eth1Chain : List Block} {vote : Eth1Data}
    (voted : getEth1Vote config state before timestamp getEth1Data eth1Chain = .ok vote) :
    (state.eth1Data before).depositCount ≤ vote.depositCount := by
  rcases getEth1Vote_eq_or_candidate voted with rfl | ⟨_, _, _, _, _, _, counted⟩
  · exact UInt64.le_refl _
  · exact counted

/-- Before Fulu, with deposits of the contract left, let a vote of the state be a vote to consider.

Then the Eth1 vote is also a vote of the state and a vote to consider.

No vote to consider has more copies among the votes of the state. -/
theorem getEth1Vote_most_voted {Block : Type} {config : Config}
    -- The fork is before Heze.
    {state : BeaconState preset fork} {before : fork < .hegota} {timestamp : Block → UInt64}
    {getEth1Data : Block → Eth1Data} {eth1Chain : List Block} {vote : Eth1Data}
    {periodStart : UInt64} {votes : List Eth1Data}
    -- The fork is before Fulu.
    (beforeFulu : fork < .fusaka)
    -- From Electra, the deposits of the contract are not all processed.
    (notDone : ∀ electra : .pectra ≤ fork,
      state.eth1DepositIndex before ≠ state.depositRequestsStartIndex ⟨electra, before⟩)
    -- The voting period starts at `periodStart`.
    (started : votingPeriodStartTime config state = .ok periodStart)
    -- The votes to consider are `votes`.
    (considered :
      votesToConsider config state before timestamp getEth1Data periodStart eth1Chain = .ok votes)
    -- The Eth1 vote is `vote`.
    (voted : getEth1Vote config state before timestamp getEth1Data eth1Chain = .ok vote)
    -- Some vote `other` is a vote to consider.
    {other : Eth1Data} (otherMem : other ∈ votes)
    -- That vote `other` is also a vote of the state.
    (otherVoted : other ∈ (state.eth1DataVotes before).data.toList) :
    -- The Eth1 vote is a vote of the state.
    vote ∈ votes ∧ vote ∈ (state.eth1DataVotes before).data.toList ∧
      -- Among the votes of the state that are votes to consider, `other` has at most its copies.
      let valid := (state.eth1DataVotes before).data.toList.filter (· ∈ votes)
      valid.count other ≤ valid.count vote := by
  rw [getEth1Vote_of_not_done beforeFulu notDone] at voted
  simp only [started, considered, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at voted
  subst voted
  have otherValid : other ∈ (state.eth1DataVotes before).data.toList.filter (· ∈ votes) :=
    List.mem_filter.mpr ⟨otherVoted, by simpa using otherMem⟩
  obtain ⟨member, most⟩ :=
    mostVoted_spec (List.ne_nil_of_mem otherValid) (votes.getLast?.getD (state.eth1Data before))
  obtain ⟨inState, inVotes⟩ := List.mem_filter.mp member
  exact ⟨by simpa using inVotes, inState, most other otherValid⟩

/-! ## Pending deposits -/

/-- In Electra, the pending deposit count is at most the most deposits per block. -/
theorem getEth1PendingDepositCount_le (state : BeaconState preset fork)
    (electra : .pectra ≤ fork ∧ fork < .fusaka) :
    getEth1PendingDepositCount state electra ≤ preset.MAX_DEPOSITS := by
  unfold getEth1PendingDepositCount
  dsimp only
  split
  · exact Std.min_le_left
  · exact UInt64.zero_le

/-- In Electra, the pending deposit count is the number of deposits that the block must hold. -/
theorem expectedDepositCount_eq_getEth1PendingDepositCount (state : BeaconState preset fork)
    (electra : .pectra ≤ fork ∧ fork < .fusaka) :
    expectedDepositCount state (Nat.lt_trans electra.2 (by decide)) =
      .ok (getEth1PendingDepositCount state electra).toNat := by
  have notFulu : ¬Fork.fusaka ≤ fork := fun fulu =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le electra.2 fulu)
  unfold expectedDepositCount getEth1PendingDepositCount
  simp only [notFulu, electra.1, ite_false, dite_true]
  split <;> rfl

/-! ## The state root -/

/-- The new state root is the root of the state after the block with an empty signature.

The transition runs without the checks of the result. -/
theorem computeNewStateRoot_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    {block : BeaconBlock preset fork} {root : Root} :
    computeNewStateRoot config checks engine state block = .ok root ↔
      ∃ post, stateTransition config checks engine state
          ⟨block, fun _ => Vector.replicate 96 0, fun _ => Vector.replicate _ 0⟩ false = .ok post ∧
        SszType.hashTreeRoot post = .ok root := by
  unfold computeNewStateRoot
  simp only [bind_ok_iff, mapError_ok_iff]

/-- The block processing never reads the state root of the block. -/
theorem processBlock_stateRoot (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) (root : Root) :
    processBlock config checks engine state { block with stateRoot := root } =
      processBlock config checks engine state block := by
  cases block
  rfl

/-- A block that carries the new state root passes the full state transition, checks included. -/
theorem stateTransition_of_computeNewStateRoot {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    {block : BeaconBlock preset fork} {root : Root}
    -- The new state root of the block is `root`.
    (computed : computeNewStateRoot config checks engine state block = .ok root)
    {signature : Until .pq fork BLSSignature} {xmssSignature : Since .pq fork XMSSSignature}
    -- The signature passes the check of the block signature, on the state at the slot of the block.
    (signed : ∀ slotted, processSlots config checks state block.slot = .ok slotted →
      verifyBlockSignature config checks slotted
        { message := { block with stateRoot := root }, signature, xmssSignature } = .ok true) :
    -- The block with that root and the signature passes the transition, to a state `post`.
    ∃ post, stateTransition config checks engine state
        { message := { block with stateRoot := root }, signature, xmssSignature } = .ok post ∧
      -- The root of `post` is the root that the block carries.
      SszType.hashTreeRoot post = .ok root := by
  obtain ⟨post, transitioned, rooted⟩ := computeNewStateRoot_eq_ok_iff.mp computed
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  -- The block with the new root runs as the block without it, and it then passes both checks.
  exact ⟨run.result, stateTransition_eq_result
    (signed := ⟨{ block with stateRoot := root }, signature, xmssSignature⟩)
    (validateResult := true)
    { advanced := run.advanced
      advancedOk := run.advancedOk
      block :=
        { signatureOk := fun _ => signed run.advanced run.advancedOk
          processed := run.result
          processedOk := (processBlock_stateRoot config checks engine run.advanced block root).trans
            run.block.processedOk
          rootOk := fun _ => rooted } }, rooted⟩

/-! ## The on-chain aggregate -/

/-- The committee of a network aggregate is the first committee whose bit it sets. -/
theorem committeeOfAggregate_eq_ok_iff {electra : .pectra ≤ fork}
    {aggregate : Attestation preset fork} {keyed : CommitteeIndex × Attestation preset fork} :
    committeeOfAggregate electra aggregate = .ok keyed ↔
      (getCommitteeIndices (aggregate.committeeBits electra)).head? = some keyed.1 ∧
        keyed.2 = aggregate := by
  unfold committeeOfAggregate
  split
  · rename_i index named
    rw [named]
    constructor
    · rintro ⟨⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨first, second⟩
      cases keyed
      simp_all
  · rename_i none_
    simp [none_]

/-- The indices of the set bits from a start increase strictly, and are at least the start. -/
theorem filterMap_zipIdx_increasing (bits : List Bool) (start : Nat)
    (small : start + bits.length ≤ 2 ^ 64) :
    ((bits.zipIdx start).filterMap fun (bit, index) =>
        if bit then some index.toUInt64 else none).Pairwise (· < ·) ∧
      ∀ index ∈ (bits.zipIdx start).filterMap (fun (bit, index) =>
        if bit then some index.toUInt64 else none), start ≤ index.toNat := by
  induction bits generalizing start with
  | nil => simp
  | cons bit rest ih =>
    obtain ⟨increasing, above⟩ := ih (start + 1) (by simp at small; omega)
    have startNat : start.toUInt64.toNat = start := by
      have lt : start < 2 ^ 64 := by simp at small; omega
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases bit with
    | false =>
      refine ⟨increasing, fun index member => ?_⟩
      have := above index member
      omega
    | true =>
      refine ⟨List.pairwise_cons.mpr ⟨fun index member => ?_, increasing⟩, fun index member => ?_⟩
      · rw [UInt64.lt_iff_toNat_lt, startNat]
        have := above index member
        omega
      · rcases List.mem_cons.mp member with rfl | member
        · rw [startNat]
        · have := above index member
          omega

/-- Joining arrays from an accumulator gives the accumulator, then each array in turn. -/
theorem foldl_append_toList {α β : Type} (f : α → Array β) (l : List α) (acc : Array β) :
    ((l.map f).foldl (· ++ ·) acc).toList = acc.toList ++ l.flatMap fun x => (f x).toList := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih => simp [ih]

/-- From Electra, the committees that committee bits name are below their number. -/
theorem lt_of_mem_getCommitteeIndices {count : Nat}
    {bits : Serialization.Ssz.Bitvector count} {index : CommitteeIndex}
    (member : index ∈ getCommitteeIndices bits) : index.toNat < count := by
  unfold getCommitteeIndices at member
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    List.mem_zipIdx_iff_getElem?, Prod.exists] at member
  obtain ⟨bit, position, found, -, rfl⟩ := member
  have inside := (List.getElem?_eq_some_iff.mp found).1
  simp only [Vector.length_toList] at inside
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) inside

/-- The committees that committee bits name increase strictly. -/
theorem getCommitteeIndices_sorted {count : Nat} (bits : Serialization.Ssz.Bitvector count)
    (small : count ≤ 2 ^ 64) : (getCommitteeIndices bits).Pairwise (· < ·) := by
  unfold getCommitteeIndices
  exact (filterMap_zipIdx_increasing _ 0 (by simpa using small)).1

/-- The order of the aggregates by their committee is transitive. -/
theorem committee_le_trans (a b c : CommitteeIndex × Attestation preset fork)
    (ab : decide (a.1 ≤ b.1) = true) (bc : decide (b.1 ≤ c.1) = true) : decide (a.1 ≤ c.1) = true :=
  decide_eq_true (UInt64.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))

/-- Any two aggregates compare by their committee, one way or the other. -/
theorem committee_le_total (a b : CommitteeIndex × Attestation preset fork) :
    (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
  rcases UInt64.le_total a.1 b.1 with le | le <;> simp [le]

/-- The on-chain aggregate joins the network aggregates in the order of their committees. -/
theorem computeOnChainAggregate_spec
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {attestation : Attestation preset fork}
    -- The on-chain aggregate of the network aggregates is `attestation`.
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    -- Some order of the aggregates, each with a committee, is a permutation of them.
    ∃ ordered : List (CommitteeIndex × Attestation preset fork),
      (ordered.map (·.2)).Perm networkAggregates ∧
      -- The order is sorted by the committee.
      ordered.Pairwise (fun a b => a.1 ≤ b.1) ∧
      -- The committee of each aggregate is the first committee that its bits name.
      (∀ keyed ∈ ordered,
        (getCommitteeIndices (keyed.2.committeeBits electra)).head? = some keyed.1) ∧
      -- The aggregation bits are those of each aggregate, in that order.
      attestation.aggregationBits.bits =
        (ordered.map (·.2.aggregationBits.bits)).foldl (· ++ ·) #[] ∧
      (∀ before : fork < .pq,
        -- The signature is the aggregate of their signatures, in that order.
        Signatures.aggregate (ordered.map fun entry => entry.2.signature before).toArray =
          .ok (attestation.signature before) ∧
        -- That signature is not the point at infinity.
        attestation.signature before ≠ Signatures.G2_POINT_AT_INFINITY) ∧
      -- The data is the data of the first aggregate of the order.
      ∃ first, ordered.head? = some first ∧ attestation.data = first.2.data := by
  unfold computeOnChainAggregate at joined
  obtain ⟨keyed, keyedOk, joined⟩ := bind_ok_iff.mp joined
  have seconds : keyed.map (·.2) = networkAggregates := by
    have := map_of_mapM_ok (p := (·.2)) (q := id)
      (fun x y step => (committeeOfAggregate_eq_ok_iff.mp step).2) keyedOk
    simpa using this
  have perm := List.mergeSort_perm keyed fun a b => decide (a.1 ≤ b.1)
  refine ⟨keyed.mergeSort fun a b => decide (a.1 ≤ b.1), ?_, ?_, ?_, ?_⟩
  · rw [← seconds]
    exact perm.map _
  · exact (List.pairwise_mergeSort committee_le_trans committee_le_total keyed).imp
      of_decide_eq_true
  · intro entry member
    obtain ⟨aggregate, -, step⟩ := mapM_ok_mem keyedOk entry (perm.mem_iff.mp member)
    have ⟨named, same⟩ := committeeOfAggregate_eq_ok_iff.mp step
    rw [same]
    exact named
  · dsimp only at joined
    split at joined
    · rename_i first headed
      split at joined
      · by_cases before : fork < .pq
        · simp only [before, ↓reduceDIte] at joined
          obtain ⟨aggregate, signed, joined⟩ := bind_ok_iff.mp joined
          simp only [pure, Except.pure, bind, Except.bind] at joined
          split at joined
          · rename_i signature mapped
            simp only [Except.ok.injEq, Option.some.injEq] at joined
            subst joined
            -- At the point at infinity there is no attestation.
            cases aggregate with
            | none => cases mapped
            | some joint =>
            obtain rfl := Option.some.inj mapped
            -- Before PQ the signature is the aggregate of those of the aggregates.
            exact ⟨rfl, fun _ =>
              blsAggregateSignatures_eq_ok_some_iff.mp (mapError_ok_iff.mp signed), first, headed,
              rfl⟩
          · cases joined
        · simp only [before, ↓reduceDIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
            Option.some.injEq] at joined
          subst joined
          exact ⟨rfl, fun early => absurd early before, first, headed, rfl⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at joined
    · simp [throw, throwThe, MonadExceptOf.throw] at joined

/-- From Electra, the on-chain aggregate is none only at the point at infinity. -/
theorem computeOnChainAggregate_eq_ok_none
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)}
    -- The network aggregates give no on-chain aggregate.
    (joined : computeOnChainAggregate electra networkAggregates = .ok none) :
    -- Some order of the aggregates, each with a committee, is a permutation of them.
    ∃ ordered : List (CommitteeIndex × Attestation preset fork),
      (ordered.map (·.2)).Perm networkAggregates ∧
      -- The order is sorted by the committee.
      ordered.Pairwise (fun a b => a.1 ≤ b.1) ∧
      ∃ before : fork < .pq,
        -- Their signatures, in that order, aggregate to the point at infinity.
        Signatures.aggregate (ordered.map fun entry => entry.2.signature before).toArray =
          .ok Signatures.G2_POINT_AT_INFINITY := by
  unfold computeOnChainAggregate at joined
  obtain ⟨keyed, keyedOk, joined⟩ := bind_ok_iff.mp joined
  have seconds : keyed.map (·.2) = networkAggregates := by
    have := map_of_mapM_ok (p := (·.2)) (q := id)
      (fun x y step => (committeeOfAggregate_eq_ok_iff.mp step).2) keyedOk
    simpa using this
  have perm := List.mergeSort_perm keyed fun a b => decide (a.1 ≤ b.1)
  refine ⟨keyed.mergeSort fun a b => decide (a.1 ≤ b.1), ?_, ?_, ?_⟩
  · rw [← seconds]
    exact perm.map _
  · exact (List.pairwise_mergeSort committee_le_trans committee_le_total keyed).imp
      of_decide_eq_true
  · dsimp only at joined
    split at joined
    · split at joined
      -- From PQ there is always an attestation, so the fork is before PQ.
      · by_cases before : fork < .pq
        · simp only [before, ↓reduceDIte] at joined
          obtain ⟨aggregate, signed, joined⟩ := bind_ok_iff.mp joined
          simp only [pure, Except.pure, bind, Except.bind] at joined
          split at joined
          · cases joined
          · rename_i unmapped
            cases aggregate with
            | none =>
              exact ⟨before, blsAggregateSignatures_eq_ok_none_iff.mp (mapError_ok_iff.mp signed)⟩
            | some joint => exact (unmapped _ rfl).elim
        · simp [before, pure, Except.pure, bind, Except.bind] at joined
      · simp [throw, throwThe, MonadExceptOf.throw] at joined
    · simp [throw, throwThe, MonadExceptOf.throw] at joined

/-- The committee bits of the on-chain aggregate mark the committees of the network aggregates. -/
theorem committeeBits_computeOnChainAggregate
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {attestation : Attestation preset fork}
    -- The on-chain aggregate of the network aggregates is `attestation`.
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation))
    -- A committee position below the most committees per slot.
    (index : Fin (maxCommitteesPerSlot preset fork).toNat) :
    -- The committee bit at the position is set exactly when a network aggregate names it first.
    (attestation.committeeBits electra).bits[index] = true ↔
      ∃ aggregate ∈ networkAggregates,
        -- The first committee that the bits of the aggregate name is at the position.
        (getCommitteeIndices (aggregate.committeeBits electra)).head? =
          some index.val.toUInt64 := by
  unfold computeOnChainAggregate at joined
  obtain ⟨keyed, keyedOk, joined⟩ := bind_ok_iff.mp joined
  have perm := List.mergeSort_perm keyed fun a b => decide (a.1 ≤ b.1)
  dsimp only at joined
  split at joined
  · split at joined
    · -- Before PQ the signature is an aggregate, and from PQ there is none.
      by_cases before : fork < .pq
      on_goal 1 =>
        simp only [before, ↓reduceDIte] at joined
        obtain ⟨aggregate, -, joined⟩ := bind_ok_iff.mp joined
        simp only [pure, Except.pure, bind, Except.bind] at joined
        split at joined
        on_goal 2 => cases joined
      all_goals
        simp only [before, ↓reduceDIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at joined
        subst joined
        simp only [Fin.getElem_fin, Vector.getElem_ofFn, List.contains_iff_mem, List.mem_map]
        constructor
        · rintro ⟨entry, member, named⟩
          obtain ⟨aggregate, member', step⟩ := mapM_ok_mem keyedOk entry (perm.mem_iff.mp member)
          have ⟨first, same⟩ := committeeOfAggregate_eq_ok_iff.mp step
          exact ⟨aggregate, member', named ▸ first⟩
        · rintro ⟨aggregate, member, named⟩
          obtain ⟨entry, member', step⟩ := exists_mem_of_mapM_ok keyedOk member
          obtain ⟨first, -⟩ := committeeOfAggregate_eq_ok_iff.mp step
          exact ⟨entry, perm.mem_iff.mpr member', Option.some.inj (first.symm.trans named)⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at joined
  · simp [throw, throwThe, MonadExceptOf.throw] at joined

/-- From Electra, the on-chain aggregate of network aggregates of one data has that data. -/
theorem computeOnChainAggregate_data {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {attestation : Attestation preset fork}
    {data : AttestationData}
    -- Assume that the network aggregates share the data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    attestation.data = data := by
  obtain ⟨_, perm, -, -, -, -, first, firstHead, firstData⟩ :=
    computeOnChainAggregate_spec joined
  -- The first entry is one of the network aggregates.
  have member : first.2 ∈ networkAggregates :=
    perm.subset (List.mem_map_of_mem (List.mem_of_mem_head? firstHead))
  rw [firstData, sameData _ member]

/-! ## The sync aggregate -/

/-- From Altair, the sync aggregate of contributions, from what it is built of. -/
theorem processSyncCommitteeContributions_spec
    {contributions : List (SyncCommitteeContribution preset)} {aggregate : SyncAggregate preset}
    -- The contributions give the sync aggregate `aggregate`.
    (built : processSyncCommitteeContributions contributions = .ok aggregate) :
    -- Each contribution names a subcommittee below the number of subnets.
    (∀ contribution ∈ contributions,
      contribution.subcommitteeIndex.toNat < Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT) ∧
    -- No two contributions name the same subcommittee.
    (contributions.map (·.subcommitteeIndex)).Nodup ∧
    -- Either a bit of the sync aggregate is set exactly when a contribution sets it.
    ((∀ participant : Fin preset.SYNC_COMMITTEE_SIZE.toNat,
        aggregate.syncCommitteeBits.bits[participant.val] = true ↔
          -- Some contribution has some seat in its subcommittee.
          ∃ contribution ∈ contributions, ∃ seat : Fin (syncSubcommitteeSize preset),
            -- The participant is that seat, counted from the first bit of its subcommittee.
            participant.val =
              contribution.subcommitteeIndex.toNat * syncSubcommitteeSize preset + seat.val ∧
            -- The contribution sets the bit of that seat.
            contribution.aggregationBits.bits[seat.val] = true) ∧
      -- The signatures of the contributions, in their order, aggregate to its signature.
      Signatures.aggregate (contributions.map (·.signature)).toArray =
        .ok aggregate.syncCommitteeSignature ∧
      -- That signature is not the point at infinity.
      aggregate.syncCommitteeSignature ≠ Signatures.G2_POINT_AT_INFINITY ∨
    -- Or the signatures of the contributions aggregate to the point at infinity.
    Signatures.aggregate (contributions.map (·.signature)).toArray =
        .ok Signatures.G2_POINT_AT_INFINITY ∧
      -- The sync aggregate then sets no bit and has that point as its signature.
      aggregate =
        { syncCommitteeBits := ⟨Vector.replicate _ false⟩
          syncCommitteeSignature := Signatures.G2_POINT_AT_INFINITY }) := by
  unfold processSyncCommitteeContributions at built
  split at built
  · simp [throw, throwThe, MonadExceptOf.throw] at built
  rename_i inRange
  dsimp only at built
  split at built
  · simp [throw, throwThe, MonadExceptOf.throw] at built
  rename_i once
  obtain ⟨signature, signed, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff] at signed
  refine ⟨fun contribution member => ?_, ?_, ?_⟩
  · have below := List.find?_eq_none.mp inRange contribution member
    simpa using below
  · refine List.nodup_iff_count.mpr fun index => ?_
    by_cases member : index ∈ contributions.map (·.subcommitteeIndex)
    · have once := List.find?_eq_none.mp once index member
      simpa using once
    · rw [List.count_eq_zero_of_not_mem member]
      exact Nat.zero_le _
  cases signature with
  | none =>
    -- At the point at infinity, the aggregate sets no bit.
    simp only [pure, Except.pure, Except.ok.injEq] at built
    exact .inr ⟨blsAggregateSignatures_eq_ok_none_iff.mp signed, built.symm⟩
  | some signature =>
  simp only [pure, Except.pure, Except.ok.injEq] at built
  subst built
  obtain ⟨aggregated, apart⟩ := blsAggregateSignatures_eq_ok_some_iff.mp signed
  refine .inl ⟨fun participant => ?_, aggregated, apart⟩
  · simp only [Vector.getElem_ofFn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨contribution, member, quotient, set⟩
      -- A set bit lies inside the bits of the subcommittee, so the subcommittee has a seat.
      have inside : participant.val % syncSubcommitteeSize preset <
          syncSubcommitteeSize preset := by
        by_contra outside
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_none (by rw [Vector.size_toArray]; omega)] at set
        simp at set
      refine ⟨contribution, member, ⟨_, inside⟩, ?_, ?_⟩
      · rw [quotient, Nat.mul_comm]
        exact (Nat.div_add_mod _ _).symm
      · simpa [Array.getD_eq_getD_getElem?, inside] using set
    · rintro ⟨contribution, member, seat, position, set⟩
      have positive : 0 < syncSubcommitteeSize preset :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) seat.isLt
      refine ⟨contribution, member, ?_, ?_⟩
      · rw [position, Nat.add_comm, Nat.add_mul_div_right _ _ positive,
          Nat.div_eq_of_lt seat.isLt, Nat.zero_add]
      · rw [position, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt seat.isLt]
        simpa [Array.getD_eq_getD_getElem?, seat.isLt] using set

/-! ## Execution requests -/

/-- The first byte of a type byte followed by data is the type byte. -/
theorem getElem?_zero_cons_append (type : UInt8) (data : ByteArray) :
    (ByteArray.mk #[type] ++ data).data[0]? = some type := by
  rw [ByteArray.data_append, Array.getElem?_append_left (Nat.succ_pos 0)]
  rfl

/-- The bytes after the type byte are the data. -/
theorem extract_one_cons_append (type : UInt8) (data : ByteArray) :
    (ByteArray.mk #[type] ++ data).extract 1 (ByteArray.mk #[type] ++ data).size = data := by
  exact ByteArray.extract_append_eq_right (by rfl) ByteArray.size_append

/-- Two lists of bytes, each strictly increasing, with the same members are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List UInt8}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, same => absurd ((same b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, same => absurd ((same a).mp (by simp)) (by simp)
  | a :: as, b :: bs, sorted₁, sorted₂, same => by
    rw [List.pairwise_cons] at sorted₁ sorted₂
    have heads : a = b := by
      rcases List.mem_cons.mp ((same a).mp (by simp)) with eq | mem
      · exact eq
      · rcases List.mem_cons.mp ((same b).mpr (by simp)) with eq | mem'
        · exact eq.symm
        · exact absurd (UInt8.lt_trans (sorted₂.1 a mem) (sorted₁.1 b mem')) (UInt8.lt_irrefl _)
    subst heads
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff sorted₁.2 sorted₂.2 fun x => ?_
    constructor
    · intro mem
      rcases List.mem_cons.mp ((same x).mp (by simp [mem])) with rfl | mem'
      · exact absurd (sorted₁.1 _ mem) (UInt8.lt_irrefl _)
      · exact mem'
    · intro mem
      rcases List.mem_cons.mp ((same x).mpr (by simp [mem])) with rfl | mem'
      · exact absurd (sorted₂.1 _ mem) (UInt8.lt_irrefl _)
      · exact mem'

/-- The request types strictly increase. -/
theorem requestTypes_pairwise (fork : Fork) : (requestTypes fork).Pairwise (· < ·) := by
  unfold requestTypes
  split <;> split <;> split <;> decide

/-- The count and the SSZ bytes of the list of one type; a type of no list has an empty slot. -/
def requestSlot (requests : ExecutionRequests preset fork) (type : UInt8) :
    Nat × Except Err ByteArray :=
  if type = DEPOSIT_REQUEST_TYPE[0] then
    (requests.deposits.data.size, SszType.serialize requests.deposits)
  else if type = WITHDRAWAL_REQUEST_TYPE[0] then
    (requests.withdrawals.data.size, SszType.serialize requests.withdrawals)
  else if type = CONSOLIDATION_REQUEST_TYPE[0] then
    (requests.consolidations.data.size, SszType.serialize requests.consolidations)
  else if gloas : .glamsterdam ≤ fork then
    if type = BUILDER_DEPOSIT_REQUEST_TYPE[0] then
      ((requests.builderDeposits gloas).data.size,
        SszType.serialize (requests.builderDeposits gloas))
    else if type = BUILDER_EXIT_REQUEST_TYPE[0] then
      ((requests.builderExits gloas).data.size, SszType.serialize (requests.builderExits gloas))
    else if heze : .hegota ≤ fork then
      if type = VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE[0] then
        ((requests.validatorPqRegistrations heze).data.size,
          SszType.serialize (requests.validatorPqRegistrations heze))
      else if type = BUILDER_PQ_REGISTRATION_REQUEST_TYPE[0] then
        ((requests.builderPqRegistrations heze).data.size,
          SszType.serialize (requests.builderPqRegistrations heze))
      else if pq : .pq ≤ fork then
        if type = VOLUNTARY_EXIT_REQUEST_TYPE[0] then
          ((requests.voluntaryExits pq).data.size, SszType.serialize (requests.voluntaryExits pq))
        else (0, .ok .empty)
      else (0, .ok .empty)
    else (0, .ok .empty)
  else (0, .ok .empty)

/-- The lists of the requests, by type: the list of each request type in turn. -/
theorem typedLists_eq_map (requests : ExecutionRequests preset fork) :
    requests.typedLists = (requestTypes fork).map fun type =>
      { type := #v[type]
        count := (requestSlot requests type).1
        bytes := (requestSlot requests type).2 } := by
  unfold ExecutionRequests.typedLists requestTypes
  by_cases gloas : Fork.glamsterdam ≤ fork
  · by_cases heze : Fork.hegota ≤ fork
    · by_cases pq : Fork.pq ≤ fork <;>
        simp [gloas, heze, pq, requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
          CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
          VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
          VOLUNTARY_EXIT_REQUEST_TYPE]
    · have pq : ¬Fork.pq ≤ fork := fun pq => heze (Nat.le_trans (by decide) pq)
      simp [gloas, heze, pq, requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
        CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE]
  · have heze : ¬Fork.hegota ≤ fork := fun heze => gloas (Nat.le_trans (by decide) heze)
    have pq : ¬Fork.pq ≤ fork := fun pq => gloas (Nat.le_trans (by decide) pq)
    simp [gloas, heze, pq, requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
      CONSOLIDATION_REQUEST_TYPE]

/-- The list that the execution layer receives, by type. -/
theorem getExecutionRequestsList_eq (requests : ExecutionRequests preset fork) :
    getExecutionRequestsList requests =
      ((requestTypes fork).filter fun type => (requestSlot requests type).1 != 0).mapM
        fun type => do return ⟨#[type]⟩ ++ (← (requestSlot requests type).2) := by
  unfold getExecutionRequestsList
  rw [typedLists_eq_map, List.filter_map, List.mapM_map]
  rfl

/-- The empty requests have an empty list of each type. -/
theorem requestSlot_empty (type : UInt8) :
    requestSlot (ExecutionRequests.empty preset fork) type = (0, .ok .empty) := by
  unfold requestSlot
  have forkList : ∀ {α : Type} [SszType α] [LawfulSszType α] {limit : Nat}
      {progressive : Option Nat},
      SszType.serialize
          (⟨#[], withinBound_zero _⟩ : ForkList .glamsterdam fork α limit progressive) =
        .ok .empty := fun {_ _ _ _ _} => SszType.serialize_deserialize deserialize_forkList_empty
  have progressive : ∀ {α : Type} [SszType α] [LawfulSszType α] {limit : Nat},
      SszType.serialize (⟨#[], Nat.zero_le _⟩ : LimitedProgressiveList α limit) = .ok .empty :=
    fun {_ _ _ _} => SszType.serialize_deserialize deserialize_limitedProgressiveList_empty
  simp [ExecutionRequests.empty, forkList, progressive]

/-- Setting the deposit requests keeps the slot of every other type. -/
private theorem requestSlot_setDeposits (requests : ExecutionRequests preset fork)
    (list : DepositRequests preset fork) {other : UInt8}
    (ne : other ≠ DEPOSIT_REQUEST_TYPE[0]) :
    requestSlot { requests with deposits := list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the withdrawal requests keeps the slot of every other type. -/
private theorem requestSlot_setWithdrawals (requests : ExecutionRequests preset fork)
    (list : WithdrawalRequests preset fork) {other : UInt8}
    (ne : other ≠ WITHDRAWAL_REQUEST_TYPE[0]) :
    requestSlot { requests with withdrawals := list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the consolidation requests keeps the slot of every other type. -/
private theorem requestSlot_setConsolidations (requests : ExecutionRequests preset fork)
    (list : ConsolidationRequests preset fork) {other : UInt8}
    (ne : other ≠ CONSOLIDATION_REQUEST_TYPE[0]) :
    requestSlot { requests with consolidations := list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the builder deposit requests keeps the slot of every other type. -/
private theorem requestSlot_setBuilderDeposits (requests : ExecutionRequests preset fork)
    (list : BuilderDepositRequests preset) {other : UInt8}
    (ne : other ≠ BUILDER_DEPOSIT_REQUEST_TYPE[0]) :
    requestSlot { requests with builderDeposits := fun _ => list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the builder exit requests keeps the slot of every other type. -/
private theorem requestSlot_setBuilderExits (requests : ExecutionRequests preset fork)
    (list : BuilderExitRequests preset) {other : UInt8}
    (ne : other ≠ BUILDER_EXIT_REQUEST_TYPE[0]) :
    requestSlot { requests with builderExits := fun _ => list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the validator PQ registration requests keeps the slot of every other type. -/
private theorem requestSlot_setValidatorPqRegistrations (requests : ExecutionRequests preset fork)
    (list : ValidatorPQRegistrationRequests preset) {other : UInt8}
    (ne : other ≠ VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE[0]) :
    requestSlot { requests with validatorPqRegistrations := fun _ => list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the builder PQ registration requests keeps the slot of every other type. -/
private theorem requestSlot_setBuilderPqRegistrations (requests : ExecutionRequests preset fork)
    (list : BuilderPQRegistrationRequests preset) {other : UInt8}
    (ne : other ≠ BUILDER_PQ_REGISTRATION_REQUEST_TYPE[0]) :
    requestSlot { requests with builderPqRegistrations := fun _ => list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the voluntary exit requests keeps the slot of every other type. -/
private theorem requestSlot_setVoluntaryExits (requests : ExecutionRequests preset fork)
    (list : VoluntaryExitRequests preset) {other : UInt8}
    (ne : other ≠ VOLUNTARY_EXIT_REQUEST_TYPE[0]) :
    requestSlot { requests with voluntaryExits := fun _ => list } other =
      requestSlot requests other := by
  unfold requestSlot
  simp [ne]

/-- Setting the list of one type changes only the slot of that type.

That slot then holds the bytes, with a count of zero exactly when the bytes are empty. -/
theorem setRequestList_slot {requests updated : ExecutionRequests preset fork} {type : UInt8}
    {data : ByteArray} (set : setRequestList requests type data = .ok updated) :
    (∀ other, other ≠ type → requestSlot updated other = requestSlot requests other) ∧
      (type ∈ requestTypes fork →
        ∃ count, (count = 0 ↔ data.size = 0) ∧ requestSlot updated type = (count, .ok data)) := by
  unfold setRequestList at set
  by_cases deposit : type = DEPOSIT_REQUEST_TYPE[0]
  · simp only [deposit, ↓reduceIte] at set
    obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
    simp only [pure, Except.pure, Except.ok.injEq] at made
    subst made
    have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
    refine ⟨fun other ne => ?_, fun _ => ⟨_, forkList_size_eq_zero_iff wrote, ?_⟩⟩
    · exact requestSlot_setDeposits _ _ fun hit => ne (hit.trans deposit.symm)
    · simp [requestSlot, DEPOSIT_REQUEST_TYPE,  deposit, wrote]
  simp only [deposit, ↓reduceIte] at set
  by_cases withdrawal : type = WITHDRAWAL_REQUEST_TYPE[0]
  · simp only [withdrawal, ↓reduceIte] at set
    obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
    simp only [pure, Except.pure, Except.ok.injEq] at made
    subst made
    have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
    refine ⟨fun other ne => ?_, fun _ => ⟨_, forkList_size_eq_zero_iff wrote, ?_⟩⟩
    · exact requestSlot_setWithdrawals _ _ fun hit => ne (hit.trans withdrawal.symm)
    · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,  withdrawal, wrote]
  simp only [withdrawal, ↓reduceIte] at set
  by_cases consolidation : type = CONSOLIDATION_REQUEST_TYPE[0]
  · simp only [consolidation, ↓reduceIte] at set
    obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
    simp only [pure, Except.pure, Except.ok.injEq] at made
    subst made
    have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
    refine ⟨fun other ne => ?_, fun _ => ⟨_, forkList_size_eq_zero_iff wrote, ?_⟩⟩
    · exact requestSlot_setConsolidations _ _ fun hit => ne (hit.trans consolidation.symm)
    · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
        consolidation, wrote]
  simp only [consolidation, ↓reduceIte] at set
  by_cases gloas : Fork.glamsterdam ≤ fork
  · simp only [gloas, ↓reduceDIte] at set
    by_cases builderDeposit : type = BUILDER_DEPOSIT_REQUEST_TYPE[0]
    · simp only [builderDeposit, ↓reduceIte] at set
      obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
      simp only [pure, Except.pure, Except.ok.injEq] at made
      subst made
      have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
      refine ⟨fun other ne => ?_, fun _ => ⟨_, progressiveList_size_eq_zero_iff wrote, ?_⟩⟩
      · exact requestSlot_setBuilderDeposits _ _ fun hit => ne (hit.trans builderDeposit.symm)
      · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
          CONSOLIDATION_REQUEST_TYPE,
          BUILDER_DEPOSIT_REQUEST_TYPE, builderDeposit, gloas, wrote]
    simp only [builderDeposit, ↓reduceIte] at set
    by_cases builderExit : type = BUILDER_EXIT_REQUEST_TYPE[0]
    · simp only [builderExit, ↓reduceIte] at set
      obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
      simp only [pure, Except.pure, Except.ok.injEq] at made
      subst made
      have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
      refine ⟨fun other ne => ?_, fun _ => ⟨_, progressiveList_size_eq_zero_iff wrote, ?_⟩⟩
      · exact requestSlot_setBuilderExits _ _ fun hit => ne (hit.trans builderExit.symm)
      · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
          CONSOLIDATION_REQUEST_TYPE,
          BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE, builderExit, gloas, wrote]
    simp only [builderExit, ↓reduceIte] at set
    by_cases heze : Fork.hegota ≤ fork
    · simp only [heze, ↓reduceDIte] at set
      by_cases validatorPq : type = VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE[0]
      · simp only [validatorPq, ↓reduceIte] at set
        obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
        simp only [pure, Except.pure, Except.ok.injEq] at made
        subst made
        have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
        refine ⟨fun other ne => ?_, fun _ => ⟨_, progressiveList_size_eq_zero_iff wrote, ?_⟩⟩
        · exact requestSlot_setValidatorPqRegistrations _ _
            fun hit => ne (hit.trans validatorPq.symm)
        · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
            CONSOLIDATION_REQUEST_TYPE,
            BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
            VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, validatorPq, gloas, heze, wrote]
      simp only [validatorPq, ↓reduceIte] at set
      by_cases builderPq : type = BUILDER_PQ_REGISTRATION_REQUEST_TYPE[0]
      · simp only [builderPq, ↓reduceIte] at set
        obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
        simp only [pure, Except.pure, Except.ok.injEq] at made
        subst made
        have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
        refine ⟨fun other ne => ?_, fun _ => ⟨_, progressiveList_size_eq_zero_iff wrote, ?_⟩⟩
        · exact requestSlot_setBuilderPqRegistrations _ _ fun hit => ne (hit.trans builderPq.symm)
        · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
            CONSOLIDATION_REQUEST_TYPE,
            BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
            VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE, builderPq,
            gloas, heze, wrote]
      simp only [builderPq, ↓reduceIte] at set
      by_cases pq : Fork.pq ≤ fork
      · simp only [pq, ↓reduceDIte] at set
        by_cases voluntary : type = VOLUNTARY_EXIT_REQUEST_TYPE[0]
        · simp only [voluntary, ↓reduceIte] at set
          obtain ⟨list, read, made⟩ := bind_ok_iff.mp set
          simp only [pure, Except.pure, Except.ok.injEq] at made
          subst made
          have wrote := SszType.serialize_deserialize (mapError_ok_iff.mp read)
          refine ⟨fun other ne => ?_, fun _ => ⟨_, progressiveList_size_eq_zero_iff wrote, ?_⟩⟩
          · exact requestSlot_setVoluntaryExits _ _ fun hit => ne (hit.trans voluntary.symm)
          · simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
              CONSOLIDATION_REQUEST_TYPE,
              BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
              VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
              VOLUNTARY_EXIT_REQUEST_TYPE,
              voluntary, gloas, heze, pq, wrote]
        simp only [voluntary, ↓reduceIte] at set
        · simp only [pure, Except.pure, Except.ok.injEq] at set
          subst set
          refine ⟨fun _ _ => rfl, fun member => ?_⟩
          simp_all [requestTypes, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
              CONSOLIDATION_REQUEST_TYPE,
            BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
            VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
            VOLUNTARY_EXIT_REQUEST_TYPE]
      · simp only [pq, ↓reduceDIte] at set
        · simp only [pure, Except.pure, Except.ok.injEq] at set
          subst set
          refine ⟨fun _ _ => rfl, fun member => ?_⟩
          have : ¬Fork.pq ≤ fork := pq
          simp_all [requestTypes, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
            CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
            VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE]
    · simp only [heze, ↓reduceDIte] at set
      · simp only [pure, Except.pure, Except.ok.injEq] at set
        subst set
        refine ⟨fun _ _ => rfl, fun member => ?_⟩
        have : ¬Fork.hegota ≤ fork := heze
        have : ¬Fork.pq ≤ fork := fun pq => heze (Nat.le_trans (by decide) pq)
        simp_all [requestTypes, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
          CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE]
  · simp only [gloas, ↓reduceDIte] at set
    · simp only [pure, Except.pure, Except.ok.injEq] at set
      subst set
      refine ⟨fun _ _ => rfl, fun member => ?_⟩
      have : ¬Fork.hegota ≤ fork := fun heze => gloas (Nat.le_trans (by decide) heze)
      have : ¬Fork.pq ≤ fork := fun pq => gloas (Nat.le_trans (by decide) pq)
      simp_all [requestTypes, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
        CONSOLIDATION_REQUEST_TYPE]

/-- One step of reading the requests succeeds exactly when its checks pass and its list decodes. -/
theorem getExecutionRequestsFrom_cons_eq_ok_iff {previous : Option UInt8}
    {requests result : ExecutionRequests preset fork} {request : ByteArray}
    {rest : List ByteArray} :
    -- Reading the entries from `request` on succeeds with `result` exactly when these hold.
    getExecutionRequestsFrom previous requests (request :: rest) = .ok result ↔
      -- The first byte of the entry is a type, which is a request type.
      ∃ type updated, request.data[0]? = some type ∧ type ∈ requestTypes fork ∧
        -- Data follows the type byte, and the type comes after the type before it.
        (request.extract 1 request.size).size ≠ 0 ∧ (∀ p, previous = some p → p < type) ∧
        -- The data decodes as the list of that type, which gives `updated`.
        setRequestList requests type (request.extract 1 request.size) = .ok updated ∧
        -- Reading the other entries from `updated` gives `result`.
        getExecutionRequestsFrom (some type) updated rest = .ok result := by
  rw [getExecutionRequestsFrom]
  generalize request.extract 1 request.size = data
  cases first : request.data[0]? with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some type =>
    by_cases member : type ∈ requestTypes fork
    · by_cases empty : data.size = 0
      · simp [member, empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · cases previous with
        | none => simp [member, empty, bind_ok_iff]
        | some p =>
          by_cases lt : p < type
          · simp [member, empty, lt, bind_ok_iff]
          · simp [member, empty, lt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp [member, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- What reading the requests gives, when it succeeds. -/
theorem getExecutionRequestsFrom_spec :
    -- This holds for every list of entries, previous type, start `requests` and result.
    ∀ {list : List ByteArray} {previous : Option UInt8}
      {requests result : ExecutionRequests preset fork},
      -- Reading the entries from `requests` gives `result`.
      getExecutionRequestsFrom previous requests list = .ok result →
      -- The types of the entries strictly increase.
      (list.map (·.data[0]?.getD 0)).Pairwise (· < ·) ∧
      -- Each entry starts with a request type.
      (∀ request ∈ list, ∃ type, request.data[0]? = some type ∧ type ∈ requestTypes fork ∧
        -- It comes after the type before the list, and data follows the type byte.
        (∀ p, previous = some p → p < type) ∧ (request.extract 1 request.size).size ≠ 0 ∧
        -- The slot of that type holds its data, with a nonzero count.
        ∃ count, count ≠ 0 ∧
          requestSlot result type = (count, .ok (request.extract 1 request.size))) ∧
      -- The slot of every other type is unchanged.
      (∀ type, type ∉ list.map (·.data[0]?.getD 0) →
        requestSlot result type = requestSlot requests type)
  | [], _, _, _, read => by
    simp only [getExecutionRequestsFrom, pure, Except.pure, Except.ok.injEq] at read
    subst read
    simp
  | request :: rest, previous, requests, result, read => by
    obtain ⟨type, updated, first, member, nonempty, after, set, others⟩ :=
      getExecutionRequestsFrom_cons_eq_ok_iff.mp read
    obtain ⟨sorted, each, untouched⟩ := getExecutionRequestsFrom_spec others
    obtain ⟨kept, placed⟩ := setRequestList_slot set
    have head : request.data[0]?.getD 0 = type := by rw [first]; rfl
    -- Every later type comes after this one.
    have later : ∀ other ∈ rest.map (·.data[0]?.getD 0), type < other := by
      intro other mem
      obtain ⟨request', mem', rfl⟩ := List.mem_map.mp mem
      obtain ⟨type', first', -, after', -⟩ := each request' mem'
      rw [first']
      exact after' type rfl
    have notLater : type ∉ rest.map (·.data[0]?.getD 0) := fun mem =>
      UInt8.lt_irrefl _ (later type mem)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_cons, head, List.pairwise_cons]
      exact ⟨later, sorted⟩
    · intro request' mem
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨count, sized, slot⟩ := placed member
        refine ⟨type, first, member, after, nonempty, count, fun zero => nonempty (sized.mp zero),
          ?_⟩
        rw [untouched type notLater, slot]
      · obtain ⟨type', first', member', after', nonempty', slot'⟩ := each request' mem
        refine ⟨type', first', member', fun p named => ?_, nonempty', slot'⟩
        have : type' ∈ rest.map (·.data[0]?.getD 0) :=
          List.mem_map.mpr ⟨request', mem, by rw [first']; rfl⟩
        exact UInt8.lt_trans (after p named) (later type' this)
    · intro other notMem
      rw [List.map_cons, head, List.mem_cons, not_or] at notMem
      rw [untouched other notMem.2, kept other notMem.1]

/-- The members of the request types: three, from Gloas five, from Heze seven, from PQ eight. -/
theorem mem_requestTypes {type : UInt8} :
    type ∈ requestTypes fork ↔ type = 0 ∨ type = 1 ∨ type = 2 ∨
      (.glamsterdam ≤ fork ∧ (type = 3 ∨ type = 4)) ∨ (.hegota ≤ fork ∧ (type = 5 ∨ type = 6)) ∨
        (.pq ≤ fork ∧ type = 9) := by
  unfold requestTypes
  by_cases pq : Fork.pq ≤ fork
  · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
    have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
    simp [gloas, heze, pq, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
      CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE, or_assoc]
  · by_cases gloas : Fork.glamsterdam ≤ fork
    · by_cases heze : Fork.hegota ≤ fork <;>
        simp [gloas, heze, pq, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
          CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
          VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE, or_assoc]
    · have heze : ¬Fork.hegota ≤ fork := fun heze => gloas (Nat.le_trans (by decide) heze)
      simp [gloas, heze, pq, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
        CONSOLIDATION_REQUEST_TYPE]

/-- The bytes of a slot of a request type decode, so they can set the list of that type. -/
theorem setRequestList_of_requestSlot {requests start : ExecutionRequests preset fork}
    {type : UInt8} {data : ByteArray} (member : type ∈ requestTypes fork)
    (bytes : (requestSlot requests type).2 = .ok data) :
    ∃ updated, setRequestList start type data = .ok updated := by
  rcases mem_requestTypes.mp member with rfl | rfl | rfl | ⟨gloas, rfl | rfl⟩ | ⟨heze, rfl | rfl⟩ |
    ⟨pq, rfl⟩
  all_goals
    try have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
  all_goals
    try have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  all_goals
    simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE, *] at bytes
  all_goals
    simp [setRequestList, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
      CONSOLIDATION_REQUEST_TYPE, BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE,
      SszType.deserialize_serialize bytes, bind, Except.bind, Except.mapError, pure, Except.pure, *]

/-- A slot of a request type with no request has empty bytes. -/
theorem requestSlot_bytes_of_count_eq_zero {requests : ExecutionRequests preset fork}
    {type : UInt8} (member : type ∈ requestTypes fork) (zero : (requestSlot requests type).1 = 0) :
    (requestSlot requests type).2 = .ok .empty := by
  rcases mem_requestTypes.mp member with rfl | rfl | rfl | ⟨gloas, rfl | rfl⟩ | ⟨heze, rfl | rfl⟩ |
    ⟨pq, rfl⟩
  all_goals
    try have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
  all_goals
    try have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  all_goals
    simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE, *] at zero ⊢
  · generalize requests.deposits = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_forkList_empty
  · generalize requests.withdrawals = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_forkList_empty
  · generalize requests.consolidations = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_forkList_empty
  · generalize requests.builderDeposits gloas = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_limitedProgressiveList_empty
  · generalize requests.builderExits gloas = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_limitedProgressiveList_empty
  · generalize requests.validatorPqRegistrations heze = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_limitedProgressiveList_empty
  · generalize requests.builderPqRegistrations heze = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_limitedProgressiveList_empty
  · generalize requests.voluntaryExits pq = list at zero ⊢
    obtain ⟨data, bound⟩ := list
    obtain rfl : data = #[] := zero
    exact serialize_limitedProgressiveList_empty

/-- Two requests whose slots of every request type hold the same bytes are equal. -/
theorem eq_of_requestSlot {requests other : ExecutionRequests preset fork}
    (same : ∀ type ∈ requestTypes fork, ∃ data, (requestSlot requests type).2 = .ok data ∧
      (requestSlot other type).2 = .ok data) : requests = other := by
  obtain ⟨d0, l0, r0⟩ := same 0 (mem_requestTypes.mpr (.inl rfl))
  obtain ⟨d1, l1, r1⟩ := same 1 (mem_requestTypes.mpr (.inr (.inl rfl)))
  obtain ⟨d2, l2, r2⟩ := same 2 (mem_requestTypes.mpr (.inr (.inr (.inl rfl))))
  simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE,
    CONSOLIDATION_REQUEST_TYPE] at l0 r0 l1 r1 l2 r2
  have deposits := SszType.serialize_injective l0 r0
  have withdrawals := SszType.serialize_injective l1 r1
  have consolidations := SszType.serialize_injective l2 r2
  have builders : ∀ gloas : .glamsterdam ≤ fork,
      requests.builderDeposits gloas = other.builderDeposits gloas ∧
        requests.builderExits gloas = other.builderExits gloas := by
    intro gloas
    obtain ⟨d3, l3, r3⟩ :=
      same 3 (mem_requestTypes.mpr (.inr (.inr (.inr (.inl ⟨gloas, .inl rfl⟩)))))
    obtain ⟨d4, l4, r4⟩ :=
      same 4 (mem_requestTypes.mpr (.inr (.inr (.inr (.inl ⟨gloas, .inr rfl⟩)))))
    simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE, gloas] at l3 r3 l4 r4
    exact ⟨SszType.serialize_injective l3 r3, SszType.serialize_injective l4 r4⟩
  have registrations : ∀ heze : .hegota ≤ fork,
      requests.validatorPqRegistrations heze = other.validatorPqRegistrations heze ∧
        requests.builderPqRegistrations heze = other.builderPqRegistrations heze := by
    intro heze
    have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
    obtain ⟨d5, l5, r5⟩ :=
      same 5 (mem_requestTypes.mpr (.inr (.inr (.inr (.inr (.inl ⟨heze, .inl rfl⟩))))))
    obtain ⟨d6, l6, r6⟩ :=
      same 6 (mem_requestTypes.mpr (.inr (.inr (.inr (.inr (.inl ⟨heze, .inr rfl⟩))))))
    simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE, gloas,
      heze] at l5 r5 l6 r6
    exact ⟨SszType.serialize_injective l5 r5, SszType.serialize_injective l6 r6⟩
  have exits : ∀ pq : .pq ≤ fork, requests.voluntaryExits pq = other.voluntaryExits pq := by
    intro pq
    have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
    have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
    obtain ⟨d9, l9, r9⟩ :=
      same 9 (mem_requestTypes.mpr (.inr (.inr (.inr (.inr (.inr ⟨pq, rfl⟩))))))
    simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE, gloas, heze, pq] at l9 r9
    exact SszType.serialize_injective l9 r9
  cases requests
  cases other
  simp only at deposits withdrawals consolidations builders registrations exits
  subst deposits withdrawals consolidations
  congr 1
  · funext gloas
    exact (builders gloas).1
  · funext gloas
    exact (builders gloas).2
  · funext heze
    exact (registrations heze).1
  · funext heze
    exact (registrations heze).2
  · funext pq
    exact exits pq

/-- A pairing that names each left member by its partner maps the right list onto the left. -/
theorem map_eq_of_forall₂ {α β : Type} {f : β → α} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun x y => f y = x) xs ys → ys.map f = xs
  | _, _, .nil => rfl
  | _, _, .cons head tail => by rw [List.map_cons, head, map_eq_of_forall₂ tail]

/-- A slot of a request type has no request exactly when its bytes are empty. -/
theorem requestSlot_count_eq_zero_iff {requests : ExecutionRequests preset fork} {type : UInt8}
    {data : ByteArray} (member : type ∈ requestTypes fork)
    (bytes : (requestSlot requests type).2 = .ok data) :
    (requestSlot requests type).1 = 0 ↔ data.size = 0 := by
  rcases mem_requestTypes.mp member with rfl | rfl | rfl | ⟨gloas, rfl | rfl⟩ | ⟨heze, rfl | rfl⟩ |
    ⟨pq, rfl⟩
  all_goals
    try have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
  all_goals
    try have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  all_goals
    simp [requestSlot, DEPOSIT_REQUEST_TYPE, WITHDRAWAL_REQUEST_TYPE, CONSOLIDATION_REQUEST_TYPE,
      BUILDER_DEPOSIT_REQUEST_TYPE, BUILDER_EXIT_REQUEST_TYPE,
      VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE, BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
      VOLUNTARY_EXIT_REQUEST_TYPE, *] at bytes ⊢
  · simpa using forkList_size_eq_zero_iff bytes
  · simpa using forkList_size_eq_zero_iff bytes
  · simpa using forkList_size_eq_zero_iff bytes
  · simpa using progressiveList_size_eq_zero_iff bytes
  · simpa using progressiveList_size_eq_zero_iff bytes
  · simpa using progressiveList_size_eq_zero_iff bytes
  · simpa using progressiveList_size_eq_zero_iff bytes
  · simpa using progressiveList_size_eq_zero_iff bytes

/-- The bytes of the slots of some request types, in increasing order, read back. -/
theorem getExecutionRequestsFrom_exists {requests : ExecutionRequests preset fork} :
    -- This holds for every list of types, list of entries, previous type and start.
    ∀ {types : List UInt8} {list : List ByteArray} {previous : Option UInt8}
      {start : ExecutionRequests preset fork},
      -- Each entry is its type byte, then the nonempty bytes of the slot of that type.
      List.Forall₂ (fun type request => ∃ data, (requestSlot requests type).2 = .ok data ∧
        data.size ≠ 0 ∧ request = ⟨#[type]⟩ ++ data) types list →
      -- The types strictly increase.
      types.Pairwise (· < ·) →
      -- Each type is a request type, after the type before the list.
      (∀ type ∈ types, type ∈ requestTypes fork ∧ ∀ p, previous = some p → p < type) →
      -- Reading the entries succeeds.
      ∃ result, getExecutionRequestsFrom previous start list = .ok result
  | [], [], _, start, .nil, _, _ => ⟨start, rfl⟩
  | type :: types, request :: list, previous, start, .cons head tail, sorted, known => by
    obtain ⟨data, bytes, nonempty, rfl⟩ := head
    obtain ⟨member, after⟩ := known type (by simp)
    obtain ⟨updated, set⟩ := setRequestList_of_requestSlot (start := start) member bytes
    rw [List.pairwise_cons] at sorted
    obtain ⟨result, read⟩ := getExecutionRequestsFrom_exists (previous := some type)
      (start := updated) tail sorted.2 fun other mem =>
        ⟨(known other (by simp [mem])).1, fun p named => by
          cases named
          exact sorted.1 other mem⟩
    refine ⟨result, getExecutionRequestsFrom_cons_eq_ok_iff.mpr
      ⟨type, updated, getElem?_zero_cons_append type data, member, ?_, after, ?_, read⟩⟩
    · rw [extract_one_cons_append]
      exact nonempty
    · rw [extract_one_cons_append]
      exact set

/-- The requests read from a list are exactly the requests that give that list.

So reading inverts the list that the execution layer receives, and each list has one reading. -/
theorem getExecutionRequests_eq_ok_iff {list : List ByteArray}
    {requests : ExecutionRequests preset fork} :
    getExecutionRequests list = .ok requests ↔ getExecutionRequestsList requests = .ok list := by
  constructor
  · intro read
    obtain ⟨sorted, each, untouched⟩ := getExecutionRequestsFrom_spec read
    -- A request type without an entry keeps the empty list.
    have empty : ∀ type, type ∉ list.map (·.data[0]?.getD 0) →
        requestSlot requests type = (0, .ok .empty) := fun type notMem => by
      rw [untouched type notMem, requestSlot_empty]
    -- The types with a request are the types of the entries, in the same order.
    have types : (requestTypes fork).filter (fun type => (requestSlot requests type).1 != 0) =
        list.map (·.data[0]?.getD 0) := by
      refine eq_of_pairwise_lt_of_mem_iff
        ((requestTypes_pairwise fork).sublist List.filter_sublist) sorted fun type => ?_
      rw [List.mem_filter]
      constructor
      · rintro ⟨-, nonzero⟩
        by_contra notMem
        simp [empty type notMem] at nonzero
      · intro mem
        obtain ⟨request, mem', rfl⟩ := List.mem_map.mp mem
        obtain ⟨type, first, member, -, -, count, nonzero, slot⟩ := each request mem'
        rw [first]
        simp [member, slot, nonzero]
    rw [getExecutionRequestsList_eq, types, List.mapM_map]
    refine (mapM_eq_ok_map (g := id) fun request mem => ?_).trans (by rw [List.map_id])
    obtain ⟨type, first, -, -, -, count, -, slot⟩ := each request mem
    simp only [Function.comp, first, Option.getD_some, slot, bind, Except.bind, pure, Except.pure,
      id]
    rw [Base.byteArray_singleton_append_extract_one first]
  · intro wrote
    rw [getExecutionRequestsList_eq] at wrote
    generalize filtered : (requestTypes fork).filter
      (fun type => (requestSlot requests type).1 != 0) = types at wrote
    -- Each entry is the type byte followed by the nonempty bytes of its slot.
    have entries : List.Forall₂ (fun type request => ∃ data,
        (requestSlot requests type).2 = .ok data ∧ data.size ≠ 0 ∧
          request = ⟨#[type]⟩ ++ data) types list := by
      refine (forall₂_mem_of_mapM_ok wrote).imp fun type request ⟨mem, step⟩ => ?_
      rw [← filtered, List.mem_filter] at mem
      cases bytes : (requestSlot requests type).2 with
      | error e => simp [bytes, bind, Except.bind] at step
      | ok data =>
        simp only [bytes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at step
        refine ⟨data, rfl, fun zero => ?_, step.symm⟩
        have := (requestSlot_count_eq_zero_iff mem.1 bytes).mpr zero
        simp [this] at mem
    have sorted : types.Pairwise (· < ·) :=
      filtered ▸ (requestTypes_pairwise fork).sublist List.filter_sublist
    have known : ∀ type ∈ types, type ∈ requestTypes fork := fun type mem =>
      (List.mem_filter.mp (filtered ▸ mem)).1
    obtain ⟨result, read⟩ := getExecutionRequestsFrom_exists (previous := none)
      (start := ExecutionRequests.empty preset fork) entries sorted
      fun type mem => ⟨known type mem, fun _ named => by cases named⟩
    obtain ⟨-, each, untouched⟩ := getExecutionRequestsFrom_spec read
    have firsts : list.map (·.data[0]?.getD 0) = types :=
      map_eq_of_forall₂ (entries.imp fun type request ⟨data, _, _, made⟩ => by
        rw [made, getElem?_zero_cons_append]
        rfl)
    suffices same : result = requests by
      rw [← same]
      exact read
    refine eq_of_requestSlot fun type member => ?_
    by_cases mem : type ∈ types
    · obtain ⟨request, requestMem, data, bytes, -, made⟩ := exists_mem_of_forall₂ entries mem
      obtain ⟨type', first, -, -, -, count, -, slot⟩ := each request requestMem
      have : type' = type := by
        rw [made, getElem?_zero_cons_append] at first
        exact (Option.some.inj first).symm
      subst this
      refine ⟨data, ?_, bytes⟩
      rw [slot, made, extract_one_cons_append]
    · have zero : (requestSlot requests type).1 = 0 := by
        have notKept := fun kept => mem (filtered ▸ List.mem_filter.mpr ⟨member, kept⟩)
        simpa using notKept
      refine ⟨.empty, ?_, requestSlot_bytes_of_count_eq_zero member zero⟩
      rw [untouched type (firsts ▸ mem), requestSlot_empty]

/-! ## Custody -/

/-- Checking each addition gives the same result as checking the final sum. -/
private theorem foldlM_addEffectiveBalance {state : BeaconState preset fork} :
    -- The list of indices and the initial balance.
    ∀ (validatorIndices : List ValidatorIndex) (start : Gwei),
      -- Add each effective balance to the running total, checking for overflow at every step.
      validatorIndices.foldlM (fun sum index =>
          match state.validators.data[index.toNat]? with
          | none => pure sum
          | some validator =>
            (addChecked sum validator.effectiveBalance).mapError ProposerError.arith) start =
        -- Sum the balances as natural numbers, then check the total once.
        Except.mapError ProposerError.arith (ofNatChecked (start.toNat +
          (validatorIndices.map fun index =>
            ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum))
  | [], start => by
    simp only [List.foldlM_nil, List.map_nil, List.sum_nil, Nat.add_zero, ofNatChecked_toNat]
    rfl
  | index :: rest, start => by
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    cases state.validators.data[index.toNat]? with
    | none =>
      -- An index outside the registry leaves the running total unchanged.
      simp only [Option.map_none, Option.getD_none, Nat.zero_add]
      exact foldlM_addEffectiveBalance rest start
    | some validator =>
      simp only [Option.map_some, Option.getD_some, ← Nat.add_assoc]
      cases added : addChecked start validator.effectiveBalance with
      | ok middle =>
        -- The rest starts at the exact sum of the first two terms.
        rw [mapError_ok_bind, foldlM_addEffectiveBalance, (addChecked_ok_iff.mp added).2]
      | error fault =>
        -- Once a partial sum overflows, the final sum is at least as large.
        obtain ⟨rfl, large⟩ := addChecked_error_iff.mp added
        rw [ofNatChecked_error_iff.mpr ⟨rfl, Nat.le_trans large (Nat.le_add_right _ _)⟩]
        rfl

/-- Checking each addition gives the same value or error as checking the sum once.

Each occurrence of an index counts, and an index outside the registry contributes zero. -/
theorem sumEffectiveBalances_eq (state : BeaconState preset fork)
    (validatorIndices : List ValidatorIndex) :
    sumEffectiveBalances state validatorIndices =
      Except.mapError ProposerError.arith (ofNatChecked (validatorIndices.map fun index =>
        ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum) := by
  -- The sum starts at zero, so the running total is the sum of the balances alone.
  refine (foldlM_addEffectiveBalance (state := state) validatorIndices 0).trans ?_
  rw [UInt64.toNat_zero, Nat.zero_add]

/-- The sum of the effective balances of some validators exists exactly when it is below 2^64. -/
theorem sumEffectiveBalances_eq_ok_iff {state : BeaconState preset fork}
    {validatorIndices : List ValidatorIndex} {total : Gwei} :
    -- The sum of the effective balances of the validators is `total` exactly when these hold.
    sumEffectiveBalances state validatorIndices = .ok total ↔
      -- The sum is below `2^64`, an index outside the registry adding 0.
      (validatorIndices.map fun index =>
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum <
            2 ^ 64 ∧
        -- The value `total` is that sum, with a repeated index counted again.
        total.toNat = (validatorIndices.map fun index =>
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum := by
  rw [sumEffectiveBalances_eq, mapError_ok_iff, ofNatChecked_ok_iff]

/-- The custody requirement is the count of balance increments, held between its two bounds.

It succeeds when the sum of the effective balances has a value and the increment is not zero. -/
theorem getValidatorsCustodyRequirement_eq_ok_iff {config : Config}
    {state : BeaconState preset fork} {validatorIndices : List ValidatorIndex} {count : UInt64} :
    getValidatorsCustodyRequirement config state validatorIndices = .ok count ↔
      ∃ total, sumEffectiveBalances state validatorIndices = .ok total ∧
        config.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP ≠ 0 ∧
        count = min (max (total / config.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP)
          config.VALIDATOR_CUSTODY_REQUIREMENT) config.NUMBER_OF_CUSTODY_GROUPS := by
  unfold getValidatorsCustodyRequirement
  simp only [bind_ok_iff, mapError_ok_iff, divChecked, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨total, summed, quotient, divided, rfl⟩
    split at divided
    · simp at divided
    · rename_i nonzero
      simp only [Except.ok.injEq] at divided
      subst divided
      exact ⟨total, summed, nonzero, rfl⟩
  · rintro ⟨total, summed, nonzero, rfl⟩
    exact ⟨total, summed, total / config.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP, by simp [nonzero],
      rfl⟩

/-- The custody requirement is at most the number of custody groups.

It is at least the validator custody minimum, when that minimum is at most the number. -/
theorem getValidatorsCustodyRequirement_bounds {config : Config}
    {state : BeaconState preset fork} {validatorIndices : List ValidatorIndex} {count : UInt64}
    (made : getValidatorsCustodyRequirement config state validatorIndices = .ok count) :
    count ≤ config.NUMBER_OF_CUSTODY_GROUPS ∧
      (config.VALIDATOR_CUSTODY_REQUIREMENT ≤ config.NUMBER_OF_CUSTODY_GROUPS →
        config.VALIDATOR_CUSTODY_REQUIREMENT ≤ count) := by
  obtain ⟨total, -, -, rfl⟩ := getValidatorsCustodyRequirement_eq_ok_iff.mp made
  refine ⟨Std.min_le_right, fun within => ?_⟩
  exact Std.le_min_iff.mpr ⟨Std.right_le_max, within⟩

/-- The order of the attached validators does not change the custody requirement or its error. -/
theorem getValidatorsCustodyRequirement_perm (config : Config) (state : BeaconState preset fork)
    -- Two lists with the same indices, each repeated as often.
    {first second : List ValidatorIndex} (reordered : first.Perm second) :
    -- Both give the same count, or the same error.
    getValidatorsCustodyRequirement config state first =
      getValidatorsCustodyRequirement config state second := by
  -- The sum on natural numbers is the same, so both checks give the same result.
  simp only [getValidatorsCustodyRequirement, sumEffectiveBalances_eq, (reordered.map _).sum_nat]

section Advertise

/-- The larger of two 64-bit integers is the second, when the first is at most the second. -/
private theorem max_eq_right_of_le {a b : UInt64} (h : a ≤ b) : max a b = b := by
  rw [UInt64.max_def, ite_eq_left h]

variable {config : Config} {metadata : MetaData config fork} {status : Status fork}
  {fulu : .fusaka ≤ fork} {requirement : UInt64} {slot : Slot}

/-- A requirement at most the advertised count leaves the metadata and the status as they are. -/
theorem advertiseCustody_of_le (within : requirement ≤ metadata.custodyGroupCount fulu) :
    advertiseCustody metadata status fulu requirement slot = .ok (metadata, status) := by
  simp [advertiseCustody, within, pure, Except.pure]

/-- A requirement above the advertised count is advertised at once, from the slot of the change.

The metadata takes the new count and the next sequence number, when that number has room. -/
theorem advertiseCustody_of_lt (above : metadata.custodyGroupCount fulu < requirement)
    (room : metadata.seqNumber.toNat + 1 < 2 ^ 64) :
    advertiseCustody metadata status fulu requirement slot =
      .ok ({ metadata with
          seqNumber := metadata.seqNumber + 1, custodyGroupCount := fun _ => requirement },
        { status with earliestAvailableSlot := fun _ => slot }) := by
  have notWithin : ¬ requirement ≤ metadata.custodyGroupCount fulu := UInt64.not_le.mpr above
  have added : addChecked metadata.seqNumber 1 = .ok (metadata.seqNumber + 1) := by
    simp only [addChecked, UInt64.toNat_one, room, ↓reduceIte]
  simp [advertiseCustody, notWithin, added, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- After the update, the advertised count is the larger of the old count and the requirement. -/
theorem advertiseCustody_custodyGroupCount {metadata' : MetaData config fork}
    {status' : Status fork}
    (advertised :
      advertiseCustody metadata status fulu requirement slot = .ok (metadata', status')) :
    metadata'.custodyGroupCount fulu = max (metadata.custodyGroupCount fulu) requirement := by
  by_cases within : requirement ≤ metadata.custodyGroupCount fulu
  · rw [advertiseCustody_of_le within, Except.ok.injEq, Prod.mk.injEq] at advertised
    obtain ⟨rfl, -⟩ := advertised
    exact (Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ within).symm
  · simp only [advertiseCustody, within, ↓reduceIte, bind, Except.bind,
      Except.mapError] at advertised
    split at advertised
    · cases advertised
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at advertised
      obtain ⟨rfl, -⟩ := advertised
      exact (max_eq_right_of_le (UInt64.le_of_lt (UInt64.not_le.mp within))).symm

/-- After the update, the earliest available slot is the slot of the change, if the count grew. -/
theorem advertiseCustody_earliestAvailableSlot {metadata' : MetaData config fork}
    {status' : Status fork}
    (advertised :
      advertiseCustody metadata status fulu requirement slot = .ok (metadata', status')) :
    status'.earliestAvailableSlot fulu = if metadata.custodyGroupCount fulu < requirement then slot
      else status.earliestAvailableSlot fulu := by
  by_cases within : requirement ≤ metadata.custodyGroupCount fulu
  · rw [advertiseCustody_of_le within, Except.ok.injEq, Prod.mk.injEq] at advertised
    obtain ⟨-, rfl⟩ := advertised
    rw [ite_eq_right (UInt64.not_lt.mpr within)]
  · simp only [advertiseCustody, within, ↓reduceIte, bind, Except.bind,
      Except.mapError] at advertised
    split at advertised
    · cases advertised
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at advertised
      obtain ⟨-, rfl⟩ := advertised
      rw [ite_eq_left (UInt64.not_le.mp within)]

/-- An increase followed by a requirement at most the first keeps the higher count. -/
theorem advertiseCustody_increase_then_decrease {requirement' : UInt64} {slot' : Slot}
    {metadata₁ metadata₂ : MetaData config fork} {status₁ status₂ : Status fork}
    -- The first update, at `slot`, gives `metadata₁` and `status₁`.
    (first : advertiseCustody metadata status fulu requirement slot = .ok (metadata₁, status₁))
    -- The second update, from those, gives `metadata₂` and `status₂`.
    (second :
      advertiseCustody metadata₁ status₁ fulu requirement' slot' = .ok (metadata₂, status₂))
    -- The first requirement is above the advertised count.
    (increase : metadata.custodyGroupCount fulu < requirement)
    -- The second requirement is at most the first.
    (atMost : requirement' ≤ requirement) :
    -- The advertised count is the first requirement.
    metadata₂.custodyGroupCount fulu = requirement ∧
      -- The earliest available slot is the slot of the increase.
      status₂.earliestAvailableSlot fulu = slot := by
  have count₁ := advertiseCustody_custodyGroupCount first
  rw [max_eq_right_of_le (UInt64.le_of_lt increase)] at count₁
  have within : requirement' ≤ metadata₁.custodyGroupCount fulu := count₁ ▸ atMost
  rw [advertiseCustody_of_le within, Except.ok.injEq, Prod.mk.injEq] at second
  obtain ⟨rfl, rfl⟩ := second
  refine ⟨count₁, ?_⟩
  rw [advertiseCustody_earliestAvailableSlot first, ite_eq_left increase]

/-- The update fails exactly when the count grows and the sequence number is `2^64 - 1`. -/
theorem advertiseCustody_eq_error_iff {e : ProposerError} :
    advertiseCustody metadata status fulu requirement slot = .error e ↔
      metadata.custodyGroupCount fulu < requirement ∧ metadata.seqNumber.toNat + 1 = 2 ^ 64 ∧
        e = .arith .overflow := by
  by_cases within : requirement ≤ metadata.custodyGroupCount fulu
  · rw [advertiseCustody_of_le within]
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun above => absurd within (UInt64.not_le.mpr above)
  · have above := UInt64.not_le.mp within
    by_cases room : metadata.seqNumber.toNat + 1 < 2 ^ 64
    · rw [advertiseCustody_of_lt above room]
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun _ full => absurd full (Nat.ne_of_lt room)
    · have full : metadata.seqNumber.toNat + 1 = 2 ^ 64 := by
        have := UInt64.toNat_lt metadata.seqNumber
        omega
      simp [advertiseCustody, within, addChecked, bind, Except.bind, Except.mapError, above, full,
        eq_comm]

/-- Once Fulu has an epoch, a record written with the advertised count holds the higher count. -/
theorem lookup_cgc_of_advertiseCustody {metadata' : MetaData config fork}
    {status' : Status fork}
    -- The update gives `metadata'` and `status'`.
    (advertised :
      advertiseCustody metadata status fulu requirement slot = .ok (metadata', status'))
    {genesisValidatorsRoot : Root} {epoch : Epoch}
    {attnets : Networking.Enr.Attnets
      (config.attestationSubnetCount (config.consensusForkAtEpoch epoch))}
    {syncnets : Networking.Enr.Syncnets}
    {pairs : List (ByteArray × Serialization.Rlp.Item)} {nfd : ForkDigest}
    {sk : Cryptography.Secp256k1.Fn} {seq : UInt64} {record : Networking.Enr.Enr}
    -- The consensus entries of the node are written with the count of `metadata'`.
    (written : consensusPairs config genesisValidatorsRoot epoch attnets syncnets
      (metadata'.custodyGroupCount fulu) = .ok pairs)
    -- The digest of the next fork is `nfd`.
    (next : nextForkDigest config genesisValidatorsRoot epoch = .ok nfd)
    -- The node record is built from those entries.
    (signed : Networking.Enr.makeRecordV4 sk seq pairs = .ok record)
    -- Fulu has an epoch.
    (scheduled : config.FULU_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) :
    -- The record holds the larger of the old count and the requirement.
    Networking.Enr.lookup record .cgc =
      some (.scalar (max (metadata.custodyGroupCount fulu) requirement).toNat) := by
  rw [lookup_cgc_of_consensusPairs written next signed scheduled,
    advertiseCustody_custodyGroupCount advertised]

/-- A node that advertises the requirement of its validators advertises at most every group. -/
theorem advertiseCustody_custodyGroupCount_le {metadata' : MetaData config fork}
    {status' : Status fork} {state : BeaconState preset fork}
    {validatorIndices : List ValidatorIndex}
    -- The custody requirement of the validators is `requirement`.
    (computed : getValidatorsCustodyRequirement config state validatorIndices = .ok requirement)
    -- The advertised count is at most the number of custody groups before the update.
    (within : metadata.custodyGroupCount fulu ≤ config.NUMBER_OF_CUSTODY_GROUPS)
    -- The update gives `metadata'` and `status'`.
    (advertised :
      advertiseCustody metadata status fulu requirement slot = .ok (metadata', status')) :
    -- The advertised count is at most the number of custody groups after it.
    metadata'.custodyGroupCount fulu ≤ config.NUMBER_OF_CUSTODY_GROUPS := by
  rw [advertiseCustody_custodyGroupCount advertised, UInt64.max_def]
  split
  · exact (getValidatorsCustodyRequirement_bounds computed).1
  · exact within

end Advertise

/-! ## The proof of a block -/

/-- A merge of proofs, each of which proves its own statements, proves them all in order.

The merge must keep proofs valid, and there must be a proof to merge. -/
theorem verifyAggregates_of_getBlockProof {checks : SignatureChecks} {prover : XMSSProver}
    -- The merge keeps the claims of valid proofs.
    (merges : prover.MergeSoundOn checks.xmss)
    {parts : Array (Array XMSSAggregateStatement × AttestationProof preset)}
    {proof : AttestationProof preset}
    -- The proof of each part proves its statements.
    (proved : ∀ part ∈ parts, checks.xmss.verifyAggregates part.1 ⟨part.2.data⟩ = true)
    -- There is a part.
    (nonempty : parts.size ≠ 0)
    -- The merge of the proofs of the parts is `proof`.
    (merged : getBlockProof prover (parts.map (·.2)) = .ok proof) :
    -- That proof proves the statements of the parts, one after another.
    checks.xmss.verifyAggregates (parts.flatMap (·.1)) ⟨proof.data⟩ = true := by
  -- The merge of the parts, as bytes, proves their statements one after another.
  have accepted := merges (parts.map fun part => (part.1, ⟨part.2.data⟩))
    (by simpa [← Array.size_eq_zero_iff] using nonempty) (by
    intro part member
    obtain ⟨original, inParts, rfl⟩ := Array.mem_map.mp member
    exact proved original inParts)
  have flat : (parts.map fun part => (part.1, (⟨part.2.data⟩ : ByteArray))).flatMap (·.1) =
      parts.flatMap (·.1) := by
    simp [Array.flatMap_map]
  have bytes : (parts.map fun part => (part.1, (⟨part.2.data⟩ : ByteArray))).map (·.2) =
      (parts.map (·.2)).map fun proof => ⟨proof.data⟩ := by
    simp [Array.map_map, Function.comp_def]
  rw [flat, bytes] at accepted
  -- The proof of the block is that merge.
  unfold getBlockProof at merged
  rw [ite_eq_right (by simpa using nonempty)] at merged
  dsimp only at merged
  split at merged
  · simp only [Except.ok.injEq] at merged
    rw [← merged]
    rw [Array.map_map] at accepted
    simpa using accepted
  · exact absurd merged (by simp)

/-- From PQ a block whose proof merges proofs of its statements passes the check of its proof.

The proof of each part proves its statements, and the merge proves the claims of the parts.

The statements of the attestations of the block are those of the parts, one after another.

The block has attestations exactly when there are parts. -/
theorem processStark_ok_of_getBlockProof {config : Config} {checks : SignatureChecks}
    {prover : XMSSProver} {state : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (pq : .pq ≤ fork) (merges : prover.MergeSoundOn checks.xmss)
    (parts : Array (Array XMSSAggregateStatement × AttestationProof preset))
    (proved : ∀ part ∈ parts, checks.xmss.verifyAggregates part.1 ⟨part.2.data⟩ = true)
    (present : body.attestations.data.size = 0 ↔ parts.size = 0)
    (statements : getBlockStatements config state body pq = .ok (parts.flatMap (·.1)))
    (merged : getBlockProof prover (parts.map (·.2)) = .ok (body.proof pq)) :
    processStark config checks state body pq = .ok () := by
  unfold processStark
  by_cases none : parts.size = 0
  -- Without parts the block has no attestation, and its proof is the empty proof.
  · unfold getBlockProof at merged
    rw [ite_eq_left (by simpa using none)] at merged
    rw [ite_eq_left (present.mpr none), ← Except.ok.inj merged]
    rfl
  -- With parts, the proof of the block proves their statements one after another.
  rw [ite_eq_right (mt present.mp none), statements]
  simp only [bind, Except.bind, ensure,
    verifyAggregates_of_getBlockProof merges proved none merged, ↓reduceIte]

end EthLib.Consensus
