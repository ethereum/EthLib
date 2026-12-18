module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.SlotReplay

/-!
# The replay of a block

The operations of a block compose into one replay.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

section

open Cryptography.Bls

/-! ## The block fold: composition and the carried pieces -/

/-- An operation of silent frame steps that keeps the fields the replay reads records nothing. -/
private theorem operationReplay_carry {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    -- The operation leads from `s` to `t` through silent frame steps.
    (path : FramePath config checks ⟨fork, s⟩ ⟨fork, t⟩)
    -- It keeps the registry.
    (registry : t.validators = s.validators)
    -- It keeps the balances.
    (balances : t.balances = s.balances)
    -- It keeps the slot.
    (slot : t.slot = s.slot)
    -- It keeps the pending consolidations.
    (pending : t.pendingConsolidations = s.pendingConsolidations)
    -- It keeps the earliest consolidation epoch.
    (earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch)
    -- It keeps the consolidation balance to consume.
    (consume : t.consolidationBalanceToConsume = s.consolidationBalanceToConsume) :
    -- The operation replays with no event and no site.
    OperationReplay (config := config) (checks := checks) x high rounding electra s t [] [] :=
  operationReplay_quiet path fun ordered _ =>
    ⟨RegistryStep.of_validators (congrArg (·.data) registry) slot ordered, balances, pending,
      congrFun earliest electra, congrFun consume electra,
      SlashedExitAssigned.of_validators_eq (congrArg (·.data) registry)⟩

/-- The deposit requests of a block record nothing and are one frame. -/
private theorem operationReplay_depositRequests (x : ForkedBeaconState preset) (high : Nat)
    (rounding : Nat → Nat) {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (requests : List DepositRequest)
    (ok : requests.foldlM (processDepositRequest · electra ·) s = .ok t) :
    OperationReplay (config := config) (checks := checks) x high rounding electra s t [] [] := by
  obtain ⟨registry, balances, slot, pending, earliest, consume, path⟩ :=
    depositRequests_kept requests ok
  exact operationReplay_carry path registry balances slot pending earliest consume

/-- An operation's replay for every input ownership that meets `guard`. -/
private def GuardedReplay (guard : Ownership → Prop) (x : ForkedBeaconState preset)
    (high : Nat) (rounding : Nat → Nat) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) (added : List (BalanceEvent preset))
    (sites : List (ForkedBeaconState preset)) : Prop :=
  ∀ (queue : List TaggedEntry) (owned : Ownership)
    (eventPosition paymentPosition callPosition : Nat), guard owned →
    OperationReplayAt (config := config) (checks := checks) x high rounding electra s t added
      sites queue owned eventPosition paymentPosition callPosition

/-- An operation's replay for every ownership is its replay under any guard. -/
private theorem OperationReplay.guarded {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {added : List (BalanceEvent preset)}
    -- The guard `guard` is any condition on the input ownership.
    {sites : List (ForkedBeaconState preset)} (guard : Ownership → Prop)
    -- The operation replays from `s` to `t` for every input ownership.
    (replay : OperationReplay (config := config) (checks := checks) x high rounding electra s t
      added sites) :
    -- It replays for every input ownership that meets `guard`.
    GuardedReplay (config := config) (checks := checks) guard x high rounding electra s t added
      sites :=
  fun queue owned eventPosition paymentPosition callPosition _ =>
    replay queue owned eventPosition paymentPosition callPosition

/-- Two operations in sequence replay as one. -/
private theorem GuardedReplay.append {guard : Ownership → Prop} {x : ForkedBeaconState preset}
    {high : Nat} {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {s m t : BeaconState preset fork} {first second : List (BalanceEvent preset)}
    {firstSites secondSites : List (ForkedBeaconState preset)}
    -- The first operation replays from `s` to `m`.
    (one : GuardedReplay (config := config) (checks := checks) guard x high rounding electra s m
      first firstSites)
    -- The second operation replays from `m` to `t`.
    (two : GuardedReplay (config := config) (checks := checks) guard x high rounding electra m t
      second secondSites)
    -- The guard holds of every ownership whose originals are below one that meets it.
    (lower : ∀ o o' : Ownership, guard o → (∀ i, o'.original i ≤ o.original i) → guard o')
    -- The first operation keeps the current epoch.
    (epoch : getCurrentEpoch m = getCurrentEpoch s)
    -- Matched sizes, ordered exits and the registry's growth from `x` carry from `s` to `m`.
    (facts : BalancesMatch s → ExitsOrdered s → RegistryLifecycle x.state s →
      BalancesMatch m ∧
      ExitsOrdered m ∧
      RegistryLifecycle x.state m) :
    -- One operation replays from `s` to `t`, with the events and the sites of both in turn.
    GuardedReplay (config := config) (checks := checks) guard x high rounding electra s t
      (first ++ second) (firstSites ++ secondSites) := by
  intro queue owned eventPosition paymentPosition callPosition held reserve assignment erasure
    prior retired cover future matched exits life start finite slashed fresh
  obtain ⟨queue₁, calls₁, owned₁, replay₁, reserve₁, assignment₁, erasure₁, retired₁, cover₁,
      future₁, slashed₁, fresh₁, trace₁, sites₁⟩ :=
    one queue owned eventPosition paymentPosition callPosition held reserve assignment erasure
      prior retired cover future matched exits life start finite slashed fresh
  obtain ⟨matched₁, exits₁, life₁⟩ := facts matched exits life
  have prior₁ := replay₁.counters prior
  simp only [List.length_nil, Nat.add_zero] at prior₁
  have held₁ := lower owned owned₁ held replay₁.counters_original.2.2.1
  obtain ⟨queue₂, calls₂, owned₂, replay₂, reserve₂, assignment₂, erasure₂, retired₂, cover₂,
      future₂, slashed₂, fresh₂, trace₂, sites₂⟩ :=
    two queue₁ owned₁ (eventPosition + first.length) paymentPosition
      (callPosition + calls₁.length) held₁ (epoch ▸ reserve₁) assignment₁ erasure₁ prior₁
      retired₁ cover₁ future₁ matched₁ exits₁ life₁ (epoch ▸ start) (epoch ▸ finite)
      slashed₁ fresh₁
  refine ⟨queue₂, calls₁ ++ calls₂, owned₂, ?_, reserve₂, assignment₂, erasure₂, retired₂,
    cover₂, future₂, slashed₂, fresh₂, ?_, ?_⟩
  · have joined := replay₁.append (rest := second) (restPayments := [])
      (restAllocations := []) (by simpa only [List.length_nil, Nat.add_zero] using replay₂)
    simpa only [List.append_nil] using joined
  · rw [List.map_append]
    exact trace₁.append trace₂
  · intro called member
    rcases List.mem_append.mp member with inFirst | inSecond
    · obtain ⟨site, at₁, rest⟩ := sites₁ called inFirst
      exact ⟨site, List.mem_append_left _ at₁, rest⟩
    · obtain ⟨site, at₂, rest⟩ := sites₂ called inSecond
      exact ⟨site, List.mem_append_right _ at₂, rest⟩

/-- An operation's replay stays valid with more sites. -/
private theorem GuardedReplay.sites_mono {guard : Ownership → Prop}
    {x : ForkedBeaconState preset} {high : Nat} {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {added : List (BalanceEvent preset)}
    {sites wider : List (ForkedBeaconState preset)}
    -- The operation replays from `s` to `t` with the sites `sites`.
    (replay : GuardedReplay (config := config) (checks := checks) guard x high rounding electra s
      t added sites)
    -- Each site of `sites` is in `wider`.
    (included : ∀ site ∈ sites, site ∈ wider) :
    -- The operation replays with the sites `wider`.
    GuardedReplay (config := config) (checks := checks) guard x high rounding electra s t added
      wider := by
  intro queue owned eventPosition paymentPosition callPosition held reserve assignment erasure
    prior retired cover future matched exits life start finite slashed fresh
  obtain ⟨queue', calls, owned', replayed, reserve', assignment', erasure', retired', cover',
      future', slashed', fresh', trace, located⟩ :=
    replay queue owned eventPosition paymentPosition callPosition held reserve assignment
      erasure prior retired cover future matched exits life start finite slashed fresh
  refine ⟨queue', calls, owned', replayed, reserve', assignment', erasure', retired', cover',
    future', slashed', fresh', trace, ?_⟩
  intro called member
  obtain ⟨site, inside, rest⟩ := located called member
  exact ⟨site, included site inside, rest⟩

/-- The block header records nothing. -/
private theorem operationReplay_header {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (ok : processBlockHeader s block = .ok t) :
    OperationReplay (config := config) (checks := checks) x high rounding electra s t [] [] := by
  have path : FramePath config checks ⟨fork, s⟩ ⟨fork, t⟩ := .cons (.header ok) .nil
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact operationReplay_carry path rfl rfl rfl rfl rfl rfl

/-- The randao reveal records nothing. -/
private theorem operationReplay_randao {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (ok : processRandao config checks s body = .ok t) :
    OperationReplay (config := config) (checks := checks) x high rounding electra s t [] [] := by
  have path : FramePath config checks ⟨fork, s⟩ ⟨fork, t⟩ := .cons (.randao ok) .nil
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact operationReplay_carry path rfl rfl rfl rfl rfl rfl

/-- The eth1 vote records nothing. -/
private theorem operationReplay_eth1 {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork} {early : fork < .hegota}
    (ok : processEth1Data early s body = .ok t) :
    OperationReplay (config := config) (checks := checks) x high rounding electra s t [] [] := by
  have path : FramePath config checks ⟨fork, s⟩ ⟨fork, t⟩ := .cons (.eth1 early ok) .nil
  have same := (processEth1Data_eq ok).2.2
  exact operationReplay_carry path (congrArg (·.validators) same) (congrArg (·.balances) same)
    (congrArg (·.slot) same) (congrArg (·.pendingConsolidations) same)
    (congrArg (·.earliestConsolidationEpoch) same)
    (congrArg (·.consolidationBalanceToConsume) same)

/-- The execution part of a block keeps the slot and the pending consolidations.

It also keeps the consolidation churn.

This holds at every fork. -/
private theorem processBlockExecution_consolidations {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    t.pendingConsolidations = s.pendingConsolidations ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      t.consolidationBalanceToConsume = s.consolidationBalanceToConsume ∧ t.slot = s.slot := by
  let R := fun (a b : BeaconState preset fork) =>
    b.pendingConsolidations = a.pendingConsolidations ∧
      b.earliestConsolidationEpoch = a.earliestConsolidationEpoch ∧
      b.consolidationBalanceToConsume = a.consolidationBalanceToConsume ∧ b.slot = a.slot
  have refl : ∀ a, R a a := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have trans : ∀ {a b c}, R a b → R b c → R a c := fun one two =>
    ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.trans one.2.2.2⟩
  -- The fields written after the withdrawals are none of the four fields of the relation.
  refine processBlockExecution_of_writes R (refl _) trans ?_ (fun _ _ => refl _) ok
  intro b capella payload withdrawnOk
  -- From Gloas, after a parent without its payload, the withdrawals keep the state.
  refine processWithdrawals_of R (refl _) (fun _ applied => ?_) withdrawnOk
  refine applyExpectedWithdrawals_of_updates R refl trans ?_ (fun _ _ => refl _)
    (fun _ _ _ => refl _) (fun _ _ _ _ => refl _) (fun _ _ => refl _) (fun _ _ => refl _)
    (fun _ _ _ => refl _) applied
  intro c d w one
  obtain ⟨-, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases one
  · -- From Gloas, a withdrawal of a builder writes only the builders.
    exact refl _
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    exact refl _

/-- The execution part of a block records one withdrawals event, with no credit. -/
private theorem operationReplay_execution {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    -- The fork is Bellatrix or later.
    {bellatrix : .bellatrix ≤ fork}
    {debit : Nat}
    -- The execution part of the block leads from `s` to `t`.
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t)
    -- No balance grows from `s` to `t`.
    (bounded : ({ source := .withdrawals
                  before := ⟨fork, s⟩
                  after := ⟨fork, t⟩
                  creditLimit := 0
                  debitLimit := debit } : BalanceEvent preset).credits ≤
      0) :
    -- It replays as one withdrawals event with no credit and the debit limit `debit`, no site.
    OperationReplay (config := config) (checks := checks) x high rounding electra s t
      [{ source := .withdrawals
         before := ⟨fork, s⟩
         after := ⟨fork, t⟩
         creditLimit := 0
         debitLimit := debit }] [] := by
  intro queue owned eventPosition paymentPosition callPosition reserve assignment erasure _
    retired cover future _ _ _ _ _ slashed fresh
  let e : BalanceEvent preset := ⟨.withdrawals, ⟨fork, s⟩, ⟨fork, t⟩, 0, debit⟩
  have registry := processBlockExecution_validators ok
  obtain ⟨pending, earliest, consume, slot⟩ := processBlockExecution_consolidations ok
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  have notTransfer : e.source ≠ .consolidations := fun same => by cases same
  have queueSame : pendingQueue (⟨fork, t⟩ : ForkedBeaconState preset) =
      pendingQueue ⟨fork, s⟩ := by
    simp only [pendingQueue, fundingSources, electra, ↓reduceDIte, pending]
  have decreases : ∀ i, actualBalanceAt (⟨fork, t⟩ : ForkedBeaconState preset) i ≤
      actualBalanceAt ⟨fork, s⟩ i := by
    intro i
    by_cases inside : i < t.balances.data.size
    · have single := Finset.single_le_sum
        (fun j (_ : j ∈ Finset.range t.balances.data.size) =>
          Nat.zero_le (actualBalanceAt (⟨fork, t⟩ : ForkedBeaconState preset) j -
            actualBalanceAt ⟨fork, s⟩ j))
        (Finset.mem_range.mpr inside)
      change actualBalanceAt (⟨fork, t⟩ : ForkedBeaconState preset) i -
        actualBalanceAt ⟨fork, s⟩ i ≤ e.credits at single
      have zero : e.credits ≤ 0 := bounded
      omega
    · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  have tagged : TagEvent (config := config) e callPosition queue queue [] [] [] :=
    ⟨erasure, queueSame ▸ erasure, Or.inl ⟨notTransfer, rfl, rfl, rfl, rfl⟩⟩
  have owned' := reservedEvent_zero_credit (eventPosition := eventPosition)
    (paymentPosition := paymentPosition) (e := e) notTransfer rfl
    (congrArg (·.data) registry) epoch bounded rfl reserve assignment
  have frame := reservedFrame_refl (config := config) (checks := checks)
    (rounding := rounding) reserve assignment erasure
  have replay := ReservedReplay.singleton_nonconsolidation (callPosition := callPosition)
    notTransfer frame tagged owned'
  have reserveT : ReserveCut x high ⟨fork, t⟩ (getCurrentEpoch t) (queue.map (·.entry))
      owned := by
    rw [epoch]
    exact reserveCut_balance_decrease (u := ⟨fork, s⟩) (v := ⟨fork, t⟩) rfl
      (congrArg (·.data) registry) decreases reserve
  refine ⟨queue, [], owned, replay, reserveT, assignment, queueSame ▸ erasure, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa only [RetiredActivated, registry] using retired
  · apply endpointCover_mono (u := ⟨fork, s⟩) ?_ (fun _ => Nat.le_refl _) cover
    intro i w found clean notExited current
    have foundS : s.validators.data[i]? = some w := by
      change t.validators.data[i]? = some w at found
      rwa [registry] at found
    exact ⟨w, foundS, clean, notExited, epoch ▸ current, rfl,
      min_le_min (decreases i) (Nat.le_refl _)⟩
  · exact futureCover_records registry (UInt64.le_of_eq epoch.symm) future
  · simpa only [SlashedExitAssigned, registry] using slashed
  · simpa only [FreshExits, registry] using fresh
  · rw [earliest, consume]
    exact .nil _ _
  · intro called member
    cases member

/-- An operation that keeps the fields the replay reads replays as its one bounded credit event. -/
private theorem operationReplay_credit {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {source : BalanceSource} {credit debit : Nat}
    -- The event is not a deposit.
    (notDeposit : source ≠ .deposits)
    -- The event is not a consolidation.
    (notTransfer : source ≠ .consolidations)
    -- The operation keeps the registry.
    (registry : t.validators = s.validators)
    -- It keeps the slot.
    (slot : t.slot = s.slot)
    -- It keeps the pending consolidations.
    (pending : t.pendingConsolidations = s.pendingConsolidations)
    -- It keeps the earliest consolidation epoch.
    (earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch)
    -- It keeps the consolidation balance to consume.
    (consume : t.consolidationBalanceToConsume = s.consolidationBalanceToConsume)
    -- If the registry and the balances have one entry per validator at `s`, so do they at `t`.
    (sizes : BalancesMatch s → BalancesMatch t)
    -- The balance gains from `s` to `t` are at most the credit limit `credit`.
    (bounded : ({ source
                  before := ⟨fork, s⟩
                  after := ⟨fork, t⟩
                  creditLimit := credit
                  debitLimit := debit } : BalanceEvent preset).credits ≤
      credit) :
    -- The operation replays as that one event, with no site; the ownership grows by its credit.
    OperationReplay (config := config) (checks := checks) x high rounding electra s t
      [{ source
         before := ⟨fork, s⟩
         after := ⟨fork, t⟩
         creditLimit := credit
         debitLimit := debit }] [] := by
  intro queue owned eventPosition paymentPosition callPosition reserve assignment erasure prior
    retired cover future matchedS _ _ _ _ slashed fresh
  let e : BalanceEvent preset := ⟨source, ⟨fork, s⟩, ⟨fork, t⟩, credit, debit⟩
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  have queueSame : pendingQueue (⟨fork, t⟩ : ForkedBeaconState preset) =
      pendingQueue ⟨fork, s⟩ := by
    simp only [pendingQueue, fundingSources, electra, ↓reduceDIte, pending]
  have matched : t.validators.data.size = t.balances.data.size := (sizes matchedS).symm
  have frame := reservedFrame_refl (config := config) (checks := checks)
    (rounding := rounding) reserve assignment erasure
  obtain ⟨tagged, event⟩ := reservedCredit_facts (e := e) (callPosition := callPosition)
    electra notDeposit notTransfer rfl (congrArg (·.data) registry) epoch matched queueSame
    bounded frame prior
  have replay := ReservedReplay.singleton_nonconsolidation notTransfer frame tagged event
  have fresh' := prior.credit_fresh (Nat.le_refl eventPosition)
  have owned' := ownedCredit_of_bounded (e := e) reserve.1 fresh' electra notTransfer matched
    bounded
  have reserveT := event.2.2.2
  simp only [e, notTransfer, ↓reduceIte] at reserveT
  refine ⟨queue, [], _, replay, reserveT.2, event.2.2.1, queueSame ▸ erasure, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa only [RetiredActivated, registry, creditOwnership] using retired
  · exact endpointCover_nonDeposit (e := e) notDeposit rfl (congrArg (·.data) registry) epoch
      matchedS fresh' owned' cover
  · refine futureCover_credit (e := e) ⟨#[], by
      change t.validators.data = s.validators.data ++ #[]
      rw [registry, Array.append_empty]⟩ epoch matchedS ?_ fresh' owned' future
    intro j w outside found
    have inside : j < t.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
    change s.validators.data.size ≤ j at outside
    have same : t.validators.data.size = s.validators.data.size := by rw [registry]
    omega
  · simpa only [SlashedExitAssigned, registry] using slashed
  · simpa only [FreshExits, registry] using fresh
  · rw [earliest, consume]
    exact .nil _ _
  · intro called member
    cases member

/-- A recorded fold replays as one operation when each of its steps does. -/
private theorem GuardedReplay.recordFold {guard : Ownership → Prop}
    {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {α : Type}
    {source : BalanceSource} {wide : List (ForkedBeaconState preset)}
    {limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : α → BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {all : List α} {start : BeaconState preset fork}
    -- Take a step on an item of `all` with the items `done` before it and `rest` after it.
    (step : ∀ (done rest : List α) (item : α) (a b : BeaconState preset fork)
      (credit debit : Nat), all = done ++ item :: rest →
      -- The items before it reach its input `a` from the fold's start `start`.
      done.foldlM (fun a i => action i a) start = .ok a →
      -- Its limits at `a` are `credit` and `debit`.
      limits item a = .ok (credit, debit) →
      -- Its action leads from `a` to `b`.
      action item a = .ok b →
      -- Its balance gains are at most `credit`.
      ({ source
         before := ⟨fork, a⟩
         after := ⟨fork, b⟩
         creditLimit := credit
         debitLimit := debit } : BalanceEvent preset).credits ≤ credit →
      -- The step replays as its one event, recorded at its input, with the sites `wide`.
      GuardedReplay (config := config) (checks := checks) guard x high rounding electra a b
        [{ source
           before := ⟨fork, a⟩
           after := ⟨fork, b⟩
           creditLimit := credit
           debitLimit := debit }] wide ∧
      -- The step keeps the current epoch.
      getCurrentEpoch b = getCurrentEpoch a ∧
      -- Matched sizes, ordered exits and the registry's growth from `x` carry from `a` to `b`.
      (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
        BalancesMatch b ∧
        ExitsOrdered b ∧
        RegistryLifecycle x.state b))
    -- The guard holds of every ownership whose originals are below one that meets it.
    (lower : ∀ o o' : Ownership, guard o → (∀ i, o'.original i ≤ o.original i) → guard o') :
    -- Take the items `items` that follow the items `done` in `all`.
    ∀ (items done : List α) (s t : BeaconState preset fork)
      (prior events : List (BalanceEvent preset)), all = done ++ items →
      -- The items `done` reach `s` from `start`.
      done.foldlM (fun a i => action i a) start = .ok s →
      -- The recorded fold of `items` leads from `s` to `t`, and from `prior` to `events`.
      items.foldlM (fun pre item => recordBalance source (limits item) (action item) pre)
        (s, prior) = .ok (t, events) →
      -- Each event's balance changes are within its limits.
      EventsBounded events →
      -- The fold appends the events `added`.
      ∃ added, events = prior ++ added ∧
        -- These events replay as one guarded operation from `s` to `t`, with the sites `wide`.
        GuardedReplay (config := config) (checks := checks) guard x high rounding electra s t
          added wide ∧
        -- The current epoch stays.
        getCurrentEpoch t = getCurrentEpoch s ∧
        -- Matched sizes, ordered exits and the registry's growth from `x` carry from `s` to `t`.
        (BalancesMatch s → ExitsOrdered s → RegistryLifecycle x.state s →
          BalancesMatch t ∧
          ExitsOrdered t ∧
          RegistryLifecycle x.state t) := by
  intro items
  induction items with
  | nil =>
    intro done s t prior events _ _ ok _
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨[], by simp, ?_, rfl, fun a b c => ⟨a, b, c⟩⟩
    exact ((operationReplay_carry .nil rfl rfl rfl rfl rfl rfl).guarded guard).sites_mono
      (by simp)
  | cons item items ih =>
    intro done s t prior events split reached ok bounded
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨m, middle⟩, first, rest⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨⟨credit, debit⟩, limitsOk, post, actionOk, same⟩ := first
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    let event : BalanceEvent preset := ⟨source, ⟨fork, s⟩, ⟨fork, post⟩, credit, debit⟩
    have reachedNext : (done ++ [item]).foldlM (fun a i => action i a) start = .ok post := by
      rw [List.foldlM_append, reached]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure]
      exact ⟨s, rfl, post, actionOk, rfl⟩
    obtain ⟨added, rfl, replay, epoch, facts⟩ := ih (done ++ [item]) post t _ events
      (by simp [split]) reachedNext rest bounded
    have own := bounded event (by simp [event])
    obtain ⟨single, epoch₁, facts₁⟩ := step done items item s post credit debit split reached
      limitsOk actionOk own.1
    refine ⟨event :: added, by simp [event], ?_, epoch.trans epoch₁, ?_⟩
    · simpa only [List.singleton_append] using
        (single.append replay lower epoch₁ facts₁).sites_mono (fun site member => by
          rcases List.mem_append.mp member with inside | inside <;> exact inside)
    · intro matched exits life
      obtain ⟨matched₁, exits₁, life₁⟩ := facts₁ matched exits life
      exact facts matched₁ exits₁ life₁

/-- From Altair, an attestation keeps the registry, the slot, the consolidation queue and churn. -/
private theorem processAttestation_kept {fork : Fork}
    {s t : BeaconState preset fork} {parentSlot : Slot} {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The attestation leads from `s` to `t`.
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    -- The registry stays.
    t.validators = s.validators ∧
      -- The slot stays.
      t.slot = s.slot ∧
      -- The pending consolidations and the consolidation churn stay.
      t.pendingConsolidations = s.pendingConsolidations ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      t.consolidationBalanceToConsume = s.consolidationBalanceToConsume := by
  -- The attestation writes the flags, the proposer's balance and, from Gloas, the builder payments.
  rw [processAttestation_of_altair altair] at ok
  -- The step ends with the proposer reward, then the builder payments.
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
  rw [run.result_writes]
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  -- The state after the proposer reward is the state with the new flags and one balance set.
  obtain ⟨_, raised⟩ := setBalance_ok set
  rw [raised]
  simp only [setEpochParticipation_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The attestations of a block replay as one operation, one rewards event each. -/
private theorem guardedReplay_attestations {guard : Ownership → Prop}
    {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The attestations read the parent slot `parentSlot`, and `credit` gives each one's limits.
    (parentSlot : Slot) (credit : Attestation preset fork →
      BeaconState preset fork → Except TransitionError (Nat × Nat))
    -- The guard holds of every ownership whose originals are below one that meets it.
    (lower : ∀ o o' : Ownership, guard o → (∀ i, o'.original i ≤ o.original i) → guard o') :
    -- Take attestations `items`, from `s` to `t`, with the events `prior` before them.
    ∀ (items : List (Attestation preset fork)) (s t : BeaconState preset fork)
      (prior events : List (BalanceEvent preset)),
      -- The recorded fold of the attestations, one rewards event each, ends with `events`.
      items.foldlM (fun pre item => recordBalance .rewards (credit item)
        (processAttestation config checks · parentSlot item) pre) (s, prior) = .ok (t, events) →
      -- Each event's balance changes are within its limits.
      EventsBounded events →
      -- The fold appends the events `added`.
      ∃ added, events = prior ++ added ∧
        -- These events replay as one guarded operation from `s` to `t`, with no site.
        GuardedReplay (config := config) (checks := checks) guard x high rounding electra s t
          added [] ∧
        -- The current epoch stays.
        getCurrentEpoch t = getCurrentEpoch s ∧
        -- Matched sizes, ordered exits and the registry's growth from `x` carry from `s` to `t`.
        (BalancesMatch s → ExitsOrdered s → RegistryLifecycle x.state s →
          BalancesMatch t ∧
          ExitsOrdered t ∧
          RegistryLifecycle x.state t) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  intro items s t prior events ok bounded
  refine GuardedReplay.recordFold (all := items) (start := s) ?_ lower items [] s t prior events
    (by simp) rfl ok bounded
  intro _ _ item a b credit' debit _ _ _ ok bounded
  obtain ⟨registry, slot, pending, earliest, consume⟩ := processAttestation_kept altair ok
  have frame := frame_processAttestation ok
  refine ⟨(operationReplay_credit electra (fun same => by cases same)
      (fun same => by cases same) registry slot pending earliest consume frame.balancesMatch
      bounded).guarded guard,
    by simp only [getCurrentEpoch, slot], ?_⟩
  intro matched exits life
  exact ⟨frame.balancesMatch matched, frame.exitsOrdered exits,
    life.trans (registryLifecycle_processAttestation ok)⟩

/-- The sync aggregate records one sync event. -/
private theorem operationReplay_sync {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    {credit debit : Nat}
    -- The sync aggregate leads from `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t)
    -- The balance gains from `s` to `t` are at most the credit limit `credit`.
    (bounded : ({ source := .sync
                  before := ⟨fork, s⟩
                  after := ⟨fork, t⟩
                  creditLimit := credit
                  debitLimit := debit } : BalanceEvent preset).credits ≤
      credit) :
    -- The aggregate replays as one sync event with the limits `credit` and `debit`, and no site.
    OperationReplay (config := config) (checks := checks) x high rounding electra s t
      [{ source := .sync
         before := ⟨fork, s⟩
         after := ⟨fork, t⟩
         creditLimit := credit
         debitLimit := debit }] [] := by
  have frame := frame_processSyncAggregate ok
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
  exact operationReplay_credit electra (fun same => by cases same) (fun same => by cases same)
    rfl rfl rfl rfl rfl frame.balancesMatch bounded

/-- One recorded operation: its limits at the input, its action, and one appended event. -/
theorem recordBalance_single {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {s t : BeaconState preset fork} {prior events : List (BalanceEvent preset)}
    -- Recording takes the state `s` with events `prior` to the state `t` with events `events`.
    (ok : recordBalance source limits action (s, prior) = .ok (t, events)) :
    -- The limits at `s` are some credit limit `credit` and debit limit `debit`.
    ∃ credit debit, limits s = .ok (credit, debit) ∧
      -- The action takes `s` to `t`.
      action s = .ok t ∧
      -- The events are `prior` and one event of `source` from `s` to `t` with those limits.
      events = prior ++
        [{ source
           before := ⟨fork, s⟩
           after := ⟨fork, t⟩
           creditLimit := credit
           debitLimit := debit }] := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitsOk, post, actionOk, same⟩ := ok
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨credit, debit, limitsOk, actionOk, rfl⟩

/-- A recorded fold runs the plain fold of its actions. -/
theorem recordFold_plain {fork : Fork} {α : Type} {source : BalanceSource}
    {limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : α → BeaconState preset fork → Except TransitionError (BeaconState preset fork)} :
    ∀ (items : List α) (s t : BeaconState preset fork) (prior events : List (BalanceEvent preset)),
      items.foldlM (fun pre item => recordBalance source (limits item) (action item) pre)
        (s, prior) = .ok (t, events) →
      items.foldlM (fun a i => action i a) s = .ok t := by
  intro items
  induction items with
  | nil =>
    intro s t prior events ok
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [ok.1]
    rfl
  | cons item items ih =>
    intro s t prior events ok
    simp only [List.foldlM_cons, bind_ok_iff] at ok ⊢
    obtain ⟨⟨m, middle⟩, first, rest⟩ := ok
    obtain ⟨_, _, _, actionOk, _⟩ := recordBalance_single first
    exact ⟨m, actionOk, ih m t middle events rest⟩

/-- The block's assignment bound holds of every ownership with lower originals. -/
private theorem blockAssigned_lower {rounding : Nat → Nat} {f h : Fork}
    {m : BeaconState preset f} {n : BeaconState preset h} {o o' : Ownership}
    (held : BlockAssigned rounding m n o) (lower : ∀ i, o'.original i ≤ o.original i) :
    BlockAssigned rounding m n o' :=
  fun i v w found later unset assigned => (lower i).trans (held i v w found later unset assigned)

/-- One consolidation request of a block, under the block's assignment bound. -/
private theorem guardedReplay_consolidationRequest {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The withdrawability delay is at least one epoch.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The activation balance is at most the maximum effective balance of Electra.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {S T a b : BeaconState preset fork} {request : ConsolidationRequest}
    {wide : List (ForkedBeaconState preset)}
    -- The consolidation request leads from `a` to `b`.
    (ok : processConsolidationRequest config a electra request = .ok b)
    -- The registry goes through the lifecycle from the block input `S` to the request input `a`.
    (lifeSA : RegistryLifecycle S a)
    -- Each validator of `S` keeps its effective balance at `a`.
    (keptSA : EffectiveKept S a)
    -- The registry then goes through the lifecycle from the request output to the block output.
    (lifeBT : RegistryLifecycle b T)
    -- The registry at `x` has at most as many entries as the registry at `S`.
    (sizeX : x.state.validators.data.size ≤ S.validators.data.size)
    -- An accepted request reads the churn at its input, which is a site of the block.
    (siteIn : (b.pendingConsolidations electra).data.size ≠
      (a.pendingConsolidations electra).data.size → (⟨fork, a⟩ : ForkedBeaconState preset) ∈ wide) :
    -- Its request bound comes from the block's bound.
    GuardedReplay (config := config) (checks := checks) (BlockAssigned rounding S T) x high
      rounding electra a b
      [{ source := .excess
         before := ⟨fork, a⟩
         after := ⟨fork, b⟩
         creditLimit := 0
         debitLimit :=
           match findValidatorByPubkey a request.sourcePubkey with
           -- With no source in the registry, the debit limit is zero.
           | none => 0
           -- Otherwise it is the balance of the source above the activation balance.
           | some i =>
             actualBalanceAt ⟨fork, a⟩ i.val -
               preset.MIN_ACTIVATION_BALANCE.toNat }]
      wide := by
  intro queue owned eventPosition paymentPosition callPosition held reserve assignment erasure
    _ retired cover future _ _ life _ _ slashed fresh
  have frame := reservedFrame_refl (config := config) (checks := checks) (rounding := rounding)
    reserve assignment erasure
  have assigned := requestAssigned_of_block held lifeSA keptSA lifeBT (fun _ => Nat.le_refl _)
    reserve sizeX
  obtain ⟨queue', calls', owned', replay, frameT, retiredT, coverT, futureT, trace, sitesA,
      freshTags, grow⟩ :=
    reservedReplay_consolidationRequest (eventPosition := eventPosition)
      (paymentPosition := paymentPosition) (callPosition := callPosition) frame retired cover
      future life electra ok compounding slashed assigned delay
      (fun _ _ _ queued => queueConsolidation_call electra queued)
      (fun _ switch e before after notTransfer => reservedReplay_switchToCompounding electra
        switch frame retired cover future compounding e before after notTransfer)
  obtain ⟨_, _, _, _, assignmentT, _, erasureT, _, reserveT⟩ := frameT
  refine ⟨queue', calls', owned', replay, reserveT, assignmentT, erasureT, retiredT, coverT,
    futureT, processConsolidationRequest_slashed_exit_assigned ok slashed, ?_,
    trace electra, ?_⟩
  · intro tag member n isFresh
    by_cases old : tag ∈ queue
    · obtain ⟨v, found, epoch, assignedExit⟩ := fresh tag old n isFresh
      obtain ⟨w, foundB, kept⟩ :=
        (registryLifecycle_processConsolidationRequest ok).validators _ v found
      have same := kept.exitEpoch assignedExit
      exact ⟨w, foundB, same ▸ epoch, same ▸ assignedExit⟩
    · obtain ⟨_, v, found, epoch, assignedExit⟩ := freshTags tag member old
      exact ⟨v, found, epoch, assignedExit⟩
  · intro called member
    rcases grow with empty | grows
    · rw [empty] at member
      cases member
    · obtain ⟨site, inA, rest⟩ := sitesA called member
      rw [List.mem_singleton] at inA
      subst inA
      exact ⟨_, siteIn grows, rest⟩

private theorem keptTrans {f : Fork} {a b c : BeaconState preset f}
    (one : RegistryLifecycle a b ∧ EffectiveKept a b)
    (two : RegistryLifecycle b c ∧ EffectiveKept b c) :
    RegistryLifecycle a c ∧ EffectiveKept a c :=
  ⟨one.1.trans two.1, EffectiveKept.trans one.2 two.2 one.1.size_le⟩

/-- A fold whose steps keep the lifecycle and the effective balances keeps both. -/
private theorem keptFold {fork : Fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (each : ∀ a item b, step a item = .ok b → RegistryLifecycle a b ∧ EffectiveKept a b)
    {items : List α} {a b : BeaconState preset fork} (ok : items.foldlM step a = .ok b) :
    RegistryLifecycle a b ∧ EffectiveKept a b :=
  foldlM_ok_rel (fun a b => RegistryLifecycle a b ∧ EffectiveKept a b)
    (fun a => ⟨.refl a, EffectiveKept.refl a⟩) keptTrans each ok

private theorem keptSame {f : Fork} {a b : BeaconState preset f}
    (same : b.validators = a.validators) : RegistryLifecycle a b ∧ EffectiveKept a b :=
  ⟨.of_data (congrArg (·.data) same), effectiveKept_data (congrArg (·.data) same)⟩

/-- Before Gloas, the replay of a block is one operation under the block's assignment bound. -/
private theorem blockReplay_early
    -- The window starts at `x`, with the epoch bound `high` and the rounding `rounding`.
    (x : ForkedBeaconState preset) (high : Nat)
    (rounding : Nat → Nat) {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The withdrawability delay is at least one epoch.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The activation balance is at most the maximum effective balance of Electra.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- A signed block runs on `s` with the execution engine `engine`.
    {s t : BeaconState preset fork} (engine : ExecutionEngine preset fork)
    -- No fork upgrade is due at the slot of `s`.
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
    -- The block, with its signature and state root checked, leads from `s` to `t`.
    (ok : applySignedBlock config checks engine s signed true = .ok t)
    {events : List (BalanceEvent preset)}
    -- The replay of the block step records the balance events `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- The block replays as one operation over these events and its consolidation sites.
    BlockOperationReplay (config := config) (checks := checks) x high rounding electra s t
      events (Step.block (checks := checks) engine signed due ok).consolidationSites := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) electra
  have bellatrix : Fork.bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) electra
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have beforePq : fork < .pq := Nat.lt_trans early (by decide)
  have notGloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt early
  have whole := Step.balanceEvents_block (config := config) (checks := checks) early replayed
  have replay := whole
  simp only [blockBalanceReplay, altair, bellatrix, electra, capella, beforePq, and_self,
    ↓reduceDIte, bind_ok_iff,
    carryBalance, pure, Except.pure, ensure_ok_iff, Except.ok.injEq] at replay
  obtain ⟨_, ⟨headed, headerOk, rfl⟩, ⟨executed, execEvents⟩, executionRec, _,
    ⟨revealed, randaoOk, rfl⟩, _, ⟨voted, eth1Ok, rfl⟩, expected, expectedOk, _, countOk,
    ⟨proposed, propEvents⟩, proposedRec, ⟨slashedS, slashEvents⟩, slashedRec,
    ⟨attested, attEvents⟩, attestedRec, ⟨deposited, depEvents⟩, depositedRec, _,
    ⟨exited, exitedOk, rfl⟩, _, ⟨changed, changedOk, rfl⟩, _, ⟨requested, requestedOk, rfl⟩, _,
    ⟨withdrawn, withdrawnOk, rfl⟩, ⟨consolidated, consEvents⟩, consolidatedRec, syncRec⟩ := replay
  -- The plain folds of the recorded operations.
  have proposedOk := recordFold_plain _ _ _ _ _ proposedRec
  have slashedOk := recordFold_plain _ _ _ _ _ slashedRec
  have attestedOk := recordFold_plain _ _ _ _ _ attestedRec
  have depositedOk := recordFold_plain _ _ _ _ _ depositedRec
  have consolidatedOk := recordFold_plain _ _ _ _ _ consolidatedRec
  dsimp only at randaoOk eth1Ok expectedOk exitedOk changedOk requestedOk withdrawnOk
  obtain ⟨wCredit, wDebit, wLimits, executionOk, execEq⟩ := recordBalance_single executionRec
  obtain ⟨syncCredit, syncDebit, _, syncOk, syncEq⟩ := recordBalance_single syncRec
  simp only [bind_ok_iff, Except.ok.injEq, Prod.mk.injEq] at wLimits
  obtain ⟨_, _, rfl, _⟩ := wLimits
  -- The guard is the block's assignment bound; it holds of every ownership with lower originals.
  let G := BlockAssigned rounding s t
  have lower : ∀ o o' : Ownership, G o → (∀ i, o'.original i ≤ o.original i) → G o' :=
    fun _ _ held below => blockAssigned_lower held below
  let wide := (Step.block (checks := checks) engine signed due ok).consolidationSites
  -- The lifecycle and the kept effective balances from the block input to the requests.
  have kHead : RegistryLifecycle s withdrawn ∧ EffectiveKept s withdrawn := by
    have k1 : RegistryLifecycle s headed ∧ EffectiveKept s headed := by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
      exact keptSame rfl
    have k2 := keptSame (processBlockExecution_validators executionOk)
    have k3 : RegistryLifecycle executed revealed ∧ EffectiveKept executed revealed := by
      obtain ⟨_, rfl⟩ := processRandao_eq randaoOk
      exact keptSame rfl
    have k4 : RegistryLifecycle revealed voted ∧ EffectiveKept revealed voted := by
      have same := (processEth1Data_eq eth1Ok).2.2
      exact keptSame (congrArg (·.validators) same)
    have k5 := keptFold (fun _ _ _ one => ⟨registryLifecycle_processProposerSlashing one,
      effectiveKept_proposerSlashing one⟩) proposedOk
    have k6 := keptFold (fun _ _ _ one => ⟨registryLifecycle_processAttesterSlashing one,
      effectiveKept_attesterSlashing one⟩) slashedOk
    have k7 := keptFold (fun _ _ _ one => keptSame (processAttestation_registry one).1) attestedOk
    have k8 := keptFold (fun _ _ _ one => ⟨registryLifecycle_processDeposit one,
      effectiveKept_processDeposit one⟩) depositedOk
    have k9 := keptFold (fun _ _ _ one => ⟨registryLifecycle_processVoluntaryExit one,
      effectiveKept_voluntaryExit one⟩) (by simpa only [← Array.foldlM_toList] using exitedOk)
    have k10 : RegistryLifecycle exited changed ∧ EffectiveKept exited changed := by
      rw [processBlsToExecutionChanges, ← Array.foldlM_toList] at changedOk
      exact keptFold (fun _ _ _ one => ⟨registryLifecycle_processBlsToExecutionChange one,
        effectiveKept_blsChange one⟩) changedOk
    have k11 := keptFold (fun _ _ _ one => ⟨registryLifecycle_processDepositRequest one,
      effectiveKept_depositRequest one⟩) (by simpa only [← Array.foldlM_toList] using requestedOk)
    have k12 := keptFold (fun _ _ _ one => ⟨registryLifecycle_processWithdrawalRequest one,
      effectiveKept_withdrawalRequest one⟩)
      (by simpa only [← Array.foldlM_toList] using withdrawnOk)
    exact keptTrans k1 <| keptTrans k2 <| keptTrans k3 <| keptTrans k4 <| keptTrans k5 <|
      keptTrans k6 <| keptTrans k7 <| keptTrans k8 <| keptTrans k9 <| keptTrans k10 <|
      keptTrans k11 k12
  have syncLife : RegistryLifecycle consolidated t := by
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq syncOk
    exact .of_data rfl
  intro queue owned eventPosition paymentPosition callPosition held reserve assignment erasure
    prior retired cover future matched exits life start finite slashed fresh
  have bounded : EventsBounded events :=
    blockBalanceReplay_bounded (config := config) (checks := checks) early engine signed.message
      matched whole
  have sizeX := life.size_le
  -- The consolidation requests, each under the block's bound, at the block's sites.
  rw [syncEq] at bounded
  obtain ⟨addedC, consEq, replayC, epochC, factsC⟩ :=
    GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
      (rounding := rounding) (guard := G) (wide := wide)
      (all := (signed.message.body.executionRequests ⟨electra, early⟩).consolidations.data.toList)
      (start := withdrawn)
      (fun done rest item a b credit debit split reached limitsOk actionOk _ => by
        simp only [Except.ok.injEq, Prod.mk.injEq] at limitsOk
        obtain ⟨rfl, rfl⟩ := limitsOk
        have kept := keptTrans kHead (keptFold (fun _ _ _ one =>
          ⟨registryLifecycle_processConsolidationRequest one,
            effectiveKept_consolidationRequest one⟩) reached)
        have restOk : rest.foldlM (fun u i => processConsolidationRequest config u electra i) b =
            .ok consolidated := by
          have all := consolidatedOk
          rw [split] at all
          simp only [List.foldlM_append, List.foldlM_cons, bind_ok_iff] at all
          obtain ⟨a', reachedA, b', steppedB, restB⟩ := all
          obtain rfl := Except.ok.inj (reachedA.symm.trans reached)
          obtain rfl := Except.ok.inj (steppedB.symm.trans actionOk)
          exact restB
        have lifeBT := (RegistryLifecycle.foldlM (fun _ _ _ one =>
          registryLifecycle_processConsolidationRequest one) restOk).trans syncLife
        refine ⟨guardedReplay_consolidationRequest (config := config) (checks := checks) (x := x)
          (high := high) electra delay compounding actionOk
          kept.1 kept.2 lifeBT sizeX ?_, (runFacts_consolidationRequest (x := x) actionOk).1,
          (runFacts_consolidationRequest (x := x) actionOk).2⟩
        intro grows
        -- Before Gloas no parent payload runs, and before Heze the vote runs.
        exact Step.consolidationSites_of_request electra early
          (.of_run
            { parented := s, parentedOk := fun gloas => absurd gloas notGloas,
              parentedBefore := fun _ => rfl, headed, headedOk := headerOk, executed,
              executedOk := fun _ => executionOk,
              executedBefore := fun pre => absurd bellatrix (Nat.not_le_of_lt pre), revealed,
              revealedOk := randaoOk, voted, votedOk := fun _ => eth1Ok,
              votedSkipped := fun late => absurd before (Nat.not_lt_of_le late) })
          expectedOk countOk (by simpa only [← Array.foldlM_toList] using proposedOk)
          (by simpa only [← Array.foldlM_toList] using slashedOk)
          (by simpa only [← Array.foldlM_toList] using attestedOk)
          (by simpa only [← Array.foldlM_toList] using depositedOk) exitedOk changedOk
          requestedOk withdrawnOk consolidatedOk split reached actionOk grows)
      lower _ [] withdrawn consolidated depEvents consEvents (by simp) rfl consolidatedRec
      (fun e member => bounded e (List.mem_append_left _ member))
  rw [consEq] at bounded
  obtain ⟨addedD, depEq, replayD, epochD, factsD⟩ :=
    GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
      (rounding := rounding) (guard := G) (wide := [])
      (all := (signed.message.body.deposits before).data.toList) (start := attested)
      (fun _ _ item a b credit debit _ _ limitsOk actionOk bnd => by
        have r := operationReplay_deposit (x := x) (high := high) (rounding := rounding) electra
          item a b credit debit limitsOk actionOk bnd
        exact ⟨r.1.guarded G, r.2.1, r.2.2⟩)
      lower _ [] attested deposited attEvents depEvents (by simp) rfl depositedRec
      (fun e member => bounded e (List.mem_append_left _ (List.mem_append_left _ member)))
  rw [depEq] at bounded
  obtain ⟨addedA, attEq, replayA, epochA, factsA⟩ :=
    guardedReplay_attestations (guard := G) (x := x) (high := high) (rounding := rounding)
      electra s.latestBlockHeader.slot _ lower _ slashedS attested slashEvents attEvents
      attestedRec (fun e member => bounded e
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))))
  rw [attEq] at bounded
  obtain ⟨addedS, slashEq, replayS, epochS, factsS⟩ :=
    GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
      (rounding := rounding) (guard := G) (wide := [])
      (all := signed.message.body.attesterSlashings.data.toList) (start := proposed)
      (fun _ _ item a b credit debit _ _ limitsOk actionOk _ =>
        ⟨(reservedReplay_attesterSlashing x high rounding electra delay item limitsOk
          actionOk).guarded G, (runFacts_attesterSlashing (x := x) actionOk).1,
          (runFacts_attesterSlashing (x := x) actionOk).2⟩)
      lower _ [] proposed slashedS propEvents slashEvents (by simp) rfl slashedRec
      (fun e member => bounded e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ member)))))
  rw [slashEq] at bounded
  obtain ⟨addedP, propEq, replayP, epochP, factsP⟩ :=
    GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
      (rounding := rounding) (guard := G) (wide := [])
      (all := signed.message.body.proposerSlashings.data.toList) (start := voted)
      (fun _ _ item a b credit debit _ _ limitsOk actionOk _ =>
        ⟨(reservedReplay_proposerSlashing x high rounding electra delay item limitsOk
          actionOk).guarded G, (runFacts_proposerSlashing (x := x) actionOk).1,
          (runFacts_proposerSlashing (x := x) actionOk).2⟩)
      lower _ [] voted proposed execEvents propEvents (by simp) rfl proposedRec
      (fun e member => bounded e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))))))
  rw [propEq, execEq] at bounded
  -- The single operations and the carried folds.
  have execBound := (bounded _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))))))).1
  have syncBound := (bounded _ (List.mem_append_right _ (List.mem_singleton_self _))).1
  have exitsList : signed.message.body.exits.toList.foldlM
      (processVoluntaryExit config checks) deposited = .ok exited := by
    simpa only [Array.foldlM_toList] using exitedOk
  have requestsList :
      (signed.message.body.executionRequests ⟨electra, early⟩).deposits.data.toList.foldlM
        (processDepositRequest · electra ·) changed = .ok requested := by
    simpa only [Array.foldlM_toList] using requestedOk
  have withdrawalsList :
      (signed.message.body.executionRequests ⟨electra, early⟩).withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · electra ·) requested = .ok withdrawn := by
    simpa only [Array.foldlM_toList] using withdrawnOk
  have requestFacts :=
      runFacts_of_frame (x := x)
      (BlockFrame.foldlM (fun _ _ _ one => frame_processDepositRequest one) requestsList)
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processDepositRequest one)
          requestsList)
  have syncFrame := frame_processSyncAggregate syncOk
  have composite :=
    ((operationReplay_header (x := x) (high := high) (rounding := rounding) electra
      headerOk).guarded G).append
    (((operationReplay_execution (x := x) (high := high) (rounding := rounding) electra
      executionOk execBound).guarded G).append
    (((operationReplay_randao (x := x) (high := high) (rounding := rounding) electra
      randaoOk).guarded G).append
    (((operationReplay_eth1 (x := x) (high := high) (rounding := rounding) electra
      eth1Ok).guarded G).append
    (replayP.append (replayS.append (replayA.append (replayD.append
    (((reservedReplay_voluntaryExits x high rounding electra _ exitsList).guarded G).append
    (((operationReplay_blsChanges x high rounding electra _ changedOk).guarded G).append
    (((operationReplay_depositRequests x high rounding electra _ requestsList).guarded G).append
    (((reservedReplay_withdrawalRequests x high rounding electra _
      withdrawalsList).guarded G).append
    (replayC.append ((operationReplay_sync (x := x) (high := high) (rounding := rounding)
      electra syncOk syncBound).guarded G)
      lower epochC factsC)
      lower (runFacts_withdrawalRequests (x := x) withdrawalsList).1
        (runFacts_withdrawalRequests (x := x) withdrawalsList).2)
      lower requestFacts.1 requestFacts.2)
      lower (runFacts_blsChanges (x := x) changedOk).1
        (runFacts_blsChanges (x := x) changedOk).2)
      lower (runFacts_voluntaryExits (x := x) exitsList).1
        (runFacts_voluntaryExits (x := x) exitsList).2)
      lower epochD factsD) lower epochA factsA) lower epochS factsS) lower epochP factsP)
      lower (runFacts_of_frame (x := x) (frame_processEth1Data eth1Ok)
        (registryLifecycle_processEth1Data eth1Ok)).1
        (runFacts_of_frame (x := x) (frame_processEth1Data eth1Ok)
          (registryLifecycle_processEth1Data eth1Ok)).2)
      lower (runFacts_of_frame (x := x) (frame_processRandao randaoOk)
        (registryLifecycle_processRandao randaoOk)).1
        (runFacts_of_frame (x := x) (frame_processRandao randaoOk)
          (registryLifecycle_processRandao randaoOk)).2)
      lower (runFacts_of_frame (x := x) (frame_processBlockExecution executionOk)
        (.of_data (congrArg (·.data) (processBlockExecution_validators executionOk)))).1
        (runFacts_of_frame (x := x) (frame_processBlockExecution executionOk)
          (.of_data (congrArg (·.data) (processBlockExecution_validators executionOk)))).2)
      lower (runFacts_of_frame (x := x) (frame_processBlockHeader headerOk)
        (registryLifecycle_processBlockHeader headerOk)).1
        (runFacts_of_frame (x := x) (frame_processBlockHeader headerOk)
          (registryLifecycle_processBlockHeader headerOk)).2
  have shape : events = [] ++ ([⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, 0, wDebit⟩] ++
      ([] ++ ([] ++ (addedP ++ (addedS ++ (addedA ++ (addedD ++ ([] ++ ([] ++ ([] ++ ([] ++
        (addedC ++ [⟨.sync, ⟨fork, consolidated⟩, ⟨fork, t⟩, syncCredit, syncDebit⟩]))))))))))))
      := by
    rw [syncEq, consEq, depEq, attEq, slashEq, propEq, execEq]
    simp only [List.nil_append, List.append_assoc]
  rw [shape]
  exact (composite.sites_mono (fun site member => by simpa using member)) queue owned
    eventPosition paymentPosition callPosition held reserve assignment erasure prior retired
    cover future matched exits life start finite slashed fresh

/-! ## The block fold from Gloas -/

/-- An operation's guarded replay, with the run facts that carry across it. -/
private abbrev Stage (guard : Ownership → Prop) (x : ForkedBeaconState preset) (high : Nat)
    (rounding : Nat → Nat) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) (added : List (BalanceEvent preset))
    (sites : List (ForkedBeaconState preset)) : Prop :=
  GuardedReplay (config := config) (checks := checks) guard x high rounding electra s t added
      sites ∧
    getCurrentEpoch t = getCurrentEpoch s ∧
    (BalancesMatch s → ExitsOrdered s → RegistryLifecycle x.state s →
      BalancesMatch t ∧ ExitsOrdered t ∧ RegistryLifecycle x.state t)

/-- Two stages in sequence form one stage. -/
private theorem Stage.append {guard : Ownership → Prop} {x : ForkedBeaconState preset}
    {high : Nat} {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {s m t : BeaconState preset fork} {first second : List (BalanceEvent preset)}
    {firstSites secondSites : List (ForkedBeaconState preset)}
    -- The first stage leads from `s` to `m`.
    (one : Stage (config := config) (checks := checks) guard x high rounding electra s m first
      firstSites)
    -- The second stage leads from `m` to `t`.
    (two : Stage (config := config) (checks := checks) guard x high rounding electra m t second
      secondSites)
    -- The guard holds of every ownership whose originals are below one that meets it.
    (lower : ∀ o o' : Ownership, guard o → (∀ i, o'.original i ≤ o.original i) → guard o') :
    -- One stage leads from `s` to `t`, with the events and the sites of both in turn.
    Stage (config := config) (checks := checks) guard x high rounding electra s t
      (first ++ second) (firstSites ++ secondSites) := by
  obtain ⟨replay₁, epoch₁, facts₁⟩ := one
  obtain ⟨replay₂, epoch₂, facts₂⟩ := two
  refine ⟨replay₁.append replay₂ lower epoch₁ facts₁, epoch₂.trans epoch₁, ?_⟩
  intro matched exits life
  obtain ⟨matched₁, exits₁, life₁⟩ := facts₁ matched exits life
  exact facts₂ matched₁ exits₁ life₁

/-- A stage stays valid with equal events and more sites. -/
private theorem Stage.recast {guard : Ownership → Prop} {x : ForkedBeaconState preset}
    {high : Nat} {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {added added' : List (BalanceEvent preset)}
    {sites wider : List (ForkedBeaconState preset)}
    -- A stage from `s` to `t` records `added` and reads at `sites`.
    (stage : Stage (config := config) (checks := checks) guard x high rounding electra s t added
      sites)
    -- The list `added'` is the same list of events.
    (same : added = added')
    -- Each site of `sites` is in `wider`.
    (included : ∀ site ∈ sites, site ∈ wider) :
    -- The stage records `added'` and reads at `wider`.
    Stage (config := config) (checks := checks) guard x high rounding electra s t added'
      wider := by
  subst same
  obtain ⟨replay, epoch, facts⟩ := stage
  exact ⟨replay.sites_mono included, epoch, facts⟩

/-- An operation that records nothing and forms a block frame is a stage. -/
private theorem Stage.silent {guard : Ownership → Prop} {x : ForkedBeaconState preset}
    {high : Nat} {rounding : Nat → Nat} {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    (replay : OperationReplay (config := config) (checks := checks) x high rounding electra s t
      [] [])
    (frame : BlockFrame s t) (life : RegistryLifecycle s t) :
    Stage (config := config) (checks := checks) guard x high rounding electra s t [] [] :=
  ⟨replay.guarded guard, runFacts_of_frame frame life⟩

/-- Two states with the same registry, balances, slot and consolidation queue and churn. -/
private abbrev SixKept {fork : Fork} (a b : BeaconState preset fork) : Prop :=
  b.validators = a.validators ∧ b.balances = a.balances ∧ b.slot = a.slot ∧
    b.pendingConsolidations = a.pendingConsolidations ∧
    b.earliestConsolidationEpoch = a.earliestConsolidationEpoch ∧
    b.consolidationBalanceToConsume = a.consolidationBalanceToConsume

private theorem SixKept.trans {fork : Fork} {a b c : BeaconState preset fork}
    (one : SixKept a b) (two : SixKept b c) : SixKept a c :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.1.trans one.2.2.2.2.1,
    two.2.2.2.2.2.trans one.2.2.2.2.2⟩

/-- A silent frame path that keeps the six fields is a stage that records nothing. -/
private theorem Stage.kept {guard : Ownership → Prop} {x : ForkedBeaconState preset}
    {high : Nat} {rounding : Nat → Nat} {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    (path : FramePath config checks ⟨fork, s⟩ ⟨fork, t⟩) (kept : SixKept s t)
    (frame : BlockFrame s t) :
    Stage (config := config) (checks := checks) guard x high rounding electra s t [] [] :=
  Stage.silent (operationReplay_carry path kept.1 kept.2.1 kept.2.2.1 kept.2.2.2.1
    kept.2.2.2.2.1 kept.2.2.2.2.2) frame (.of_data (congrArg (·.data) kept.1))

/-- From Gloas, the builder requests of a parent payload record nothing and keep the registry. -/
private theorem stage_builderRequests {guard : Ownership → Prop} {x : ForkedBeaconState preset}
    {high : Nat} {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {s m t : BeaconState preset fork}
    {deposits : List BuilderDepositRequest} {exits : List BuilderExitRequest}
    -- The builder deposit requests lead from `s` to `m`.
    (depositsOk : deposits.foldlM (processBuilderDepositRequest config checks · gloas ·) s =
      .ok m)
    -- The builder exit requests then lead from `m` to `t`.
    (exitsOk : exits.foldlM (processBuilderExitRequest config · gloas ·) m = .ok t) :
    -- The requests form a stage from `s` to `t` that records no event and reads no site.
    Stage (config := config) (checks := checks) guard x high rounding electra s t [] [] ∧
      -- The registry of validators stays.
      t.validators = s.validators := by
  have refl : ∀ a : BeaconState preset fork, SixKept a a := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Each request writes only the registry of builders.
  have kept : SixKept s t := SixKept.trans
    (foldlM_ok_rel SixKept refl SixKept.trans (fun _ _ _ one => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_eq one
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) depositsOk)
    (foldlM_ok_rel SixKept refl SixKept.trans (fun _ _ _ one => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders one
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) exitsOk)
  refine ⟨Stage.kept ((foldlM_framePath _ _ depositsOk fun _ _ _ _ eq =>
      .builderDeposit gloas eq).trans (foldlM_framePath _ _ exitsOk fun _ _ _ _ eq =>
      .builderExit gloas eq)) kept
    ((BlockFrame.foldlM (fun _ _ _ one => frame_processBuilderDepositRequest one)
      depositsOk).trans
      (BlockFrame.foldlM (fun _ _ _ one => frame_processBuilderExitRequest one) exitsOk)),
    kept.1⟩

/-- The voluntary exit requests of a parent payload record nothing.

Before PQ there are none. -/
private theorem stage_parentVoluntaryExits {guard : Ownership → Prop}
    {x : ForkedBeaconState preset} {high : Nat} {rounding : Nat → Nat} {fork : Fork}
    {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {requests : ExecutionRequests preset fork}
    (ok : processParentVoluntaryExits config s requests = .ok t) :
    Stage (config := config) (checks := checks) guard x high rounding electra s t [] [] ∧
      RegistryLifecycle s t := by
  have life := processParentVoluntaryExits_rel RegistryLifecycle RegistryLifecycle.refl
    (fun one two => one.trans two) registryLifecycle_processVoluntaryExitRequest ok
  refine ⟨?_, life⟩
  unfold processParentVoluntaryExits at ok
  split at ok
  · rename_i pq
    rw [← Array.foldlM_toList] at ok
    exact ⟨(reservedReplay_voluntaryExitRequests x high rounding electra pq _ ok).guarded guard,
      runFacts_of_frame
        (BlockFrame.foldlM (fun _ _ _ one => frame_processVoluntaryExitRequest one) ok) life⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact Stage.kept .nil ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (BlockFrame.refl _)

/-- A carried stage runs its action and keeps the events. -/
private theorem carryBalance_ok {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {s t : BeaconState preset fork} {prior events : List (BalanceEvent preset)}
    (ok : carryBalance action (s, prior) = .ok (t, events)) :
    action s = .ok t ∧ prior = events := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨_, acted, rfl, rfl⟩ := ok
  exact ⟨acted, rfl⟩

/-- From Gloas, the withdrawals of a block record no credit. -/
private theorem gloasWithdrawalLimits_credit {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {s : BeaconState preset fork} {credit debit : Nat}
    (ok : gloasWithdrawalLimits gloas s = .ok (credit, debit)) : credit = 0 := by
  unfold gloasWithdrawalLimits at ok
  split at ok
  · obtain ⟨_, _, same⟩ := bind_ok_iff.mp ok
    exact (Prod.mk.inj (Except.ok.inj same)).1.symm
  · exact (Prod.mk.inj (Except.ok.inj ok)).1.symm

/-- From Gloas, the replay of a block is one operation under the block's assignment bound. -/
private theorem blockReplay_gloas
    -- The window starts at `x`, with the epoch bound `high` and the rounding `rounding`.
    (x : ForkedBeaconState preset) (high : Nat)
    (rounding : Nat → Nat) {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The withdrawability delay is at least one epoch.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The activation balance is at most the maximum effective balance of Electra.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- A signed block runs on `s` with the execution engine `engine`.
    {s t : BeaconState preset fork} (engine : ExecutionEngine preset fork)
    -- No fork upgrade is due at the slot of `s`.
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
    -- The block, with its signature and state root checked, leads from `s` to `t`.
    (ok : applySignedBlock config checks engine s signed true = .ok t)
    {events : List (BalanceEvent preset)}
    -- The replay of the block step records the balance events `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- The block replays as one operation over these events and its consolidation sites.
    BlockOperationReplay (config := config) (checks := checks) x high rounding electra s t
      events (Step.block (checks := checks) engine signed due ok).consolidationSites := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) electra
  have whole := Step.balanceEvents_block_gloas (config := config) (checks := checks) gloas
    replayed
  -- The stages of the replay, in order.
  have replay := whole
  unfold gloasBlockBalanceReplay at replay
  obtain ⟨⟨parented, paidEvents⟩, paidOk, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨headed, headEvents⟩, headerRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨executed, execEvents⟩, executionRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨revealed, randaoEvents⟩, randaoRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨voted, votedEvents⟩, eth1Rec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨proposed, propEvents⟩, proposedRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨slashedS, slashEvents⟩, slashedRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨attested, attEvents⟩, attestedRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨exited, exitEvents⟩, exitRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨changed, changeEvents⟩, changeRec, replay⟩ := bind_ok_iff.mp replay
  obtain ⟨⟨attended, attendEvents⟩, payloadRec, tailRec⟩ := bind_ok_iff.mp replay
  obtain ⟨headerOk, rfl⟩ := carryBalance_ok headerRec
  obtain ⟨wCredit, wDebit, wLimits, executionOk, execEq⟩ := recordBalance_single executionRec
  obtain rfl := gloasWithdrawalLimits_credit wLimits
  obtain ⟨randaoOk, rfl⟩ := carryBalance_ok randaoRec
  obtain ⟨exitedOk, rfl⟩ := carryBalance_ok exitRec
  obtain ⟨changedOk, rfl⟩ := carryBalance_ok changeRec
  obtain ⟨payloadOk, rfl⟩ := carryBalance_ok payloadRec
  -- The payload attestations keep the state.
  obtain rfl : changed = attended :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => a = b) (fun _ => rfl)
      (fun one two => one.trans two) (fun _ _ _ one => (processPayloadAttestation_eq one).symm)
      (by simpa only [← Array.foldlM_toList] using payloadOk)
  -- The guard is the block's assignment bound; it holds of every ownership with lower originals.
  let G := BlockAssigned rounding s t
  have lower : ∀ o o' : Ownership, G o → (∀ i, o'.original i ≤ o.original i) → G o' :=
    fun _ _ held below => blockAssigned_lower held below
  -- Before PQ the sync aggregate ends the block; from PQ the state carries over.
  obtain ⟨tail, syncEq, syncLife, syncStage⟩ : ∃ tail : List (BalanceEvent preset),
      events = attEvents ++ tail ∧ RegistryLifecycle changed t ∧
      (EventsBounded events → Stage (config := config) (checks := checks) G x high rounding
        electra changed t tail []) := by
    split at tailRec
    · obtain ⟨syncCredit, syncDebit, _, syncOk, syncEq⟩ := recordBalance_single tailRec
      have syncLife : RegistryLifecycle changed t := by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq syncOk
        exact .of_data rfl
      refine ⟨_, syncEq, syncLife, fun bounded => ?_⟩
      have syncBound := (bounded ⟨.sync, ⟨fork, changed⟩, ⟨fork, t⟩, syncCredit, syncDebit⟩
        (by simp [syncEq])).1
      exact ⟨(operationReplay_sync electra syncOk syncBound).guarded G,
        runFacts_of_frame (x := x) (frame_processSyncAggregate syncOk) syncLife⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at tailRec
      obtain ⟨rfl, rfl⟩ := tailRec
      exact ⟨[], by simp, .refl _, fun _ =>
        Stage.kept .nil ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (BlockFrame.refl _)⟩
  -- The plain folds of the recorded operations.
  have proposedOk := recordFold_plain _ _ _ _ _ proposedRec
  have slashedOk := recordFold_plain _ _ _ _ _ slashedRec
  have attestedOk := recordFold_plain _ _ _ _ _ attestedRec
  have exitsList : signed.message.body.exits.toList.foldlM
      (processVoluntaryExit config checks) attested = .ok exited := by
    simpa only [Array.foldlM_toList] using exitedOk
  let wide := (Step.block (checks := checks) engine signed due ok).consolidationSites
  -- The vote runs only before Heze; from Heze the state carries over.
  have eth1Stage : execEvents = votedEvents ∧ RegistryLifecycle revealed voted ∧
      Stage (config := config) (checks := checks) G x high rounding electra revealed voted [] []
      := by
    split at eth1Rec
    · obtain ⟨eth1Ok, rfl⟩ := carryBalance_ok eth1Rec
      exact ⟨rfl, registryLifecycle_processEth1Data eth1Ok,
        Stage.silent (operationReplay_eth1 electra eth1Ok) (frame_processEth1Data eth1Ok)
          (registryLifecycle_processEth1Data eth1Ok)⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at eth1Rec
      obtain ⟨rfl, rfl⟩ := eth1Rec
      exact ⟨rfl, .refl _, Stage.kept .nil ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (.refl _)⟩
  obtain ⟨rfl, eth1Life, eth1Stage⟩ := eth1Stage
  have blsLife : RegistryLifecycle exited changed := by
    have folded := changedOk
    rw [processBlsToExecutionChanges, ← Array.foldlM_toList] at folded
    exact RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processBlsToExecutionChange
      one) folded
  -- The lifecycle from the payload of the parent to the block output.
  have tailLife : RegistryLifecycle parented t :=
    (registryLifecycle_processBlockHeader headerOk).trans <|
    (RegistryLifecycle.of_data
      (congrArg (·.data) (processBlockExecution_validators executionOk))).trans <|
    (registryLifecycle_processRandao randaoOk).trans <| eth1Life.trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processProposerSlashing one)
      proposedOk).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processAttesterSlashing one)
      slashedOk).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processAttestation one)
      attestedOk).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processVoluntaryExit one)
      exitsList).trans <| blsLife.trans syncLife
  intro queue owned eventPosition paymentPosition callPosition held reserve assignment erasure
    prior retired cover future matched exits life start finite slashed fresh
  have bounded : EventsBounded events :=
    gloasBlockBalanceReplay_bounded (config := config) (checks := checks) gloas engine
      signed.message matched whole
  have sizeX := life.size_le
  have syncStage := syncStage bounded
  -- The recorded folds of the operations, from the last one back.
  rw [syncEq] at bounded
  obtain ⟨addedA, attEq, replayA, epochA, factsA⟩ :=
    guardedReplay_attestations (guard := G) (x := x) (high := high) (rounding := rounding)
      electra s.latestBlockHeader.slot _ lower _ slashedS attested slashEvents attEvents
      attestedRec (fun e member => bounded e (by simp [member]))
  rw [attEq] at bounded
  obtain ⟨addedS, slashEq, replayS, epochS, factsS⟩ :=
    GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
      (rounding := rounding) (guard := G) (wide := [])
      (all := signed.message.body.attesterSlashings.data.toList) (start := proposed)
      (fun _ _ item a b credit debit _ _ limitsOk actionOk _ =>
        ⟨(reservedReplay_attesterSlashing x high rounding electra delay item limitsOk
          actionOk).guarded G, (runFacts_attesterSlashing (x := x) actionOk).1,
          (runFacts_attesterSlashing (x := x) actionOk).2⟩)
      lower _ [] proposed slashedS propEvents slashEvents (by simp) rfl slashedRec
      (fun e member => bounded e (by simp [member]))
  rw [slashEq] at bounded
  obtain ⟨addedP, propEq, replayP, epochP, factsP⟩ :=
    GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
      (rounding := rounding) (guard := G) (wide := [])
      (all := signed.message.body.proposerSlashings.data.toList) (start := voted)
      (fun _ _ item a b credit debit _ _ limitsOk actionOk _ =>
        ⟨(reservedReplay_proposerSlashing x high rounding electra delay item limitsOk
          actionOk).guarded G, (runFacts_proposerSlashing (x := x) actionOk).1,
          (runFacts_proposerSlashing (x := x) actionOk).2⟩)
      lower _ [] voted proposed execEvents propEvents (by simp) rfl proposedRec
      (fun e member => bounded e (by simp [member]))
  rw [propEq, execEq] at bounded
  -- The payload of the parent: nothing when it is empty, else its stages in order.
  have parentStage : Stage (config := config) (checks := checks) G x high rounding electra s
      parented paidEvents wide := by
    unfold parentBalanceReplay at paidOk
    obtain ⟨paid, paidRun, paidOk⟩ := bind_ok_iff.mp paidOk
    dsimp only at paidOk
    split at paidOk
    · rename_i empty
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at paidOk
      obtain ⟨rfl, rfl⟩ := paidOk
      obtain ⟨-, -, rfl⟩ | ⟨full, -⟩ := processParentExecutionPayload_ok paidRun
      · exact (Stage.kept .nil ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (.refl _)).recast rfl
          (fun _ member => by cases member)
      · exact absurd full empty
    rename_i full
    obtain ⟨empty, -, -⟩ | ⟨fullEq, settled, deposited, withdrawn, consolidated, builderDeposited,
      builderExited, validatorRegistrations, builderRegistrations, requested, bits, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, builderExitsOk, pqOk, exitsOk,
      bitsOk, rfl⟩ :=
      processParentExecutionPayload_ok paidRun
    · exact absurd empty full
    have inputs := payloadInputs_parentSteps settledOk depositsOk withdrawalsOk consolidationsOk
      buildersOk builderExitsOk exitsOk (bits := bits) (hash := 0)
    obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp paidOk
    obtain ⟨⟨recState, recEvents⟩, recordedOk, last⟩ := bind_ok_iff.mp rest
    simp only [carryBalance, settledOk, depositsOk, withdrawalsOk, bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] at carriedOk
    subst carriedOk
    have consPlain := recordFold_plain _ _ _ _ _ recordedOk
    rw [consolidationsOk, Except.ok.injEq] at consPlain
    subst consPlain
    simp only [carryBalance, buildersOk, builderExitsOk, pqOk, exitsOk, liftAccessor, bitsOk,
      Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at last
    obtain ⟨rfl, rfl⟩ := last
    -- The settlement keeps every field but the queues of builder payments and withdrawals.
    have settledSame := settleParentPayment_eq settledOk
    have kSix : SixKept s settled := by
      rw [settledSame]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨builderStage, builderSame⟩ := stage_builderRequests (guard := G) (x := x)
      (high := high) (rounding := rounding) (electra := electra) gloas buildersOk builderExitsOk
    -- The lifecycle and the kept effective balances from the block input to the requests.
    have kHead : RegistryLifecycle s withdrawn ∧ EffectiveKept s withdrawn :=
      keptTrans (keptSame kSix.1) <| keptTrans
        (keptFold (fun _ _ _ one => ⟨registryLifecycle_processDepositRequest one,
          effectiveKept_depositRequest one⟩) depositsOk)
        (keptFold (fun _ _ _ one => ⟨registryLifecycle_processWithdrawalRequest one,
          effectiveKept_withdrawalRequest one⟩) withdrawalsOk)
    -- The voluntary exit requests run only from PQ, and record nothing.
    obtain ⟨exitRequestStage, exitRequestLife⟩ := stage_parentVoluntaryExits (guard := G) (x := x)
      (high := high) (rounding := rounding) (electra := electra) exitsOk
    -- The lifecycle from the end of the consolidation requests to the block output.
    have parentTail : RegistryLifecycle consolidated t :=
      (RegistryLifecycle.of_data (congrArg (·.data) builderSame)).trans <|
        (RegistryLifecycle.of_data rfl).trans <| exitRequestLife.trans <|
        (show RegistryLifecycle requested { requested with
          executionPayloadAvailability := fun _ => ⟨bits⟩
          latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } from
          .of_data rfl).trans tailLife
    -- The consolidation requests, each under the block's bound, at the block's sites.
    obtain ⟨addedC, consEq, replayC, epochC, factsC⟩ :=
      GuardedReplay.recordFold (config := config) (checks := checks) (x := x) (high := high)
        (rounding := rounding) (guard := G) (wide := wide) (electra := electra)
        (all := (signed.message.body.parentExecutionRequests gloas).consolidations.data.toList)
        (start := withdrawn)
        (fun done rest item a b credit debit split reached limitsOk actionOk _ => by
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at limitsOk
          obtain ⟨rfl, rfl⟩ := limitsOk
          have kept := keptTrans kHead (keptFold (fun _ _ _ one =>
            ⟨registryLifecycle_processConsolidationRequest one,
              effectiveKept_consolidationRequest one⟩) reached)
          have restOk : rest.foldlM (fun u i => processConsolidationRequest config u electra i)
              b = .ok consolidated := by
            have all := consolidationsOk
            rw [split] at all
            simp only [List.foldlM_append, List.foldlM_cons, bind_ok_iff] at all
            obtain ⟨a', reachedA, b', steppedB, restB⟩ := all
            obtain rfl := Except.ok.inj (reachedA.symm.trans reached)
            obtain rfl := Except.ok.inj (steppedB.symm.trans actionOk)
            exact restB
          have lifeBT := (RegistryLifecycle.foldlM (fun _ _ _ one =>
            registryLifecycle_processConsolidationRequest one) restOk).trans parentTail
          refine ⟨guardedReplay_consolidationRequest (config := config) (checks := checks)
            (x := x) (high := high) electra delay compounding actionOk kept.1 kept.2 lifeBT
            sizeX ?_, (runFacts_consolidationRequest (x := x) actionOk).1,
            (runFacts_consolidationRequest (x := x) actionOk).2⟩
          intro grows
          -- From Gloas the sites are those of the parent payload, which is full.
          exact Step.consolidationSites_of_parent_request gloas fullEq settledOk depositsOk
            withdrawalsOk consolidationsOk split reached actionOk grows)
        lower _ [] withdrawn consolidated [] recEvents (by simp) rfl recordedOk
        (fun e member => bounded e (by simp [member]))
    have settleStage : Stage (config := config) (checks := checks) G x high rounding electra s
        settled [] [] :=
      Stage.kept (.cons (.settle gloas settledOk) .nil) kSix (frame_settleParentPayment settledOk)
    have depositStage : Stage (config := config) (checks := checks) G x high rounding electra
        settled deposited [] [] :=
      Stage.silent (operationReplay_depositRequests x high rounding electra _ depositsOk)
        (BlockFrame.foldlM (fun _ _ _ one => frame_processDepositRequest one) depositsOk)
        (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processDepositRequest one)
          depositsOk)
    have withdrawalStage : Stage (config := config) (checks := checks) G x high rounding electra
        deposited withdrawn [] [] :=
      ⟨(reservedReplay_withdrawalRequests x high rounding electra _ withdrawalsOk).guarded G,
        runFacts_withdrawalRequests (x := x) withdrawalsOk⟩
    have consolidationStage : Stage (config := config) (checks := checks) G x high rounding
        electra withdrawn consolidated addedC wide := ⟨replayC, epochC, factsC⟩
    -- The PQ registrations write only their own lists.
    have registrationStage : Stage (config := config) (checks := checks) G x high rounding electra
        builderExited { builderExited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } [] [] :=
      Stage.kept (.cons (.pqRegistrations pqOk) .nil) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        (BlockFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun _ =>
          processParentPqRegistrations_distinct pqOk))
    have recordStage : Stage (config := config) (checks := checks) G x high rounding electra
        requested { requested with
          executionPayloadAvailability := fun _ => ⟨bits⟩
          latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } [] [] :=
      -- The payment and the requests of the parent keep its bid, whose hash is recorded.
      --
      -- They also keep the header, whose slot is the one marked available.
      have bid :
          requested.latestExecutionPayloadBid gloas = s.latestExecutionPayloadBid gloas :=
        congrFun inputs.latestExecutionPayloadBid gloas
      have header : requested.latestBlockHeader = s.latestBlockHeader :=
        inputs.latestBlockHeader
      bid ▸ Stage.kept (.cons (.payloadRecord gloas (header ▸ bitsOk)) .nil)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (BlockFrame.of_validators ⟨rfl, rfl⟩)
    exact (settleStage.append (depositStage.append (withdrawalStage.append
      (consolidationStage.append (builderStage.append (registrationStage.append
        (exitRequestStage.append recordStage lower) lower) lower) lower) lower) lower)
      lower).recast (by rw [consEq]; simp) (fun site member => by simpa using member)
  -- The single operations and the carried folds.
  have execBound := (bounded ⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, 0, wDebit⟩
    (by simp)).1
  have headerStage : Stage (config := config) (checks := checks) G x high rounding electra
      parented headed [] [] :=
    Stage.silent (operationReplay_header electra headerOk) (frame_processBlockHeader headerOk)
      (registryLifecycle_processBlockHeader headerOk)
  have executionStage : Stage (config := config) (checks := checks) G x high rounding electra
      headed executed [⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, 0, wDebit⟩] [] :=
    ⟨(operationReplay_execution electra executionOk execBound).guarded G,
      runFacts_of_frame (x := x) (frame_processBlockExecution executionOk)
        (.of_data (congrArg (·.data) (processBlockExecution_validators executionOk)))⟩
  have randaoStage : Stage (config := config) (checks := checks) G x high rounding electra
      executed revealed [] [] :=
    Stage.silent (operationReplay_randao electra randaoOk) (frame_processRandao randaoOk)
      (registryLifecycle_processRandao randaoOk)
  have exitStage : Stage (config := config) (checks := checks) G x high rounding electra
      attested exited [] [] :=
    ⟨(reservedReplay_voluntaryExits x high rounding electra _ exitsList).guarded G,
      runFacts_voluntaryExits (x := x) exitsList⟩
  have blsStage : Stage (config := config) (checks := checks) G x high rounding electra
      exited changed [] [] :=
    ⟨(operationReplay_blsChanges x high rounding electra _ changedOk).guarded G,
      runFacts_blsChanges (x := x) changedOk⟩
  have composite := parentStage.append (headerStage.append (executionStage.append
    (randaoStage.append (eth1Stage.append (Stage.append ⟨replayP, epochP, factsP⟩
      (Stage.append ⟨replayS, epochS, factsS⟩ (Stage.append ⟨replayA, epochA, factsA⟩
        (exitStage.append (blsStage.append syncStage lower) lower) lower) lower) lower) lower)
      lower) lower) lower) lower
  have shape : paidEvents ++ ([] ++ ([⟨.withdrawals, ⟨fork, headed⟩, ⟨fork, executed⟩, 0,
      wDebit⟩] ++ ([] ++ ([] ++ (addedP ++ (addedS ++ (addedA ++ ([] ++ ([] ++
        tail))))))))) = events := by
    rw [syncEq, attEq, slashEq, propEq, execEq]
    simp only [List.nil_append, List.append_assoc]
  exact (composite.recast shape (fun site member => by simpa using member)).1 queue owned
    eventPosition paymentPosition callPosition held reserve assignment erasure prior retired
    cover future matched exits life start finite slashed fresh

/-- The replay of a block is one operation under the block's assignment bound. -/
theorem blockReplay_proved :
    BlockReplay (preset := preset) (config := config) (checks := checks) := by
  intro x high rounding fork electra delay compounding s t engine signed due ok events replayed
  by_cases early : fork < .glamsterdam
  · exact blockReplay_early x high rounding electra early delay compounding engine signed due ok
      replayed
  · exact blockReplay_gloas x high rounding electra (Nat.le_of_not_lt early) delay compounding
      engine signed due ok replayed

end

/-- The pending deposits of an epoch read at most the exit flow of that epoch. -/
private theorem deposit_churn_le_exits {gloas : Bool} {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x a) (high : Nat)
    -- The branch from `x` to `a` is supported with the Gloas flag `gloas` and the bound `high`.
    (supported : SupportedWith gloas shared pre high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork) (cached reset : BeaconState preset a.fork) (churn : Gwei)
    -- The state `cached` has the validators of the epoch's input `a`.
    (validators : cached.validators = a.state.validators)
    -- It has the slot of `a`.
    (slot : cached.slot = a.state.slot)
    -- The six stages before the deposits lead from `cached` to `reset`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] cached reset)
    -- The deposits read the churn `churn` at `reset`, after those six stages.
    (churnOk : depositChurnLimitAtFork config reset = .ok churn) :
    -- The churn is at most the exit flow with the flag `gloas` at the epoch of `a`.
    --
    -- From Electra the flow of an epoch is the exit churn envelope of the ceiling.
    churn.toNat ≤ exitFlowAtWith (config := config) gloas x high
      ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat) := by
  obtain ⟨genesis, _, _, aligned, flag, _, guard, _, pq⟩ := id supported
  have unit := ceiling_unit_of_guardWith shared genesis pq.sharedKeys aligned electra guard
  have ceiling := (ceilingFloor_electraWith shared pre high gloas supported twoSlots electra).1
  -- The deposits read at most the exit churn envelope of the total at `a`.
  --
  -- The stages keep activity and effective balances, so the churn reads the total at `a`.
  obtain ⟨total, readA, rate⟩ :=
    depositChurn_le_exitChurnFor_of_stages flag cached reset validators slot trace churnOk
  -- The ceiling bounds that total.
  have bounded := total_le_of_read (u := a) readA
    (unit.trans (ceilingAtWith_mono electra gloas high (Nat.zero_le _))) ceiling
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have flow : exitFlowAtWith (config := config) gloas x high
      ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat) =
      exitChurnFor preset config gloas (stakeCeilingAtWith config gloas x high (ix x a)) := by
    simp [exitFlowAtWith, exitFlowWith, preElectraEpochs, notBefore]
  rw [flow]
  exact rate.trans (exitChurnFor_mono gloas bounded)

/-- From Electra, the deposit credits of a branch and its final carry fit the window's exit flow. -/
theorem depositExits_provedWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- A run leads from `g` to the branch start `x`, and the branch `tail` from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    -- The branch is supported with the Gloas flag `gloas`, up to the epoch bound `high`.
    (supported : SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The branch starts at Electra or later.
    (electra : .pectra ≤ x.fork) (events : List (BalanceEvent preset))
    -- The replay of the branch records the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The deposit credits of the events plus the deposit carry at `y` are bounded.
    (events.map funding_deposit_credit).sum + fundingCarry y ≤
      -- The bound is the carry at `x` plus the exit flow of each window epoch under `gloas`.
      fundingCarry x +
          ((List.range (driftHorizon x high + 1)).map
            (exitFlowAtWith (config := config) gloas x high)).sum := by
  obtain ⟨genesis, parameters, caps, aligned, flag, endEpoch, guard, small, pq⟩ :=
    id supported
  have delayTwo : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := guard.2.2.2.2.2.2.2.2.2.1
  have bound := funding_deposit_run_rate shared tail genesis (fun _ => show 0 < _ by omega) high
    endEpoch events replayed
    (fun e => exitFlowAtWith (config := config) gloas x high (e - (getCurrentEpoch x.state).toNat))
    (fun pre step member aFork aEpoch cached reset churn validators slot trace churnOk => by
      -- The step and the rest of the branch lead from the epoch's input to the end.
      obtain ⟨_, post, _⟩ := tail.contains_split step member
      have reach := ((Run.nil.snoc step).append post).chainSteps
      exact deposit_churn_le_exits shared pre high
        ⟨genesis, parameters, caps, aligned, fun off => Nat.lt_of_le_of_lt aFork (flag off),
          aEpoch, guard, fun later => (registryGrows_of_chainSteps reach).trans
            (small (Nat.le_trans later aFork)),
          pq.before pre ((Run.nil.snoc step).append post)⟩
        twoSlots electra cached reset churn validators slot trace churnOk)
  simp only [Nat.add_sub_cancel_left] at bound
  have count : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high + 1 := by
    unfold driftHorizon
    omega
  have widen := Finset.sum_le_sum_of_subset
    (f := exitFlowAtWith (config := config) gloas x high) (Finset.range_mono count)
  have list : ∑ k ∈ Finset.range (driftHorizon x high + 1),
        exitFlowAtWith (config := config) gloas x high k =
      ((List.range (driftHorizon x high + 1)).map
        (exitFlowAtWith (config := config) gloas x high)).sum := by
    simp [Finset.sum, Finset.range_val, Multiset.range]
  omega

/-- The headline with its deposit premise discharged.

It waits only on the operation replay of each block step. -/
theorem headline_of_block_deposits
    (block : BlockReplay (preset := preset) (config := config) (checks := checks)) :
    AccountableDriftBound (preset := preset) (config := config) (checks := checks) ∧
      AccountableWindowBound (preset := preset) (config := config) (checks := checks) :=
  headline_of_block block fun _ _ _ shared tail high supported twoSlots electra events replayed =>
    depositExits_provedWith shared tail high supported.toWith twoSlots electra events replayed

/-- The drift of every supported branch is at most the a priori drift of its window.

The branch is supported with the Gloas flag `gloas`, and the drift is that of the flag. -/
theorem stateProducer_provedWith (gloas : Bool) (g x y : ForkedBeaconState preset) :
    StateProducerWith (config := config) (checks := checks) (g := g) (x := x) (y := y) gloas :=
  stateProducer_of_blockWith blockReplay_proved (fun _ _ _ => depositExits_provedWith) g x y

/-- The drift of every supported branch is at most the a priori drift of its window. -/
theorem stateProducer_proved (g x y : ForkedBeaconState preset) :
    StateProducer (config := config) (checks := checks) (g := g) (x := x) (y := y) :=
  (stateProducer_provedWith false g x y).toStateProducer

/-- On a supported branch, the gain outside the initial previous-only keys fits the gain budget.

The branch is supported with the Gloas flag `gloas`, and the budget is that of the flag. -/
theorem gainWithoutPreviousOnly_le_gainBudgetWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    (supported : SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    gainWithoutPreviousOnly x y ≤ gainBudgetWith (config := config) gloas x high :=
  gainWithoutPreviousOnly_le_gainBudgetWith_of_block blockReplay_proved
    (fun _ _ _ => depositExits_provedWith) shared tail high supported twoSlots

/-- On a supported branch, the gain outside the initial previous-only keys fits the gain budget. -/
theorem gainWithoutPreviousOnly_le_gainBudget {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    (supported : Supported shared tail high) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    gainWithoutPreviousOnly x y ≤ gainBudget (config := config) x high :=
  gainWithoutPreviousOnly_le_gainBudgetWith shared tail high supported.toWith twoSlots

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
