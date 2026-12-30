module

public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# Proofs: consolidation history across a beacon-chain run

Under EIP-7251, an accepted consolidation request sets the source exit epoch and queues the pair.

From an empty queue with positive withdrawability delay, every observed source keeps an exit.

Across all queues of a run, each source has at most one target and no path forms a cycle.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus.DirectSafety

section ConsolidationHistory

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
variable {f g : Fork} {s t u : BeaconState preset f}

/-- A validator has an assigned exit epoch in the registry. -/
private def ConsolidationAssigned (a : BeaconState preset f) (i : ValidatorIndex) : Prop :=
  ∃ v, a.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH

private theorem ConsolidationAssigned.carry {b : BeaconState preset g} {i : ValidatorIndex}
    (old : ConsolidationAssigned s i) (life : RegistryLifecycle s b) :
    ConsolidationAssigned b i := by
  obtain ⟨v, read, set⟩ := old
  obtain ⟨w, found, vl⟩ := life.validators _ v read
  exact ⟨w, found, by rw [vl.exitEpoch set]; exact set⟩

private theorem ConsolidationAssigned.ne {i j : ValidatorIndex} {v : Validator}
    (old : ConsolidationAssigned s i)
    (read : s.validators.data[j.toNat]? = some v) (free : v.exitEpoch = FAR_FUTURE_EPOCH) :
    i ≠ j := by
  rintro rfl
  obtain ⟨w, found, set⟩ := old
  obtain rfl : w = v := Option.some.inj (found.symm.trans read)
  exact set free

/-- Every observed source has an exit and a unique edge, and every edge increases a rank. -/
private def ConsolidationHistorySound (a : BeaconState preset f)
    (es : List PendingConsolidation) : Prop :=
  ∃ (edge : ValidatorIndex → PendingConsolidation) (rank : ValidatorIndex → Nat),
    ∀ c ∈ es, ConsolidationAssigned a c.sourceIndex ∧ edge c.sourceIndex = c ∧
      rank c.sourceIndex < rank c.targetIndex

private theorem ConsolidationHistorySound.carry {b : BeaconState preset g}
    {es ds : List PendingConsolidation}
    (old : ConsolidationHistorySound s es) (life : RegistryLifecycle s b) (sub : ds ⊆ es) :
    ConsolidationHistorySound b ds := by
  obtain ⟨edge, rank, good⟩ := old
  refine ⟨edge, rank, fun c mem => ?_⟩
  obtain ⟨set, rest⟩ := good c (sub mem)
  exact ⟨set.carry life, rest⟩

/-- Only the target needs a larger rank because no old edge leaves either endpoint. -/
private theorem ConsolidationHistorySound.push {es : List PendingConsolidation}
    {i j : ValidatorIndex}
    (old : ConsolidationHistorySound s es) (life : RegistryLifecycle s t)
    (set : ConsolidationAssigned t i)
    (fresh : ∀ k, ConsolidationAssigned s k → k ≠ i ∧ k ≠ j) (apart : i ≠ j) :
    ConsolidationHistorySound t (es ++ [{ sourceIndex := i, targetIndex := j }]) := by
  obtain ⟨edge, rank, good⟩ := old
  refine ⟨fun k => if k = i then { sourceIndex := i, targetIndex := j } else edge k,
    fun k => if k = j then rank k + rank i + 1 else rank k, fun c mem => ?_⟩
  rcases List.mem_append.mp mem with before | last
  · obtain ⟨exit, same, lt⟩ := good c before
    obtain ⟨left, right⟩ := fresh _ exit
    refine ⟨exit.carry life, ?_, ?_⟩
    · simp only [left, ↓reduceIte, same]
    · simp only [right, ↓reduceIte]
      split <;> omega
  · rw [List.mem_singleton.mp last]
    refine ⟨set, by simp, ?_⟩
    simp only [apart, ↓reduceIte]
    omega

/-- A state transition preserves soundness of earlier observations combined with the live queue. -/
private def ConsolidationHistoryKeeps (a : BeaconState preset f)
    (b : BeaconState preset g) : Prop :=
  ∀ es, ConsolidationHistorySound a (es ++ fundingSources a) →
    ConsolidationHistorySound b (es ++ fundingSources b)

namespace ConsolidationHistoryKeeps

private theorem refl (a : BeaconState preset f) : ConsolidationHistoryKeeps a a := fun _ => id

private theorem trans (one : ConsolidationHistoryKeeps s t) (two : ConsolidationHistoryKeeps t u) :
    ConsolidationHistoryKeeps s u :=
  fun es h => two es (one es h)

private theorem frame (queue : SamePendingQueue s t) (life : RegistryLifecycle s t) :
    ConsolidationHistoryKeeps s t := by
  intro es h
  apply h.carry life
  unfold SamePendingQueue at queue
  unfold fundingSources
  rw [queue]

private theorem fold {α : Type} {op : BeaconState preset f → α → Except TransitionError _}
    {xs : List α} (each : ∀ a x b, op a x = .ok b → ConsolidationHistoryKeeps a b)
    (ok : xs.foldlM op s = .ok t) : ConsolidationHistoryKeeps s t :=
  foldlM_ok_rel ConsolidationHistoryKeeps refl trans each ok

private theorem request (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {electra : .pectra ≤ f} {req : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra req = .ok t) :
    ConsolidationHistoryKeeps s t := by
  have life := registryLifecycle_processConsolidationRequest ok
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨i, source, j, target, accepted, queued⟩
  · exact refl _
  · exact frame (.compounding switched) life
  · -- At a shared index the two key searches would have read the same public key.
    have apart : i ≠ j := by
      rintro rfl
      obtain ⟨a, left, ha⟩ := Option.map_eq_some_iff.mp accepted.sourceFirst
      obtain ⟨b, right, hb⟩ := Option.map_eq_some_iff.mp accepted.targetFirst
      obtain rfl : a = b := Fin.ext (ha.trans hb.symm)
      unfold findValidatorByPubkey at left right
      have key := beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp left).1
      have other := beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp right).1
      exact accepted.different (key.symm.trans other)
    obtain ⟨_, _, _, _, _, set, _, _, write, same, queue⟩ := queueConsolidation_queued delay queued
    have exit : ConsolidationAssigned t i := by
      unfold ConsolidationAssigned
      rw [same]
      exact ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self write), set⟩
    intro es h
    have grew : fundingSources t = fundingSources s ++ [{ sourceIndex := i, targetIndex := j }] :=
      by simpa only [fundingSources_of_electra electra] using queue
    rw [grew, ← List.append_assoc]
    refine h.push life exit (fun _ old => ?_) apart
    exact ⟨old.ne accepted.sourceAt accepted.sourceStays,
      old.ne accepted.targetAt accepted.targetStays⟩

variable (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)

include delay in
/-- The block and the parent payload run these three request lists in the same order. -/
private theorem requests {electra : .pectra ≤ f} {a b : BeaconState preset f}
    {ds : List DepositRequest} {ws : List WithdrawalRequest} {cs : List ConsolidationRequest}
    (dep : ds.foldlM (processDepositRequest · electra ·) s = .ok a)
    (withdraw : ws.foldlM (processWithdrawalRequest config · electra ·) a = .ok b)
    (con : cs.foldlM (processConsolidationRequest config · electra ·) b = .ok t) :
    ConsolidationHistoryKeeps s t := by
  have first := fold (fun _ _ _ ok => frame (.depositRequest ok)
    (registryLifecycle_processDepositRequest ok)) dep
  have second := fold (fun _ _ _ ok => frame (.withdrawalRequest ok)
    (registryLifecycle_processWithdrawalRequest ok)) withdraw
  exact first.trans (second.trans (fold (fun _ _ _ ok => request delay ok) con))

include delay in
private theorem parent {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    ConsolidationHistoryKeeps s t := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, settled, _, _, _, _, _, _, paid, dep, withdraw, con, builders, exits, _, rfl⟩
  · exact refl _
  · have start : ConsolidationHistoryKeeps s settled := by
      rw [settleParentPayment_eq paid]
      exact fun _ h => h
    have added := fold (fun _ _ _ done => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders done
      exact fun _ h => h) builders
    have left := fold (fun _ _ _ done => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders done
      exact fun _ h => h) exits
    -- The availability and bid writes affect neither the queue nor the registry.
    exact (start.trans (requests delay dep withdraw con)).trans (added.trans left)

include delay in
private theorem operations (electra : .pectra ≤ f) {body : BeaconBlockBody preset f}
    {slot : Slot} (ok : processOperations config checks s body slot = .ok t) :
    ConsolidationHistoryKeeps s t := by
  obtain ⟨_, first, last⟩ := processOperations_parts_of
    ConsolidationHistoryKeeps ConsolidationHistoryKeeps refl trans
    (fun h => frame (.proposer h) (registryLifecycle_processProposerSlashing h))
    (fun h => frame (.attester h) (registryLifecycle_processAttesterSlashing h))
    (fun h => frame (.attestation electra h) (registryLifecycle_processAttestation h))
    refl trans
    (fun h => frame (.deposit electra h) (registryLifecycle_processDeposit h))
    (fun h => frame (.voluntary h) (registryLifecycle_processVoluntaryExit h))
    (fun h => frame (.bls h) (registryLifecycle_processBlsToExecutionChange h))
    (fun h => by
      simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at h
      obtain ⟨_, dep, _, withdraw, con⟩ := h
      exact requests delay dep withdraw con) ok
  exact first.trans last

include delay in
private theorem block {engine : ExecutionEngine preset f} {b : BeaconBlock preset f}
    (ok : processBlock config checks engine s b = .ok t) :
    ConsolidationHistoryKeeps s t := by
  by_cases electra : .pectra ≤ f
  · obtain ⟨run, rfl⟩ := processBlock_ok ok
    have start : ConsolidationHistoryKeeps s run.input.result := OperationsInput.step_of
      ConsolidationHistoryKeeps refl trans
      (fun _ h => parent delay h)
      (fun h => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq h; exact fun _ p => p)
      (fun _ h => frame (.blockExecution h)
        (.of_data (congrArg (·.data) (processBlockExecution_validators h))))
      (fun h => by obtain ⟨_, rfl⟩ := processRandao_eq h; exact fun _ p => p)
      (fun h => by
        obtain ⟨_, _, eq⟩ := processEth1Data_eq h
        rw [← eq]
        exact fun _ p => p) (.of_run run.input)
    refine (start.trans (operations delay electra run.operatedOk)).trans ?_
    exact run.syncedStep_of ConsolidationHistoryKeeps refl fun _ h => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq h
      exact fun _ p => p
  · intro es h
    exact h.carry (registryLifecycle_processBlock ok) (by simp [fundingSources, electra])

/-- An epoch can consume a prefix, and fork upgrades preserve the remaining entries. -/
private theorem slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) :
    fundingSources y.state ⊆ fundingSources x.state := by
  obtain ⟨_, advanced, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_fundingSources upgraded]
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  obtain ⟨_, cache⟩ := processSlot_ok run.cachedOk
  have same : fundingSources run.cached = fundingSources x.state := by rw [cache]; rfl
  change fundingSources run.epoched ⊆ fundingSources x.state
  rw [← same]
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, eq⟩
  · obtain ⟨_, _, first, pass, last⟩ := processEpoch_cut .pendingConsolidations epoch
    rw [last.fundingSources_eq (by decide), ← first.fundingSources_eq (by decide)]
    rw [EpochStage.action_cases] at pass
    simp only [EpochStage.Edge] at pass
    split at pass
    · rw [processPendingConsolidations_fundingSources pass]
      exact List.drop_subset _ _
    · rw [pass]
  · rw [eq]

include delay in
private theorem step {x y : ForkedBeaconState preset} (move : Step config checks x y) :
    ConsolidationHistoryKeeps x.state y.state := by
  have life := RegistryLifecycle.chainStep move.chainStep
  cases move with
  | slot ok =>
    intro es h
    exact h.carry life (List.append_subset.mpr ⟨List.subset_append_left _ _,
      fun _ mem => List.mem_append_right _ (slot ok mem)⟩)
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact block delay run.processedOk

end ConsolidationHistoryKeeps

variable {first last : ForkedBeaconState preset}

open ConsolidationHistoryKeeps (step) in
private theorem consolidationHistory_sound (run : Run config checks first last)
    (empty : fundingSources first.state = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ConsolidationHistorySound last.state (run.states.flatMap fun x => fundingSources x.state) := by
  induction run with
  | nil =>
    refine ⟨fun i => { sourceIndex := i, targetIndex := i }, fun _ => 0, ?_⟩
    simp [Run.states, empty]
  | @snoc middle last pre move ih =>
    simp only [Run.states, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    apply step delay move _
    -- The queue before the step is already in the history of the prefix.
    have seen : middle ∈ pre.states := by cases pre <;> simp [Run.states]
    apply ih.carry (RegistryLifecycle.refl _)
    exact List.append_subset.mpr ⟨fun _ h => h, fun _ h => List.mem_flatMap.mpr ⟨_, seen, h⟩⟩

/-- Every consolidation source observed along a run keeps an assigned exit in the final state. -/
theorem Run.consolidationHistory_source_exited
    -- The beacon-chain run across all fork upgrades.
    (run : Run config checks first last)
    -- The initial consolidation queue is empty, as at genesis.
    (empty : fundingSources first.state = [])
    -- Positive withdrawability delay keeps computed exit epochs below the unassigned sentinel.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An entry observed in the pending consolidation queue of some state along the run.
    {c : PendingConsolidation} (mem : c ∈ run.states.flatMap fun x => fundingSources x.state) :
    -- The final registry records an assigned exit epoch for the source validator.
    ∃ v, last.state.validators.data[c.sourceIndex.toNat]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨_, _, good⟩ := consolidationHistory_sound run empty delay
  exact (good c mem).1

/-- Across all pending consolidation queues observed along a run, each source has one target. -/
theorem Run.consolidationHistory_target_unique
    -- The beacon-chain run across all fork upgrades.
    (run : Run config checks first last)
    -- The initial consolidation queue is empty, as at genesis.
    (empty : fundingSources first.state = [])
    -- Positive withdrawability delay keeps computed exit epochs below the unassigned sentinel.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {c d : PendingConsolidation}
    -- The first entry was observed in a pending consolidation queue along the run.
    (memC : c ∈ run.states.flatMap fun x => fundingSources x.state)
    -- The second entry was observed in a pending consolidation queue along the run.
    (memD : d ∈ run.states.flatMap fun x => fundingSources x.state)
    -- Both entries share the same source validator index.
    (sameSource : d.sourceIndex = c.sourceIndex) :
    -- The two observed consolidation entries are identical.
    d = c := by
  obtain ⟨edge, _, good⟩ := consolidationHistory_sound run empty delay
  exact (good d memD).2.1.symm.trans ((congrArg edge sameSource).trans (good c memC).2.1)

/-- Across all pending consolidation queues observed along a run, no path leads back to a source. -/
theorem Run.consolidationHistory_acyclic
    -- The beacon-chain run across all fork upgrades.
    (run : Run config checks first last)
    -- The initial consolidation queue is empty, as at genesis.
    (empty : fundingSources first.state = [])
    -- Positive withdrawability delay keeps computed exit epochs below the unassigned sentinel.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An entry observed in the pending consolidation queue of some state along the run.
    {c : PendingConsolidation} (mem : c ∈ run.states.flatMap fun x => fundingSources x.state) :
    -- No path of observed consolidations (including length zero) leads from target back to source.
    ¬ Relation.ReflTransGen
        (fun i j => { sourceIndex := i, targetIndex := j } ∈
          run.states.flatMap fun x => fundingSources x.state)
        c.targetIndex c.sourceIndex := by
  obtain ⟨_, rank, good⟩ := consolidationHistory_sound run empty delay
  have mono {i j : ValidatorIndex}
      (path : Relation.ReflTransGen
        (fun a b => { sourceIndex := a, targetIndex := b } ∈
          run.states.flatMap fun x => fundingSources x.state) i j) :
      rank i ≤ rank j := by
    induction path with
    | refl => exact Nat.le_refl _
    | tail _ link ih => exact Nat.le_trans ih (Nat.le_of_lt (good _ link).2.2)
  exact fun path => Nat.not_le_of_lt (good c mem).2.2 (mono path)

end ConsolidationHistory

end EthLib.Consensus
