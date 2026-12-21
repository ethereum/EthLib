module

public import EthLib.Consensus.Proofs.Transition.MixesKept
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: exact RANDAO mix fold along every run and fork

Along every run, the RANDAO mix of each held epoch is the XOR fold of the block reveals up to it.

Empty slots, epochs and fork upgrades preserve earlier mixes, and later blocks keep earlier mixes.

So the seed of an epoch depends only on the starting mix and the blocks up to its lookahead epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The epoch and hashed reveal of a block step, or empty for a slot step. -/
def Step.randaoReveals {x y : ForkedBeaconState preset} :
    Step config checks x y → List (Epoch × Bytes32)
  | .slot _ => []
  | .block (before := before) (signed := signed) .. =>
    [(getCurrentEpoch before,
      Cryptography.Hash.Sha256.hash32 (bytesOfVector signed.message.body.randaoReveal))]

/-- Fold the hashed RANDAO reveals up to an epoch into a starting mix. -/
def foldRandaoMix (reveals : List (Epoch × Bytes32)) (epoch : Epoch) (initial : Bytes32) :
    Bytes32 :=
  (reveals.filter (·.1 ≤ epoch)).foldl (fun mix reveal => Vector.zipWith (· ^^^ ·) mix reveal.2)
    initial

private def RandaoKept {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  t.randaoMixes = s.randaoMixes ∧ t.slot = s.slot

namespace RandaoKept

private theorem refl (s : BeaconState preset fork) : RandaoKept s s := ⟨rfl, rfl⟩

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : RandaoKept s t) (two : RandaoKept t u) : RandaoKept s u :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

variable {s t : BeaconState preset fork}

private theorem setValidator {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : RandaoKept s t := by
  rw [setValidator_eq_setValidatorAt] at ok
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact ⟨rfl, rfl⟩

private theorem setBalance {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : RandaoKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨rfl, rfl⟩

private theorem excess {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) : RandaoKept s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact ⟨rfl, rfl⟩

private theorem inputs (same : PayloadInputs s t) : RandaoKept s t :=
  ⟨same.randaoMixes, same.slot⟩

private theorem action {stage : EpochStage} (other : stage ≠ .randaoReset)
    (ok : EpochStage.action config checks stage s = .ok t) : RandaoKept s t := by
  have edge := EpochStage.action_cases.mp ok
  by_cases look : stage = .proposerLookahead
  · subst look
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl⟩
    · exact edge ▸ refl _
  · exact inputs (edge.payloadInputs ⟨other, look⟩)

end RandaoKept

private theorem randaoKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : RandaoKept pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case phase0 =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    have kept := foldlM_ok_rel RandaoKept RandaoKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        obtain ⟨_, rfl, -⟩ := translateAttestation_spec ok
        exact ⟨rfl, rfl⟩) folded
    exact ⟨kept.1.trans rfl, kept.2.trans rfl⟩
  case altair => subst ok; exact ⟨rfl, rfl⟩
  case bellatrix => subst ok; exact ⟨rfl, rfl⟩
  case shapella => subst ok; exact ⟨rfl, rfl⟩
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queuedOk, compounded⟩ := upgraded
    have two := foldlM_ok_rel RandaoKept RandaoKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · exact RandaoKept.refl _
        · exact RandaoKept.excess queueOk) compounded
    have one := foldlM_ok_rel RandaoKept RandaoKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at ok
        obtain ⟨_, _, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
        exact (RandaoKept.setBalance set₁).trans ((RandaoKept.setValidator set₂).trans ⟨rfl, rfl⟩))
      queuedOk
    have kept := one.trans two
    exact ⟨kept.1.trans rfl, kept.2.trans rfl⟩
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact ⟨rfl, rfl⟩
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    unfold upgradeToGloas at upgraded
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact ⟨rfl, rfl⟩

private theorem readCircular_writeCircularRooted
    {old new : RootedVector Bytes32 preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat}
    {i : Epoch} {value : Bytes32} (ok : writeCircularRooted old i value = .ok new) :
    readCircular new.elements i = .ok value ∧
      ∀ j, i % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ j % preset.EPOCHS_PER_HISTORICAL_VECTOR →
        readCircular new.elements j = readCircular old.elements j := by
  have plain := writeCircularRooted_elements old i value
  rw [ok] at plain
  exact ⟨readCircular_writeCircular plain.symm,
    fun _ apart => readCircular_writeCircular_of_ne plain.symm apart⟩

private theorem processEpoch_randaoMix {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) :
    ∃ (next : Epoch) (mix : Bytes32), next.toNat = (getCurrentEpoch s).toNat + 1 ∧
      getRandaoMix s (getCurrentEpoch s) = .ok mix ∧ getRandaoMix t next = .ok mix ∧
      ∀ j, next % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
        j % preset.EPOCHS_PER_HISTORICAL_VECTOR → getRandaoMix t j = getRandaoMix s j := by
  obtain ⟨cleared, mixed, initial, mixedOk, rest⟩ := processEpoch_cut .randaoReset ok
  have head : RandaoKept s cleared := initial.transport RandaoKept .refl (fun a b => a.trans b)
    fun _ member _ _ ok => .action (ne_of_mem_of_not_mem member (by decide)) ok
  have tail : RandaoKept mixed t := rest.transport RandaoKept .refl (fun a b => a.trans b)
    fun _ member _ _ ok => .action (ne_of_mem_of_not_mem member (by decide)) ok
  have reset : processRandaoMixesReset cleared = .ok mixed := EpochStage.action_cases.mp mixedOk
  obtain ⟨next, mix, _, nextEq, mixOk, written, rfl⟩ := processRandaoMixesReset_eq reset
  have epoch : getCurrentEpoch cleared = getCurrentEpoch s := by
    simp only [getCurrentEpoch, head.2]
  rw [epoch] at nextEq mixOk
  obtain ⟨one, other⟩ := readCircular_writeCircularRooted written
  unfold getRandaoMix at mixOk ⊢
  rw [head.1] at mixOk other
  exact ⟨next, mix, nextEq, mixOk, by rw [tail.1]; exact one,
    fun j apart => by rw [tail.1]; exact other j apart⟩

private theorem advanceSlotAcross_randaoMix {x y : ForkedBeaconState preset}
    -- Advancing one slot (with any fork upgrade) succeeds from `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y) :
    -- Either the epoch and every RANDAO mix stay unchanged...
    (getCurrentEpoch y.state = getCurrentEpoch x.state ∧
        ∀ j, getRandaoMix y.state j = getRandaoMix x.state j) ∨
      -- ...or the epoch advances by one, copying the old mix to the new epoch and keeping others.
      ((getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat + 1 ∧
        getRandaoMix y.state (getCurrentEpoch y.state) =
          getRandaoMix x.state (getCurrentEpoch x.state) ∧
        ∀ j, getCurrentEpoch y.state % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          j % preset.EPOCHS_PER_HISTORICAL_VECTOR →
            getRandaoMix y.state j = getRandaoMix x.state j) := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have up : RandaoKept advanced y.state := processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
    (property := fun post => RandaoKept advanced post.state)
    (fun before ok => before.trans (randaoKept_upgradeNext ok)) (RandaoKept.refl advanced) upgrades
  have nowEq : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, up.2]
  have mixEq : ∀ j, getRandaoMix y.state j = getRandaoMix advanced j := fun j => by
    simp only [getRandaoMix, up.1]
  simp only [nowEq, mixEq]
  obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
  have next := run.next_toNat
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedMix : ∀ j, getRandaoMix run.cached j = getRandaoMix x.state j := by
    rw [cachedEq]
    exact fun _ => rfl
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch x.state := by
    rw [cachedEq]; rfl
  have epochX : (getCurrentEpoch x.state).toNat =
      x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  have epochY : (getCurrentEpoch run.result).toNat =
      run.next.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  have resultMix : ∀ j, getRandaoMix run.result j = getRandaoMix run.epoched j := fun _ => rfl
  simp only [resultMix]
  obtain ⟨starts, ok⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have divides : preset.SLOTS_PER_EPOCH.toNat ∣ x.state.slot.toNat + 1 := by
      have zero := congrArg UInt64.toNat starts
      rw [UInt64.toNat_mod, next] at zero
      exact Nat.dvd_of_mod_eq_zero zero
    have epochs : (getCurrentEpoch run.result).toNat = (getCurrentEpoch x.state).toNat + 1 := by
      rw [epochY, epochX, next, Nat.succ_div_of_dvd divides]
    obtain ⟨start, mix, startEq, mixOk, startOk, others⟩ := processEpoch_randaoMix ok
    rw [cachedEpoch] at startEq mixOk
    have starting : start = getCurrentEpoch run.result :=
      UInt64.toNat_inj.mp (startEq.trans epochs.symm)
    subst starting
    refine .inr ⟨epochs, ?_, fun j apart => (others j apart).trans (cachedMix j)⟩
    rw [startOk, ← cachedMix, mixOk]
  · refine .inl ⟨?_, fun j => by rw [same, cachedMix]⟩
    apply UInt64.toNat_inj.mp
    rw [epochY, epochX, next]
    by_cases none : preset.SLOTS_PER_EPOCH.toNat = 0
    · simp only [none, Nat.div_zero]
    · rw [Nat.succ_div_of_not_dvd]
      intro d
      apply inside
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, next]
      exact Nat.mod_eq_zero_of_dvd d

private theorem processBlock_randaoMix {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block transition succeeds from `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The current epoch is unchanged, its mix XORs the hashed reveal, and other entries stay.
    getCurrentEpoch t = getCurrentEpoch s ∧
      (∃ mix, getRandaoMix s (getCurrentEpoch s) = .ok mix ∧
        getRandaoMix t (getCurrentEpoch s) = .ok (Vector.zipWith (· ^^^ ·) mix
          (Cryptography.Hash.Sha256.hash32 (bytesOfVector block.body.randaoReveal)))) ∧
      ∀ j, getCurrentEpoch s % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
        j % preset.EPOCHS_PER_HISTORICAL_VECTOR → getRandaoMix t j = getRandaoMix s j := by
  obtain ⟨whole, rfl⟩ := processBlock_ok ok
  obtain ⟨run, same⟩ := (OperationsInput.of_run whole.input).exists_run
  have head : RandaoKept s run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · have same := payloadInputs_processParentExecutionPayload (run.parentedOk gloas)
      exact ⟨same.randaoMixes, same.slot⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _
  have header : RandaoKept run.parented run.headed :=
    ⟨(payloadInputs_processBlockHeader run.headedOk).randaoMixes,
      (payloadInputs_processBlockHeader run.headedOk).slot⟩
  have paid : RandaoKept run.headed run.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact ⟨randaoMixes_processBlockExecution (run.executedOk bellatrix),
        (frame_processBlockExecution (run.executedOk bellatrix)).slot⟩
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact .refl _
  have vote : RandaoKept run.revealed run.voted :=
    .inputs (payloadInputs_processEth1Data run.votedOk)
  have operated : RandaoKept whole.input.result whole.operated :=
    .inputs (payloadInputs_processOperations whole.operatedOk)
  have tail : RandaoKept whole.operated whole.result := whole.syncedStep_of RandaoKept .refl
    fun _ synced => .inputs (payloadInputsLaws.processSyncAggregate synced)
  have before : RandaoKept s run.executed := head.trans (header.trans paid)
  have after : RandaoKept run.revealed whole.result := by
    rw [same] at operated
    exact vote.trans (operated.trans tail)
  obtain ⟨reveal, revealedEq⟩ := processRandao_eq run.revealedOk
  have slots : run.revealed.slot = run.executed.slot := by rw [revealedEq]
  have epoch : getCurrentEpoch run.executed = getCurrentEpoch s := by
    simp only [getCurrentEpoch, before.2]
  have mixOk := reveal.mixOk
  obtain ⟨one, other⟩ := readCircular_writeCircularRooted reveal.randaoMixesOk
  have mixes : whole.result.randaoMixes = reveal.randaoMixes := by rw [after.1, revealedEq]
  rw [epoch] at mixOk one other
  unfold getRandaoMix at mixOk ⊢
  rw [before.1] at mixOk other
  rw [mixes]
  exact ⟨by simp only [getCurrentEpoch, after.2, slots, before.2], ⟨_, mixOk, one⟩, other⟩

private theorem epoch_mod_ne_of_lt {e l : Epoch} (lt : e < l)
    (near : l.toNat < e.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    l % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ e % preset.EPOCHS_PER_HISTORICAL_VECTOR := by
  intro same
  have same := congrArg UInt64.toNat same
  rw [UInt64.toNat_mod, UInt64.toNat_mod] at same
  have := UInt64.lt_iff_toNat_lt.mp lt
  exact Nat.mod_ne_of_sub_lt (low := e.toNat) (high := l.toNat)
    (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) same

private theorem run_randao_facts {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix) :
    -- The current epoch never decreases, reveals stay in range and ordered, and held mixes match.
    getCurrentEpoch first.state ≤ getCurrentEpoch last.state ∧
      (∀ reveal ∈ run.stepList Step.randaoReveals,
        getCurrentEpoch first.state ≤ reveal.1 ∧ reveal.1 ≤ getCurrentEpoch last.state) ∧
      (run.stepList Step.randaoReveals).Pairwise (·.1 ≤ ·.1) ∧
      ∀ epoch, epoch ≤ getCurrentEpoch last.state →
        (getCurrentEpoch last.state).toNat <
          epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat →
        (getCurrentEpoch first.state ≤ epoch →
          getRandaoMix last.state epoch =
            .ok (foldRandaoMix (run.stepList Step.randaoReveals) epoch mix)) ∧
          (epoch < getCurrentEpoch first.state →
            getRandaoMix last.state epoch = getRandaoMix first.state epoch) := by
  induction run with
  | nil =>
    refine ⟨UInt64.le_refl _, by simp [Run.stepList], .nil,
      fun epoch le _ => ⟨fun ge => ?_, fun _ => rfl⟩⟩
    rw [UInt64.le_antisymm le ge]
    exact start
  | @snoc x y pre step ih =>
    obtain ⟨forward, inside, sorted, held⟩ := ih
    cases step with
    | slot ok =>
      have same : (pre.snoc (.slot ok)).stepList Step.randaoReveals =
          pre.stepList Step.randaoReveals := List.append_nil _
      rw [same]
      obtain ⟨nowEq, mixes⟩ | ⟨nowEq, moved, others⟩ := advanceSlotAcross_randaoMix ok
      · simp only [nowEq, mixes]
        exact ⟨forward, inside, sorted, held⟩
      · have up : getCurrentEpoch x.state ≤ getCurrentEpoch y.state :=
          UInt64.le_iff_toNat_le.mpr (by omega)
        refine ⟨UInt64.le_trans forward up,
          fun reveal member => ⟨(inside reveal member).1,
            UInt64.le_trans (inside reveal member).2 up⟩,
          sorted, fun epoch le near => ?_⟩
        by_cases here : epoch = getCurrentEpoch y.state
        · subst here
          have late : ¬ getCurrentEpoch y.state < getCurrentEpoch first.state := fun lt => by
            have := UInt64.lt_iff_toNat_lt.mp lt
            have := UInt64.le_iff_toNat_le.mp forward
            omega
          refine ⟨fun _ => ?_, fun lt => absurd lt late⟩
          have positive : 0 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by omega
          rw [moved, (held (getCurrentEpoch x.state) (UInt64.le_refl _) (by omega)).1 forward]
          have all : ∀ e, getCurrentEpoch x.state ≤ e →
              (pre.stepList Step.randaoReveals).filter (·.1 ≤ e) =
                pre.stepList Step.randaoReveals := fun e le =>
            List.filter_eq_self.mpr fun r member =>
              by simpa using UInt64.le_trans (inside r member).2 le
          simp only [foldRandaoMix, all _ up, all _ (UInt64.le_refl _)]
        · have lt : epoch < getCurrentEpoch y.state := UInt64.lt_of_le_of_ne le here
          have old : epoch ≤ getCurrentEpoch x.state := UInt64.le_iff_toNat_le.mpr (by
            have := UInt64.lt_iff_toNat_lt.mp lt
            omega)
          rw [others epoch (epoch_mod_ne_of_lt lt near)]
          exact held epoch old (by omega)
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have stepMix := processBlock_randaoMix blockRun.processedOk
      have result : blockRun.processed = blockRun.result := rfl
      rw [result, ← same] at stepMix
      obtain ⟨nowEq, ⟨old, oldOk, newOk⟩, others⟩ := stepMix
      have list : (pre.snoc (.block engine signed due ok)).stepList Step.randaoReveals =
          pre.stepList Step.randaoReveals ++
            [(getCurrentEpoch before,
              Cryptography.Hash.Sha256.hash32 (bytesOfVector signed.message.body.randaoReveal))] :=
        rfl
      rw [list]
      change getCurrentEpoch first.state ≤ getCurrentEpoch after ∧ _
      rw [nowEq]
      refine ⟨forward, fun reveal member => ?_, ?_, fun epoch le near => ?_⟩
      · rcases List.mem_append.mp member with early | last
        · exact inside reveal early
        · rw [List.mem_singleton.mp last]
          exact ⟨forward, UInt64.le_refl _⟩
      · refine List.pairwise_append.mpr ⟨sorted, List.pairwise_singleton _ _, ?_⟩
        intro a early b last
        rw [List.mem_singleton.mp last]
        exact (inside a early).2
      · by_cases here : epoch = getCurrentEpoch before
        · subst here
          refine ⟨fun _ => ?_, fun lt => absurd lt (UInt64.not_lt.mpr forward)⟩
          have value := (held _ (UInt64.le_refl _) near).1 forward
          have oldEq : old = _ := Except.ok.inj (oldOk.symm.trans value)
          change getRandaoMix after _ = _
          rw [newOk, oldEq]
          simp [foldRandaoMix, List.filter_append]
        · have lt : epoch < getCurrentEpoch before := UInt64.lt_of_le_of_ne le here
          have kept : getRandaoMix after epoch = getRandaoMix before epoch :=
            others epoch (epoch_mod_ne_of_lt lt near)
          have skip : foldRandaoMix (pre.stepList Step.randaoReveals ++
              [(getCurrentEpoch before,
                Cryptography.Hash.Sha256.hash32 (bytesOfVector signed.message.body.randaoReveal))])
              epoch mix = foldRandaoMix (pre.stepList Step.randaoReveals) epoch mix := by
            have no : ¬ getCurrentEpoch before ≤ epoch := UInt64.not_le.mpr lt
            simp [foldRandaoMix, List.filter_append, no]
          change (getCurrentEpoch first.state ≤ epoch → getRandaoMix after epoch = _) ∧
            (epoch < getCurrentEpoch first.state → getRandaoMix after epoch = _)
          rw [kept, skip]
          exact held epoch le near

private theorem getSeed_of_getRandaoMix {s : BeaconState preset fork} {e q : Epoch} {mix : Bytes32}
    (domain : DomainType) (back : e.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 = q.toNat)
    (room : q.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (read : getRandaoMix s e = .ok mix) :
    getSeed s q domain = .ok (Cryptography.Hash.Sha256.hash32
      ⟨domain.toArray ++ (ByteOrder.toLE 8 q.toNat).toArray ++ mix.toArray⟩) := by
  have subOk : ∀ a b : UInt64, b.toNat ≤ a.toNat → Uint64.subChecked a b = .ok (a - b) :=
    fun a b le => by simp [Uint64.subChecked, UInt64.le_iff_toNat_le, le]
  have sum := Uint64.toNat_add_of_lt room
  have low : preset.MIN_SEED_LOOKAHEAD.toNat ≤
      (q + preset.EPOCHS_PER_HISTORICAL_VECTOR).toNat := by omega
  have one := subOk _ _ low
  have oneEq := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr low)
  have unit : (1 : UInt64).toNat = 1 := rfl
  have low' : (1 : UInt64).toNat ≤ (q + preset.EPOCHS_PER_HISTORICAL_VECTOR -
      preset.MIN_SEED_LOOKAHEAD).toNat := by omega
  have two := subOk _ _ low'
  have twoEq := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr low')
  have place : (q + preset.EPOCHS_PER_HISTORICAL_VECTOR - preset.MIN_SEED_LOOKAHEAD - 1) %
      preset.EPOCHS_PER_HISTORICAL_VECTOR = e % preset.EPOCHS_PER_HISTORICAL_VECTOR := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_mod, show (q + preset.EPOCHS_PER_HISTORICAL_VECTOR -
      preset.MIN_SEED_LOOKAHEAD - 1).toNat =
        e.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat by omega, Nat.add_mod_right]
  have moved : getRandaoMix s (q + preset.EPOCHS_PER_HISTORICAL_VECTOR -
      preset.MIN_SEED_LOOKAHEAD - 1) = .ok mix := by
    rw [← read]
    simp only [getRandaoMix, readCircular, place]
  simp only [getSeed, liftArith, Uint64.addChecked_of_lt room, one, two, moved, bind,
    Except.bind, Except.mapError, pure, Except.pure]

/-- Along any run, the recorded block reveals appear in non-decreasing epoch order. -/
theorem Run.randaoReveals_pairwise {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix) :
    -- The epochs of the block reveals are non-decreasing.
    (run.stepList Step.randaoReveals).Pairwise (·.1 ≤ ·.1) :=
  (run_randao_facts run start).2.2.1

/-- Along any run, every block reveal falls between the starting and ending epochs. -/
theorem Run.randaoReveals_bounds {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix)
    -- Any reveal recorded along the run.
    {reveal : Epoch × Bytes32} (member : reveal ∈ run.stepList Step.randaoReveals) :
    -- Its epoch lies between the first and last epochs of the run.
    getCurrentEpoch first.state ≤ reveal.1 ∧ reveal.1 ≤ getCurrentEpoch last.state :=
  (run_randao_facts run start).2.1 reveal member

/-- Along any run, every held epoch before the start keeps its original RANDAO mix. -/
theorem Run.getRandaoMix_of_lt {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix)
    -- The epoch precedes the starting epoch of the run.
    {epoch : Epoch} (beforeStart : epoch < getCurrentEpoch first.state)
    -- The last state still holds `epoch` in its circular buffer.
    (held : (getCurrentEpoch last.state).toNat <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The last state keeps the starting state's RANDAO mix at `epoch`.
    getRandaoMix last.state epoch = getRandaoMix first.state epoch := by
  have facts := run_randao_facts run start
  have leLast : epoch ≤ getCurrentEpoch last.state :=
    UInt64.le_trans (UInt64.le_of_lt beforeStart) facts.1
  exact (facts.2.2.2 epoch leLast held).2 beforeStart

/-- Along any run, the RANDAO mix of each held epoch from the start is the exact reveal fold. -/
theorem Run.getRandaoMix_eq_fold {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix)
    -- The epoch is at or after the starting epoch of the run.
    {epoch : Epoch} (geStart : getCurrentEpoch first.state ≤ epoch)
    -- The epoch is at or before the ending epoch of the run.
    (leLast : epoch ≤ getCurrentEpoch last.state)
    -- The last state still holds `epoch` in its circular buffer.
    (held : (getCurrentEpoch last.state).toNat <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Its mix equals the starting mix folded with all block reveals up to `epoch`.
    getRandaoMix last.state epoch =
      .ok (foldRandaoMix (run.stepList Step.randaoReveals) epoch mix) :=
  ((run_randao_facts run start).2.2.2 epoch leLast held).1 geStart

/-- Along any run, the seed of an epoch hashes the exact fold of reveals up to its lookahead. -/
theorem Run.getSeed_eq_of_run {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix)
    -- The lookahead epoch is at or after the starting epoch of the run.
    {epoch seeded : Epoch} (geStart : getCurrentEpoch first.state ≤ epoch)
    -- The lookahead epoch is at or before the ending epoch of the run.
    (leLast : epoch ≤ getCurrentEpoch last.state)
    -- The last state still holds `epoch` in its circular buffer.
    (held : (getCurrentEpoch last.state).toNat <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- `seeded` sits `MIN_SEED_LOOKAHEAD + 1` epochs after `epoch`.
    (lookahead : epoch.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 = seeded.toNat)
    -- Adding the buffer length to `seeded` does not overflow 64 bits.
    (room : seeded.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Any seed domain type.
    (domain : DomainType) :
    -- The seed hashes the domain, `seeded`, and the reveal fold up to `epoch`.
    getSeed last.state seeded domain = .ok (Cryptography.Hash.Sha256.hash32
      ⟨domain.toArray ++ (ByteOrder.toLE 8 seeded.toNat).toArray ++
        (foldRandaoMix (run.stepList Step.randaoReveals) epoch mix).toArray⟩) :=
  getSeed_of_getRandaoMix domain lookahead room
    (Run.getRandaoMix_eq_fold run start geStart leLast held)

end EthLib.Consensus
