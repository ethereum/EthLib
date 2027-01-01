module

public import EthLib.Consensus.Proofs.Transition.MixesKept
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: the RANDAO mixes along a run, across fork upgrades

Take the mix of the current epoch at the start of a run.

At the end, each held epoch from the start has that mix XORed with the hashed reveals up to it.

Each held epoch before the start keeps its mix.

So the mix in the seed of an epoch comes from that mix and the reveals up to its looked-back epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A block step gives its epoch and hashed reveal, and a slot step gives none. -/
def Step.randaoReveals {x y : ForkedBeaconState preset} :
    Step config checks x y → List (Epoch × Bytes32)
  | .slot _ => []
  | .block (fork := fork) (before := before) (signed := signed) .. =>
    [(getCurrentEpoch before,
      Cryptography.Hash.Sha256.hash32 (bytesOfVector signed.message.body.randaoReveal))]

/-- Fold the hashed RANDAO reveals up to an epoch into a starting mix. -/
def foldRandaoMix (reveals : List (Epoch × Bytes32)) (epoch : Epoch) (initial : Bytes32) :
    Bytes32 :=
  (reveals.filter (·.1 ≤ epoch)).foldl (fun mix reveal => Vector.zipWith (· ^^^ ·) mix reveal.2)
    initial

/-- Two states, of any forks, with the same RANDAO mixes. -/
private def MixesEq {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  s.randaoMixes = t.randaoMixes

/-- A fork upgrade keeps the RANDAO mixes. -/
private theorem randaoMixes_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : MixesEq pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  have trans : ∀ {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
      {u : BeaconState preset h}, MixesEq s t → MixesEq t u → MixesEq s u :=
    fun one two => one.trans two
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case phase0 =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    exact foldlM_ok_rel MixesEq (fun _ => rfl) trans
      (fun _ _ _ ok => by
        obtain ⟨_, rfl, -⟩ := translateAttestation_spec ok
        rfl) folded
  case altair => subst ok; rfl
  case bellatrix => subst ok; rfl
  case shapella => subst ok; rfl
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queuedOk, compounded⟩ := upgraded
    have two := foldlM_ok_rel MixesEq (fun _ => rfl) trans
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · rfl
        · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
          rfl) compounded
    have one := foldlM_ok_rel MixesEq (fun _ => rfl) trans
      (fun _ _ _ ok => by
        obtain ⟨_, _, _, rfl⟩ := queuePreActivation_writes ok
        rfl) queuedOk
    exact trans one two
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    rfl
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    rfl
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl

/-- One slot, with its upgrades, moves the epoch by at most one and carries the current mix into it.

It writes no other mix. -/
private theorem advanceSlotAcross_mixes {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 1 ∧
      getRandaoMix y.state (getCurrentEpoch y.state) =
        getRandaoMix x.state (getCurrentEpoch x.state) ∧
      MixesKeptBut (getCurrentEpoch y.state) x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  -- The upgrades keep the mixes and the slot.
  have mixes : MixesEq advanced y.state := processUpgrades_induction
    (forked := ⟨x.fork, advanced⟩) (property := fun post => MixesEq advanced post.state)
    (fun before ok => before.trans (randaoMixes_upgradeNext ok)) rfl upgrades
  have epoch : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, processUpgrades_slot upgrades]
  have slots := advanceSlot_slot slotOk
  have kept := mixesKeptBut_advanceSlot slotOk
  rw [epoch]
  refine ⟨?_, ?_, ?_, fun other apart => ?_⟩
  · rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slots]
    exact Nat.div_le_div_right (Nat.le_succ _)
  · rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slots, Nat.succ_div]
    split <;> omega
  · show readCircular y.state.randaoMixes.elements _ = _
    rw [← mixes]
    exact getRandaoMix_advanceSlot slotOk
  · show readCircular y.state.randaoMixes.elements _ = _
    rw [← mixes]
    exact kept other apart

/-- A step of a chain writes no RANDAO mix outside the ring position of its ending epoch. -/
theorem ChainStep.mixesKeptBut {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) :
    MixesKeptBut (getCurrentEpoch y.state) x.state y.state := by
  cases step with
  | slot ok => exact (advanceSlotAcross_mixes ok).2.2.2
  | @block f before after engine signed _ ok =>
    obtain ⟨block, rfl⟩ := applySignedBlock_steps ok
    have epoch := (frame_processBlock block.processedOk).epochs.1
    change MixesKeptBut (getCurrentEpoch block.result) before block.result
    rw [epoch]
    exact mixesKeptBut_processBlock block.processedOk

/-- A step writes no RANDAO mix outside the ring position of its ending epoch. -/
theorem Step.mixesKeptBut {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    MixesKeptBut (getCurrentEpoch y.state) x.state y.state :=
  step.chainStep.mixesKeptBut

/-- Along chain steps, a RANDAO mix at a position that no epoch of the steps takes is kept. -/
theorem readCircular_randaoMixes_of_chainSteps {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) (read : Epoch)
    -- No epoch from the start to the end of the steps takes the position of `read`.
    (apart : ∀ written : Epoch, getCurrentEpoch first.state ≤ written →
      written ≤ getCurrentEpoch last.state →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          read % preset.EPOCHS_PER_HISTORICAL_VECTOR) :
    -- The last state keeps the mix of the starting state at that position.
    readCircular last.state.randaoMixes.elements read =
      readCircular first.state.randaoMixes.elements read := by
  induction steps with
  | refl => rfl
  | tail pre step ih =>
    have last := step.currentEpoch_le
    have first := currentEpoch_le_of_chainSteps pre
    exact (step.mixesKeptBut read fun same =>
      apart _ (UInt64.le_trans first last) (UInt64.le_refl _) same.symm).trans
      (ih fun written low high => apart written low (UInt64.le_trans high last))

/-- Along any run, a RANDAO mix at a position that no epoch of the run takes is kept. -/
theorem Run.readCircular_randaoMixes {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) (read : Epoch)
    -- No epoch from the start to the end of the run takes the position of `read`.
    (apart : ∀ written : Epoch, getCurrentEpoch first.state ≤ written →
      written ≤ getCurrentEpoch last.state →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          read % preset.EPOCHS_PER_HISTORICAL_VECTOR) :
    -- The last state keeps the mix of the starting state at that position.
    readCircular last.state.randaoMixes.elements read =
      readCircular first.state.randaoMixes.elements read :=
  readCircular_randaoMixes_of_chainSteps run.chainSteps read apart

/-- Along a run, the epoch only grows, and each held epoch has its fold or its starting mix. -/
private theorem run_randao_facts {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix) :
    -- The run ends at or after its starting epoch.
    getCurrentEpoch first.state ≤ getCurrentEpoch last.state ∧
      -- Each block reveal lies between the starting and the ending epoch.
      (∀ reveal ∈ run.stepList Step.randaoReveals,
        getCurrentEpoch first.state ≤ reveal.1 ∧ reveal.1 ≤ getCurrentEpoch last.state) ∧
      -- Each epoch that the last state holds:
      ∀ epoch, epoch ≤ getCurrentEpoch last.state →
        (getCurrentEpoch last.state).toNat <
          epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat →
        -- from the starting epoch on, its mix is the fold of the reveals into the starting mix;
        (getCurrentEpoch first.state ≤ epoch →
          getRandaoMix last.state epoch =
            .ok (foldRandaoMix (run.stepList Step.randaoReveals) epoch mix)) ∧
          -- before the starting epoch, its mix is the one that the starting state holds.
          (epoch < getCurrentEpoch first.state →
            getRandaoMix last.state epoch = getRandaoMix first.state epoch) := by
  induction run with
  | nil =>
    refine ⟨UInt64.le_refl _, by simp [Run.stepList],
      fun epoch le _ => ⟨fun ge => ?_, fun _ => rfl⟩⟩
    rw [UInt64.le_antisymm le ge]
    exact start
  | @snoc x y pre step ih =>
    obtain ⟨forward, inside, held⟩ := ih
    cases step with
    | slot ok =>
      have same : (pre.snoc (.slot ok)).stepList Step.randaoReveals =
          pre.stepList Step.randaoReveals := List.append_nil _
      rw [same]
      obtain ⟨low, high, moved, others⟩ := advanceSlotAcross_mixes ok
      have up : getCurrentEpoch x.state ≤ getCurrentEpoch y.state :=
        UInt64.le_iff_toNat_le.mpr low
      refine ⟨UInt64.le_trans forward up,
        fun reveal member => ⟨(inside reveal member).1,
          UInt64.le_trans (inside reveal member).2 up⟩,
        fun epoch le near => ?_⟩
      by_cases here : epoch = getCurrentEpoch y.state
      · subst here
        have late : ¬ getCurrentEpoch y.state < getCurrentEpoch first.state := fun lt => by
          have := UInt64.lt_iff_toNat_lt.mp lt
          have := UInt64.le_iff_toNat_le.mp forward
          omega
        refine ⟨fun _ => ?_, fun lt => absurd lt late⟩
        rw [moved, (held (getCurrentEpoch x.state) (UInt64.le_refl _) (by omega)).1 forward]
        -- Every reveal so far is at most the epoch before the slot, so both folds take them all.
        have all : ∀ e, getCurrentEpoch x.state ≤ e →
            (pre.stepList Step.randaoReveals).filter (·.1 ≤ e) =
              pre.stepList Step.randaoReveals := fun e le =>
          List.filter_eq_self.mpr fun r member =>
            by simpa using UInt64.le_trans (inside r member).2 le
        simp only [foldRandaoMix, all _ up, all _ (UInt64.le_refl _)]
      · have lt : epoch < getCurrentEpoch y.state := UInt64.lt_of_le_of_ne le here
        have ltNat := UInt64.lt_iff_toNat_lt.mp lt
        have old : epoch ≤ getCurrentEpoch x.state := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [show getRandaoMix y.state epoch = getRandaoMix x.state epoch from
          others.read_of_lt ltNat near]
        exact held epoch old (by omega)
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have processed : processBlock config checks engine before signed.message = .ok after := by
        rw [same]
        exact blockRun.processedOk
      obtain ⟨old, oldOk, newOk⟩ := getRandaoMix_processBlock processed
      have others := mixesKeptBut_processBlock processed
      have nowEq := (frame_processBlock processed).epochs.1
      have list : (pre.snoc (.block engine signed due ok)).stepList Step.randaoReveals =
          pre.stepList Step.randaoReveals ++
            [(getCurrentEpoch before,
              Cryptography.Hash.Sha256.hash32 (bytesOfVector signed.message.body.randaoReveal))] :=
        rfl
      rw [list]
      change getCurrentEpoch first.state ≤ getCurrentEpoch after ∧ _
      rw [nowEq]
      refine ⟨forward, fun reveal member => ?_, fun epoch le near => ?_⟩
      · rcases List.mem_append.mp member with early | last
        · exact inside reveal early
        · rw [List.mem_singleton.mp last]
          exact ⟨forward, UInt64.le_refl _⟩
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
            others.read_of_lt (UInt64.lt_iff_toNat_lt.mp lt) near
          -- The reveal of this block is after the epoch, so the fold leaves it out.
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

/-- The seed of an epoch hashes the domain, the epoch, and the mix that it looks back to. -/
private theorem getSeed_of_getRandaoMix {state : BeaconState preset fork}
    {lookedBack seeded : Epoch} {mix : Bytes32} (domain : DomainType)
    (lookahead : lookedBack.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 = seeded.toNat)
    (epochRoom : seeded.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (read : getRandaoMix state lookedBack = .ok mix) :
    getSeed state seeded domain = .ok (Cryptography.Hash.Sha256.hash32
      ⟨domain.toArray ++ (ByteOrder.toLE 8 seeded.toNat).toArray ++ mix.toArray⟩) := by
  have subOk : ∀ a b : UInt64, b.toNat ≤ a.toNat → Uint64.subChecked a b = .ok (a - b) :=
    fun a b le => by simp [Uint64.subChecked, UInt64.le_iff_toNat_le, le]
  have sum := Uint64.toNat_add_of_lt epochRoom
  have lowFirst : preset.MIN_SEED_LOOKAHEAD.toNat ≤
      (seeded + preset.EPOCHS_PER_HISTORICAL_VECTOR).toNat := by omega
  have first := subOk _ _ lowFirst
  have firstEq := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr lowFirst)
  have unit : (1 : UInt64).toNat = 1 := rfl
  have lowSecond : (1 : UInt64).toNat ≤ (seeded + preset.EPOCHS_PER_HISTORICAL_VECTOR -
      preset.MIN_SEED_LOOKAHEAD).toNat := by omega
  have second := subOk _ _ lowSecond
  have secondEq := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr lowSecond)
  -- The position that the seed reads is that of the looked-back epoch, one buffer length later.
  have place : (seeded + preset.EPOCHS_PER_HISTORICAL_VECTOR - preset.MIN_SEED_LOOKAHEAD - 1) %
      preset.EPOCHS_PER_HISTORICAL_VECTOR = lookedBack % preset.EPOCHS_PER_HISTORICAL_VECTOR := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_mod, show (seeded + preset.EPOCHS_PER_HISTORICAL_VECTOR -
      preset.MIN_SEED_LOOKAHEAD - 1).toNat =
        lookedBack.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat by omega, Nat.add_mod_right]
  have moved : getRandaoMix state (seeded + preset.EPOCHS_PER_HISTORICAL_VECTOR -
      preset.MIN_SEED_LOOKAHEAD - 1) = .ok mix := by
    rw [← read]
    simp only [getRandaoMix, readCircular, place]
  simp only [getSeed, liftArith, Uint64.addChecked_of_lt epochRoom, first, second, moved, bind,
    Except.bind, Except.mapError, pure, Except.pure]

/-- Along any run, every held epoch before the start keeps its original RANDAO mix. -/
theorem Run.getRandaoMix_of_lt {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last)
    -- The epoch precedes the starting epoch of the run.
    {epoch : Epoch} (beforeStart : epoch < getCurrentEpoch first.state)
    -- The last state still holds `epoch` in its circular buffer.
    (held : (getCurrentEpoch last.state).toNat <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The last state keeps the starting state's RANDAO mix at `epoch`.
    getRandaoMix last.state epoch = getRandaoMix first.state epoch := by
  have forward := currentEpoch_le_of_chainSteps run.chainSteps
  have leLast : epoch ≤ getCurrentEpoch last.state :=
    UInt64.le_trans (UInt64.le_of_lt beforeStart) forward
  -- The buffer is not empty, since it holds `epoch`, so the starting state has a current mix.
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    have := UInt64.le_iff_toNat_le.mp leLast
    simp only [zero, UInt64.toNat_zero, Nat.add_zero] at held
    omega
  have start : getRandaoMix first.state (getCurrentEpoch first.state) =
      .ok (first.state.randaoMixes.elements[(getCurrentEpoch first.state %
        preset.EPOCHS_PER_HISTORICAL_VECTOR).toNat]'(toNat_mod_lt nonzero)) := by
    simp only [getRandaoMix, readCircular, nonzero, dite_false]
  exact ((run_randao_facts run start).2.2 epoch leLast held).2 beforeStart

/-- Along any run, each held epoch from the start has the starting mix XORed with the reveals. -/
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
    -- Its mix is the starting mix XORed with the hashed reveals of the blocks up to `epoch`.
    getRandaoMix last.state epoch =
      .ok (foldRandaoMix (run.stepList Step.randaoReveals) epoch mix) :=
  ((run_randao_facts run start).2.2 epoch leLast held).1 geStart

/-- Along any run, the seed of an epoch hashes the reveal fold up to the epoch it looks back to.

That epoch is `MIN_SEED_LOOKAHEAD + 1` epochs before the seeded one. -/
theorem Run.getSeed_eq_fold {first last : ForkedBeaconState preset}
    -- The run advances from `first` to `last`.
    (run : Run config checks first last) {mix : Bytes32}
    -- The starting state holds `mix` at its current epoch.
    (start : getRandaoMix first.state (getCurrentEpoch first.state) = .ok mix)
    -- The looked-back epoch is at or after the starting epoch of the run.
    {lookedBack seeded : Epoch} (geStart : getCurrentEpoch first.state ≤ lookedBack)
    -- The looked-back epoch is at or before the ending epoch of the run.
    (leLast : lookedBack ≤ getCurrentEpoch last.state)
    -- The last state still holds the looked-back epoch in its circular buffer.
    (held : (getCurrentEpoch last.state).toNat <
      lookedBack.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- `seeded` sits `MIN_SEED_LOOKAHEAD + 1` epochs after the looked-back epoch.
    (lookahead : lookedBack.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 = seeded.toNat)
    -- Adding the buffer length to `seeded` does not overflow 64 bits.
    (epochRoom : seeded.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Any seed domain type.
    (domain : DomainType) :
    -- The seed hashes the domain, `seeded`, and the reveal fold up to the looked-back epoch.
    getSeed last.state seeded domain = .ok (Cryptography.Hash.Sha256.hash32
      ⟨domain.toArray ++ (ByteOrder.toLE 8 seeded.toNat).toArray ++
        (foldRandaoMix (run.stepList Step.randaoReveals) lookedBack mix).toArray⟩) :=
  getSeed_of_getRandaoMix domain lookahead epochRoom
    (Run.getRandaoMix_eq_fold run start geStart leLast held)

end EthLib.Consensus
