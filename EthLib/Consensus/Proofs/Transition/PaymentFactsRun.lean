module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsPq
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: along a run from genesis, each queued builder withdrawal names a builder

Each step of a chain keeps the facts on the payments, through the upgrades to Gloas, Heze and PQ.

So each queued builder withdrawal of a state of a run from genesis names a builder.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The registry of builders across forks -/

/-- An upgrade from Gloas on keeps the number of builders. -/
private theorem upgradeNext_builders_size {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post)
    (early : .glamsterdam ≤ pre.fork) (late : .glamsterdam ≤ post.val.fork) :
    (post.val.state.builders late).data.size = (pre.state.builders early).data.size := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- Only Heze follows Gloas, and its upgrade carries the builders.
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- PQ follows Heze, and its upgrade maps each builder to one builder.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact Array.size_map ..
  all_goals first
    | (dsimp only at early; exact absurd early (by decide))
    | (simp only [upgradeNext] at computed; cases computed)

/-- The upgrades due at a slot keep the number of builders, from Gloas on. -/
private theorem processUpgrades_builders_size {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork) :
    (after.state.builders late).data.size = (forked.state.builders early).data.size := by
  obtain ⟨_, same⟩ := processUpgrades_induction
    (property := fun upgraded : ForkedBeaconState preset =>
      ∃ since : .glamsterdam ≤ upgraded.fork,
        (upgraded.state.builders since).data.size = (forked.state.builders early).data.size)
    (fun {_ post} ⟨since, same⟩ stepOk =>
      ⟨Nat.le_trans since (Nat.le_of_lt post.property),
        (upgradeNext_builders_size stepOk since _).trans same⟩) ⟨early, rfl⟩ computed
  exact same

/-- One step of a chain never shrinks the registry of builders, across forks. -/
theorem ChainStep.buildersGrowAcross {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after)
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork) :
    (forked.state.builders early).data.size ≤ (after.state.builders late).data.size := by
  cases step with
  | slot computed =>
    -- A slot keeps the builders, and so do the upgrades due at the slot it reaches.
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    rw [processUpgrades_builders_size (forked := ⟨forked.fork, advanced⟩) upgraded early late,
      advanceSlot_builders early advancedOk]
  | block engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    exact processBlock_buildersGrow early run.processedOk

/-! ## The facts on the payments across forks -/

/-- From Gloas, the facts on the payments; before Gloas there is nothing to state. -/
def ForkedPaymentFacts (forked : ForkedBeaconState preset) : Prop :=
  ∀ gloas : .glamsterdam ≤ forked.fork, PaymentFacts forked.state gloas

/-- With a positive quorum, an upgrade keeps the facts on the payments, from Gloas. -/
private theorem upgradeNext_paymentFacts (positive : preset.PaymentQuorumPositive)
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : ForkedPaymentFacts pre) (computed : upgradeNext config checks pre = .ok post) :
    ForkedPaymentFacts post.val := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- The upgrade to Gloas starts the facts, and those to Heze and to PQ keep them.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => paymentFacts_upgradeToGloas upgraded
        | exact fun _ => (holds (by dsimp only; decide)).upgradeToHeze upgraded
        | exact fun _ => (holds (by dsimp only; decide)).upgradeToPq positive upgraded)

/-- With a positive quorum, the upgrades due at a slot keep the facts on the payments. -/
theorem ForkedPaymentFacts.processUpgrades (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} (holds : ForkedPaymentFacts forked)
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    ForkedPaymentFacts after :=
  processUpgrades_induction (fun held stepOk => upgradeNext_paymentFacts positive held stepOk)
    holds computed

/-- With a positive quorum, one slot keeps the facts on the payments, with its upgrades. -/
theorem ForkedPaymentFacts.advanceSlotAcross (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} (holds : ForkedPaymentFacts forked)
    (computed : Consensus.advanceSlotAcross config checks forked = .ok after) :
    ForkedPaymentFacts after := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  exact ForkedPaymentFacts.processUpgrades (forked := ⟨forked.fork, advanced⟩) positive
    (fun gloas => (holds gloas).advanceSlot positive advancedOk) upgraded

/-- One step of a chain keeps the facts on the payments, across forks.

The preset needs a positive payment quorum and at least two slots in an epoch.

From Gloas, each registry must hold at most 2^40 entries after the step. -/
theorem ForkedPaymentFacts.chainStep (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {forked after : ForkedBeaconState preset}
    (holds : ForkedPaymentFacts forked) (step : ChainStep config checks forked after)
    (validatorsFit : .glamsterdam ≤ after.fork → after.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : ∀ gloas : .glamsterdam ≤ after.fork,
      (after.state.builders gloas).data.size ≤ 2 ^ 40) :
    ForkedPaymentFacts after := by
  cases step with
  | slot computed => exact holds.advanceSlotAcross positive computed
  | block engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    exact fun gloas => (holds gloas).processBlock positive twoSlots (validatorsFit gloas)
      (buildersFit gloas) run.processedOk

/-- The last state of a run from genesis has the facts on the payments, from Gloas.

The preset needs a positive payment quorum and at least two slots in an epoch.

From Gloas, each registry of the last state must hold at most 2^40 entries. -/
theorem Run.paymentFacts (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (validatorsFit : .glamsterdam ≤ x.fork → x.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : ∀ gloas : .glamsterdam ≤ x.fork,
      (x.state.builders gloas).data.size ≤ 2 ^ 40) :
    ForkedPaymentFacts x := by
  induction run with
  -- A genesis state built from deposits is before Gloas.
  | nil => exact fun gloas => absurd (Nat.lt_of_le_of_lt gloas genesis.before) (by decide)
  | snoc pre step ih =>
    have chained := step.chainStep
    -- No step shrinks a registry, so the registries before the last step fit too.
    refine (ih (fun gloas => ?_) fun gloas => ?_).chainStep positive twoSlots chained
      validatorsFit buildersFit
    · exact Nat.le_trans chained.registryGrows
        (validatorsFit (Nat.le_trans gloas chained.fork_le))
    · exact Nat.le_trans (chained.buildersGrowAcross gloas _)
        (buildersFit (Nat.le_trans gloas chained.fork_le))

/-- From Gloas, each queued builder withdrawal of a state of a run from genesis names a builder.

The preset needs a positive payment quorum and at least two slots in an epoch.

Each registry of the state must hold at most 2^40 entries. -/
theorem reachable_builderWithdrawalsInside (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (gloas : .glamsterdam ≤ x.fork) (validatorsFit : x.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (x.state.builders gloas).data.size ≤ 2 ^ 40) :
    BuilderWithdrawalsInside x.state gloas :=
  (run.paymentFacts positive twoSlots genesis (fun _ => validatorsFit) (fun _ => buildersFit)
    gloas).builderWithdrawalsInside

end EthLib.Consensus
