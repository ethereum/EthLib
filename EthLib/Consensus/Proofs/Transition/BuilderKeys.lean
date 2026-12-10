module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Builders
import EthLib.Consensus.Proofs.Transition.DepositKeys
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: every builder key passes key validation

`Run.builderKeysValid`: with the BLS checks, a run keeps every key of the builder registry valid.

A key enters the registry only with a deposit whose signature verifies under it.

A builder deposit request checks it under the builder deposit domain.

The upgrade to Gloas checks it under the deposit domain, for each pending deposit that it onboards.

Every other step keeps the key at each position of the registry.

A state before Gloas has no builder registry, so a run from it keeps every builder key valid.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Every key of the builder registry passes key validation; a state before Gloas has none. -/
def BuilderKeysValid (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data,
    ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point

namespace BuilderKeysValid

/-- A state before Gloas has valid builder keys. -/
theorem of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysValid state :=
  fun gloas => absurd gloas (Nat.not_le_of_lt early)

/-- A state with the key of each position of the registry keeps their validity. -/
theorem of_keys {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (keys : ∀ gloas : .glamsterdam ≤ fork, ∀ i : Nat,
      ((after.builders gloas).data[i]?).map (·.pubkey) =
        ((state.builders gloas).data[i]?).map (·.pubkey)) :
    BuilderKeysValid after := by
  intro gloas builder member
  obtain ⟨i, found⟩ := Array.getElem?_of_mem member
  have same := keys gloas i
  rw [found] at same
  cases old : (state.builders gloas).data[i]? with
  | none => simp [old] at same
  | some earlier =>
    rw [old, Option.map_some, Option.map_some, Option.some.injEq] at same
    rw [same]
    exact held gloas earlier (Array.mem_of_getElem? old)

/-- A state with the same builders keeps their validity. -/
theorem of_eq {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (builders : after.builders = state.builders) : BuilderKeysValid after :=
  held.of_keys fun _ _ => by rw [builders]

/-- Writing a builder with a valid key at a position keeps the validity. -/
theorem putBuilder {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (valid : ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) := by
  intro gloas' member found
  rcases Array.mem_or_eq_of_mem_set (w := inside) found with old | rfl
  · exact held gloas' _ old
  · exact valid

/-- Writing a builder with the key it had keeps the validity. -/
theorem putBuilder_same {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (same : builder.pubkey = ((state.builders gloas).data[index]).pubkey) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) :=
  held.putBuilder inside (same ▸ held gloas _ (Array.getElem_mem inside))

/-- Adding a builder with a valid key keeps the validity. -/
theorem addBuilderToRegistry {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (valid : ∃ point, G1.keyValidatePoint pubkey.bytes = .ok point)
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    BuilderKeysValid after := by
  unfold Consensus.addBuilderToRegistry at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, computed⟩ := computed
  split at computed
  · cases computed
    exact held.putBuilder _ valid
  · cases computed
    intro gloas' builder member
    rcases Array.mem_push.mp member with old | rfl
    · exact held gloas' builder old
    · exact valid

/-- With the BLS checks, a builder deposit request keeps the validity. -/
theorem processBuilderDepositRequest {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config .bls state gloas request = .ok after) :
    BuilderKeysValid after := by
  unfold Consensus.processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact held
  split at computed
  · -- A new key joins only when the signature verifies under it.
    simp only [bind_ok_iff] at computed
    obtain ⟨accepted, acceptedOk, computed⟩ := computed
    split at computed
    · rename_i yes
      subst yes
      exact held.addBuilderToRegistry
        (keyValidatePoint_of_isValidDepositMessageSignature acceptedOk) computed
    · cases computed
      exact held
  · -- A known key keeps its builder, with a new balance and withdrawable epoch.
    dsimp only at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.putBuilder_same _ rfl

/-- A builder exit request keeps the validity. -/
theorem processBuilderExitRequest {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderKeysValid after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact held
  simp only [initiateBuilderExit, bind_ok_iff] at exited
  obtain ⟨builder, found, _, -, set⟩ := exited
  obtain ⟨inside, rfl⟩ := setBuilder_ok set
  refine held.putBuilder_same inside ?_
  have read := getBuilder_eq_ok_iff.mp found
  simp only [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
  rw [read]

/-- With the BLS checks, the payload of the parent keeps the validity. -/
theorem processParentExecutionPayload {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config .bls state gloas body = .ok after) :
    BuilderKeysValid after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, -, rfl⟩
  · exact held
  -- The payment and the requests of validators keep the builders.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have consolidated := (held.of_eq (settleParentPayment_builders settledOk)).of_eq frame.builders
  -- The requests of builders keep the validity one at a time.
  have deposited := foldlM_ok_invariant BuilderKeysValid
    (fun _ _ _ before ok => before.processBuilderDepositRequest ok) consolidated buildersOk
  exact (foldlM_ok_invariant BuilderKeysValid
    (fun _ _ _ before ok => before.processBuilderExitRequest ok) deposited exitsOk).of_eq rfl

/-- With the BLS checks, a block keeps the validity. -/
theorem processBlock {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config .bls engine state block = .ok after) :
    BuilderKeysValid after := by
  refine if gloas : .glamsterdam ≤ fork then ?_ else of_lt after (Nat.lt_of_not_le gloas)
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, payload, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, afterFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  have parentedValid := held.processParentExecutionPayload parentOk
  -- The header writes no builder.
  have headedValid : BuilderKeysValid headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact parentedValid.of_eq rfl
  -- The withdrawals write only balances of builders.
  have withdrawnValid : BuilderKeysValid withdrawn :=
    headedValid.of_keys fun gloas' i =>
      processWithdrawals_builderKeys (gloas := gloas') withdrawnOk i
  have biddedValid := withdrawnValid.of_eq (processExecutionPayloadBid_builders gloas biddedOk)
  have votedValid := biddedValid.of_eq votedFrame.builders
  have operatedValid := votedValid.of_eq (processOperations_builders gloas operatedOk)
  exact operatedValid.of_eq afterFrame.builders

/-- With the BLS checks, onboarding one pending deposit keeps the validity. -/
theorem onboardDeposit {validatorKeys : List BLSPubkey}
    {pair after : BeaconState preset .glamsterdam × Array PendingDeposit} {deposit : PendingDeposit}
    (held : BuilderKeysValid pair.1)
    (computed : onboardDeposit config .bls validatorKeys pair deposit = .ok after) :
    BuilderKeysValid after.1 := by
  obtain ⟨state, kept⟩ := pair
  dsimp only [Consensus.onboardDeposit] at computed
  split at computed
  · cases computed
    exact held
  split at computed
  · -- A known builder keeps its key, with a new balance.
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    cases computed
    exact held.putBuilder_same _ rfl
  · -- A new key joins only when the signature verifies under it.
    obtain ⟨accepted, acceptedOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i yes
      subst yes
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.addBuilderToRegistry
        (keyValidatePoint_of_isValidDepositMessageSignature acceptedOk) addedOk
    -- Otherwise the deposit stays in the queue or is dropped, and the state is kept.
    · split at computed
      · cases computed
        exact held
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      split at computed <;> cases computed <;> exact held

/-- With the BLS checks, the upgrade to Gloas makes every builder key valid. -/
theorem upgradeToGloas {pre : BeaconState preset .fusaka} {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config .bls pre = .ok after) : BuilderKeysValid after := by
  simp only [Consensus.upgradeToGloas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨root, -, window, -, onboarded⟩ := computed
  unfold onboardBuildersFromPendingDeposits at onboarded
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp onboarded
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  -- The registry starts empty, and each pending deposit keeps the validity.
  have empty : BuilderKeysValid
      { upgradeGloasFields config pre root with ptcWindow := fun _ => window } := by
    intro gloas builder member
    simp [upgradeGloasFields] at member
  have onboardedValid := foldlM_ok_invariant (fun pair => BuilderKeysValid pair.1)
    (fun _ _ _ before ok => before.onboardDeposit ok) empty foldedOk
  exact onboardedValid.of_eq rfl

/-- With the BLS checks, an upgrade keeps the validity. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (held : BuilderKeysValid pre.state) (computed : upgradeNext config .bls pre = .ok post) :
    BuilderKeysValid post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, -, rfl⟩ := computed
    exact of_lt _ (show Fork.altair < .glamsterdam by decide)
  · subst computed
    exact of_lt _ (show Fork.bellatrix < .glamsterdam by decide)
  · subst computed
    exact of_lt _ (show Fork.shapella < .glamsterdam by decide)
  · subst computed
    exact of_lt _ (show Fork.dencun < .glamsterdam by decide)
  · obtain ⟨_, -, rfl⟩ := computed
    exact of_lt _ (show Fork.pectra < .glamsterdam by decide)
  · obtain ⟨_, -, rfl⟩ := computed
    exact of_lt _ (show Fork.fusaka < .glamsterdam by decide)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToGloas upgraded
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro _ builder member
    exact held (show Fork.glamsterdam ≤ .glamsterdam by decide) builder member

/-- With the BLS checks, a step keeps the validity. -/
theorem step {x y : ForkedBeaconState preset} (step : Step config .bls x y)
    (held : BuilderKeysValid x.state) : BuilderKeysValid y.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- A slot keeps the builders, and each upgrade keeps the validity.
    have slot : BuilderKeysValid advanced :=
      held.of_keys fun gloas _ => by rw [advanceSlot_builders gloas advancedOk]
    exact processUpgrades_induction (property := fun u => BuilderKeysValid u.state)
      (fun before stepOk => before.upgradeNext stepOk) slot upgraded
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact held.processBlock blockRun.processedOk

end BuilderKeysValid

/-- With the BLS checks, a run keeps every builder key valid.

Its start must have valid builder keys, as every state before Gloas has. -/
theorem Run.builderKeysValid {x y : ForkedBeaconState preset} (run : Run config .bls x y)
    (start : BuilderKeysValid x.state) : BuilderKeysValid y.state := by
  induction run with
  | nil => exact start
  | snoc _ step ih => exact BuilderKeysValid.step step ih

end EthLib.Consensus
