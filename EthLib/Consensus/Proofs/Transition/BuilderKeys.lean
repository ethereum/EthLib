module

public import EthLib.Consensus.Proofs.Transition.BuilderRegistry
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
import Mathlib.Data.List.Nodup

/-!
# Proofs: every builder key passes key validation, and no two builders share a key

A run that ends before PQ keeps each law of the builder keys that a new key keeps.

With the BLS checks, it keeps every key valid.

With any checks, it keeps the keys distinct.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A law of lists of builder keys that a new key keeps.

The empty list meets it.

A key that the list lacks, with a deposit signature that the check accepts, keeps it.

That holds whether the key replaces one at a position or comes at the end. -/
structure BuilderKeyLaw (config : Config) (checks : SignatureChecks)
    (law : List BLSPubkey → Prop) : Prop where
  /-- The empty list meets the law. -/
  nil : law []
  /-- A new key with an accepted deposit signature keeps the law in place of the key at `i`. -/
  replaced {keys : List BLSPubkey} {key : BLSPubkey} {domainType : DomainType}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature} (i : Nat) :
    law keys → key ∉ keys →
    isValidDepositMessageSignature config checks domainType key withdrawalCredentials amount
      signature = .ok true →
    law (keys.set i key)
  /-- A new key with an accepted deposit signature keeps the law at the end. -/
  appended {keys : List BLSPubkey} {key : BLSPubkey} {domainType : DomainType}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature} :
    law keys → key ∉ keys →
    isValidDepositMessageSignature config checks domainType key withdrawalCredentials amount
      signature = .ok true →
    law (keys ++ [key])

/-- The keys of the builder registry, in order, meet a law; a state before Gloas has none. -/
def BuilderKeysHold (law : List BLSPubkey → Prop) (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork, law (builderKeys state gloas)

namespace BuilderKeysHold

variable {law : List BLSPubkey → Prop}

/-- A state before Gloas meets every law. -/
theorem of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysHold law state :=
  fun gloas => absurd gloas (Nat.not_le_of_lt early)

/-- A state with the same key at each position of the registry keeps the law. -/
theorem of_keys {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (keys : ∀ gloas : .glamsterdam ≤ fork, ∀ i : Nat,
      ((after.builders gloas).data[i]?).map (·.pubkey) =
        ((state.builders gloas).data[i]?).map (·.pubkey)) :
    BuilderKeysHold law after := by
  intro gloas
  have same : builderKeys after gloas = builderKeys state gloas :=
    List.ext_getElem? fun i => by
      simp only [builderKeys, List.getElem?_map, Array.getElem?_toList, keys gloas i]
  rw [same]
  exact held gloas

/-- A state with the same builders keeps the law. -/
theorem of_eq {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (builders : after.builders = state.builders) : BuilderKeysHold law after :=
  held.of_keys fun _ _ => by rw [builders]

/-- Writing a builder with the key it had keeps the law. -/
theorem putBuilder_same {state : BeaconState preset fork} (held : BuilderKeysHold law state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (same : builder.pubkey = ((state.builders gloas).data[index]).pubkey) :
    BuilderKeysHold law (state.putBuilder gloas index inside builder) :=
  held.of_keys fun _ i => by
    by_cases here : index = i
    · subst here
      simp [BeaconState.putBuilder, Array.getElem?_eq_getElem inside, same]
    · simp [BeaconState.putBuilder, here]

/-- Adding a builder with a new key and an accepted deposit signature keeps a law of new keys. -/
theorem addBuilderToRegistry
    -- The law holds for the empty list and is kept by each new key with an accepted signature.
    (lawful : BuilderKeyLaw config checks law)
    {state after : BeaconState preset fork}
    -- The builder keys of `state` meet the law.
    (held : BuilderKeysHold law state)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- These are the fields of the new builder and of its deposit message.
    {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    {domainType : DomainType} {withdrawalCredentials : Bytes32} {depositAmount : Gwei}
    {signature : BLSSignature}
    -- The key is that of no builder of `state`.
    (unknown : findBuilderByPubkey state gloas pubkey = none)
    -- The check accepts the deposit signature of the key.
    (signed : isValidDepositMessageSignature config checks domainType pubkey withdrawalCredentials
      depositAmount signature = .ok true)
    -- Adding the builder to the registry of `state` succeeds with the state `after`.
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    -- The builder keys of `after` meet the law.
    BuilderKeysHold law after := by
  have fresh := findBuilderByPubkey_eq_none_iff.mp unknown
  unfold Consensus.addBuilderToRegistry at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, computed⟩ := computed
  split at computed
  · -- The key replaces the one at a reused position.
    cases computed
    intro _
    simpa [builderKeys, BeaconState.putBuilder, Array.toList_set, List.map_set] using
      lawful.replaced _ (held gloas) fresh signed
  · -- The key comes at the end.
    cases computed
    intro _
    simpa [builderKeys, Array.toList_push] using lawful.appended (held gloas) fresh signed

/-- A step of the registry keeps a law of new keys, since only a new key joins it. -/
theorem _root_.EthLib.Consensus.BuilderKeyLaw.of_registryStep
    -- The law holds for the empty list and is kept by each new key with an accepted signature.
    (lawful : BuilderKeyLaw config checks law) {epoch : Epoch} {before after : Array Builder}
    -- A step leads from the builders `before` to the builders `after`.
    (step : BuilderRegistryStep config checks epoch before after)
    -- The keys of `before` meet the law.
    (held : law (before.toList.map (·.pubkey))) :
    -- The keys of `after` meet the law.
    law (after.toList.map (·.pubkey)) := by
  obtain ⟨deposited, deposits, kept⟩ := step
  -- A registration holds the key, so the same registrations keep the law.
  have registered {one two : Array Builder}
      (same : two.map Builder.registration = one.map Builder.registration)
      (held : law (one.toList.map (·.pubkey))) : law (two.toList.map (·.pubkey)) := by
    have keys := congrArg (fun builders => builders.toList.map (·.pubkey)) same
    simp only [Array.toList_map, List.map_map] at keys
    exact Eq.mpr (congrArg law keys) held
  refine registered kept ?_
  clear kept
  induction deposits with
  | refl => exact held
  | tail _ step ih =>
    cases step with
    | replaced _ _ joins =>
      obtain ⟨_, _, -, accepted⟩ := joins.accepted
      simpa [Array.toList_set, List.map_set] using lawful.replaced _ ih joins.fresh accepted
    | added joins =>
      obtain ⟨_, _, -, accepted⟩ := joins.accepted
      simpa [Array.toList_push] using lawful.appended ih joins.fresh accepted
    | toppedUp _ same _ _ => exact registered (by grind) ih

/-- Before PQ, a builder deposit request keeps a law of new keys. -/
theorem processBuilderDepositRequest (lawful : BuilderKeyLaw config checks law)
    {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (beforePq : fork < .pq) {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BuilderKeysHold law after := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt beforePq
  unfold Consensus.processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact held
  -- Before PQ the key is the one of the request.
  simp only [notPq, applyBuilderDeposit,
    depositRegistryKey, ↓reduceIte, false_and, bind_pure] at computed
  split at computed
  · -- A new key joins only when the check accepts its signature, in the builder deposit domain.
    rename_i unknown
    simp only [bind_ok_iff] at computed
    obtain ⟨accepted, acceptedOk, computed⟩ := computed
    split at computed
    · rename_i yes
      subst yes
      exact held.addBuilderToRegistry lawful unknown acceptedOk computed
    · cases computed
      exact held
  · -- A known key keeps its builder, with a new balance and withdrawable epoch.
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.putBuilder_same _ rfl

/-- A builder exit request keeps the law. -/
theorem processBuilderExitRequest {state after : BeaconState preset fork}
    (held : BuilderKeysHold law state) {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderKeysHold law after :=
  held.of_keys fun _ i => by
    simpa [Function.comp_def, Builder.registration] using
      congrArg (fun builders => (builders[i]?).map (·.pubkey))
        (map_registration_processBuilderExitRequest computed)

/-- Before PQ, the payload of the parent keeps a law of new keys. -/
theorem processParentExecutionPayload (lawful : BuilderKeyLaw config checks law)
    {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (beforePq : fork < .pq) {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BuilderKeysHold law after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, exitedOk, -, rfl⟩
  · exact held
  -- The payment and the requests of validators keep the builders.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have consolidated := (held.of_eq (settleParentPayment_builders settledOk)).of_eq frame.builders
  -- The requests of builders keep the law one at a time.
  have deposited := foldlM_ok_invariant (BuilderKeysHold law)
    (fun _ _ _ before ok => before.processBuilderDepositRequest lawful beforePq ok) consolidated
    buildersOk
  -- Before PQ the voluntary exits do not run.
  rw [processParentVoluntaryExits_of_lt_pq beforePq, Except.ok.injEq] at exitedOk
  subst exitedOk
  exact (foldlM_ok_invariant (BuilderKeysHold law)
    (fun _ _ _ before ok => before.processBuilderExitRequest ok) deposited exitsOk).of_eq rfl

/-- Before PQ, a block keeps a law of new keys. -/
theorem processBlock (lawful : BuilderKeyLaw config checks law)
    {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (beforePq : fork < .pq) {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    BuilderKeysHold law after := by
  refine if gloas : .glamsterdam ≤ fork then ?_ else of_lt after (Nat.lt_of_not_le gloas)
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, payload, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, afterFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  have parentedHeld := held.processParentExecutionPayload lawful beforePq parentOk
  -- The header writes no builder.
  have headedHeld : BuilderKeysHold law headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact parentedHeld.of_eq rfl
  -- The withdrawals write only balances of builders.
  have withdrawnHeld : BuilderKeysHold law withdrawn :=
    headedHeld.of_keys fun gloas' i =>
      processWithdrawals_builderKeys (gloas := gloas') withdrawnOk i
  have biddedHeld := withdrawnHeld.of_eq (processExecutionPayloadBid_builders gloas biddedOk)
  have votedHeld := biddedHeld.of_eq votedFrame.builders
  have operatedHeld := votedHeld.of_eq (processOperations_builders gloas operatedOk)
  exact operatedHeld.of_eq afterFrame.builders

/-- Onboarding one pending deposit keeps a law of new keys. -/
theorem onboardDeposit (lawful : BuilderKeyLaw config checks law)
    {validatorKeys : List BLSPubkey}
    {pair after : BeaconState preset .glamsterdam × Array PendingDeposit} {deposit : PendingDeposit}
    (held : BuilderKeysHold law pair.1)
    (computed : onboardDeposit config checks validatorKeys pair deposit = .ok after) :
    BuilderKeysHold law after.1 := by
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
  · -- A new key joins only when the check accepts its signature, in the deposit domain.
    rename_i unknown
    obtain ⟨accepted, acceptedOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i yes
      subst yes
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.addBuilderToRegistry lawful unknown acceptedOk addedOk
    -- Otherwise the deposit stays in the queue or is dropped, and the state is kept.
    · split at computed
      · cases computed
        exact held
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      split at computed <;> cases computed <;> exact held

/-- The upgrade to Gloas meets a law of new keys. -/
theorem upgradeToGloas (lawful : BuilderKeyLaw config checks law)
    {pre : BeaconState preset .fusaka} {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) : BuilderKeysHold law after := by
  simp only [Consensus.upgradeToGloas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨root, -, window, -, onboarded⟩ := computed
  unfold onboardBuildersFromPendingDeposits at onboarded
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp onboarded
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  -- The registry starts empty, and each pending deposit keeps the law.
  have empty : BuilderKeysHold law
      { upgradeGloasFields config pre root with ptcWindow := fun _ => window } := by
    intro gloas
    simpa [builderKeys, upgradeGloasFields] using lawful.nil
  have onboardedHeld := foldlM_ok_invariant (fun pair => BuilderKeysHold law pair.1)
    (fun _ _ _ before ok => before.onboardDeposit lawful ok) empty foldedOk
  exact onboardedHeld.of_eq rfl

/-- An upgrade to a fork before PQ keeps a law of new keys. -/
theorem upgradeNext (lawful : BuilderKeyLaw config checks law) {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (held : BuilderKeysHold law pre.state) (computed : upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .pq) :
    BuilderKeysHold law post.val.state := by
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
    exact upgradeToGloas lawful upgraded
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro _
    exact held (show Fork.glamsterdam ≤ .glamsterdam by decide)
  -- The upgrade from Heze is to PQ, which the bound rules out.
  · obtain ⟨_, -, rfl⟩ := computed
    exact absurd beforePq (Nat.lt_irrefl _)

/-- A step to a state before PQ keeps a law of new keys. -/
theorem step (lawful : BuilderKeyLaw config checks law) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (held : BuilderKeysHold law x.state) (beforePq : y.fork < .pq) :
    BuilderKeysHold law y.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- A slot keeps the builders, and each upgrade keeps the law.
    have slot : BuilderKeysHold law advanced :=
      held.of_keys fun gloas _ => by rw [advanceSlot_builders gloas advancedOk]
    exact processUpgrades_induction_within (property := fun u => BuilderKeysHold law u.state)
      (fun before stepOk early => before.upgradeNext lawful stepOk early) slot upgraded
      (.of_lt_pq beforePq)
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact held.processBlock lawful beforePq blockRun.processedOk

end BuilderKeysHold

/-- A run keeps a law of new keys.

A key joins the registry only through a deposit for that key whose signature the check accepts.

It joins only when no builder has it, and every other step keeps the key at each position.

Its start must meet the law, as every state before Gloas does.

Its end must be before PQ, where a deposit checks no signature. -/
theorem Run.builderKeysHold {law : List BLSPubkey → Prop}
    (lawful : BuilderKeyLaw config checks law)
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (start : BuilderKeysHold law x.state) (beforePq : y.fork < .pq) :
    BuilderKeysHold law y.state := by
  induction run with
  | nil => exact start
  | snoc _ step ih =>
    have middle := Nat.lt_of_le_of_lt
      (fork_le_of_chainSteps (Relation.ReflTransGen.single step.chainStep)) beforePq
    exact BuilderKeysHold.step lawful step (ih middle) beforePq

/-- Each key of a list passes key validation. -/
def KeysPassValidation (keys : List BLSPubkey) : Prop :=
  ∀ key ∈ keys, ∃ point, G1.keyValidatePoint key.bytes = .ok point

/-- With the BLS checks, a new key keeps the keys valid, since its signature verifies under it. -/
theorem BuilderKeyLaw.keysPassValidation : BuilderKeyLaw config .bls KeysPassValidation where
  nil := by simp [KeysPassValidation]
  replaced _ held _ signed key member := by
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact held key old
    · exact keyValidatePoint_of_isValidDepositMessageSignature signed
  appended held _ signed key member := by
    rcases List.mem_append.mp member with old | single
    · exact held key old
    · rw [List.mem_singleton.mp single]
      exact keyValidatePoint_of_isValidDepositMessageSignature signed

/-- Every key of the builder registry passes key validation; a state before Gloas has none. -/
def BuilderKeysValid (state : BeaconState preset fork) : Prop :=
  BuilderKeysHold KeysPassValidation state

namespace BuilderKeysValid

/-- The keys are valid exactly when the key of each builder of the registry passes validation. -/
theorem iff_forall_mem {state : BeaconState preset fork} :
    BuilderKeysValid state ↔
      ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data,
        ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point := by
  simp [BuilderKeysValid, BuilderKeysHold, builderKeys, KeysPassValidation]

/-- A state before Gloas has valid builder keys. -/
theorem of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysValid state :=
  BuilderKeysHold.of_lt state early

/-- A state with the same key at each position of the registry keeps the validity. -/
theorem of_keys {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (keys : ∀ gloas : .glamsterdam ≤ fork, ∀ i : Nat,
      ((after.builders gloas).data[i]?).map (·.pubkey) =
        ((state.builders gloas).data[i]?).map (·.pubkey)) :
    BuilderKeysValid after :=
  BuilderKeysHold.of_keys held keys

/-- A state with the same builders keeps their validity. -/
theorem of_eq {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (builders : after.builders = state.builders) : BuilderKeysValid after :=
  BuilderKeysHold.of_eq held builders

/-- Writing a builder with a valid key at a position keeps the validity. -/
theorem putBuilder {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (valid : ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) := by
  rw [iff_forall_mem] at held ⊢
  intro gloas' member found
  rcases Array.mem_or_eq_of_mem_set (w := inside) found with old | rfl
  · exact held gloas' _ old
  · exact valid

/-- Writing a builder with the key it had keeps the validity. -/
theorem putBuilder_same {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (same : builder.pubkey = ((state.builders gloas).data[index]).pubkey) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) :=
  BuilderKeysHold.putBuilder_same held inside same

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
    rw [iff_forall_mem] at held ⊢
    intro gloas' builder member
    rcases Array.mem_push.mp member with old | rfl
    · exact held gloas' builder old
    · exact valid

/-- Before PQ, with the BLS checks, a builder deposit request keeps the validity. -/
theorem processBuilderDepositRequest {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) (beforePq : fork < .pq) {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config .bls state gloas request = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processBuilderDepositRequest BuilderKeyLaw.keysPassValidation held beforePq
    computed

/-- A builder exit request keeps the validity. -/
theorem processBuilderExitRequest {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processBuilderExitRequest held computed

/-- Before PQ, with the BLS checks, the payload of the parent keeps the validity. -/
theorem processParentExecutionPayload {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) (beforePq : fork < .pq) {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config .bls state gloas body = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processParentExecutionPayload BuilderKeyLaw.keysPassValidation held beforePq
    computed

/-- Before PQ, with the BLS checks, a block keeps the validity. -/
theorem processBlock {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (beforePq : fork < .pq)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config .bls engine state block = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processBlock BuilderKeyLaw.keysPassValidation held beforePq computed

/-- With the BLS checks, onboarding one pending deposit keeps the validity. -/
theorem onboardDeposit {validatorKeys : List BLSPubkey}
    {pair after : BeaconState preset .glamsterdam × Array PendingDeposit} {deposit : PendingDeposit}
    (held : BuilderKeysValid pair.1)
    (computed : onboardDeposit config .bls validatorKeys pair deposit = .ok after) :
    BuilderKeysValid after.1 :=
  BuilderKeysHold.onboardDeposit BuilderKeyLaw.keysPassValidation held computed

/-- With the BLS checks, the upgrade to Gloas makes every builder key valid. -/
theorem upgradeToGloas {pre : BeaconState preset .fusaka} {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config .bls pre = .ok after) : BuilderKeysValid after :=
  BuilderKeysHold.upgradeToGloas BuilderKeyLaw.keysPassValidation computed

/-- With the BLS checks, an upgrade to a fork before PQ keeps the validity. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (held : BuilderKeysValid pre.state) (computed : upgradeNext config .bls pre = .ok post)
    (beforePq : post.val.fork < .pq) : BuilderKeysValid post.val.state :=
  BuilderKeysHold.upgradeNext BuilderKeyLaw.keysPassValidation held computed beforePq

/-- With the BLS checks, a step to a state before PQ keeps the validity. -/
theorem step {x y : ForkedBeaconState preset} (step : Step config .bls x y)
    (held : BuilderKeysValid x.state) (beforePq : y.fork < .pq) : BuilderKeysValid y.state :=
  BuilderKeysHold.step BuilderKeyLaw.keysPassValidation step held beforePq

end BuilderKeysValid

/-- With the BLS checks, a run keeps every builder key valid.

Its start must have valid builder keys, as every state before Gloas has.

Its end must be before PQ. -/
theorem Run.builderKeysValid {x y : ForkedBeaconState preset} (run : Run config .bls x y)
    (start : BuilderKeysValid x.state) (beforePq : y.fork < .pq) : BuilderKeysValid y.state :=
  run.builderKeysHold BuilderKeyLaw.keysPassValidation start beforePq

/-- A new key keeps the keys distinct, since the list lacks it. -/
theorem BuilderKeyLaw.nodup : BuilderKeyLaw config checks List.Nodup where
  nil := List.nodup_nil
  replaced _ held fresh _ := List.Nodup.set held fresh
  appended held fresh _ := by
    refine List.nodup_append.mpr ⟨held, by simp, ?_⟩
    intro key member other single same
    rw [List.mem_singleton.mp single] at same
    exact fresh (same ▸ member)

/-- No two builders of the registry share a key; a state before Gloas has no builders.

A builder may still share its key with a validator.

The two registries are keyed independently. -/
def BuilderKeysDistinct (state : BeaconState preset fork) : Prop :=
  BuilderKeysHold List.Nodup state

/-- A state before Gloas has distinct builder keys. -/
theorem BuilderKeysDistinct.of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysDistinct state :=
  BuilderKeysHold.of_lt state early

/-- With any checks, a run keeps the builder keys distinct.

Its start must have distinct builder keys, as every state before Gloas has.

Its end must be before PQ. -/
theorem Run.builderKeysDistinct {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (start : BuilderKeysDistinct x.state) (beforePq : y.fork < .pq) : BuilderKeysDistinct y.state :=
  run.builderKeysHold BuilderKeyLaw.nodup start beforePq

end EthLib.Consensus
