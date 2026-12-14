module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradePq.Validators
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.DepositPubkey
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.UpgradePq.Builders

/-!
# Proofs: registration selection and distinct validator keys at PQ

The upgrade rewrites validator keys and selects the last eligible registration for each owner.

Heze keeps the PQ registrations free of two equal keys.

The upgrade drops a registration of the legacy key of a validator.

Validator keys stay distinct along a run from genesis unless two BLS keys derive one legacy key.

Those BLS keys give a collision in the 36-byte output of SHAKE256.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## Selection of PQ registrations -/

/-- Replacing an entry preserves the last match if a later entry matches or both entries fail. -/
private theorem findRev?_eq_of_replace {α : Type} (p : α → Bool) (earlier suffix : List α)
    (old new : α) (keep : (p old = false ∧ p new = false) ∨ ∃ x ∈ suffix, p x = true) :
    (earlier ++ new :: suffix).findRev? p = (earlier ++ old :: suffix).findRev? p := by
  cases found : suffix.reverse.find? p with
  | some _ =>
    simp [List.findRev?_eq_find?_reverse, List.reverse_append, List.find?_append, found]
  | none =>
    have misses : p old = false ∧ p new = false := by
      rcases keep with misses | ⟨x, member, hit⟩
      · exact misses
      · have member' : x ∈ suffix.reverse := by simpa using member
        exact False.elim ((List.find?_eq_none.mp found x member') hit)
    simp [List.findRev?_eq_find?_reverse, List.reverse_append, List.find?_append, found,
      misses.1, misses.2]

/-- Changing a validator registration's data preserves every lookup if a later one supersedes it. -/
theorem validatorPqData_getElem?_eq_of_shadowed {pre updated : BeaconState preset .hegota}
    {earlier suffix : List ValidatorPQRegistration} {old : ValidatorPQRegistration}
    {data : Vector UInt8 72}
    (original : (pre.validatorPqRegistrations (by decide)).data =
      (earlier ++ old :: suffix).toArray)
    (shadowed : ∃ later ∈ suffix, later.validatorIndex = old.validatorIndex ∧
      !(pre.validators.data.any fun v =>
        (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey later.pqData))
    (replaced : (updated.validatorPqRegistrations (by decide)).data =
      (earlier ++ ⟨old.validatorIndex, data⟩ :: suffix).toArray)
    (validators : updated.validators = pre.validators) (index : ValidatorIndex) :
    (validatorPqData updated)[index]? = (validatorPqData pre)[index]? := by
  obtain ⟨later, member, owner, eligible⟩ := shadowed
  rw [validatorPqData_getElem?, validatorPqData_getElem?, replaced, original, validators]
  simp only [Array.findRev?_eq_find?_reverse, ← Array.find?_toList, Array.toList_reverse,
    ← List.findRev?_eq_find?_reverse]
  congr 1
  apply findRev?_eq_of_replace
  by_cases same : old.validatorIndex = index
  · exact .inr ⟨later, member, by simp [owner, same, eligible]⟩
  · exact .inl ⟨by simp [same], by simp [same]⟩

/-- Changing a builder registration's data preserves the builders if a later one supersedes it. -/
theorem computeBuilders_eq_of_shadowed {pre updated : BeaconState preset .hegota}
    {earlier suffix : List BuilderPQRegistration} {old : BuilderPQRegistration} {data : Bytes36}
    (original : (pre.builderPqRegistrations (by decide)).data = (earlier ++ old :: suffix).toArray)
    (shadowed : ∃ later ∈ suffix, later.builderPubkey = old.builderPubkey ∧
      !((pre.builders (by decide)).data.any fun b =>
        (computeLegacyXmssPubkey b.pubkey.bytes).bytes == later.pqData))
    (replaced : (updated.builderPqRegistrations (by decide)).data =
      (earlier ++ ⟨old.builderPubkey, data⟩ :: suffix).toArray)
    (builders : updated.builders = pre.builders)
    (epoch : getCurrentEpoch updated = getCurrentEpoch pre) :
    computeBuilders updated = computeBuilders pre := by
  obtain ⟨later, member, owner, eligible⟩ := shadowed
  have selected (builder : Builder) :
      (getBuilderPqRegistrations updated).findRev? (·.builderPubkey == builder.pubkey) =
        (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == builder.pubkey) := by
    unfold getBuilderPqRegistrations
    rw [replaced, original, builders]
    simp only [Array.findRev?_eq_find?_reverse, ← Array.find?_toList, Array.toList_reverse,
      Array.toList_filter, ← List.filter_reverse, List.find?_filter,
      ← List.findRev?_eq_find?_reverse]
    apply findRev?_eq_of_replace
    by_cases same : old.builderPubkey = builder.pubkey
    · refine .inr ⟨later, member, ?_⟩
      simp only [owner, same, beq_self_eq_true, Array.contains_map]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Array.any_eq_false, beq_iff_eq] at eligible
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Array.any_eq_false, beq_iff_eq,
        decide_eq_true_eq, and_true]
      intro i inside equal
      exact eligible i inside (congrArg XMSSPubkey.bytes equal).symm
    · exact .inl ⟨by simp [same], by simp [same]⟩
  simp only [computeBuilders, builders, epoch]
  congr 1
  apply Array.map_congr_left
  intro builder _
  rw [selected builder]

/-- The migrated leanXMSS keys are equal exactly when the selected keys are equal.

Equal registered keys give equal request keys. -/
theorem upgradeToPq_xmssPubkey_eq_iff_of_selected {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} {position i : Nat} {validator : Validator} {old : Builder}
    {data : Vector UInt8 72} {registration : BuilderPQRegistration}
    (upgraded : upgradeToPq config pre = .ok post)
    (found : pre.validators.data[position]? = some validator)
    (validatorSelected : (validatorPqData pre)[position.toUInt64]? = some data)
    (builderFound : (pre.builders (by decide)).data[i]? = some old)
    (builderSelected : ((pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
      r.builderPubkey == old.pubkey && !((pre.builders (by decide)).data.any fun b =>
        (computeLegacyXmssPubkey b.pubkey.bytes).bytes == r.pqData)) = some registration) :
    ∃ migrated builder, post.validators.data[position]? = some migrated ∧
      (post.builders (by decide)).data[i]? = some builder ∧
      (migrated.xmssPubkey = builder.xmssPubkey ↔ pqKey data = registration.pqData) ∧
      (pqKey data = registration.pqData → migrated.pubkey = builder.pubkey) := by
  obtain ⟨migrated, migratedFound, holds⟩ := upgradeToPq_validator upgraded found
  obtain ⟨inside, entry⟩ := Array.getElem?_eq_some_iff.mp builderFound
  have oldAt : (pre.builders (by decide)).data[(⟨i, inside⟩ : Fin _)] = old := entry
  have selectedAt : ((pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
      r.builderPubkey == ((pre.builders (by decide)).data[(⟨i, inside⟩ : Fin _)]).pubkey &&
        !((pre.builders (by decide)).data.any fun b =>
          (computeLegacyXmssPubkey b.pubkey.bytes).bytes == r.pqData)) = some registration := by
    rw [oldAt]
    exact builderSelected
  have builderAt := (upgradeToPq_builders upgraded).2 ⟨i, inside⟩
  simp only [selectedAt] at builderAt
  unfold PqMigrated at holds
  rw [validatorSelected] at holds
  subst holds
  refine ⟨_, _, migratedFound, builderAt, ⟨?_, ?_⟩, ?_⟩
  · exact congrArg XMSSPubkey.bytes
  · exact congrArg XMSSPubkey.mk
  · intro equal
    exact congrArg (fun key => requestPubkey ⟨key⟩) equal

/-! ## The keys after the upgrade to PQ -/

/-- Two different BLS keys of the list derive one legacy leanXMSS key.

The legacy key is SHAKE256 at 36 bytes of the BLS key and one domain byte.

So this is a collision of it. -/
def LegacyKeyCollision (keys : List BLSPubkey) : Prop :=
  ∃ one ∈ keys, ∃ other ∈ keys, one ≠ other ∧
    computeLegacyXmssPubkey one.bytes = computeLegacyXmssPubkey other.bytes

/-- An index with PQ data has a registration that gives it that data.

Its key is the legacy key of no validator of the state. -/
theorem validatorPqData_getElem?_eq_some {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {data : Vector UInt8 72}
    (found : (validatorPqData pre)[index]? = some data) :
    ∃ registration ∈ (pre.validatorPqRegistrations ⟨Nat.le_refl _, by decide⟩).data,
      registration.validatorIndex = index ∧ registration.pqData = data ∧
        ∀ validator ∈ pre.validators.data,
          (computeLegacyXmssPubkey validator.pubkey.bytes).bytes ≠ pqKey data := by
  rw [validatorPqData_getElem?] at found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [Array.findRev?_eq_find?_reverse] at hr
  have holds := Array.find?_some hr
  have member := Array.mem_reverse.mp (Array.mem_of_find?_eq_some hr)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Array.any_eq_false] at holds
  refine ⟨r, member, holds.1, rfl, fun validator inside same => ?_⟩
  obtain ⟨i, small, rfl⟩ := Array.mem_iff_getElem.mp inside
  exact holds.2 i small same

/-- A migrated validator holds the request form of its registered key, or of its legacy key. -/
private theorem PqMigrated.pubkey_cases {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {validator migrated : Validator}
    (holds : PqMigrated config pre index validator migrated) :
    (∃ data, (validatorPqData pre)[index]? = some data ∧
        migrated.pubkey = requestPubkey ⟨pqKey data⟩) ∨
      ((validatorPqData pre)[index]? = none ∧
        migrated.pubkey = requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)) := by
  unfold PqMigrated at holds
  split at holds
  · rename_i data found
    subst holds
    exact .inl ⟨data, found, rfl⟩
  · rename_i found
    obtain ⟨-, rfl⟩ := holds
    exact .inr ⟨found, rfl⟩

/-- The PQ upgrade preserves distinct validator keys unless two BLS keys derive one legacy key.

It assumes distinct validator keys before the upgrade and distinct keys in the registrations.

The proof uses only the distinct key condition from the registration hypothesis.

Two BLS keys that derive one legacy key give a SHAKE256 collision at 36 bytes. -/
theorem upgradeToPq_pubkeysDistinct {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    (distinct : PubkeysDistinct pre)
    (registrations : PqRegistrationsDistinct pre ⟨Nat.le_refl _, by decide⟩) :
    PubkeysDistinct after ∨ LegacyKeyCollision (validatorKeys pre) := by
  by_cases collision : LegacyKeyCollision (validatorKeys pre)
  · exact .inr collision
  refine .inl ?_
  obtain ⟨validators, _, _, _, _, computedValidators, _, _, _, _, shape⟩ :=
    upgradeToPq_ok_iff.mp computed
  have same : after.validators.data = validators := by rw [shape]; rfl
  obtain ⟨size, bound, migrated⟩ := computeValidators_ok computedValidators
  -- Two positions before the upgrade hold different keys.
  have before : ∀ p q (hp : p < pre.validators.data.size) (hq : q < pre.validators.data.size),
      p < q → pre.validators.data[p].pubkey ≠ pre.validators.data[q].pubkey := by
    intro p q hp hq lt
    have := List.pairwise_iff_getElem.mp distinct p q (by simpa [validatorKeys] using hp)
      (by simpa [validatorKeys] using hq) lt
    simpa [validatorKeys] using this
  -- A registered key is the key of one registration, which names its validator.
  have owner : ∀ p (_ : p < pre.validators.data.size) data,
      (validatorPqData pre)[p.toUInt64]? = some data →
        ∃ r ∈ (pre.validatorPqRegistrations ⟨Nat.le_refl _, by decide⟩).data.toList,
          r.validatorIndex = p.toUInt64 ∧ r.pqData = data ∧
            ∀ (q : Nat) (hq : q < pre.validators.data.size),
              (⟨pqKey data⟩ : XMSSPubkey) ≠
                computeLegacyXmssPubkey pre.validators.data[q].pubkey.bytes := by
    intro p _ data found
    obtain ⟨r, member, index, rData, fresh⟩ := validatorPqData_getElem?_eq_some found
    refine ⟨r, Array.mem_toList_iff.mpr member, index, rData, fun q hq equal => ?_⟩
    exact fresh _ (Array.getElem_mem hq) (congrArg XMSSPubkey.bytes equal).symm
  unfold PubkeysDistinct validatorKeys
  rw [same, List.Nodup, List.pairwise_iff_getElem]
  intro p q hp hq lt equal
  simp only [List.length_map, Array.length_toList] at hp hq
  simp only [List.getElem_map, Array.getElem_toList] at equal
  have hp' : p < pre.validators.data.size := size ▸ hp
  have hq' : q < pre.validators.data.size := size ▸ hq
  rcases (migrated p hp').pubkey_cases with ⟨dp, foundP, keyP⟩ | ⟨foundP, keyP⟩ <;>
    rcases (migrated q hq').pubkey_cases with ⟨dq, foundQ, keyQ⟩ | ⟨foundQ, keyQ⟩ <;>
    rw [keyP, keyQ] at equal <;> have inner := requestPubkey_injective equal
  · -- Two registered validators hold the keys of two registrations with different owners.
    obtain ⟨rp, memberP, indexP, dataP, -⟩ := owner p hp' dp foundP
    obtain ⟨rq, memberQ, indexQ, dataQ, -⟩ := owner q hq' dq foundQ
    have keys : pqKey rp.pqData = pqKey rq.pqData := by
      rw [dataP, dataQ]
      exact congrArg XMSSPubkey.bytes inner
    have sameR := List.inj_on_of_nodup_map registrations.1 memberP memberQ keys
    have indices : p.toUInt64 = q.toUInt64 := by rw [← indexP, ← indexQ, sameR]
    have := congrArg UInt64.toNat indices
    rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · -- A registered key is the legacy key of no validator.
    obtain ⟨-, -, -, -, notLegacy⟩ := owner p hp' dp foundP
    exact notLegacy q hq' inner
  · obtain ⟨-, -, -, -, notLegacy⟩ := owner q hq' dq foundQ
    exact notLegacy p hp' inner.symm
  · -- Two unregistered validators hold different keys, which derive different legacy keys.
    refine collision ⟨_, ?_, _, ?_, before p q hp' hq' lt, inner⟩
    · exact List.mem_map.mpr ⟨_, Array.getElem_mem_toList hp', rfl⟩
    · exact List.mem_map.mpr ⟨_, Array.getElem_mem_toList hq', rfl⟩

/-! ## The PQ registrations along a run -/

/-- One slot keeps the PQ registrations free of two equal keys and of two equal owners. -/
theorem advanceSlot_pqRegistrationsDistinct {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) (heze : .hegota ≤ fork ∧ fork < .pq)
    (distinct : PqRegistrationsDistinct state heze) : PqRegistrationsDistinct after heze := by
  obtain ⟨⟨next, -, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps computed
  have first := (frame_processSlot cachedOk).pqRegistrationsDistinct heze distinct
  -- The epoch step is justification, which writes only checkpoints, then an epoch frame.
  obtain ⟨_, epochedOk⟩ | ⟨_, rfl⟩ := epochIfLast_cases epochedOk
  · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    have same : PqRegistrationsDistinct justified heze := by
      rw [processJustificationAndFinalization_eq justifiedOk]
      exact first
    exact frame.pqRegistrationsDistinct heze same
  · exact first

/-- An upgrade to Heze starts with no PQ registration, and no other upgrade reaches Heze. -/
theorem upgradeNext_pqRegistrationsDistinct {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post)
    (heze : .hegota ≤ post.val.fork ∧ post.val.fork < .pq) :
    PqRegistrationsDistinct post.val.state heze := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 | dencun | pectra | fusaka =>
    -- These upgrades end before Heze.
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd heze.1 (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd heze.1 (by dsimp only; decide)
  case glamsterdam =>
    -- From Gloas, the upgrade to Heze starts both lists of registrations empty.
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    simp [PqRegistrationsDistinct, upgradeHezeFields]
  case hegota =>
    -- The upgrade from Heze reaches PQ, where the state holds no registration.
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd heze.2 (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- A run from genesis keeps the PQ registrations free of two equal keys and of two equal owners.
-/
theorem Run.pqRegistrationsDistinct {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g) :
    ∀ heze, PqRegistrationsDistinct a.state heze := by
  induction run with
  | nil => intro heze; exact absurd heze.1 (by rw [genesis.phase0]; decide)
  | snoc pre step ih =>
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      refine processUpgrades_induction (forked := ⟨_, advanced⟩)
        (property := fun s => ∀ heze, PqRegistrationsDistinct s.state heze)
        (fun _ stepOk heze => upgradeNext_pqRegistrationsDistinct stepOk heze)
        (fun heze => advanceSlot_pqRegistrationsDistinct advancedOk heze (ih heze)) upgraded
    | block engine signed due applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      exact fun heze =>
        (frame_processBlock blockRun.processedOk).pqRegistrationsDistinct heze
          (ih heze)

/-! ## The keys of the registry along a run -/

/-- A collision among some keys is a collision among more keys. -/
theorem LegacyKeyCollision.mono {keys more : List BLSPubkey} (sub : keys ⊆ more)
    (collision : LegacyKeyCollision keys) : LegacyKeyCollision more := by
  obtain ⟨one, oneIn, other, otherIn, differ, same⟩ := collision
  exact ⟨one, sub oneIn, other, sub otherIn, differ, same⟩

/-- The BLS keys from which the upgrade to PQ of a step derives legacy keys.

They are the keys of the registry after the slot, for the slot step that reaches PQ.

No other step derives a legacy key. -/
def Step.legacyKeys {before after : ForkedBeaconState preset} :
    Step config checks before after → List BLSPubkey
  | .slot _ =>
    if before.fork < .pq ∧ .pq ≤ after.fork then
      match advanceSlot config checks before.state with
      | .ok advanced => validatorKeys advanced
      | .error _ => []
    else []
  | .block .. => []

/-- The BLS keys from which the upgrade to PQ of a run derives legacy keys. -/
def Run.legacyKeys {first last : ForkedBeaconState preset} :
    Run config checks first last → List BLSPubkey
  | .nil => []
  | .snoc pre step => pre.legacyKeys ++ step.legacyKeys

/-- A run that ends before PQ derives no legacy key. -/
theorem Run.legacyKeys_eq_nil {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : last.fork < .pq) : run.legacyKeys = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    have late : ¬ (Fork.pq ≤ _) := Nat.not_le_of_lt early
    cases step <;> simp [Run.legacyKeys, Step.legacyKeys, ih middle, late]

/-- An upgrade that reaches PQ keeps the keys distinct, unless two keys derive one legacy key.

The PQ registrations before it must hold distinct keys and owners. -/
theorem upgradeNext_pubkeysDistinct_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (late : .pq ≤ post.val.fork)
    (distinct : PubkeysDistinct pre.state)
    (registrations : ∀ heze, PqRegistrationsDistinct pre.state heze) :
    PubkeysDistinct post.val.state ∨ LegacyKeyCollision (validatorKeys pre.state) := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    -- These upgrades end before PQ.
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd late (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd late (by dsimp only; decide)
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToPq_pubkeysDistinct upgraded distinct (registrations _)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- Along a run from genesis, no two validators share a key, at every fork.

Otherwise the upgrade to PQ derives one legacy key from two different keys of the registry.

The legacy key is a SHAKE256 digest of 36 bytes, so this is a collision of SHAKE256. -/
theorem Run.pubkeysDistinct_or_legacyKeyCollision {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g) :
    PubkeysDistinct a.state ∨ LegacyKeyCollision run.legacyKeys := by
  induction run with
  | nil =>
    obtain ⟨fork, state⟩ := g
    obtain ⟨_, _, _, phase0, initialized⟩ := genesis
    have early : fork < .pq := by
      change fork = .phase0 at phase0
      rw [phase0]; decide
    exact .inl (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized .refl early).2
  | @snoc middle last pre step ih =>
    rcases ih with distinct | collision
    swap
    · exact .inr (collision.mono (List.subset_append_left _ _))
    have registrations := pre.pqRegistrationsDistinct genesis
    cases step with
    | block engine signed due applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      exact .inl ((frame_processBlock blockRun.processedOk).pubkeysDistinct distinct)
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain ⟨-, advancedDistinct⟩ := keys_advanceSlot advancedOk
      -- Before PQ an upgrade keeps the keys and the registrations.
      --
      -- The upgrade to PQ keeps the keys distinct, or two keys derive one legacy key.
      obtain ⟨-, -, result⟩ := processUpgrades_induction (forked := ⟨middle.fork, advanced⟩)
        (property := fun s => middle.fork ≤ s.fork ∧
          (s.fork < .pq → validatorKeys s.state = validatorKeys advanced ∧
            ∀ heze, PqRegistrationsDistinct s.state heze) ∧
          (PubkeysDistinct s.state ∨
            (LegacyKeyCollision (validatorKeys advanced) ∧ middle.fork < .pq ∧ .pq ≤ s.fork)))
        (fun {s t} ⟨forward, kept, held⟩ (stepOk : upgradeNext config checks s = .ok t) => by
          have start := fork_lt_pq_of_upgradeNext stepOk
          obtain ⟨keys, regs⟩ := kept start
          have frame := upgradeFrame_upgradeNext stepOk
          refine ⟨Nat.le_trans forward (Nat.le_of_lt t.property), fun early => ?_, ?_⟩
          · refine ⟨(validatorKeys_eq_of_prefix_size (frame.pubkeysPrefix early)
              (upgradeNext_validators_size_eq stepOk)).trans keys, fun heze => ?_⟩
            exact upgradeNext_pqRegistrationsDistinct stepOk heze
          · rcases held with sDistinct | ⟨-, -, sLate⟩
            · by_cases early : t.val.fork < .pq
              · exact .inl (frame.pubkeysDistinct early sDistinct)
              · rcases upgradeNext_pubkeysDistinct_of_pq stepOk (Nat.le_of_not_lt early)
                    sDistinct regs with tDistinct | collision
                · exact .inl tDistinct
                · exact .inr ⟨keys ▸ collision, Nat.lt_of_le_of_lt forward start,
                    Nat.le_of_not_lt early⟩
            · exact absurd sLate (Nat.not_le_of_lt start))
        ⟨Nat.le_refl _, fun _ => ⟨rfl, fun heze =>
          advanceSlot_pqRegistrationsDistinct advancedOk heze (registrations heze)⟩,
          .inl (advancedDistinct distinct)⟩ upgraded
      rcases result with lastDistinct | ⟨collision, early, late⟩
      · exact .inl lastDistinct
      · refine .inr (collision.mono ?_)
        simp only [Run.legacyKeys, Step.legacyKeys, early, late, and_self, ↓reduceIte,
          advancedOk]
        exact List.subset_append_right _ _

end EthLib.Consensus
