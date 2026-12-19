module

public import EthLib.Consensus.BuilderApi.RequestAuth

/-!
# Proofs: the checks of a Gloas request to a builder

A request for a bid fails no check exactly when its header, data, slot and signature all hold.

A submission of preferences for a slot that has passed always fails, and leaves the store as it was.

So does a submission from a key that the builder knows is not the proposer of the slot.

So does a submission for a slot that the lookahead of a builder checking the proposer misses.

A submission for a key and slot whose preferences the store keeps leaves the store as it was.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base Cryptography.Bls Serialization.Ssz

/-- Without data agreed out of band, the agreed data is the default data of the builder's URL. -/
theorem agreedData_none (builderUrl : String) :
    agreedData none builderUrl = defaultAuthData builderUrl := rfl

/-- Data agreed out of band is the agreed data, whatever the builder's URL. -/
theorem agreedData_some (data : ByteArray) (builderUrl : String) :
    agreedData (some data) builderUrl = .ok data := rfl

/-- A request for a bid fails no check exactly when every check holds. -/
theorem authFailures_nil_iff {config : Config} {checks : SignatureChecks} {agreed : ByteArray}
    {pathSlot : Slot} {pubkey : BLSPubkey} {versionHeader : Option String}
    {auth : SignedBuilderRequestAuth} :
    authFailures config checks agreed pathSlot pubkey versionHeader auth = .ok [] ↔
      versionHeader = some ConsensusVersion.gloas.name ∧ auth.message.data.data ≠ #[] ∧
        auth.message.data.data = agreed.data ∧ auth.message.slot = pathSlot ∧
        verifyBuilderRequestAuthSignature config checks auth pubkey = .ok true := by
  unfold authFailures signatureFailures headerFailures dataFailures
  rcases h : verifyBuilderRequestAuthSignature config checks auth pubkey with e | b
  · simp [Functor.map, Except.map]
  · cases b <;>
      simp [Functor.map, Except.map, List.append_eq_nil_iff] <;> grind

/-- A request for a bid whose only failed check is the signature fails with that check alone. -/
theorem authFailures_signature_only {config : Config} {checks : SignatureChecks}
    {agreed : ByteArray} {pathSlot : Slot} {pubkey : BLSPubkey} {versionHeader : Option String}
    {auth : SignedBuilderRequestAuth} (header : versionHeader = some ConsensusVersion.gloas.name)
    (nonempty : auth.message.data.data ≠ #[]) (data : auth.message.data.data = agreed.data)
    (slot : auth.message.slot = pathSlot)
    (signature : verifyBuilderRequestAuthSignature config checks auth pubkey = .ok false) :
    authFailures config checks agreed pathSlot pubkey versionHeader auth = .ok [.badSignature] := by
  have hd : agreed.data ≠ #[] := data ▸ nonempty
  simp [authFailures, signatureFailures, headerFailures, dataFailures, signature, header, hd,
    data, slot, Functor.map, Except.map]

/-- A request whose only failed check is the signature gets 401 and no other status. -/
theorem allowedStatus_badSignature (status : Nat) :
    AllowedStatus [.badSignature] status ↔ status = 401 := by
  simp [AllowedStatus, AuthFailure.status, eq_comm]

/-- A request that submits preferences for a passed slot fails on that slot, when its checks run. -/
theorem preferencesFailures_of_passed {config : Config} {checks : SignatureChecks}
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Option (Slot → Option BLSPubkey)}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {failures : List AuthFailure} (passed : request.auth.message.slot < currentSlot)
    (checked : preferencesFailures config checks agreed currentSlot proposerOf pubkey
      versionHeader request = .ok failures) :
    .slotPassed ∈ failures := by
  unfold preferencesFailures signatureFailures at checked
  rcases h : verifyBuilderRequestAuthSignature config checks request.auth pubkey with e | b
  · simp [h, Functor.map, Except.map] at checked
  · cases b <;> simp [h, passed, Functor.map, Except.map] at checked <;> simp [← checked]

/-- The checks of the proposer and of the lookahead fail exactly when they fail on their own.

No other check of a request that submits preferences gives either failure. -/
private theorem mem_preferencesFailures_proposer {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the known proposers, the key, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Option (Slot → Option BLSPubkey)}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {failures : List AuthFailure}
    -- The checks of the request run, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot proposerOf pubkey
      versionHeader request = .ok failures)
    -- The failure is one of the two that the check of the proposer gives.
    {failure : AuthFailure} (kind : failure = .outsideLookahead ∨ failure = .notProposer) :
    -- It is among the failures exactly when the check of the proposer gives it.
    failure ∈ failures ↔
      failure ∈ proposerFailures proposerOf request.auth.message.slot pubkey := by
  unfold preferencesFailures signatureFailures headerFailures dataFailures at checked
  rcases h : verifyBuilderRequestAuthSignature config checks request.auth pubkey with e | b
  · simp [h, Functor.map, Except.map] at checked
  · cases b <;> simp [h, Functor.map, Except.map] at checked <;> subst checked <;>
      rcases kind with rfl | rfl <;> simp <;> split <;> simp <;> split <;> simp

/-- For a builder that checks the proposer, preferences fail on an uncovered slot, and only there.
-/
theorem outsideLookahead_mem_iff {config : Config} {checks : SignatureChecks}
    {agreed : ByteArray}
    -- The clock, the proposers the builder knows, the key of the path, the header and the request.
    {currentSlot : Slot} {proposerOf : Slot → Option BLSPubkey} {pubkey : BLSPubkey}
    {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {failures : List AuthFailure}
    -- The checks of the request run, the proposer's among them, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot (some proposerOf) pubkey
      versionHeader request = .ok failures) :
    -- The check of the lookahead fails exactly when the builder knows no proposer of the slot.
    .outsideLookahead ∈ failures ↔ proposerOf request.auth.message.slot = none := by
  rw [mem_preferencesFailures_proposer checked (.inl rfl)]
  rcases known : proposerOf request.auth.message.slot with _ | key
  · simp [proposerFailures, known]
  · by_cases same : key = pubkey <;> simp [proposerFailures, known, same]

/-- For a builder that checks the proposer, preferences fail on it exactly when it knows another.
-/
theorem notProposer_mem_iff {config : Config} {checks : SignatureChecks} {agreed : ByteArray}
    -- The clock, the proposers the builder knows, the key of the path, the header and the request.
    {currentSlot : Slot} {proposerOf : Slot → Option BLSPubkey} {pubkey : BLSPubkey}
    {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {failures : List AuthFailure}
    -- The checks of the request run, the proposer's among them, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot (some proposerOf) pubkey
      versionHeader request = .ok failures) :
    -- The check of the proposer fails exactly when the builder knows a proposer `key` of the slot.
    .notProposer ∈ failures ↔
      -- That proposer is not the key of the path.
      ∃ key, proposerOf request.auth.message.slot = some key ∧ key ≠ pubkey := by
  rw [mem_preferencesFailures_proposer checked (.inr rfl)]
  rcases known : proposerOf request.auth.message.slot with _ | key
  · simp [proposerFailures, known]
  · by_cases same : key = pubkey <;> simp [proposerFailures, known, same]

/-- A builder that skips the check of the proposer fails no request on the proposer or lookahead.
-/
theorem proposerChecks_not_mem_of_skip {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the key of the path, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {pubkey : BLSPubkey}
    {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {failures : List AuthFailure}
    -- The checks run without the proposer's, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot none pubkey versionHeader
      request = .ok failures) :
    -- Neither the check of the lookahead nor that of the proposer fails.
    .outsideLookahead ∉ failures ∧ .notProposer ∉ failures := by
  rw [mem_preferencesFailures_proposer checked (.inl rfl),
    mem_preferencesFailures_proposer checked (.inr rfl)]
  simp [proposerFailures]

/-- From Gloas, preferences fail on the proposer when the lookahead names another validator. -/
theorem notProposer_mem_of_lookahead {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock and the builder's state.
    {agreed : ByteArray} {currentSlot : Slot} {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Take the keys, the header, the request, the validator index and the failures.
    {pubkey key : BLSPubkey}
    {versionHeader : Option String} {request : BuilderPreferencesRequest} {index : ValidatorIndex}
    {failures : List AuthFailure}
    -- The lookahead of the state names the validator `index` as the proposer of the slot.
    (scheduled : lookaheadSchedule state (Nat.le_trans (by decide) gloas)
      request.auth.message.slot = some index)
    -- That validator has the key `key`.
    (keyed : validatorPubkey? state index = some key)
    -- That key is not the key of the path.
    (other : key ≠ pubkey)
    -- The checks run, for a builder that reads the lookahead of its state, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot
      (some (lookaheadProposerKey state gloas)) pubkey versionHeader request = .ok failures) :
    -- The check of the proposer fails.
    .notProposer ∈ failures :=
  (notProposer_mem_iff checked).mpr
    ⟨key, by simp [lookaheadProposerKey, scheduled, keyed], other⟩

/-- From Gloas, preferences never fail on the lookahead for a slot whose proposer it names. -/
theorem outsideLookahead_not_mem_of_lookahead {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock and the builder's state.
    {agreed : ByteArray} {currentSlot : Slot} {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Take the keys, the header, the request, the validator index and the failures.
    {pubkey key : BLSPubkey}
    {versionHeader : Option String} {request : BuilderPreferencesRequest} {index : ValidatorIndex}
    {failures : List AuthFailure}
    -- The lookahead of the state names the validator `index` as the proposer of the slot.
    (scheduled : lookaheadSchedule state (Nat.le_trans (by decide) gloas)
      request.auth.message.slot = some index)
    -- That validator has the key `key`.
    (keyed : validatorPubkey? state index = some key)
    -- The checks run, for a builder that reads the lookahead of its state, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot
      (some (lookaheadProposerKey state gloas)) pubkey versionHeader request = .ok failures) :
    -- The check of the lookahead does not fail.
    .outsideLookahead ∉ failures := by
  rw [outsideLookahead_mem_iff checked]
  simp [lookaheadProposerKey, scheduled, keyed]

/-- From Gloas, preferences fail on the lookahead for a slot outside the two epochs it covers.

The lookahead holds the current and the next epoch of the builder's state. -/
theorem outsideLookahead_mem_of_lookahead {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock and the builder's state.
    {agreed : ByteArray} {currentSlot : Slot} {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Take the key of the path, the header, the request and the failures.
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {failures : List AuthFailure}
    -- The slot of the request is not in the current or the next epoch of the state.
    (uncovered : ¬(currentEpochStart state ≤ request.auth.message.slot.toNat ∧
      request.auth.message.slot.toNat <
        currentEpochStart state + 2 * preset.SLOTS_PER_EPOCH.toNat))
    -- The checks run, for a builder that reads the lookahead of its state, and list `failures`.
    (checked : preferencesFailures config checks agreed currentSlot
      (some (lookaheadProposerKey state gloas)) pubkey versionHeader request = .ok failures) :
    -- The check of the lookahead fails.
    .outsideLookahead ∈ failures :=
  (outsideLookahead_mem_iff checked).mpr
    (by simp [lookaheadProposerKey, lookaheadSchedule, uncovered])

/-- The checks of a request that submits preferences do not read the preferences. -/
theorem preferencesFailures_preferences (config : Config) (checks : SignatureChecks)
    -- The agreed data, the clock, the known proposers, the key, the header and the request.
    (agreed : ByteArray) (currentSlot : Slot) (proposerOf : Option (Slot → Option BLSPubkey))
    (pubkey : BLSPubkey) (versionHeader : Option String) (request : BuilderPreferencesRequest)
    -- Any other preferences, which the signature does not cover.
    (preferences : BuilderPreferences) :
    -- The request with those preferences fails the same checks as the request.
    preferencesFailures config checks agreed currentSlot proposerOf pubkey versionHeader
        { request with preferences } =
      preferencesFailures config checks agreed currentSlot proposerOf pubkey versionHeader
        request :=
  rfl

/-- A store with preferences kept under a key and a slot changes no entry under any other pair. -/
theorem PreferencesStore.get_keep (store : PreferencesStore) (pubkey : BLSPubkey) (kept : Slot)
    (preferences : BuilderPreferences) (key : BLSPubkey) (slot : Slot) :
    (store.keep pubkey kept preferences).get key slot =
      if key = pubkey ∧ slot = kept then some preferences else store.get key slot := by
  unfold PreferencesStore.keep PreferencesStore.get
  by_cases h : key = pubkey ∧ slot = kept
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp only [h, ite_false]
    have : ((key, slot) == (pubkey, kept)) = false := by
      rw [beq_eq_false_iff_ne]
      intro e; exact h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
    simp [List.lookup_cons, this]

/-- A submission that fails no check keeps its preferences under the key and its slot. -/
theorem PreferencesStore.submit_of_accepted {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the known proposers, the key, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Option (Slot → Option BLSPubkey)}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    -- The store of preferences before the submission.
    (store : PreferencesStore)
    -- No check of the request fails.
    (accepted : preferencesFailures config checks agreed currentSlot proposerOf pubkey
      versionHeader request = .ok [])
    -- The store keeps no preferences for that key and slot before.
    (fresh : store.get pubkey request.auth.message.slot = none) :
    -- The submission keeps the preferences of the request under the key and the slot.
    store.submit config checks agreed currentSlot proposerOf pubkey versionHeader request =
      .ok (store.keep pubkey request.auth.message.slot request.preferences) := by
  simp [PreferencesStore.submit, accepted, fresh, bind, Except.bind, pure, Except.pure]

/-- A submission that some check fails leaves the store as it was. -/
private theorem PreferencesStore.submit_of_failed {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the known proposers, the key, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Option (Slot → Option BLSPubkey)}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {store after : PreferencesStore} {failure : AuthFailure}
    -- Whenever the checks run, the check `failure` is among those that fail.
    (failed : ∀ failures, preferencesFailures config checks agreed currentSlot proposerOf pubkey
      versionHeader request = .ok failures → failure ∈ failures)
    -- The submission gives the store `after`.
    (submitted : store.submit config checks agreed currentSlot proposerOf pubkey versionHeader
      request = .ok after) :
    -- The store is as it was.
    after = store := by
  unfold PreferencesStore.submit at submitted
  cases checked : preferencesFailures config checks agreed currentSlot proposerOf pubkey
      versionHeader request with
  | error e => simp [checked, bind, Except.bind] at submitted
  | ok failures =>
    have nonempty : failures ≠ [] := by
      rintro rfl
      simpa using failed _ checked
    simp [checked, nonempty, bind, Except.bind, pure, Except.pure] at submitted
    exact submitted.symm

/-- A submission for a slot that has passed leaves the store as it was. -/
theorem PreferencesStore.submit_of_passed {config : Config} {checks : SignatureChecks}
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Option (Slot → Option BLSPubkey)}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {store after : PreferencesStore} (passed : request.auth.message.slot < currentSlot)
    (submitted : store.submit config checks agreed currentSlot proposerOf pubkey versionHeader
      request = .ok after) :
    after = store :=
  submit_of_failed (fun _ => preferencesFailures_of_passed passed) submitted

/-- A submission whose key is not the proposer the builder knows leaves the store unchanged. -/
theorem PreferencesStore.submit_of_notProposer {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the known proposers, the keys, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Slot → Option BLSPubkey}
    {pubkey key : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {store after : PreferencesStore}
    -- The builder knows `key` as the proposer of the slot of the request.
    (scheduled : proposerOf request.auth.message.slot = some key)
    -- That key is not the key of the path.
    (other : key ≠ pubkey)
    -- The submission gives the store `after`.
    (submitted : store.submit config checks agreed currentSlot (some proposerOf) pubkey
      versionHeader request = .ok after) :
    -- The store is as it was.
    after = store :=
  submit_of_failed (fun _ checked => (notProposer_mem_iff checked).mpr ⟨key, scheduled, other⟩)
    submitted

/-- A submission for a slot that the lookahead does not cover leaves the store unchanged. -/
theorem PreferencesStore.submit_of_outsideLookahead {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the known proposers, the key, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Slot → Option BLSPubkey}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {store after : PreferencesStore}
    -- The builder knows no proposer of the slot of the request.
    (uncovered : proposerOf request.auth.message.slot = none)
    -- The submission, with the check of the proposer, gives the store `after`.
    (submitted : store.submit config checks agreed currentSlot (some proposerOf) pubkey
      versionHeader request = .ok after) :
    -- The store is as it was.
    after = store :=
  submit_of_failed (fun _ checked => (outsideLookahead_mem_iff checked).mpr uncovered) submitted

/-- A submission for a key and slot whose preferences the store keeps leaves the store as it was. -/
theorem PreferencesStore.submit_of_kept {config : Config} {checks : SignatureChecks}
    -- The agreed data, the clock, the known proposers, the key, the header and the request.
    {agreed : ByteArray} {currentSlot : Slot} {proposerOf : Option (Slot → Option BLSPubkey)}
    {pubkey : BLSPubkey} {versionHeader : Option String} {request : BuilderPreferencesRequest}
    {store after : PreferencesStore} {kept : BuilderPreferences}
    -- The store keeps the preferences `kept` for the key and the slot of the request.
    (stored : store.get pubkey request.auth.message.slot = some kept)
    -- The submission gives the store `after`.
    (submitted : store.submit config checks agreed currentSlot proposerOf pubkey versionHeader
      request = .ok after) :
    -- The store is as it was, so a replay with another cap cannot replace the kept preferences.
    after = store := by
  unfold PreferencesStore.submit at submitted
  cases checked : preferencesFailures config checks agreed currentSlot proposerOf pubkey
      versionHeader request with
  | error e => simp [checked, bind, Except.bind] at submitted
  | ok failures =>
    simp [checked, stored, bind, Except.bind, pure, Except.pure] at submitted
    exact submitted.symm

/-- A bid honors preferences just kept for its proposer at its slot exactly when within the cap. -/
theorem bidHonorsPreferences_keep {preset : Preset} {fork : Fork} (store : PreferencesStore)
    (pubkey : BLSPubkey) (preferences : BuilderPreferences)
    (bid : ExecutionPayloadBid preset fork) :
    BidHonorsPreferences (store.keep pubkey bid.slot preferences) pubkey bid ↔
      bid.executionPayment ≤ preferences.maxExecutionPayment := by
  simp [BidHonorsPreferences, PreferencesStore.get_keep]

end EthLib.Consensus.BuilderApi
