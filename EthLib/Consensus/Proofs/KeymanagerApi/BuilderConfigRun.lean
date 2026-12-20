module

public import EthLib.Consensus.Proofs.KeymanagerApi.Run
import EthLib.Consensus.Proofs.BuilderApi.AuthData

/-!
# Proofs: setting back the builder configuration that a get answers

Every call of the Keymanager API stores only builder configurations that a set may store.

Then a get of a managed key answers HTTP 200, if a set may store the builders of the client too.

Setting the data of that answer back gets HTTP 202, and no get of any key changes its answer.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography.Bls BuilderApi

/-! ## What a set may store -/

/-- Whether an entry is within the bounds of the schema, as its reader checks them.

Its URL has 1 to 2048 bytes, its data 1 to 4096 bytes, and its list of keys at most 64 items.

The [builder entry schema] sets these bounds.

[builder entry schema]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/builder_entry.yaml?plain=1#L54
-/
def BuilderEntrySetting.WithinBounds (entry : BuilderEntrySetting) : Prop :=
  1 ≤ entry.url.utf8ByteSize ∧ entry.url.utf8ByteSize ≤ MAX_BUILDER_URL_SIZE ∧
    (∀ data, entry.authData = some data →
      1 ≤ data.size ∧ data.size ≤ MAX_BUILDER_AUTH_DATA_SIZE) ∧
    ∀ keys, entry.builderPubkeys = some keys → keys.length ≤ MAX_BUILDER_PUBKEYS

/-- Whether a set may store a configuration: within the bounds of the schema, and allowed.

An omitted list of builders counts as empty, as it does for the rules of a set. -/
def BuilderConfigSetting.Settable (config : BuilderConfigSetting) : Prop :=
  (config.builders.getD []).length ≤ MAX_BUILDER_ENTRIES ∧
    (∀ entry ∈ config.builders.getD [], entry.WithinBounds) ∧ config.refusal = none

/-- Whether a set may store the builders of a client as the list of a key. -/
def ClientBuilderConfig.Settable (client : ClientBuilderConfig) : Prop :=
  ({ builders := some client.builders } : BuilderConfigSetting).Settable

/-- Whether a set may store each builder configuration that a state stores. -/
def KeyState.BuilderConfigsSettable (state : KeyState) : Prop :=
  ∀ stored ∈ state.builderConfigs, stored.2.Settable

/-! ## What the readers check -/

/-- A field that is present and reads gives a value that its reader gives. -/
private theorem optionalField_some {α : Type} {path name : String}
    {read : String → Json → Except KeymanagerError α} {document : Json} {value : α}
    (h : optionalField path name read document = .ok (some value)) :
    ∃ p d, read p d = .ok value := by
  unfold optionalField at h
  split at h
  · split at h
    · rename_i d _
      cases r : read s!"{path}.{name}" d with
      | error e => simp [r, bind, Except.bind] at h
      | ok v =>
        simp [r, bind, Except.bind, pure, Except.pure] at h
        exact ⟨_, _, h ▸ r⟩
    · cases h
  · cases h

/-- A required field that reads gives a value that its reader gives. -/
private theorem requiredField_ok {α : Type} {path name : String}
    {read : String → Json → Except KeymanagerError α} {document : Json} {value : α}
    (h : requiredField path name read document = .ok value) : ∃ p d, read p d = .ok value := by
  unfold requiredField at h
  obtain ⟨d, _, h⟩ := bind_ok_iff.mp h
  exact ⟨_, _, h⟩

/-- An entry that reads is within the bounds of the schema. -/
private theorem withinBounds_of_readBuilderEntrySetting {path : String} {document : Json}
    {entry : BuilderEntrySetting} (h : readBuilderEntrySetting path document = .ok entry) :
    entry.WithinBounds := by
  unfold readBuilderEntrySetting at h
  simp only [bind_ok_iff] at h
  obtain ⟨url, hurl, data, hdata, keys, hkeys, _, _, _, _, _, _, h⟩ := h
  cases h
  -- The URL has 1 to 2048 bytes.
  obtain ⟨low, high⟩ : 1 ≤ url.utf8ByteSize ∧ url.utf8ByteSize ≤ MAX_BUILDER_URL_SIZE := by
    obtain ⟨p, d, r⟩ := requiredField_ok hurl
    unfold readBuilderUrl at r
    obtain ⟨t, _, r⟩ := bind_ok_iff.mp r
    split at r
    · rename_i ok; cases r; exact ok
    · cases r
  refine ⟨low, high, ?_, ?_⟩
  · rintro d rfl
    obtain ⟨p, d', r⟩ := optionalField_some hdata
    unfold readAuthData at r
    obtain ⟨t, _, r⟩ := bind_ok_iff.mp r
    split at r
    · split at r
      · rename_i ok; cases r; exact ok
      · cases r
    · cases r
  · rintro ks rfl
    obtain ⟨p, d', r⟩ := optionalField_some hkeys
    unfold readBuilderPubkeys at r
    obtain ⟨t, _, r⟩ := bind_ok_iff.mp r
    split at r
    · rename_i ok; cases r; exact ok
    · cases r

/-- A list of entries that reads has at most 64 entries, each within the bounds of the schema.

The [builder configuration schema] allows at most 64 entries.

[builder configuration schema]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/builder_entry.yaml?plain=1#L45
-/
private theorem withinBounds_of_readBuilderEntries {path : String} {document : Json}
    {entries : List BuilderEntrySetting} (h : readBuilderEntries path document = .ok entries) :
    entries.length ≤ MAX_BUILDER_ENTRIES ∧ ∀ entry ∈ entries, entry.WithinBounds := by
  unfold readBuilderEntries at h
  split at h
  · obtain ⟨all, read, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i few
      cases h
      refine ⟨few, fun e mem => ?_⟩
      obtain ⟨⟨element, index⟩, _, r⟩ := mapM_ok_mem read e mem
      exact withinBounds_of_readBuilderEntrySetting r
    · cases h
  · cases h

/-- A configuration that reads and that the rules allow is one that a set may store. -/
theorem BuilderConfigSetting.settable_of_read {document : Json} {config : BuilderConfigSetting}
    (read : readBuilderConfigSetting document = .ok config) (allowed : config.refusal = none) :
    config.Settable := by
  unfold readBuilderConfigSetting at read
  simp only [bind_ok_iff] at read
  obtain ⟨_, _, _, _, builders, hb, read⟩ := read
  cases read
  refine ⟨?_, ?_, allowed⟩ <;> cases builders with
  | none => simp
  | some es =>
    obtain ⟨p, d, r⟩ := optionalField_some hb
    first
      | exact (withinBounds_of_readBuilderEntries r).1
      | exact (withinBounds_of_readBuilderEntries r).2

/-- The builders of a client configuration that reads are a list that a set may store. -/
theorem ClientBuilderConfig.settable_of_read {document : Json} {client : ClientBuilderConfig}
    (read : readClientBuilderConfig document = .ok client) : client.Settable := by
  unfold readClientBuilderConfig at read
  obtain ⟨_, _, read⟩ := bind_ok_iff.mp read
  obtain ⟨_, _, read⟩ := bind_ok_iff.mp read
  obtain ⟨_, _, read⟩ := bind_ok_iff.mp read
  obtain ⟨es, entries, read⟩ := bind_ok_iff.mp read
  obtain ⟨p, d, r⟩ := requiredField_ok entries
  obtain ⟨few, bounded⟩ := withinBounds_of_readBuilderEntries r
  cases refused : ({ builders := some es } : BuilderConfigSetting).refusal with
  | some m => simp [refused, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read
  | none =>
    simp [refused, pure, Except.pure] at read
    subst read
    exact ⟨few, bounded, refused⟩

/-! ## Resolution keeps the bounds and the rules -/

/-- The URL of an entry and its data, as the rules of a set compare them. -/
private def pairOf (e : BuilderEntrySetting) :
    Except AuthDataError (String × ByteArray) := do
  return (e.url, ← e.resolvedAuthData)

/-- The entries of a list that the rules allow all give their data. -/
private theorem pairs_of_refusal {es : List BuilderEntrySetting}
    (h : ({ builders := some es } : BuilderConfigSetting).refusal = none) :
    ∃ pairs, es.mapM pairOf = .ok pairs := by
  cases r : es.mapM pairOf with
  | ok pairs => exact ⟨pairs, rfl⟩
  | error e =>
    have : ({ builders := some es } : BuilderConfigSetting).refusal =
        some "an entry has no authentication data and its URL gives none" := by
      unfold BuilderConfigSetting.refusal
      simp only [Option.getD_some]
      change (match es.mapM pairOf with | .error _ => _ | .ok _ => _) = _
      rw [r]
    rw [this] at h
    cases h

/-- Two lists with the same URLs and data meet the rules of a set alike. -/
private theorem refusal_congr {es es' : List BuilderEntrySetting}
    (h : es'.mapM pairOf = es.mapM pairOf) :
    ({ builders := some es' } : BuilderConfigSetting).refusal =
      ({ builders := some es } : BuilderConfigSetting).refusal := by
  unfold BuilderConfigSetting.refusal
  simp only [Option.getD_some]
  change (match es'.mapM pairOf with | .error _ => _ | .ok _ => _) =
    (match es.mapM pairOf with | .error _ => _ | .ok _ => _)
  rw [h]

/-- The default data of a URL within the bounds of the schema is within those of the data. -/
private theorem defaultAuthData_within {url : String} {data : ByteArray}
    (few : url.utf8ByteSize ≤ MAX_BUILDER_URL_SIZE) (h : defaultAuthData url = .ok data) :
    1 ≤ data.size ∧ data.size ≤ MAX_BUILDER_AUTH_DATA_SIZE := by
  have urls : MAX_BUILDER_URL_SIZE = 2048 := rfl
  have most : MAX_BUILDER_AUTH_DATA_SIZE = 4096 := rfl
  have := defaultAuthData_size_le h
  exact ⟨defaultAuthData_nonempty h, by omega⟩

/-- Entries within the bounds that give their data resolve to entries within the bounds.

The resolved entries keep the URLs and the data. -/
private theorem resolve_list (client : ClientBuilderConfig) (minBid factor : UInt64) :
    ∀ (es : List BuilderEntrySetting) (pairs : List (String × ByteArray)),
      (∀ e ∈ es, e.WithinBounds) → es.mapM pairOf = .ok pairs →
      ∃ out, es.mapM (BuilderEntrySetting.resolve client minBid factor) = .ok out ∧
        out.length = es.length ∧ (∀ o ∈ out, o.WithinBounds) ∧
        (out.map ResolvedBuilderEntry.toSetting).mapM pairOf = .ok pairs
  | [], pairs, _, h => ⟨[], rfl, rfl, by simp, h⟩
  | e :: es, pairs, bounded, h => by
    obtain ⟨p, ps, one, rest, rfl⟩ := mapM_cons_ok.mp h
    obtain ⟨out, resolved, size, within, same⟩ :=
      resolve_list client minBid factor es ps (fun e m => bounded e (by simp [m])) rest
    obtain ⟨data, derived, made⟩ := bind_ok_iff.mp one
    cases made
    obtain ⟨low, high, own, keys⟩ := bounded e (by simp)
    have sized : 1 ≤ data.size ∧ data.size ≤ MAX_BUILDER_AUTH_DATA_SIZE := by
      unfold BuilderEntrySetting.resolvedAuthData at derived
      split at derived
      · rename_i d given
        cases derived
        exact own _ given
      · exact defaultAuthData_within high derived
    refine ⟨⟨e.url, data, ⟨e.builderPubkeys.getD [],
        e.maxExecutionPayment.getD client.maxExecutionPayment, e.minBid.getD minBid,
        e.builderBoostFactor.getD factor⟩⟩ :: out, mapM_cons_ok.mpr ⟨_, out, ?_, resolved, rfl⟩,
      by simp [size], ?_, ?_⟩
    · simp [BuilderEntrySetting.resolve, derived, bind, Except.bind, pure, Except.pure]
    · intro o mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨low, high, sized.1, sized.2, ?_⟩
        cases given : e.builderPubkeys with
        | none => simp
        | some ks => simpa using keys ks given
      · exact within o mem
    · exact mapM_cons_ok.mpr ⟨_, ps, rfl, same, rfl⟩

/-- A configuration that a set may store resolves, and its resolved form is within the bounds.

The rules of a set allow the resolved form, stored with every value set.

This needs a client whose builders a set may store, for a configuration that omits its own. -/
theorem BuilderConfigSetting.resolve_of_settable {client : ClientBuilderConfig}
    {config : BuilderConfigSetting} (clientSettable : client.Settable)
    (settable : config.Settable) :
    ∃ resolved, config.resolve client = .ok resolved ∧
      resolved.builders.length ≤ MAX_BUILDER_ENTRIES ∧
      (∀ entry ∈ resolved.builders, entry.WithinBounds) ∧ resolved.toSetting.refusal = none := by
  -- The list that resolves is that of the configuration, else that of the client.
  obtain ⟨few, bounded, allowed⟩ :
      ({ builders := some (config.builders.getD client.builders) } :
        BuilderConfigSetting).Settable := by
    cases h : config.builders with
    | none => exact clientSettable
    | some es =>
      obtain ⟨few, bounded, allowed⟩ := settable
      simp only [h, Option.getD_some] at few bounded
      exact ⟨few, bounded, by simpa [BuilderConfigSetting.refusal, h] using allowed⟩
  simp only [Option.getD_some] at few bounded
  obtain ⟨pairs, paired⟩ := pairs_of_refusal allowed
  obtain ⟨out, resolved, size, within, same⟩ := resolve_list client
    (config.minBid.getD client.minBid)
    (config.builderBoostFactor.getD client.builderBoostFactor) _ _ bounded paired
  refine ⟨⟨config.minBid.getD client.minBid,
    config.builderBoostFactor.getD client.builderBoostFactor, out⟩, ?_, size ▸ few, within, ?_⟩
  · simp [BuilderConfigSetting.resolve, resolved, bind, Except.bind, pure, Except.pure]
  · exact (refusal_congr (same.trans paired.symm)).trans allowed

/-! ## Every call stores only what a set may store -/

/-- An import of one keystore keeps the stored builder configurations. -/
private theorem builderConfigs_importKeystore (text : JsonText)
    (limits : Cryptography.Keystore.KdfLimits)
    (file : Option Interchange) (state : KeyState) (a b : String) :
    (importKeystore text limits file state a b).2.builderConfigs = state.builderConfigs := by
  unfold importKeystore
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- An import of keystores one by one keeps the stored builder configurations. -/
private theorem builderConfigs_importKeystorePairs (text : JsonText)
    (limits : Cryptography.Keystore.KdfLimits) (file : Option Interchange) :
    ∀ (pairs : List (String × String)) (state : KeyState),
    (importKeystorePairs text limits file state pairs).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | (a, b) :: rest, state =>
    (builderConfigs_importKeystorePairs text limits file rest _).trans
      (builderConfigs_importKeystore text limits file state a b)

/-- The call that imports keystores keeps the stored builder configurations. -/
private theorem builderConfigs_postKeystores (text : JsonText)
    (limits : Cryptography.Keystore.KdfLimits) (state : KeyState)
    (body : Json) : (postKeystores text limits state body).2.builderConfigs =
      state.builderConfigs := by
  unfold postKeystores
  split
  · rfl
  · split
    · rfl
    · rfl
    · rename_i statuses after done
      unfold importKeystores at done
      dsimp only
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at done
      repeat' split at done
      all_goals first
        | (cases done; done)
        | (injection done with done
           first
           | (rw [← (Prod.mk.inj done).2]; done)
           | (exact (congrArg (fun p => p.2.builderConfigs) done).symm.trans
               (builderConfigs_importKeystorePairs _ _ _ _ _)))

/-- A deletion of local keys one by one keeps the stored builder configurations. -/
private theorem builderConfigs_deleteLocalKeys : ∀ (keys : List BLSPubkey) (state : KeyState),
    (deleteLocalKeys state keys).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | key :: rest, state => by
    refine (builderConfigs_deleteLocalKeys rest _).trans ?_
    change (deleteLocalKey state key).2.builderConfigs = _
    unfold deleteLocalKey
    repeat' split
    all_goals rfl

/-- The call that deletes keystores keeps the stored builder configurations. -/
private theorem builderConfigs_deleteKeystores (text : JsonText) (state : KeyState) (body : Json) :
    (deleteKeystores text state body).2.builderConfigs = state.builderConfigs := by
  unfold deleteKeystores
  split
  · rfl
  · exact builderConfigs_deleteLocalKeys _ _

/-- An import of remote keys one by one keeps the stored builder configurations. -/
private theorem builderConfigs_importRemoteKeys :
    ∀ (keys : List ImportRemoteSignerDefinition) (state : KeyState),
    (importRemoteKeys state keys).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | key :: rest, state => by
    refine (builderConfigs_importRemoteKeys rest _).trans ?_
    change (importRemoteKey state key).2.builderConfigs = _
    unfold importRemoteKey
    repeat' split
    all_goals rfl

/-- The call that imports remote keys keeps the stored builder configurations. -/
private theorem builderConfigs_postRemoteKeys (state : KeyState) (body : Json) :
    (postRemoteKeys state body).2.builderConfigs = state.builderConfigs := by
  unfold postRemoteKeys
  split
  · rfl
  · exact builderConfigs_importRemoteKeys _ _

/-- A deletion of remote keys one by one keeps the stored builder configurations. -/
private theorem builderConfigs_deleteRemoteKeys : ∀ (keys : List BLSPubkey) (state : KeyState),
    (deleteRemoteKeys state keys).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | key :: rest, state => by
    refine (builderConfigs_deleteRemoteKeys rest _).trans ?_
    change (deleteRemoteKey state key).2.builderConfigs = _
    unfold deleteRemoteKey
    repeat' split
    all_goals rfl

/-- The call that deletes remote keys keeps the stored builder configurations. -/
private theorem builderConfigs_deleteRemoteKeysCall (state : KeyState) (body : Json) :
    (deleteRemoteKeysCall state body).2.builderConfigs = state.builderConfigs := by
  unfold deleteRemoteKeysCall
  split
  · rfl
  · exact builderConfigs_deleteRemoteKeys _ _

/-- A call on the builder configuration of a key stores only what a set may store. -/
private theorem builderConfigsSettable_builderConfigCalls {state : KeyState}
    (settable : state.BuilderConfigsSettable) (config : ClientConfig) (method : String)
    (key : BLSPubkey) (body : Json) :
    (builderConfigCalls.handle config state method key body).2.BuilderConfigsSettable := by
  unfold SettingCalls.handle
  split
  · exact settable
  · split
    · exact settable
    · split
      · exact settable
      · rename_i value read
        split
        · exact settable
        · rename_i allowed
          intro p mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact BuilderConfigSetting.settable_of_read read allowed
          · exact settable p ((List.mem_filter.mp mem).1)
    · unfold Setting.delete
      split
      · rename_i after done
        split at done
        · cases done
          exact fun p mem => settable p ((List.mem_filter.mp mem).1)
        · cases done
      · exact settable
    · exact settable

/-- Every call of the Keymanager API stores only builder configurations that a set may store. -/
theorem builderConfigsSettable_handleRequest {state : KeyState}
    (settable : state.BuilderConfigsSettable) (text : JsonText) (config : ClientConfig)
    (chain : Option ChainView) (method path : String) (body : Json) :
    (handleRequest text config chain state method path body).2.BuilderConfigsSettable := by
  -- A call that keeps the stored builder configurations keeps the property.
  have kept : ∀ after : KeyState, after.builderConfigs = state.builderConfigs →
      after.BuilderConfigsSettable :=
    fun after same p mem => settable p (same ▸ mem)
  -- A call on another setting keeps the stored builder configurations.
  have other : ∀ {α : Type} (calls : SettingCalls α),
      (∀ state mappings,
        (calls.setting.withMappings state mappings).builderConfigs = state.builderConfigs) →
      ∀ method key body, (calls.handle config state method key body).2.BuilderConfigsSettable :=
    fun calls same method key body =>
      kept _ (SettingCalls.field_handle KeyState.builderConfigs same config state method key body)
  unfold handleRequest
  dsimp only
  split
  · exact settable
  · exact kept _ (builderConfigs_postKeystores _ _ _ _)
  · exact kept _ (builderConfigs_deleteKeystores _ _ _)
  · exact settable
  · exact kept _ (builderConfigs_postRemoteKeys _ _)
  · exact kept _ (builderConfigs_deleteRemoteKeysCall _ _)
  · exact KeyState.of_withPubkey settable fun _ => other feeRecipientCalls (fun _ _ => rfl) _ _ _
  · exact KeyState.of_withPubkey settable fun _ => other gasLimitCalls (fun _ _ => rfl) _ _ _
  · exact KeyState.of_withPubkey settable fun _ => other graffitiCalls (fun _ _ => rfl) _ _ _
  · exact KeyState.of_withPubkey settable fun _ =>
      builderConfigsSettable_builderConfigCalls settable _ _ _ _
  · exact KeyState.of_withPubkey settable fun _ => settable
  · exact settable

/-- A run of calls from a state that stores only what a set may store stores only that.

Each state of the run is the one that a call leaves from the state before it. -/
theorem builderConfigsSettable_of_run {states : Nat → KeyState} {k : Nat}
    (start : (states 0).BuilderConfigsSettable)
    (run : ∀ i < k, ∃ text client chain method path body,
      states (i + 1) = (handleRequest text client chain (states i) method path body).2) :
    (states k).BuilderConfigsSettable :=
  KeyState.of_run (fun _ settable => builderConfigsSettable_handleRequest settable) start run

/-! ## Setting back what a get answers -/

/-- A get of a managed key answers HTTP 200, and setting its data back changes no answer of a get.

This holds when a set may store the builders of the client and each stored configuration. -/
theorem builderConfigCalls_get_then_set {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey}
    -- A set may store the builders of the client as the list of a key.
    (clientSettable : config.defaultBuilderConfig.Settable)
    -- A set may store each configuration that the state stores.
    (stored : state.BuilderConfigsSettable)
    -- The client manages the key.
    (managed : state.isManaged pubkey = true) :
    -- The configuration of the key resolves against that of the client to `resolved`.
    ∃ resolved, (builderConfigSetting.get config state pubkey).resolve config.defaultBuilderConfig =
        .ok resolved ∧
      -- A get answers `resolved` with HTTP 200, never with HTTP 500, and keeps the state.
      (∀ body, builderConfigCalls.handle config state "GET" pubkey body =
        (dataResponse (resolvedBuilderConfigJson resolved), state)) ∧
      -- A set of the data of that answer gets HTTP 202.
      (builderConfigCalls.handle config state "POST" pubkey
        (resolvedBuilderConfigJson resolved)).1 = { status := 202, body := .null } ∧
      -- Then a get of any key, this one included, answers as before the set.
      ∀ other body, (builderConfigCalls.handle config
          (builderConfigCalls.handle config state "POST" pubkey
            (resolvedBuilderConfigJson resolved)).2 "GET" other body).1 =
        (builderConfigCalls.handle config state "GET" other body).1 := by
  -- The configuration of the key is a stored one, or the empty one.
  have settable : (builderConfigSetting.get config state pubkey).Settable := by
    unfold Setting.get
    cases found : (builderConfigSetting.mappings state).lookup pubkey with
    | none => exact ⟨by simp [builderConfigSetting], by simp [builderConfigSetting], rfl⟩
    | some value =>
      obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
      exact stored (pubkey, value) (by
        change _ ∈ builderConfigSetting.mappings state
        simp [whole])
  obtain ⟨resolved, resolves, few, within, allowed⟩ :=
    BuilderConfigSetting.resolve_of_settable clientSettable settable
  have read := readBuilderConfigSetting_resolvedBuilderConfigJson resolved few within
  have answer : ∀ body, builderConfigCalls.handle config state "GET" pubkey body =
      (dataResponse (resolvedBuilderConfigJson resolved), state) := by
    intro body
    rw [builderConfigCalls_get managed]
    simp [builderConfigGet, resolves]
  have posted : builderConfigCalls.handle config state "POST" pubkey
      (resolvedBuilderConfigJson resolved) =
        ({ status := 202, body := .null },
          builderConfigSetting.set state pubkey resolved.toSetting) := by
    simp [SettingCalls.handle, builderConfigCalls, managed, read, allowed]
  refine ⟨resolved, resolves, answer, by rw [posted], fun other body => ?_⟩
  rw [posted]
  have same : (builderConfigSetting.set state pubkey resolved.toSetting).isManaged other =
      state.isManaged other := rfl
  by_cases key : other = pubkey
  · subst key
    rw [answer, builderConfigCalls_get (same.trans managed),
      Setting.get_set builderConfigSetting_lawful, builderConfigGet_toSetting]
  · cases held : state.isManaged other with
    | false =>
      rw [handle_of_isManaged_eq_false held, handle_of_isManaged_eq_false (same.trans held)]
    | true =>
      rw [builderConfigCalls_get held, builderConfigCalls_get (same.trans held),
        Setting.get_set_of_ne builderConfigSetting_lawful _ key]

/-- After a run of calls, a get of a managed key answers HTTP 200, and setting it back changes none.

That set answers HTTP 202.

The run starts where a set may store each stored configuration, for instance with none stored. -/
theorem builderConfigCalls_get_then_set_of_run {config : ClientConfig}
    -- A set may store the builders of the client as the list of a key.
    (clientSettable : config.defaultBuilderConfig.Settable)
    -- The states of the client in a run of `k` calls.
    {states : Nat → KeyState} {k : Nat}
    -- At the start, a set may store each configuration that the state stores.
    (start : (states 0).BuilderConfigsSettable)
    -- Any call of the Keymanager API leads from each state of the run to the next.
    (run : ∀ i < k, ∃ text client chain method path body,
      states (i + 1) = (handleRequest text client chain (states i) method path body).2)
    -- The client manages the key at the end of the run.
    {pubkey : BLSPubkey} (managed : (states k).isManaged pubkey = true) :
    -- The configuration of the key resolves against that of the client to `resolved`.
    ∃ resolved, (builderConfigSetting.get config (states k) pubkey).resolve
        config.defaultBuilderConfig = .ok resolved ∧
      -- A get answers `resolved` with HTTP 200, never with HTTP 500, and keeps the state.
      (∀ body, builderConfigCalls.handle config (states k) "GET" pubkey body =
        (dataResponse (resolvedBuilderConfigJson resolved), states k)) ∧
      -- A set of the data of that answer gets HTTP 202.
      (builderConfigCalls.handle config (states k) "POST" pubkey
        (resolvedBuilderConfigJson resolved)).1 = { status := 202, body := .null } ∧
      -- Then a get of any key, this one included, answers as before the set.
      ∀ other body, (builderConfigCalls.handle config
          (builderConfigCalls.handle config (states k) "POST" pubkey
            (resolvedBuilderConfigJson resolved)).2 "GET" other body).1 =
        (builderConfigCalls.handle config (states k) "GET" other body).1 :=
  builderConfigCalls_get_then_set clientSettable (builderConfigsSettable_of_run start run) managed

end EthLib.Consensus.KeymanagerApi
