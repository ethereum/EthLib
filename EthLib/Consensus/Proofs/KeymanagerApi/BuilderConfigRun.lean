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

/-! ## The calls on keys ignore the stored builder configurations -/

/-- A state whose stored builder configurations are the given table. -/
private def withBuilderConfigs (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) : KeyState :=
  { state with builderConfigs := table }

/-- A result whose state stores the given table instead of its own. -/
private def carryBuilderConfigs {α : Type} (table : List (BLSPubkey × BuilderConfigSetting))
    (result : α × KeyState) : α × KeyState :=
  (result.1, withBuilderConfigs result.2 table)

/-- One step of a call on keys, then the rest of the call from the state it leaves. -/
private def consStep {α : Type} (head : α × KeyState) (next : KeyState → List α × KeyState) :
    List α × KeyState :=
  (head.1 :: (next head.2).1, (next head.2).2)

/-- A step and a rest that both carry a table over carry it over together. -/
private theorem consStep_withBuilderConfigs {α : Type} {left right : α × KeyState}
    (next : KeyState → List α × KeyState) (table : List (BLSPubkey × BuilderConfigSetting))
    (eq : left = (right.1, withBuilderConfigs right.2 table))
    (ih : ∀ state, next (withBuilderConfigs state table) =
      ((next state).1, withBuilderConfigs (next state).2 table)) :
    consStep left next =
      ((consStep right next).1, withBuilderConfigs (consStep right next).2 table) := by
  rw [eq]
  change (right.1 :: (next (withBuilderConfigs right.2 table)).1,
    (next (withBuilderConfigs right.2 table)).2) = _
  rw [ih]
  rfl

/-- A deletion of local keys answers as before on another table, and keeps that table. -/
theorem deleteLocalKeys_withBuilderConfigs (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (pubkeys : List BLSPubkey) :
    deleteLocalKeys { state with builderConfigs := table } pubkeys =
      ((deleteLocalKeys state pubkeys).1,
        { (deleteLocalKeys state pubkeys).2 with builderConfigs := table }) := by
  induction pubkeys generalizing state with
  | nil => rfl
  | cons pubkey rest ih =>
    have step : deleteLocalKey (withBuilderConfigs state table) pubkey =
        ((deleteLocalKey state pubkey).1,
          withBuilderConfigs (deleteLocalKey state pubkey).2 table) := by
      unfold deleteLocalKey
      simp only [show (withBuilderConfigs state table).isReadonly pubkey =
          state.isReadonly pubkey from rfl,
        show (withBuilderConfigs state table).isRemote pubkey = state.isRemote pubkey from rfl,
        show (withBuilderConfigs state table).isActive pubkey = state.isActive pubkey from rfl]
      repeat' split
      all_goals rfl
    exact consStep_withBuilderConfigs (fun s => deleteLocalKeys s rest) table step ih

/-- A deletion of remote keys answers as before on another table, and keeps that table. -/
theorem deleteRemoteKeys_withBuilderConfigs (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (pubkeys : List BLSPubkey) :
    deleteRemoteKeys { state with builderConfigs := table } pubkeys =
      ((deleteRemoteKeys state pubkeys).1,
        { (deleteRemoteKeys state pubkeys).2 with builderConfigs := table }) := by
  induction pubkeys generalizing state with
  | nil => rfl
  | cons pubkey rest ih =>
    have step : deleteRemoteKey (withBuilderConfigs state table) pubkey =
        ((deleteRemoteKey state pubkey).1,
          withBuilderConfigs (deleteRemoteKey state pubkey).2 table) := by
      unfold deleteRemoteKey
      simp only [show (withBuilderConfigs state table).isRemote pubkey =
          state.isRemote pubkey from rfl,
        show (withBuilderConfigs state table).remoteKeys = state.remoteKeys from rfl]
      split
      · rfl
      · split <;> rfl
    exact consStep_withBuilderConfigs (fun s => deleteRemoteKeys s rest) table step ih

/-- An import of remote keys answers as before on another table, and keeps that table. -/
theorem importRemoteKeys_withBuilderConfigs (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting))
    (definitions : List ImportRemoteSignerDefinition) :
    importRemoteKeys { state with builderConfigs := table } definitions =
      ((importRemoteKeys state definitions).1,
        { (importRemoteKeys state definitions).2 with builderConfigs := table }) := by
  induction definitions generalizing state with
  | nil => rfl
  | cons definition rest ih =>
    have step : importRemoteKey (withBuilderConfigs state table) definition =
        ((importRemoteKey state definition).1,
          withBuilderConfigs (importRemoteKey state definition).2 table) := by
      unfold importRemoteKey
      simp only [show (withBuilderConfigs state table).isKnown definition.pubkey =
          state.isKnown definition.pubkey from rfl]
      split <;> rfl
    exact consStep_withBuilderConfigs (fun s => importRemoteKeys s rest) table step ih

/-- An import of keystores one by one answers as before on another table, and keeps it. -/
theorem importKeystorePairs_withBuilderConfigs (text : JsonText)
    (limits : Cryptography.Keystore.KdfLimits) (file : Option Interchange) (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (pairs : List (String × String)) :
    importKeystorePairs text limits file { state with builderConfigs := table } pairs =
      ((importKeystorePairs text limits file state pairs).1,
        { (importKeystorePairs text limits file state pairs).2 with builderConfigs := table }) := by
  induction pairs generalizing state with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨keystore, password⟩ := pair
    have step : importKeystore text limits file (withBuilderConfigs state table) keystore password =
        carryBuilderConfigs table (importKeystore text limits file state keystore password) := by
      unfold importKeystore
      cases decodeKeystore text limits keystore password with
      | error => rfl
      | ok key =>
        dsimp only
        simp only [show (withBuilderConfigs state table).isKnown key.pubkey =
            state.isKnown key.pubkey from rfl,
          show (withBuilderConfigs state table).slashingProtection =
            state.slashingProtection from rfl]
        split
        · rfl
        · split <;> rfl
    exact consStep_withBuilderConfigs (fun s => importKeystorePairs text limits file s rest) table
      step ih

/-- An import of keystores answers as before on another table, and keeps that table. -/
theorem importKeystores_withBuilderConfigs (text : JsonText)
    (limits : Cryptography.Keystore.KdfLimits) (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (request : ImportKeystoresRequest) :
    importKeystores text limits { state with builderConfigs := table } request =
      (importKeystores text limits state request).map
        fun result => (result.1, { result.2 with builderConfigs := table }) := by
  unfold importKeystores
  by_cases len : request.keystores.length = request.passwords.length
  · by_cases empty : request.keystores.isEmpty = true
    · simp only [len, empty, ↓reduceIte, pure, Except.pure, Except.map]
    · cases file : request.slashingProtection with
      | none =>
        simp only [len, empty, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map,
          importKeystorePairs_withBuilderConfigs]
        rfl
      | some parsed =>
        cases parsed <;>
          simp only [len, empty, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map,
            importKeystorePairs_withBuilderConfigs] <;> rfl
  · simp only [len, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      Except.map]

/-- The call that imports keystores answers as before on another table, and keeps that table. -/
theorem postKeystores_withBuilderConfigs (text : JsonText)
    (limits : Cryptography.Keystore.KdfLimits) (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (body : Json) :
    postKeystores text limits { state with builderConfigs := table } body =
      ((postKeystores text limits state body).1,
        { (postKeystores text limits state body).2 with builderConfigs := table }) := by
  unfold postKeystores
  cases readImportKeystoresRequest text body with
  | error => rfl
  | ok request =>
    dsimp only
    rw [importKeystores_withBuilderConfigs]
    cases importKeystores text limits state request with
    | ok => rfl
    | error err => cases err <;> rfl

/-- The call that deletes keystores answers as before on another table, and keeps that table. -/
theorem deleteKeystores_withBuilderConfigs (text : JsonText) (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (body : Json) :
    deleteKeystores text { state with builderConfigs := table } body =
      ((deleteKeystores text state body).1,
        { (deleteKeystores text state body).2 with builderConfigs := table }) := by
  unfold deleteKeystores
  cases readDeleteKeysRequest body with
  | error => rfl
  | ok _ =>
    dsimp only
    unfold deleteKeys
    rw [deleteLocalKeys_withBuilderConfigs]

/-- The call that imports remote keys answers as before on another table, and keeps it. -/
theorem postRemoteKeys_withBuilderConfigs (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (body : Json) :
    postRemoteKeys { state with builderConfigs := table } body =
      ((postRemoteKeys state body).1,
        { (postRemoteKeys state body).2 with builderConfigs := table }) := by
  unfold postRemoteKeys
  cases readImportRemoteKeysRequest body with
  | error => rfl
  | ok _ =>
    dsimp only
    rw [importRemoteKeys_withBuilderConfigs]

/-- The call that deletes remote keys answers as before on another table, and keeps it. -/
theorem deleteRemoteKeysCall_withBuilderConfigs (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) (body : Json) :
    deleteRemoteKeysCall { state with builderConfigs := table } body =
      ((deleteRemoteKeysCall state body).1,
        { (deleteRemoteKeysCall state body).2 with builderConfigs := table }) := by
  unfold deleteRemoteKeysCall
  cases readDeleteKeysRequest body with
  | error => rfl
  | ok _ =>
    dsimp only
    rw [deleteRemoteKeys_withBuilderConfigs]

/-! ## Every call stores only what a set may store -/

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
  · exact kept _ (congrArg (·.2.builderConfigs)
      (postKeystores_withBuilderConfigs _ _ state state.builderConfigs _))
  · exact kept _ (congrArg (·.2.builderConfigs)
      (deleteKeystores_withBuilderConfigs _ state state.builderConfigs _))
  · exact settable
  · exact kept _ (congrArg (·.2.builderConfigs)
      (postRemoteKeys_withBuilderConfigs state state.builderConfigs _))
  · exact kept _ (congrArg (·.2.builderConfigs)
      (deleteRemoteKeysCall_withBuilderConfigs state state.builderConfigs _))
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
