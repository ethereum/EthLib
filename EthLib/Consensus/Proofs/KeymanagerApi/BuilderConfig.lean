module

public import EthLib.Consensus.KeymanagerApi.Settings
public import EthLib.Consensus.Proofs.KeymanagerApi.Settings
public import EthLib.Consensus.Proofs.KeymanagerApi.Types

/-!
# Proofs: the builder configuration of the Keymanager API

A set, then a get, gives the configuration set, resolved.

A delete, then a get, answers as for a key never configured: the client's configuration, resolved.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography.Bls

/-! ## Resolution -/

/-- A resolved entry, stored with every term set, resolves to itself. -/
theorem ResolvedBuilderEntry.resolve_toSetting (client : ClientBuilderConfig)
    (minBid builderBoostFactor : UInt64) (entry : ResolvedBuilderEntry) :
    entry.toSetting.resolve client minBid builderBoostFactor = .ok entry := by
  rfl

/-- A resolved configuration, stored with every value set, resolves to itself. -/
theorem ResolvedBuilderConfig.resolve_toSetting (client : ClientBuilderConfig)
    (config : ResolvedBuilderConfig) : config.toSetting.resolve client = .ok config := by
  obtain ⟨minBid, factor, builders⟩ := config
  -- Each stored entry resolves to the entry it came from.
  have resolved : (builders.map ResolvedBuilderEntry.toSetting).mapM
      (BuilderEntrySetting.resolve client minBid factor) = .ok builders := by
    induction builders with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons, List.mapM_cons, ResolvedBuilderEntry.resolve_toSetting, ih, bind,
        Except.bind, pure, Except.pure]
  simp [BuilderConfigSetting.resolve, ResolvedBuilderConfig.toSetting, resolved, bind,
    Except.bind, pure, Except.pure]

/-- The empty configuration resolves to the configuration of the client.

The defaults of the client fill the key, and its builders resolve with them. -/
theorem BuilderConfigSetting.resolve_empty (client : ClientBuilderConfig) :
    ({} : BuilderConfigSetting).resolve client = (do
      let builders ← client.builders.mapM
        (BuilderEntrySetting.resolve client client.minBid client.builderBoostFactor)
      return { minBid := client.minBid, builderBoostFactor := client.builderBoostFactor,
               builders }) := by
  rfl

/-- Every term of a successful resolution, from the configuration set and that of the client. -/
theorem BuilderConfigSetting.resolve_eq_ok
    -- The configuration of the client, a configuration set, and a resolved configuration.
    {client : ClientBuilderConfig}
    {config : BuilderConfigSetting} {resolved : ResolvedBuilderConfig}
    -- The configuration set resolves, against that of the client, to `resolved`.
    (h : config.resolve client = .ok resolved) :
    -- The minimum bid is the one set, or else the one of the client.
    resolved.minBid = config.minBid.getD client.minBid ∧
      -- The boost factor is the one set, or else the one of the client.
      resolved.builderBoostFactor = config.builderBoostFactor.getD client.builderBoostFactor ∧
      -- There are as many resolved builders as builders set, or else as builders of the client.
      resolved.builders.length = (config.builders.getD client.builders).length ∧
      -- Each builder, paired in order with its resolved entry, gives these terms.
      ∀ entry out, (entry, out) ∈ (config.builders.getD client.builders).zip resolved.builders →
        -- The URL stays.
        out.url = entry.url ∧
          -- The data is the one of the entry, or else the default data of its URL.
          entry.resolvedAuthData = .ok out.authData ∧
          -- The builder keys are those of the entry, or else none, a list that accepts any builder.
          out.terms.builderPubkeys = entry.builderPubkeys.getD [] ∧
          -- The maximum payment is the one of the entry, or else the one of the client.
          out.terms.maxExecutionPayment =
            entry.maxExecutionPayment.getD client.maxExecutionPayment ∧
          -- The minimum bid is the one of the entry, then the one set, then the one of the client.
          out.terms.minBid = (entry.minBid <|> config.minBid).getD client.minBid ∧
          -- The boost factor is the one of the entry, then the one set, then the one of the client.
          out.terms.builderBoostFactor =
            (entry.builderBoostFactor <|> config.builderBoostFactor).getD
              client.builderBoostFactor := by
  simp only [BuilderConfigSetting.resolve, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i builders resolvedAll
    cases h
    refine ⟨rfl, rfl, mapM_ok_length resolvedAll, ?_⟩
    rintro ⟨url, authData, keys, cap, minBid, factor⟩ out mem
    have resolvedOne := mapM_ok_of_mem_zip resolvedAll mem
    simp only [BuilderEntrySetting.resolve, bind, Except.bind, pure, Except.pure] at resolvedOne
    split at resolvedOne
    · cases resolvedOne
    · rename_i data derived
      cases resolvedOne
      exact ⟨rfl, derived, rfl, rfl, by cases minBid <;> rfl, by cases factor <;> rfl⟩

/-! ## The JSON form -/

/-- Whether a resolved entry is within the bounds of the schema.

Its URL has 1 to 2048 bytes, its authentication data 1 to 4096 bytes, and it has at most 64 keys.

The [builder entry schema] sets these bounds.

[builder entry schema]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/builder_entry.yaml?plain=1#L54
-/
def ResolvedBuilderEntry.WithinBounds (entry : ResolvedBuilderEntry) : Prop :=
  1 ≤ entry.url.utf8ByteSize ∧ entry.url.utf8ByteSize ≤ MAX_BUILDER_URL_SIZE ∧
    1 ≤ entry.authData.size ∧ entry.authData.size ≤ MAX_BUILDER_AUTH_DATA_SIZE ∧
    entry.terms.builderPubkeys.length ≤ MAX_BUILDER_PUBKEYS

/-- Authentication data reads back as itself. -/
private theorem readAuthData_authDataJson (path : String) {data : ByteArray}
    (low : 1 ≤ data.size) (high : data.size ≤ MAX_BUILDER_AUTH_DATA_SIZE) :
    readAuthData path (authDataJson data) = .ok data := by
  have text : readString path (authDataJson data) = .ok (Serialization.Ssz.toHex data) := rfl
  simp [readAuthData, text, Serialization.Ssz.ofHex_toHex, bind, Except.bind, low, high]

/-- A resolved entry within the bounds of the schema reads back as its stored form. -/
private theorem readBuilderEntrySetting_resolvedBuilderEntryJson (path : String)
    (entry : ResolvedBuilderEntry) (bounded : entry.WithinBounds) :
    readBuilderEntrySetting path (resolvedBuilderEntryJson entry) = .ok entry.toSetting := by
  obtain ⟨url, authData, keys, maxPayment, minBid, factor⟩ := entry
  obtain ⟨urlLow, urlHigh, authLow, authHigh, fewKeys⟩ := bounded
  have readUrl : ∀ path, readBuilderUrl path (stringJson url) = .ok url := by
    intro path
    simp [readBuilderUrl, readString_stringJson, urlLow, urlHigh, bind, Except.bind]
  have readKeys : ∀ path,
      readBuilderPubkeys path (.arr (keys.map (Interchange.bytesJson ·.bytes)).toArray) =
        .ok keys := by
    intro path
    -- A key is written and read as its 48 bytes.
    have arr := Interchange.readArray_arr path
      (fun path item => BLSPubkey.mk <$> Interchange.readBytes path 48 item)
      (Interchange.bytesJson ·.bytes)
      (fun path key => by
        simp [Interchange.readBytes_bytesJson, Functor.map, Except.map]) keys
    simp [readBuilderPubkeys, readPubkeys, arr, liftProtectionError, fewKeys, bind, Except.bind]
  simp (disch := simp) [readBuilderEntrySetting, resolvedBuilderEntryJson, requiredField,
    optionalField_mkObj, Interchange.field, getObjVal?_mkObj_eq, List.lookup, readUrl,
    readAuthData_authDataJson _ authLow authHigh, readKeys, readUint64_uint64Json,
        liftProtectionError,
    bind, Except.bind, pure, Except.pure, ResolvedBuilderEntry.toSetting]

/-- At most 64 resolved entries within the bounds of the schema read back in their stored form.

The [builder configuration schema] allows at most 64 entries.

[builder configuration schema]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/builder_entry.yaml?plain=1#L45
-/
private theorem readBuilderEntries_arr (path : String) (entries : List ResolvedBuilderEntry)
    (few : entries.length ≤ MAX_BUILDER_ENTRIES)
    (bounded : ∀ entry ∈ entries, entry.WithinBounds) :
    readBuilderEntries path (.arr (entries.map resolvedBuilderEntryJson).toArray) =
      .ok (entries.map ResolvedBuilderEntry.toSetting) := by
  -- Count the positions from any start, as the recursion on the list does.
  have each : ∀ n, (((entries.map resolvedBuilderEntryJson).zipIdx n).mapM
      fun (element, index) => readBuilderEntrySetting s!"{path}[{index}]" element) =
      .ok (entries.map ResolvedBuilderEntry.toSetting) := by
    induction entries with
    | nil => intro n; rfl
    | cons entry rest ih =>
      intro n
      simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons,
        readBuilderEntrySetting_resolvedBuilderEntryJson _ _ (bounded entry (by simp)),
        ih (by simp at few; omega) (fun other mem => bounded other (by simp [mem])), bind,
        Except.bind, pure, Except.pure]
  rw [readBuilderEntries, List.toList_toArray, each 0]
  simp [bind, Except.bind, few]

/-- The reader of a configuration reads a resolved one back, as its stored form.

Each entry must be within the bounds of the schema, and there are at most 64 of them.

The [builder configuration schema] allows at most 64 entries.

[builder configuration schema]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/builder_entry.yaml?plain=1#L45
-/
theorem readBuilderConfigSetting_resolvedBuilderConfigJson (config : ResolvedBuilderConfig)
    (few : config.builders.length ≤ MAX_BUILDER_ENTRIES)
    (bounded : ∀ entry ∈ config.builders, entry.WithinBounds) :
    readBuilderConfigSetting (resolvedBuilderConfigJson config) = .ok config.toSetting := by
  simp (disch := simp) [readBuilderConfigSetting, resolvedBuilderConfigJson, optionalField_mkObj,
    getObjVal?_mkObj_eq, List.lookup, readUint64_uint64Json,
    readBuilderEntries_arr _ config.builders few bounded, bind, Except.bind, pure,
    Except.pure, ResolvedBuilderConfig.toSetting]

/-- A document that is no object does not read as a configuration, though no field is required.

It fails at the path of the document, the empty path. -/
theorem readBuilderConfigSetting_nonObject {document : Json}
    (notObject : ∀ fields, document ≠ .obj fields) :
    readBuilderConfigSetting document = .error (.field "") := by
  simp [readBuilderConfigSetting, optionalField_nonObject notObject, bind, Except.bind]

/-! ## The calls -/

/-- The builder configuration keeps its mappings. -/
theorem builderConfigSetting_lawful : builderConfigSetting.Lawful := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- The rules of a set allow a resolved configuration whose entries differ in URL or data. -/
private theorem refusal_toSetting (resolved : ResolvedBuilderConfig)
    (distinct : (resolved.builders.map fun entry => (entry.url, entry.authData)).Nodup) :
    resolved.toSetting.refusal = none := by
  simp only [BuilderConfigSetting.refusal, ResolvedBuilderConfig.toSetting, Option.getD_some,
    List.mapM_map]
  rw [Base.mapM_eq_ok_map (g := fun entry => (entry.url, entry.authData))]
  · -- A pair is read back from the bytes of its URL and its data, so distinct pairs stay apart.
    have keyed := distinct.map (S := fun a b => a ≠ b)
      (fun (url, data) => [String.toByteArray url, data])
      fun _ _ differ same => differ (by simpa [String.toByteArray_inj, Prod.ext_iff] using same)
    simp only [List.map_map] at keyed
    simpa [List.map_map, List.Nodup] using keyed
  · intro _ _
    rfl

/-- A get on a key that the client manages answers its configuration, resolved. -/
theorem builderConfigCalls_get {config : ClientConfig} {state : KeyState} {pubkey : BLSPubkey}
    {body : Json} (managed : state.isManaged pubkey = true) :
    builderConfigCalls.handle config state "GET" pubkey body =
      (builderConfigGet config (builderConfigSetting.get config state pubkey), state) :=
  SettingCalls.handle_get_of_isManaged managed

/-- A set of an allowed configuration answers HTTP 202, and a get then answers it resolved. -/
theorem builderConfigCalls_get_of_set
    -- The configuration of the client, the state of the keys, a key and two request bodies.
    {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey} {body other : Json} {value : BuilderConfigSetting}
    {resolved : ResolvedBuilderConfig}
    -- The client manages the key.
    (managed : state.isManaged pubkey = true)
    -- The body of the set reads as the configuration `value`.
    (read : readBuilderConfigSetting body = .ok value)
    -- The rules allow `value` to be set.
    (allowed : value.refusal = none)
    -- Against the defaults of the client, `value` resolves to `resolved`.
    (resolves : value.resolve config.defaultBuilderConfig = .ok resolved) :
    -- The set answers HTTP 202 with no data.
    (builderConfigCalls.handle config state "POST" pubkey body).1 =
        { status := 202, body := .null } ∧
      -- A get then answers `resolved` with HTTP 200.
      (builderConfigCalls.handle config (builderConfigCalls.handle config state "POST" pubkey
        body).2 "GET" pubkey other).1 = dataResponse (resolvedBuilderConfigJson resolved) := by
  refine ⟨by simp [SettingCalls.handle, builderConfigCalls, managed, read, allowed], ?_⟩
  rw [handle_get_of_handle_set (calls := builderConfigCalls) builderConfigSetting_lawful managed
    read allowed other]
  simp [builderConfigCalls, builderConfigGet, resolves]

/-- A set whose body is no object answers HTTP 400, and keeps the state.

So a key that the client manages keeps its stored configuration. -/
theorem builderConfigCalls_post_nonObject {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey} {body : Json} (managed : state.isManaged pubkey = true)
    (notObject : ∀ fields, body ≠ .obj fields) :
    builderConfigCalls.handle config state "POST" pubkey body =
      (badRequest "the request does not read", state) := by
  simp [SettingCalls.handle, builderConfigCalls, managed,
    readBuilderConfigSetting_nonObject notObject]

/-- A delete on a managed key answers HTTP 204.

A get then answers as for a key never configured: the client's own configuration, resolved.

It answers HTTP 500 if that configuration does not resolve. -/
theorem builderConfigCalls_get_of_delete {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey} {body other : Json} (managed : state.isManaged pubkey = true) :
    (builderConfigCalls.handle config state "DELETE" pubkey body).1 =
        { status := 204, body := .null } ∧
      (builderConfigCalls.handle config (builderConfigCalls.handle config state "DELETE" pubkey
        body).2 "GET" pubkey other).1 = builderConfigGet config {} :=
  ⟨handle_delete_of_isManaged (calls := builderConfigCalls) managed,
    handle_get_of_handle_delete (calls := builderConfigCalls) builderConfigSetting_lawful managed⟩

/-- A get answers a resolved configuration with HTTP 200 and that configuration as its data. -/
theorem builderConfigGet_toSetting (config : ClientConfig) (resolved : ResolvedBuilderConfig) :
    builderConfigGet config resolved.toSetting =
      dataResponse (resolvedBuilderConfigJson resolved) := by
  simp [builderConfigGet, ResolvedBuilderConfig.resolve_toSetting]

/-- A set of a resolved configuration, then a get, answers that configuration again. -/
theorem builderConfigCalls_get_of_set_resolved
    -- The configuration of the client, the state of the keys, a key, a body and a configuration.
    {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey} {other : Json} {resolved : ResolvedBuilderConfig}
    -- The client manages the key.
    (managed : state.isManaged pubkey = true)
    -- The configuration has at most as many builders as the schema allows.
    (few : resolved.builders.length ≤ MAX_BUILDER_ENTRIES)
    -- Each builder is within the bounds of the schema.
    (bounded : ∀ entry ∈ resolved.builders, entry.WithinBounds)
    -- No two builders share both their URL and their data.
    (distinct : (resolved.builders.map fun entry => (entry.url, entry.authData)).Nodup) :
    -- A set of the configuration, then a get, answers that configuration with HTTP 200.
    (builderConfigCalls.handle config
        (builderConfigCalls.handle config state "POST" pubkey
          (resolvedBuilderConfigJson resolved)).2
        "GET" pubkey other).1 = dataResponse (resolvedBuilderConfigJson resolved) := by
  exact (builderConfigCalls_get_of_set (other := other) managed
    (readBuilderConfigSetting_resolvedBuilderConfigJson resolved few bounded)
    (refusal_toSetting resolved distinct)
    (ResolvedBuilderConfig.resolve_toSetting config.defaultBuilderConfig resolved)).2

end EthLib.Consensus.KeymanagerApi
