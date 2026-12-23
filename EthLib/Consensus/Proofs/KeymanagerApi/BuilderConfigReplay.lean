module

public import EthLib.Consensus.Proofs.KeymanagerApi.BuilderConfigRun

/-!
# Proofs: the Keymanager API sees stored builder configurations only through their answers

Two tables of builder configurations that answer every get alike cannot be told apart.

Every run of requests gets the same answers from both, and leaves states that differ only there.

So a set of the empty configuration and a delete leave states that no later request tells apart.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean EthLib.Cryptography.Bls

/-- One HTTP request to the Keymanager API, with its JSON codec, client config, and chain view.

Each request carries its own client configuration, as after a restart of the client. -/
structure RequestCall where
  /-- JSON reader and printer for the request. -/
  text : JsonText
  /-- Client defaults applied to the request. -/
  config : ClientConfig
  /-- Optional chain view for voluntary exits. -/
  chain : Option ChainView
  /-- HTTP method. -/
  method : String
  /-- Request path, optionally with a query string. -/
  path : String
  /-- Request JSON body. -/
  body : Json

/-- One request of a run: its response goes first in the list, and the state moves on. -/
def stepRequest (acc : List Response × KeyState) (call : RequestCall) :
    List Response × KeyState :=
  let reply := handleRequest call.text call.config call.chain acc.2 call.method call.path call.body
  (reply.1 :: acc.1, reply.2)

/-- Run a sequence of Keymanager requests, recording responses in reverse order. -/
def runRequests (state : KeyState) (calls : List RequestCall) : List Response × KeyState :=
  calls.foldl stepRequest ([], state)

/-- The answer of a get of the builder configuration of a managed key, from a table. -/
def builderConfigView (table : List (BLSPubkey × BuilderConfigSetting)) (config : ClientConfig)
    (pubkey : BLSPubkey) : Response :=
  builderConfigGet config ((table.lookup pubkey).getD {})

/-- A get of a key that the client manages answers the view of its table, and keeps the state. -/
theorem builderConfigCalls_get_eq_view {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey} {body : Json} (managed : state.isManaged pubkey = true) :
    builderConfigCalls.handle config state "GET" pubkey body =
      (builderConfigView state.builderConfigs config pubkey, state) := by
  simp [SettingCalls.handle, managed, builderConfigCalls, builderConfigView, Setting.get,
    builderConfigSetting]

private abbrev BuilderTable := List (BLSPubkey × BuilderConfigSetting)

private def withBuilderConfigs (state : KeyState) (table : BuilderTable) : KeyState :=
  { state with builderConfigs := table }

private def carryBuilderConfigs {α : Type} (table : BuilderTable) (result : α × KeyState) :
    α × KeyState :=
  (result.1, withBuilderConfigs result.2 table)

private def TablesAgree (allowed : ClientConfig → Prop) (left right : BuilderTable) : Prop :=
  ∀ config, allowed config → ∀ pubkey,
    builderConfigView left config pubkey = builderConfigView right config pubkey

private def StatesAgree (allowed : ClientConfig → Prop) (left right : KeyState) : Prop :=
  withBuilderConfigs left right.builderConfigs = right ∧
    TablesAgree allowed left.builderConfigs right.builderConfigs

private def RepliesAgree (allowed : ClientConfig → Prop) (left right : Response × KeyState) :
    Prop :=
  left.1 = right.1 ∧ StatesAgree allowed left.2 right.2

private theorem repliesAgree_of_carry {allowed : ClientConfig → Prop} {state : KeyState}
    {table : BuilderTable} (agree : TablesAgree allowed state.builderConfigs table)
    (call : KeyState → Response × KeyState)
    (keep : ∀ s t, call (withBuilderConfigs s t) = carryBuilderConfigs t (call s)) :
    RepliesAgree allowed (call state) (call (withBuilderConfigs state table)) := by
  have fixed : (call state).2.builderConfigs = state.builderConfigs :=
    congrArg (fun r => r.2.builderConfigs) (keep state state.builderConfigs)
  rw [keep]
  refine ⟨rfl, rfl, ?_⟩
  change TablesAgree allowed (call state).2.builderConfigs table
  rw [fixed]
  exact agree

private theorem tablesAgree_erase {allowed : ClientConfig → Prop} {left right : BuilderTable}
    (agree : TablesAgree allowed left right) (pubkey : BLSPubkey) :
    TablesAgree allowed (left.filter (·.1 != pubkey)) (right.filter (·.1 != pubkey)) := by
  intro config allowedConfig key
  by_cases eq : key = pubkey
  · subst key
    simp only [builderConfigView, List.lookup_filter_bne_self]
  · simp only [builderConfigView, List.lookup_filter_bne_of_ne _ eq]
    exact agree config allowedConfig key

private theorem tablesAgree_write {allowed : ClientConfig → Prop} {left right : BuilderTable}
    (agree : TablesAgree allowed left right) (pubkey : BLSPubkey)
    (setting : BuilderConfigSetting) :
    TablesAgree allowed
      ((pubkey, setting) :: left.filter (·.1 != pubkey))
      ((pubkey, setting) :: right.filter (·.1 != pubkey)) := by
  intro config allowedConfig key
  by_cases eq : key = pubkey
  · subst key
    simp [builderConfigView]
  · simp only [builderConfigView, List.lookup_cons, beq_eq_false_iff_ne.mpr eq,
      List.lookup_filter_bne_of_ne _ eq]
    exact agree config allowedConfig key

private theorem otherSetting_withBuilderConfigs {α : Type} (calls : SettingCalls α)
    -- Setting reads ignore `builderConfigs`.
    (reads : ∀ s t, calls.setting.mappings (withBuilderConfigs s t) = calls.setting.mappings s)
    -- Setting writes commute with replacing `builderConfigs`.
    (writes : ∀ s t xs, calls.setting.withMappings (withBuilderConfigs s t) xs =
      withBuilderConfigs (calls.setting.withMappings s xs) t)
    -- Request parameters and states.
    (config : ClientConfig) (method : String) (pubkey : BLSPubkey) (body : Json)
    (state : KeyState) (table : BuilderTable) :
    -- Handling the non-builder setting carries the replacement table unchanged.
    calls.handle config (withBuilderConfigs state table) method pubkey body =
      carryBuilderConfigs table (calls.handle config state method pubkey body) := by
  have managed : (withBuilderConfigs state table).isManaged pubkey = state.isManaged pubkey := rfl
  unfold SettingCalls.handle
  rw [managed]
  split
  · rfl
  · split
    · unfold Setting.get
      rw [reads]
      rfl
    · split
      · rfl
      · split
        · rfl
        · unfold Setting.set
          rw [reads, writes]
          rfl
    · unfold Setting.delete
      rw [managed, reads, writes]
      cases state.isManaged pubkey <;> rfl
    · rfl

private theorem builderSetting_repliesAgree {allowed : ClientConfig → Prop} {state : KeyState}
    {table : BuilderTable} (agree : TablesAgree allowed state.builderConfigs table)
    (config : ClientConfig) (allowedConfig : allowed config) (method : String)
    (pubkey : BLSPubkey) (body : Json) :
    RepliesAgree allowed
      (builderConfigCalls.handle config state method pubkey body)
      (builderConfigCalls.handle config (withBuilderConfigs state table) method pubkey body) := by
  have managed : (withBuilderConfigs state table).isManaged pubkey = state.isManaged pubkey := rfl
  unfold SettingCalls.handle
  rw [managed]
  split
  · exact ⟨rfl, rfl, agree⟩
  · split
    · exact ⟨agree config allowedConfig pubkey, rfl, agree⟩
    · split
      · exact ⟨rfl, rfl, agree⟩
      · split
        · exact ⟨rfl, rfl, agree⟩
        · exact ⟨rfl, rfl, tablesAgree_write agree pubkey _⟩
    · unfold Setting.delete
      rw [managed]
      cases state.isManaged pubkey
      · exact ⟨rfl, rfl, agree⟩
      · exact ⟨rfl, rfl, tablesAgree_erase agree pubkey⟩
    · exact ⟨rfl, rfl, agree⟩

private theorem withPubkey_repliesAgree {allowed : ClientConfig → Prop} {state : KeyState}
    {table : BuilderTable} (agree : TablesAgree allowed state.builderConfigs table)
    (segment : String) (left right : BLSPubkey → Response × KeyState)
    (step : ∀ pubkey, RepliesAgree allowed (left pubkey) (right pubkey)) :
    RepliesAgree allowed (withPubkey segment state left)
      (withPubkey segment (withBuilderConfigs state table) right) := by
  unfold withPubkey
  cases readPubkey "pubkey" (.str segment) with
  | ok pubkey => exact step pubkey
  | error => exact ⟨rfl, rfl, agree⟩

private theorem handleRequest_repliesAgree {allowed : ClientConfig → Prop} {state : KeyState}
    {table : BuilderTable} (agree : TablesAgree allowed state.builderConfigs table)
    (call : RequestCall) (allowedConfig : allowed call.config) :
    RepliesAgree allowed
      (handleRequest call.text call.config call.chain state call.method call.path call.body)
      (handleRequest call.text call.config call.chain (withBuilderConfigs state table)
        call.method call.path call.body) := by
  unfold handleRequest
  dsimp only
  split
  · exact ⟨rfl, rfl, agree⟩
  · exact repliesAgree_of_carry agree
      (fun s => postKeystores call.text call.config.kdfLimits s call.body)
      (fun s t => postKeystores_withBuilderConfigs call.text call.config.kdfLimits s t call.body)
  · exact repliesAgree_of_carry agree
      (fun s => deleteKeystores call.text s call.body)
      (fun s t => deleteKeystores_withBuilderConfigs call.text s t call.body)
  · exact ⟨rfl, rfl, agree⟩
  · exact repliesAgree_of_carry agree (fun s => postRemoteKeys s call.body)
      (fun s t => postRemoteKeys_withBuilderConfigs s t call.body)
  · exact repliesAgree_of_carry agree (fun s => deleteRemoteKeysCall s call.body)
      (fun s t => deleteRemoteKeysCall_withBuilderConfigs s t call.body)
  · exact withPubkey_repliesAgree agree _ _ _ fun pubkey =>
      repliesAgree_of_carry agree
        (fun s => feeRecipientCalls.handle call.config s _ pubkey call.body)
        (otherSetting_withBuilderConfigs feeRecipientCalls (fun _ _ => rfl) (fun _ _ _ => rfl)
          call.config _ pubkey call.body)
  · exact withPubkey_repliesAgree agree _ _ _ fun pubkey =>
      repliesAgree_of_carry agree (fun s => gasLimitCalls.handle call.config s _ pubkey call.body)
        (otherSetting_withBuilderConfigs gasLimitCalls (fun _ _ => rfl) (fun _ _ _ => rfl)
          call.config _ pubkey call.body)
  · exact withPubkey_repliesAgree agree _ _ _ fun pubkey =>
      repliesAgree_of_carry agree (fun s => graffitiCalls.handle call.config s _ pubkey call.body)
        (otherSetting_withBuilderConfigs graffitiCalls (fun _ _ => rfl) (fun _ _ _ => rfl)
          call.config _ pubkey call.body)
  · exact withPubkey_repliesAgree agree _ _ _ fun pubkey =>
      builderSetting_repliesAgree agree call.config allowedConfig _ pubkey call.body
  · exact withPubkey_repliesAgree agree _ _ _ fun _ => ⟨rfl, rfl, agree⟩
  · exact ⟨rfl, rfl, agree⟩

private theorem runRequests_agree {allowed : ClientConfig → Prop} {left right : KeyState}
    -- The starting states agree outside `builderConfigs` and on allowed views.
    (agree : StatesAgree allowed left right)
    -- Request sequence whose client configs are all allowed.
    (calls : List RequestCall) (valid : ∀ call ∈ calls, allowed call.config)
    -- Accumulated response list.
    (responses : List Response) :
    -- Both traces emit identical responses and end in agreeing states.
    (calls.foldl stepRequest (responses, left)).1 =
      (calls.foldl stepRequest (responses, right)).1 ∧
    StatesAgree allowed (calls.foldl stepRequest (responses, left)).2
      (calls.foldl stepRequest (responses, right)).2 := by
  induction calls generalizing left right responses with
  | nil => exact ⟨rfl, agree⟩
  | cons call rest ih =>
    have step := handleRequest_repliesAgree agree.2 call (valid call List.mem_cons_self)
    rw [agree.1] at step
    obtain ⟨replyEq, nextAgree⟩ := step
    rw [List.foldl_cons, List.foldl_cons]
    unfold stepRequest
    dsimp only
    rw [replyEq]
    exact ih nextAgree (fun c mem => valid c (List.mem_cons_of_mem _ mem)) _

/-- Tables that answer every key alike under the allowed client configurations cannot be told apart.

Every run under those configurations gets the same responses from both tables.

The states that the run leaves differ only in their tables, which still answer alike. -/
theorem runRequests_of_builderConfigView_eq {allowed : ClientConfig → Prop} {state : KeyState}
    {table : List (BLSPubkey × BuilderConfigSetting)}
    -- Under each allowed client configuration, the two tables answer every key alike.
    (agree : ∀ config, allowed config → ∀ pubkey,
      builderConfigView state.builderConfigs config pubkey = builderConfigView table config pubkey)
    -- A run of requests, each under an allowed client configuration.
    (calls : List RequestCall) (valid : ∀ call ∈ calls, allowed call.config) :
    -- The run from the state as it is, and from the state with the other table.
    let left := runRequests state calls
    let right := runRequests { state with builderConfigs := table } calls
    -- Every response of the run is the same.
    left.1 = right.1 ∧
    -- The final states differ at most in their builder configurations.
    { left.2 with builderConfigs := right.2.builderConfigs } = right.2 ∧
    -- The final tables still answer every key alike.
    ∀ config, allowed config → ∀ pubkey,
      builderConfigView left.2.builderConfigs config pubkey =
        builderConfigView right.2.builderConfigs config pubkey := by
  obtain ⟨responses, states, tables⟩ :=
    runRequests_agree (left := state) (right := withBuilderConfigs state table) ⟨rfl, agree⟩
      calls valid []
  exact ⟨responses, states, tables⟩

/-- A set of the empty configuration and a delete leave states that no later run tells apart.

The [source] says that a set of `{}` is behaviorally equivalent to a delete.

The two calls answer HTTP 202 and 204; every later run gets the same responses from both states.

[source]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/apis/builder_config.yaml?plain=1#L76
-/
theorem runRequests_set_empty_eq_delete {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey}
    -- The body of the delete, and a run of requests after either call.
    (body : Json) (calls : List RequestCall) :
    -- The states that the set of `{}` and the delete leave.
    let set := (builderConfigCalls.handle config state "POST" pubkey (Json.mkObj [])).2
    let delete := (builderConfigCalls.handle config state "DELETE" pubkey body).2
    -- Every response of the run is the same.
    (runRequests set calls).1 = (runRequests delete calls).1 ∧
    -- The final states differ at most in their builder configurations.
    { (runRequests set calls).2 with
        builderConfigs := (runRequests delete calls).2.builderConfigs } =
      (runRequests delete calls).2 := by
  intro set delete
  -- On a key that the client does not manage, both calls answer HTTP 404 and keep the state.
  cases managed : state.isManaged pubkey with
  | false =>
    have keptSet : set = state := by simp [set, SettingCalls.handle, managed]
    have keptDelete : delete = state := by simp [delete, SettingCalls.handle, managed]
    rw [keptSet, keptDelete]
    exact ⟨rfl, rfl⟩
  | true =>
    -- The delete removes the entry of the key, and the set puts back the empty configuration.
    have deleted : delete = withBuilderConfigs state
        (state.builderConfigs.filter (·.1 != pubkey)) := by
      simp [delete, SettingCalls.handle, builderConfigCalls, managed, Setting.delete,
        builderConfigSetting, withBuilderConfigs]
    -- The empty object reads as the empty configuration, which the rules allow.
    have read : readBuilderConfigSetting (Json.mkObj []) = .ok {} := by
      simp [readBuilderConfigSetting, optionalField_mkObj, getObjVal?_mkObj_eq, List.lookup, bind,
        Except.bind, pure, Except.pure]
    have setted : set = withBuilderConfigs delete
        ((pubkey, {}) :: state.builderConfigs.filter (·.1 != pubkey)) := by
      rw [deleted]
      simp [set, SettingCalls.handle, builderConfigCalls, managed, Setting.set,
        builderConfigSetting, withBuilderConfigs, read]
      rfl
    -- The two tables answer every key alike, under any client configuration.
    have agree : ∀ client, True → ∀ key,
        builderConfigView delete.builderConfigs client key =
          builderConfigView ((pubkey, {}) :: state.builderConfigs.filter (·.1 != pubkey))
            client key := by
      intro client _ key
      rw [deleted]
      by_cases same : key = pubkey
      · subst key
        simp [withBuilderConfigs, builderConfigView, List.lookup_filter_bne_self]
      · simp [withBuilderConfigs, builderConfigView, List.lookup_cons,
          beq_eq_false_iff_ne.mpr same]
    obtain ⟨responses, states, -⟩ :=
      runRequests_of_builderConfigView_eq agree calls fun _ _ => trivial
    rw [setted]
    refine ⟨responses.symm, ?_⟩
    -- Putting back the table of the run after the delete gives the state it leaves.
    exact (congrArg (fun after : KeyState =>
      { after with builderConfigs := (runRequests delete calls).2.builderConfigs }) states).symm

end EthLib.Consensus.KeymanagerApi
