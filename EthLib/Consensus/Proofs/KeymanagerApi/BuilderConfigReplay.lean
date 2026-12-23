module

public import EthLib.Consensus.Proofs.KeymanagerApi.Run
public import EthLib.Consensus.Proofs.KeymanagerApi.Server
public import EthLib.Consensus.Proofs.BuilderApi.AuthData
import EthLib.Base.Proofs.List

/-!
# Proofs: smallest builder override table preserving all Keymanager traces

Two builder tables agree on all Keymanager traces iff they resolve identically per allowed config.

Every state admits a duplicate-free compatible table of minimum length.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean EthLib.Cryptography.Bls

/-- One HTTP request to the Keymanager API, with its JSON codec, client config, and chain view. -/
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

/-- Run a sequence of Keymanager requests, recording responses in reverse order. -/
def runRequests (state : KeyState) (calls : List RequestCall) : List Response × KeyState :=
  calls.foldl
    (fun acc call =>
      let reply :=
        handleRequest call.text call.config call.chain acc.2 call.method call.path call.body
      (reply.1 :: acc.1, reply.2))
    ([], state)

/-- The resolved builder response for one key under a table and client configuration. -/
def builderConfigView (table : List (BLSPubkey × BuilderConfigSetting)) (config : ClientConfig)
    (pubkey : BLSPubkey) : Response :=
  builderConfigGet config ((table.lookup pubkey).getD {})

/-- Whether a replacement builder table preserves all allowed traces and post-import reads. -/
def BuilderConfigsCompatible (allowed : ClientConfig → Prop) (state : KeyState)
    (table : List (BLSPubkey × BuilderConfigSetting)) : Prop :=
  ∀ calls : List RequestCall, (∀ call ∈ calls, allowed call.config) →
    let left := runRequests state calls
    let right := runRequests { state with builderConfigs := table } calls
    -- Every HTTP response in the trace agrees.
    left.1 = right.1 ∧
    -- Every final state field outside `builderConfigs` agrees.
    { left.2 with builderConfigs := right.2.builderConfigs } = right.2 ∧
    -- Every typed builder read after any remote-key import batch agrees.
    ∀ config, allowed config → ∀ definitions definition, definition ∈ definitions →
      (builderConfigCalls.handle config (importRemoteKeys left.2 definitions).2 "GET"
        definition.pubkey .null).1 =
      (builderConfigCalls.handle config (importRemoteKeys right.2 definitions).2 "GET"
        definition.pubkey .null).1

/-- Whether a builder setting supplies every field explicitly without falling back to defaults. -/
def ExplicitBuilderConfig (setting : BuilderConfigSetting) : Prop :=
  ∃ minBid boostFactor builders,
    setting =
      { minBid := some minBid
        builderBoostFactor := some boostFactor
        builders := some builders } ∧
    ∀ entry ∈ builders,
      (∃ authData, entry.authData = some authData) ∧
      (∃ pubkeys, entry.builderPubkeys = some pubkeys) ∧
      (∃ maxPayment, entry.maxExecutionPayment = some maxPayment) ∧
      (∃ minBid, entry.minBid = some minBid) ∧
      (∃ boostFactor, entry.builderBoostFactor = some boostFactor)

private abbrev BuilderTable := List (BLSPubkey × BuilderConfigSetting)

private def withBuilderConfigs (state : KeyState) (table : BuilderTable) : KeyState :=
  { state with builderConfigs := table }

private def carryBuilderConfigs {α : Type} (table : BuilderTable) (result : α × KeyState) :
    α × KeyState :=
  (result.1, withBuilderConfigs result.2 table)

private def consStep {α : Type} (head : α × KeyState) (next : KeyState → List α × KeyState) :
    List α × KeyState :=
  (head.1 :: (next head.2).1, (next head.2).2)

private theorem carryStep {α : Type} {left right : α × KeyState}
    (next : KeyState → List α × KeyState) (table : BuilderTable)
    (eq : left = carryBuilderConfigs table right)
    (ih : ∀ state, next (withBuilderConfigs state table) = carryBuilderConfigs table (next state)) :
    consStep left next = carryBuilderConfigs table (consStep right next) := by
  rw [eq]
  change (right.1 :: (next (withBuilderConfigs right.2 table)).1,
    (next (withBuilderConfigs right.2 table)).2) = _
  rw [ih]
  rfl

private theorem deleteLocalKeys_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (pubkeys : List BLSPubkey) :
    deleteLocalKeys (withBuilderConfigs state table) pubkeys =
      carryBuilderConfigs table (deleteLocalKeys state pubkeys) := by
  induction pubkeys generalizing state with
  | nil => rfl
  | cons pubkey rest ih =>
    have step : deleteLocalKey (withBuilderConfigs state table) pubkey =
        carryBuilderConfigs table (deleteLocalKey state pubkey) := by
      unfold deleteLocalKey
      simp only [show (withBuilderConfigs state table).isReadonly pubkey =
          state.isReadonly pubkey from rfl,
        show (withBuilderConfigs state table).isRemote pubkey = state.isRemote pubkey from rfl,
        show (withBuilderConfigs state table).isActive pubkey = state.isActive pubkey from rfl]
      repeat' split
      all_goals rfl
    exact carryStep (fun s => deleteLocalKeys s rest) table step ih

private theorem deleteRemoteKeys_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (pubkeys : List BLSPubkey) :
    deleteRemoteKeys (withBuilderConfigs state table) pubkeys =
      carryBuilderConfigs table (deleteRemoteKeys state pubkeys) := by
  induction pubkeys generalizing state with
  | nil => rfl
  | cons pubkey rest ih =>
    have step : deleteRemoteKey (withBuilderConfigs state table) pubkey =
        carryBuilderConfigs table (deleteRemoteKey state pubkey) := by
      unfold deleteRemoteKey
      simp only [show (withBuilderConfigs state table).isRemote pubkey =
          state.isRemote pubkey from rfl,
        show (withBuilderConfigs state table).remoteKeys = state.remoteKeys from rfl]
      split
      · rfl
      · split <;> rfl
    exact carryStep (fun s => deleteRemoteKeys s rest) table step ih

private theorem importRemoteKeys_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (definitions : List ImportRemoteSignerDefinition) :
    importRemoteKeys (withBuilderConfigs state table) definitions =
      carryBuilderConfigs table (importRemoteKeys state definitions) := by
  induction definitions generalizing state with
  | nil => rfl
  | cons definition rest ih =>
    have step : importRemoteKey (withBuilderConfigs state table) definition =
        carryBuilderConfigs table (importRemoteKey state definition) := by
      unfold importRemoteKey
      simp only [show (withBuilderConfigs state table).isKnown definition.pubkey =
          state.isKnown definition.pubkey from rfl]
      split <;> rfl
    exact carryStep (fun s => importRemoteKeys s rest) table step ih

private theorem isManaged_importRemoteKey (state : KeyState)
    (definition : ImportRemoteSignerDefinition) (pubkey : BLSPubkey) :
    ((importRemoteKey state definition).2.isManaged pubkey = true) ↔
      (state.isManaged pubkey = true ∨ pubkey = definition.pubkey) := by
  unfold importRemoteKey
  by_cases known : state.isKnown definition.pubkey = true
  · simp only [known, ↓reduceIte]
    exact ⟨.inl, fun h => h.elim id fun eq => eq ▸ known⟩
  · simp only [known, Bool.false_eq_true, ↓reduceIte]
    let added : SignerDefinition :=
      { pubkey := definition.pubkey
        url := definition.url
        readonly := some false }
    change (state.isActive pubkey || (state.remoteKeys ++ [added]).any (·.pubkey == pubkey)) =
      true ↔ (state.isActive pubkey || state.remoteKeys.any (·.pubkey == pubkey)) = true ∨
        pubkey = definition.pubkey
    simp only [Bool.or_eq_true, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      beq_iff_eq]
    constructor
    · rintro (h | h | eq)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr eq.symm
    · rintro ((h | h) | eq)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr eq.symm)

private theorem isManaged_importRemoteKeys_of_mem (state : KeyState)
    (definitions : List ImportRemoteSignerDefinition) {definition : ImportRemoteSignerDefinition}
    (mem : definition ∈ definitions) :
    (importRemoteKeys state definitions).2.isManaged definition.pubkey = true := by
  induction definitions generalizing state with
  | nil => cases mem
  | cons head tail ih =>
    have keep : ∀ (s : KeyState) (ds : List ImportRemoteSignerDefinition) (k : BLSPubkey),
        s.isManaged k = true → (importRemoteKeys s ds).2.isManaged k = true := by
      intro s ds k managed
      induction ds generalizing s with
      | nil => exact managed
      | cons d ds ihd =>
        exact ihd _ ((isManaged_importRemoteKey s d k).mpr (.inl managed))
    rcases List.mem_cons.mp mem with eq | tailMem
    · subst eq
      exact keep _ tail _
        ((isManaged_importRemoteKey state definition definition.pubkey).mpr (.inr rfl))
    · exact ih _ tailMem

private theorem importKeystorePairs_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (text : JsonText) (limits : Cryptography.Keystore.KdfLimits) (file : Option Interchange)
    (pairs : List (String × String)) :
    importKeystorePairs text limits file (withBuilderConfigs state table) pairs =
      carryBuilderConfigs table (importKeystorePairs text limits file state pairs) := by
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
    exact carryStep (fun s => importKeystorePairs text limits file s rest) table step ih

private theorem importKeystores_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (text : JsonText) (limits : Cryptography.Keystore.KdfLimits)
    (request : ImportKeystoresRequest) :
    importKeystores text limits (withBuilderConfigs state table) request =
      (importKeystores text limits state request).map (carryBuilderConfigs table) := by
  unfold importKeystores
  by_cases len : request.keystores.length = request.passwords.length
  · by_cases empty : request.keystores.isEmpty = true
    · simp only [len, empty, ↓reduceIte, pure, Except.pure, Except.map]
      rfl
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

private theorem postKeystores_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (text : JsonText) (limits : Cryptography.Keystore.KdfLimits) (body : Json) :
    postKeystores text limits (withBuilderConfigs state table) body =
      carryBuilderConfigs table (postKeystores text limits state body) := by
  unfold postKeystores
  cases readImportKeystoresRequest text body with
  | error => rfl
  | ok request =>
    dsimp only
    rw [importKeystores_withBuilderConfigs]
    cases importKeystores text limits state request with
    | ok => rfl
    | error err => cases err <;> rfl

private theorem deleteKeystores_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (text : JsonText) (body : Json) :
    deleteKeystores text (withBuilderConfigs state table) body =
      carryBuilderConfigs table (deleteKeystores text state body) := by
  unfold deleteKeystores
  cases readDeleteKeysRequest body with
  | error => rfl
  | ok _ =>
    dsimp only
    unfold deleteKeys
    rw [deleteLocalKeys_withBuilderConfigs]
    rfl

private theorem postRemoteKeys_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (body : Json) :
    postRemoteKeys (withBuilderConfigs state table) body =
      carryBuilderConfigs table (postRemoteKeys state body) := by
  unfold postRemoteKeys
  cases readImportRemoteKeysRequest body with
  | error => rfl
  | ok _ =>
    dsimp only
    rw [importRemoteKeys_withBuilderConfigs]
    rfl

private theorem deleteRemoteKeysCall_withBuilderConfigs (state : KeyState) (table : BuilderTable)
    (body : Json) :
    deleteRemoteKeysCall (withBuilderConfigs state table) body =
      carryBuilderConfigs table (deleteRemoteKeysCall state body) := by
  unfold deleteRemoteKeysCall
  cases readDeleteKeysRequest body with
  | error => rfl
  | ok _ =>
    dsimp only
    rw [deleteRemoteKeys_withBuilderConfigs]
    rfl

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
      (fun s t => postKeystores_withBuilderConfigs s t call.text call.config.kdfLimits call.body)
  · exact repliesAgree_of_carry agree
      (fun s => deleteKeystores call.text s call.body)
      (fun s t => deleteKeystores_withBuilderConfigs s t call.text call.body)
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

private theorem probe_eq_view (state : KeyState) (config : ClientConfig)
    (definitions : List ImportRemoteSignerDefinition) (definition : ImportRemoteSignerDefinition)
    (mem : definition ∈ definitions) :
    (builderConfigCalls.handle config (importRemoteKeys state definitions).2 "GET"
      definition.pubkey .null).1 =
      builderConfigView state.builderConfigs config definition.pubkey := by
  have managed := isManaged_importRemoteKeys_of_mem state definitions mem
  have untouched : (importRemoteKeys state definitions).2.builderConfigs = state.builderConfigs :=
    congrArg (fun r => r.2.builderConfigs)
      (importRemoteKeys_withBuilderConfigs state state.builderConfigs definitions)
  rw [builderConfigCalls_get managed]
  change builderConfigView (importRemoteKeys state definitions).2.builderConfigs config
    definition.pubkey = _
  rw [untouched]

private def stepRequest (acc : List Response × KeyState) (call : RequestCall) :
    List Response × KeyState :=
  let r := handleRequest call.text call.config call.chain acc.2 call.method call.path call.body
  (r.1 :: acc.1, r.2)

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

/-- A replacement builder table is compatible iff it agrees on every allowed config and key. -/
theorem builderConfigsCompatible_iff {allowed : ClientConfig → Prop} {state : KeyState}
    {table : List (BLSPubkey × BuilderConfigSetting)} :
    -- Trace compatibility holds iff both tables resolve identically for every allowed config.
    BuilderConfigsCompatible allowed state table ↔
      ∀ config, allowed config → ∀ pubkey,
        builderConfigView state.builderConfigs config pubkey =
          builderConfigView table config pubkey := by
  constructor
  · intro compatible config allowedConfig pubkey
    let definition : ImportRemoteSignerDefinition := { pubkey := pubkey, url := none }
    have mem : definition ∈ [definition] := List.mem_cons_self
    have eq := (compatible [] (by simp)).2.2 config allowedConfig [definition] definition mem
    rw [probe_eq_view _ _ _ _ mem, probe_eq_view _ _ _ _ mem] at eq
    exact eq
  · intro agree calls valid
    have start : StatesAgree allowed state (withBuilderConfigs state table) := ⟨rfl, agree⟩
    obtain ⟨responsesEq, stateEq, tableEq⟩ := runRequests_agree start calls valid []
    refine ⟨responsesEq, stateEq, ?_⟩
    intro config allowedConfig definitions definition mem
    rw [probe_eq_view _ _ _ _ mem, probe_eq_view _ _ _ _ mem]
    exact tableEq config allowedConfig definition.pubkey

private def RequiredKey (allowed : ClientConfig → Prop) (table : BuilderTable)
    (pubkey : BLSPubkey) : Prop :=
  ∃ config, allowed config ∧ builderConfigView table config pubkey ≠ builderConfigGet config {}

private theorem lookup_eq_none_of_not_mem_map (table : BuilderTable) (pubkey : BLSPubkey)
    (absent : pubkey ∉ table.map Prod.fst) : table.lookup pubkey = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair mem
  apply bne_iff_ne.mpr
  intro eq
  exact absent (List.mem_map.mpr ⟨pair, mem, eq.symm⟩)

private theorem mem_map_fst_of_required {allowed : ClientConfig → Prop} {left right : BuilderTable}
    {pubkey : BLSPubkey} (agree : TablesAgree allowed left right)
    (required : RequiredKey allowed left pubkey) : pubkey ∈ right.map Prod.fst := by
  by_cases mem : pubkey ∈ right.map Prod.fst
  · exact mem
  · obtain ⟨config, allowedConfig, diff⟩ := required
    exfalso
    apply diff
    rw [agree config allowedConfig pubkey]
    unfold builderConfigView
    rw [lookup_eq_none_of_not_mem_map _ _ mem]
    rfl

private theorem lookup_map_pair (keys : List BLSPubkey) (pubkey : BLSPubkey)
    (value : BLSPubkey → BuilderConfigSetting) (mem : pubkey ∈ keys) :
    (keys.map fun key => (key, value key)).lookup pubkey = some (value pubkey) := by
  induction keys with
  | nil => cases mem
  | cons head tail ih =>
    by_cases eq : pubkey = head
    · subst head
      simp
    · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {left right : List α}
    (nodup : left.Nodup) (subset : ∀ x ∈ left, x ∈ right) : left.length ≤ right.length := by
  induction left generalizing right with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    obtain ⟨notMem, tailNodup⟩ := List.nodup_cons.mp nodup
    have headMem : head ∈ right := subset head List.mem_cons_self
    have tailSub : ∀ x ∈ tail, x ∈ right.erase head := by
      intro x xMem
      have ne : x ≠ head := fun eq => notMem (eq ▸ xMem)
      exact (List.mem_erase_of_ne ne).mpr (subset x (List.mem_cons_of_mem _ xMem))
    have le := ih tailNodup tailSub
    have eraseLen := List.length_erase_of_mem headMem
    have pos : 0 < right.length := List.length_pos_of_mem headMem
    simp only [List.length_cons]
    omega

/-- Every state has a duplicate-free compatible builder table of minimum length. -/
theorem exists_minimal_builderConfigs (allowed : ClientConfig → Prop) (state : KeyState) :
    -- Some compatible table has unique keys, exact required keys, exact lookups, and minimum size.
    ∃ table : List (BLSPubkey × BuilderConfigSetting),
      -- The table preserves all allowed traces and post-import reads.
      BuilderConfigsCompatible allowed state table ∧
      -- Each key appears at most once in the table.
      (table.map Prod.fst).Nodup ∧
      -- A key is retained iff some allowed config distinguishes its setting from empty.
      (∀ pubkey, pubkey ∈ table.map Prod.fst ↔
        ∃ config, allowed config ∧
          builderConfigView state.builderConfigs config pubkey ≠ builderConfigGet config {}) ∧
      -- Retained keys keep their original lookup entry.
      (∀ pubkey ∈ table.map Prod.fst, table.lookup pubkey = state.builderConfigs.lookup pubkey) ∧
      -- No compatible table is shorter.
      ∀ other, BuilderConfigsCompatible allowed state other → table.length ≤ other.length := by
  classical
  let orig := state.builderConfigs
  let keys := (orig.map Prod.fst).eraseDups.filter fun key => decide (RequiredKey allowed orig key)
  let val := fun key => (orig.lookup key).getD ({} : BuilderConfigSetting)
  let table := keys.map fun key => (key, val key)
  have mapKeys : table.map Prod.fst = keys := by
    simp [table, Function.comp_def]
  have keySpec (pubkey : BLSPubkey) :
      pubkey ∈ table.map Prod.fst ↔ RequiredKey allowed orig pubkey := by
    rw [mapKeys]
    simp only [keys, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
    exact and_iff_right_of_imp fun req => mem_map_fst_of_required (fun _ _ _ => rfl) req
  have keepLookup (pubkey : BLSPubkey) (mem : pubkey ∈ table.map Prod.fst) :
      table.lookup pubkey = orig.lookup pubkey := by
    rw [mapKeys] at mem
    rw [lookup_map_pair keys pubkey val mem]
    obtain ⟨config, _, diff⟩ := (keySpec pubkey).mp (mapKeys.symm ▸ mem)
    unfold val
    cases eq : orig.lookup pubkey with
    | some _ => rfl
    | none =>
      unfold builderConfigView at diff
      rw [eq] at diff
      exact absurd rfl diff
  have nodup : (table.map Prod.fst).Nodup := by
    rw [mapKeys]
    exact (EthLib.Base.nodup_eraseDups _).filter _
  have compat : TablesAgree allowed orig table := by
    intro config allowedConfig pubkey
    by_cases mem : pubkey ∈ table.map Prod.fst
    · unfold builderConfigView
      rw [keepLookup pubkey mem]
    · unfold builderConfigView
      rw [lookup_eq_none_of_not_mem_map _ _ mem]
      by_cases eq : builderConfigView orig config pubkey = builderConfigGet config {}
      · exact eq
      · exact absurd ((keySpec pubkey).mpr ⟨config, allowedConfig, eq⟩) mem
  refine ⟨table, builderConfigsCompatible_iff.mpr compat, nodup, keySpec, keepLookup, ?_⟩
  intro other otherCompat
  have otherAgree := builderConfigsCompatible_iff.mp otherCompat
  have sub : ∀ key ∈ table.map Prod.fst, key ∈ other.map Prod.fst := fun key mem =>
    mem_map_fst_of_required otherAgree ((keySpec key).mp mem)
  have le := length_le_of_nodup_subset nodup sub
  simpa only [List.length_map] using le

private theorem resolve_explicit_eq {setting : BuilderConfigSetting}
    (explicit : ExplicitBuilderConfig setting) (first second : ClientBuilderConfig) :
    setting.resolve first = setting.resolve second := by
  obtain ⟨minBid, boostFactor, builders, rfl, allExplicit⟩ := explicit
  unfold BuilderConfigSetting.resolve
  simp only [Option.getD_some]
  have mapEq :
      List.mapM (BuilderEntrySetting.resolve first minBid boostFactor) builders =
        List.mapM (BuilderEntrySetting.resolve second minBid boostFactor) builders := by
    induction builders with
    | nil => rfl
    | cons entry rest ih =>
      have headEq :
          BuilderEntrySetting.resolve first minBid boostFactor entry =
            BuilderEntrySetting.resolve second minBid boostFactor entry := by
        obtain ⟨_, ⟨pks, hPks⟩, ⟨maxP, hMaxP⟩, ⟨minB, hMinB⟩, ⟨boost, hBoost⟩⟩ :=
          allExplicit entry List.mem_cons_self
        unfold BuilderEntrySetting.resolve
        simp [hPks, hMaxP, hMinB, hBoost]
      have tailEq := ih fun e mem => allExplicit e (List.mem_cons_of_mem _ mem)
      simp only [List.mapM_cons, headEq, tailEq]
  rw [mapEq]

/-- An explicit override must be retained whenever two allowed client defaults disagree. -/
theorem mem_keys_of_explicit_builderConfig {allowed : ClientConfig → Prop} {state : KeyState}
    {first second : ClientConfig}
    -- Both client configurations are allowed.
    (firstAllowed : allowed first) (secondAllowed : allowed second)
    -- The two client configurations disagree on an empty override.
    (different : builderConfigGet first {} ≠ builderConfigGet second {})
    -- The key's effective setting is fully explicit.
    {pubkey : BLSPubkey}
    (explicit : ExplicitBuilderConfig ((state.builderConfigs.lookup pubkey).getD {}))
    -- Any compatible replacement table.
    {table : List (BLSPubkey × BuilderConfigSetting)}
    (compatible : BuilderConfigsCompatible allowed state table) :
    -- The key must appear in the replacement table.
    pubkey ∈ table.map Prod.fst := by
  have sameView :
      builderConfigView state.builderConfigs first pubkey =
        builderConfigView state.builderConfigs second pubkey := by
    unfold builderConfigView builderConfigGet
    rw [resolve_explicit_eq explicit first.defaultBuilderConfig second.defaultBuilderConfig]
  have req : RequiredKey allowed state.builderConfigs pubkey := by
    by_cases eqFirst :
        builderConfigView state.builderConfigs first pubkey = builderConfigGet first {}
    · exact ⟨second, secondAllowed, fun eqSecond =>
        different (eqFirst.symm.trans (sameView.trans eqSecond))⟩
    · exact ⟨first, firstAllowed, eqFirst⟩
  exact mem_map_fst_of_required (builderConfigsCompatible_iff.mp compatible) req

end EthLib.Consensus.KeymanagerApi
