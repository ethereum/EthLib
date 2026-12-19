module

public import EthLib.Consensus.KeymanagerApi.Server
public import EthLib.Consensus.Proofs.KeymanagerApi.Run
import EthLib.Consensus.Proofs.BuilderApi.AuthData

/-!
# Proofs: setting back the builder configuration that a get answers

Every stored builder configuration stays within the schema bounds after any run of Keymanager calls.

A get of any managed key answers HTTP 200, setting it back gets HTTP 202, and no get changes.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography.Bls BuilderApi

private theorem hexGroup_length (g : UInt16) :
    (Networking.Encoding.IpAddress.hexGroup g).length ≤ 4 := by
  unfold Networking.Encoding.IpAddress.hexGroup
  rw [Nat.length_toDigits_le_iff (by decide) (by decide)]
  have := g.toNat_lt
  omega

private theorem joinGroups_length :
    ∀ gs : List UInt16, (Networking.Encoding.IpAddress.joinGroups gs).length ≤ 5 * gs.length
  | [] => by simp [Networking.Encoding.IpAddress.joinGroups]
  | [g] => by
    have := hexGroup_length g
    simp [Networking.Encoding.IpAddress.joinGroups]
    omega
  | g :: g' :: gs => by
    have one := hexGroup_length g
    have rest := joinGroups_length (g' :: gs)
    unfold Networking.Encoding.IpAddress.joinGroups at rest ⊢
    simp only [List.map_cons, List.intercalate, List.flatten_cons, List.intersperse_cons_cons,
      List.length_append, List.length_cons, List.length_nil] at rest ⊢
    omega

private theorem compress_length (a : Vector UInt16 8) :
    (Networking.Encoding.IpAddress.compressIpv6 false a).toList.length ≤ 82 := by
  have size : a.toList.length = 8 := by simp
  unfold Networking.Encoding.IpAddress.compressIpv6 Networking.Encoding.IpAddress.compressGroups
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, String.toList_ofList]
  split
  · have := joinGroups_length a.toList
    omega
  · rename_i start length _
    have x := joinGroups_length (a.toList.take start)
    have y := joinGroups_length (a.toList.drop (start + length))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop] at x y ⊢
    omega

private theorem span_loop (p : Char → Bool) : ∀ l acc : List Char,
    List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | c :: l, acc => by
    have step : List.span.loop p (c :: l) acc =
        bif p c then List.span.loop p l (c :: acc) else (acc.reverse, c :: l) := by
      cases h : p c <;> simp only [List.span.loop, h, Bool.cond_true, Bool.cond_false]
    rw [step]
    cases h : p c <;> simp [h, span_loop p l]

private theorem span_parts (p : Char → Bool) (l : List Char) :
    l.span p = (l.takeWhile p, l.dropWhile p) := by
  simp [List.span, span_loop]

private theorem takeWhile_short (p : Char → Bool) (l : List Char) :
    (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_sublist p).length_le

private theorem utf8_length : ∀ cs : List Char, cs.length ≤ (String.ofList cs).utf8ByteSize
  | [] => by simp
  | c :: cs => by
    have rest := utf8_length cs
    have pos := c.utf8Size_pos
    have split : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
      apply String.toList_inj.mp
      simp
    rw [split, String.utf8ByteSize_append, String.utf8ByteSize_singleton, List.length_cons]
    omega

private theorem afterScheme_length {cs rest : List Char}
    (h : BuilderApi.afterScheme cs = some rest) :
    rest.length ≤ cs.length := by
  unfold BuilderApi.afterScheme at h
  split at h
  · rename_i c scheme tail parts
    split at h
    · cases h
      have whole := congrArg List.length
        (List.takeWhile_append_dropWhile (p := (· ≠ ':')) (l := cs))
      rw [span_parts] at parts
      have second := congrArg (fun p => p.2.length) parts
      simp only [List.length_cons] at second
      rw [List.length_append] at whole
      omega
    · cases h
  · cases h

private theorem urlHost_length {url text : String} (h : BuilderApi.urlHost url = .ok (.name text)) :
    text.toList.length ≤ url.toList.length := by
  unfold BuilderApi.urlHost at h
  split at h
  · rename_i rest scheme
    have short := afterScheme_length scheme
    dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · injection h with h
            injection h with h
            subst h
            simp only [String.toList_ofList, List.length_map, span_parts]
            refine Nat.le_trans (takeWhile_short _ _) ?_
            rw [List.length_reverse]
            refine Nat.le_trans (takeWhile_short _ _) ?_
            rw [List.length_reverse]
            exact Nat.le_trans (takeWhile_short _ _) short
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem chars_le_bytes (s : String) : s.toList.length ≤ s.utf8ByteSize := by
  simpa using utf8_length s.toList

/-- The default data of a URL within the bounds of the schema is within those of the data. -/
private theorem default_bounded {url : String} {data : ByteArray}
    (few : url.utf8ByteSize ≤ MAX_BUILDER_URL_SIZE)
    (h : BuilderApi.defaultAuthData url = .ok data) :
    1 ≤ data.size ∧ data.size ≤ MAX_BUILDER_AUTH_DATA_SIZE := by
  refine ⟨BuilderApi.defaultAuthData_nonempty h, ?_⟩
  have most : MAX_BUILDER_AUTH_DATA_SIZE = 4096 := rfl
  have urls : MAX_BUILDER_URL_SIZE = 2048 := rfl
  unfold BuilderApi.defaultAuthData at h
  cases found : BuilderApi.urlHost url with
  | error e => rw [found] at h; cases h
  | ok host =>
    rw [found] at h
    have key : ∀ text : List Char, text.length ≤ 4096 →
        (if text.all (·.toNat < 128) = true then Except.ok (BuilderApi.asciiBytes text)
          else Except.error BuilderApi.AuthDataError.nonAscii) = Except.ok data →
        data.size ≤ 4096 := by
      intro text short h
      split at h
      · injection h with h
        subst h
        simpa [BuilderApi.asciiBytes, ByteArray.size] using short
      · cases h
    rw [most]
    cases host with
    | name t =>
      refine key t.toList ?_ h
      have := urlHost_length found
      have := chars_le_bytes url
      omega
    | ipv6 a =>
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      refine key ('[' :: (Networking.Encoding.IpAddress.compressIpv6 false a).toList ++ [']']) ?_ h
      have := compress_length a
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-! ## What the readers bound -/

private def EntryBounded (e : BuilderEntrySetting) : Prop :=
  (1 ≤ e.url.utf8ByteSize ∧ e.url.utf8ByteSize ≤ MAX_BUILDER_URL_SIZE) ∧
    (∀ d, e.authData = some d → 1 ≤ d.size ∧ d.size ≤ MAX_BUILDER_AUTH_DATA_SIZE) ∧
    ∀ ks, e.builderPubkeys = some ks → ks.length ≤ MAX_BUILDER_PUBKEYS

/-- A list of entries that a set may store. -/
private def ListGood (es : List BuilderEntrySetting) : Prop :=
  es.length ≤ MAX_BUILDER_ENTRIES ∧ (∀ e ∈ es, EntryBounded e) ∧
    ({ builders := some es } : BuilderConfigSetting).refusal = none

private def SettingGood (s : BuilderConfigSetting) : Prop :=
  ∀ es, s.builders = some es → ListGood es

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

private theorem requiredField_ok {α : Type} {path name : String}
    {read : String → Json → Except KeymanagerError α} {document : Json} {value : α}
    (h : requiredField path name read document = .ok value) : ∃ p d, read p d = .ok value := by
  unfold requiredField at h
  obtain ⟨d, _, h⟩ := bind_ok_iff.mp h
  exact ⟨_, _, h⟩

private theorem readEntry_bounded {path : String} {document : Json} {e : BuilderEntrySetting}
    (h : readBuilderEntrySetting path document = .ok e) : EntryBounded e := by
  unfold readBuilderEntrySetting at h
  simp only [bind_ok_iff] at h
  obtain ⟨url, hurl, data, hdata, keys, hkeys, _, _, _, _, _, _, h⟩ := h
  cases h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, d, r⟩ := requiredField_ok hurl
    unfold readBuilderUrl at r
    obtain ⟨t, _, r⟩ := bind_ok_iff.mp r
    split at r
    · rename_i ok; cases r; exact ok
    · cases r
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

private theorem readEntries_bounded {path : String} {document : Json}
    {es : List BuilderEntrySetting}
    (h : readBuilderEntries path document = .ok es) :
    es.length ≤ MAX_BUILDER_ENTRIES ∧ ∀ e ∈ es, EntryBounded e := by
  unfold readBuilderEntries at h
  split at h
  · obtain ⟨all, read, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i few
      cases h
      refine ⟨few, fun e mem => ?_⟩
      obtain ⟨⟨element, index⟩, _, r⟩ := mapM_ok_mem read e mem
      exact readEntry_bounded r
    · cases h
  · cases h

private theorem readSetting_good {document : Json} {s : BuilderConfigSetting}
    (h : readBuilderConfigSetting document = .ok s) (allowed : s.refusal = none) :
    SettingGood s := by
  unfold readBuilderConfigSetting at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, _, _, _, builders, hb, h⟩ := h
  cases h
  rintro es rfl
  obtain ⟨p, d, r⟩ := optionalField_some hb
  obtain ⟨few, bounded⟩ := readEntries_bounded r
  exact ⟨few, bounded, allowed⟩

private theorem readClient_good {document : Json} {c : ClientBuilderConfig}
    (h : readClientBuilderConfig document = .ok c) : ListGood c.builders := by
  unfold readClientBuilderConfig at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨es, read, h⟩ := bind_ok_iff.mp h
  obtain ⟨p, d, r⟩ := requiredField_ok read
  obtain ⟨few, bounded⟩ := readEntries_bounded r
  cases refused : ({ builders := some es } : BuilderConfigSetting).refusal with
  | some m => simp [refused, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | none =>
    simp [refused, pure, Except.pure] at h
    subst h
    exact ⟨few, bounded, refused⟩

/-! ## Resolution keeps the bounds and the rules -/

private def pairOf (e : BuilderEntrySetting) :
    Except BuilderApi.AuthDataError (String × ByteArray) := do
  return (e.url, ← e.resolvedAuthData)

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

private theorem refusal_congr {es es' : List BuilderEntrySetting}
    (h : es'.mapM pairOf = es.mapM pairOf) :
    ({ builders := some es' } : BuilderConfigSetting).refusal =
      ({ builders := some es } : BuilderConfigSetting).refusal := by
  unfold BuilderConfigSetting.refusal
  simp only [Option.getD_some]
  change (match es'.mapM pairOf with | .error _ => _ | .ok _ => _) =
    (match es.mapM pairOf with | .error _ => _ | .ok _ => _)
  rw [h]

/-- The entries of a good list resolve, within bounds, to the same URLs and data. -/
private theorem resolve_list (client : ClientBuilderConfig) (minBid factor : UInt64) :
    ∀ (es : List BuilderEntrySetting) (pairs : List (String × ByteArray)),
      (∀ e ∈ es, EntryBounded e) → es.mapM pairOf = .ok pairs →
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
    obtain ⟨⟨low, high⟩, own, keys⟩ := bounded e (by simp)
    have sized : 1 ≤ data.size ∧ data.size ≤ MAX_BUILDER_AUTH_DATA_SIZE := by
      unfold BuilderEntrySetting.resolvedAuthData at derived
      split at derived
      · rename_i d given
        cases derived
        exact own _ given
      · exact default_bounded high derived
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

/-- A good setting under a good client resolves to a configuration that may be set as it is. -/
private theorem resolve_good {client : ClientBuilderConfig} {s : BuilderConfigSetting}
    (clientGood : ListGood client.builders) (good : SettingGood s) :
    ∃ r, s.resolve client = .ok r ∧ r.builders.length ≤ MAX_BUILDER_ENTRIES ∧
      (∀ e ∈ r.builders, e.WithinBounds) ∧ r.toSetting.refusal = none := by
  obtain ⟨few, bounded, allowed⟩ : ListGood (s.builders.getD client.builders) := by
    cases h : s.builders with
    | none => exact clientGood
    | some es => exact good es h
  obtain ⟨pairs, paired⟩ := pairs_of_refusal allowed
  obtain ⟨out, resolved, size, within, same⟩ := resolve_list client
    (s.minBid.getD client.minBid) (s.builderBoostFactor.getD client.builderBoostFactor) _ _
    bounded paired
  refine ⟨⟨s.minBid.getD client.minBid, s.builderBoostFactor.getD client.builderBoostFactor,
    out⟩, ?_, size ▸ few, within, ?_⟩
  · simp [BuilderConfigSetting.resolve, resolved, bind, Except.bind, pure, Except.pure]
  · exact (refusal_congr (same.trans paired.symm)).trans allowed

/-! ## Every call keeps the stored configurations good -/

private def StateGood (state : KeyState) : Prop := ∀ p ∈ state.builderConfigs, SettingGood p.2

private theorem importKeystore_kept (text : JsonText)
    (limits : EthLib.Cryptography.Keystore.KdfLimits)
    (file : Option Interchange) (state : KeyState) (a b : String) :
    (importKeystore text limits file state a b).2.builderConfigs = state.builderConfigs := by
  unfold importKeystore
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private theorem importPairs_kept (text : JsonText) (limits : EthLib.Cryptography.Keystore.KdfLimits)
    (file : Option Interchange) : ∀ (pairs : List (String × String)) (state : KeyState),
    (importKeystorePairs text limits file state pairs).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | (a, b) :: rest, state =>
    (importPairs_kept text limits file rest _).trans
      (importKeystore_kept text limits file state a b)

private theorem postKeystores_kept (text : JsonText)
    (limits : EthLib.Cryptography.Keystore.KdfLimits) (state : KeyState)
    (body : Json) : (postKeystores text limits state body).2.builderConfigs =
      state.builderConfigs := by
  unfold postKeystores
  split
  · rfl
  · rename_i request _
    split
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
               (importPairs_kept _ _ _ _ _)))

private theorem deleteLocal_kept : ∀ (keys : List BLSPubkey) (state : KeyState),
    (deleteLocalKeys state keys).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | key :: rest, state => by
    refine (deleteLocal_kept rest _).trans ?_
    change (deleteLocalKey state key).2.builderConfigs = _
    unfold deleteLocalKey
    repeat' split
    all_goals rfl

private theorem deleteKeystores_kept (text : JsonText) (state : KeyState) (body : Json) :
    (deleteKeystores text state body).2.builderConfigs = state.builderConfigs := by
  unfold deleteKeystores
  split
  · rfl
  · exact deleteLocal_kept _ _

private theorem importRemote_kept : ∀ (keys : List ImportRemoteSignerDefinition) (state : KeyState),
    (importRemoteKeys state keys).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | key :: rest, state => by
    refine (importRemote_kept rest _).trans ?_
    change (importRemoteKey state key).2.builderConfigs = _
    unfold importRemoteKey
    repeat' split
    all_goals rfl

private theorem postRemoteKeys_kept (state : KeyState) (body : Json) :
    (postRemoteKeys state body).2.builderConfigs = state.builderConfigs := by
  unfold postRemoteKeys
  split
  · rfl
  · exact importRemote_kept _ _

private theorem deleteRemote_kept : ∀ (keys : List BLSPubkey) (state : KeyState),
    (deleteRemoteKeys state keys).2.builderConfigs = state.builderConfigs
  | [], _ => rfl
  | key :: rest, state => by
    refine (deleteRemote_kept rest _).trans ?_
    change (deleteRemoteKey state key).2.builderConfigs = _
    unfold deleteRemoteKey
    repeat' split
    all_goals rfl

private theorem deleteRemoteKeysCall_kept (state : KeyState) (body : Json) :
    (deleteRemoteKeysCall state body).2.builderConfigs = state.builderConfigs := by
  unfold deleteRemoteKeysCall
  split
  · rfl
  · exact deleteRemote_kept _ _

/-- A call on another setting keeps the stored builder configurations. -/
private theorem handle_kept {α : Type} (calls : SettingCalls α)
    (other : ∀ state m, (calls.setting.withMappings state m).builderConfigs = state.builderConfigs)
    (config : ClientConfig) (state : KeyState) (method : String) (key : BLSPubkey) (body : Json) :
    (calls.handle config state method key body).2.builderConfigs = state.builderConfigs := by
  unfold SettingCalls.handle
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact other _ _
    · unfold Setting.delete
      split
      · rename_i after done
        split at done
        · cases done; exact other _ _
        · cases done
      · rfl
    · rfl

private theorem builder_handle_good {state : KeyState} (good : StateGood state)
    (config : ClientConfig)
    (method : String) (key : BLSPubkey) (body : Json) :
    StateGood (builderConfigCalls.handle config state method key body).2 := by
  unfold SettingCalls.handle
  split
  · exact good
  · split
    · exact good
    · split
      · exact good
      · rename_i value read
        split
        · exact good
        · rename_i allowed
          intro p mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact readSetting_good read allowed
          · exact good p ((List.mem_filter.mp mem).1)
    · unfold Setting.delete
      split
      · rename_i after done
        split at done
        · cases done
          exact fun p mem => good p ((List.mem_filter.mp mem).1)
        · cases done
      · exact good
    · exact good

private theorem request_good {state : KeyState} (good : StateGood state) (text : JsonText)
    (config : ClientConfig) (chain : Option ChainView) (method path : String) (body : Json) :
    StateGood (handleRequest text config chain state method path body).2 := by
  have kept : ∀ after : KeyState, after.builderConfigs = state.builderConfigs → StateGood after :=
    fun after same p mem => good p (same ▸ mem)
  unfold handleRequest
  dsimp only
  split
  · exact good
  · exact kept _ (postKeystores_kept _ _ _ _)
  · exact kept _ (deleteKeystores_kept _ _ _)
  · exact good
  · exact kept _ (postRemoteKeys_kept _ _)
  · exact kept _ (deleteRemoteKeysCall_kept _ _)
  · exact KeyState.of_withPubkey good fun _ =>
      kept _ (handle_kept feeRecipientCalls (fun _ _ => rfl) _ _ _ _ _)
  · exact KeyState.of_withPubkey good fun _ =>
      kept _ (handle_kept gasLimitCalls (fun _ _ => rfl) _ _ _ _ _)
  · exact KeyState.of_withPubkey good fun _ =>
      kept _ (handle_kept graffitiCalls (fun _ _ => rfl) _ _ _ _ _)
  · exact KeyState.of_withPubkey good fun _ => builder_handle_good good _ _ _ _
  · exact KeyState.of_withPubkey good fun _ => good
  · exact good

private theorem lookup_mem {α : Type} {key : BLSPubkey} {value : α} :
    ∀ {l : List (BLSPubkey × α)}, l.lookup key = some value → ∃ p ∈ l, p.2 = value
  | [], h => by simp at h
  | (k, v) :: rest, h => by
    rw [List.lookup_cons] at h
    cases eq : key == k with
    | true =>
      simp only [eq] at h
      cases h; exact ⟨_, List.mem_cons_self, rfl⟩
    | false =>
      simp only [eq] at h
      obtain ⟨p, mem, same⟩ := lookup_mem h
      exact ⟨p, List.mem_cons_of_mem _ mem, same⟩

/-- Reading the builder configuration of a key and setting that answer changes no later answer. -/
theorem builderConfigCalls_get_set_of_run {config : ClientConfig} {document : Json}
    -- The configuration of the client is one that its own reader accepts.
    (client : readClientBuilderConfig document = .ok config.defaultBuilderConfig)
    {states : Nat → KeyState} {k : Nat}
    -- Each configuration stored at the start is one that a set accepts; there may be none.
    (start : ∀ stored ∈ (states 0).builderConfigs, ∃ body,
      readBuilderConfigSetting body = .ok stored.2 ∧ stored.2.refusal = none)
    -- Then any calls of the whole Keymanager API run, one after another.
    (run : ∀ i < k, ∃ text server chain method path body,
      states (i + 1) = (handleRequest text server chain (states i) method path body).2)
    -- The key is managed at the end of the run.
    {pubkey : BLSPubkey} (managed : (states k).isManaged pubkey = true) :
    -- There is a resolved configuration and post-set state with the following round-trip laws.
    ∃ resolved after,
      -- A get answers HTTP 200 with a resolved configuration, never the error with code 500.
      (∀ body, builderConfigCalls.handle config (states k) "GET" pubkey body =
        (dataResponse (resolvedBuilderConfigJson resolved), states k)) ∧
      -- A set of the data of that answer gets HTTP 202.
      builderConfigCalls.handle config (states k) "POST" pubkey
        (resolvedBuilderConfigJson resolved) = (⟨202, .null⟩, after) ∧
      -- Then a get of any key, this one included, answers as before the set.
      ∀ other body, (builderConfigCalls.handle config after "GET" other body).1 =
        (builderConfigCalls.handle config (states k) "GET" other body).1 := by
  have good : StateGood (states k) := by
    refine KeyState.of_run (holds := StateGood)
      (fun state good text server chain method path body => request_good good _ _ _ _ _ _)
      (fun p mem => ?_) run
    obtain ⟨body, read, allowed⟩ := start p mem
    exact readSetting_good read allowed
  have valued : SettingGood (builderConfigSetting.get config (states k) pubkey) := by
    unfold Setting.get
    cases found : (builderConfigSetting.mappings (states k)).lookup pubkey with
    | none => rintro es h; cases h
    | some value =>
      obtain ⟨p, mem, rfl⟩ := lookup_mem found
      exact good p mem
  obtain ⟨resolved, resolves, few, within, allowed⟩ := resolve_good (readClient_good client) valued
  have read := readBuilderConfigSetting_resolvedBuilderConfigJson resolved few within
  have answer : ∀ body, builderConfigCalls.handle config (states k) "GET" pubkey body =
      (dataResponse (resolvedBuilderConfigJson resolved), states k) := by
    intro body
    rw [builderConfigCalls_get managed]
    simp [builderConfigGet, resolves]
  have posted : builderConfigCalls.handle config (states k) "POST" pubkey
      (resolvedBuilderConfigJson resolved) =
        (⟨202, .null⟩, builderConfigSetting.set (states k) pubkey resolved.toSetting) := by
    simp [SettingCalls.handle, builderConfigCalls, managed, read, allowed]
  refine ⟨resolved, _, answer, posted, fun other body => ?_⟩
  have same : (builderConfigSetting.set (states k) pubkey resolved.toSetting).isManaged other =
      (states k).isManaged other := rfl
  by_cases key : other = pubkey
  · subst key
    rw [answer, builderConfigCalls_get (same.trans managed),
      Setting.get_set builderConfigSetting_lawful, builderConfigGet_toSetting]
  · cases held : (states k).isManaged other with
    | false =>
      rw [handle_of_isManaged_eq_false held, handle_of_isManaged_eq_false (same.trans held)]
    | true =>
      rw [builderConfigCalls_get held, builderConfigCalls_get (same.trans held),
        Setting.get_set_of_ne builderConfigSetting_lawful _ key]


end EthLib.Consensus.KeymanagerApi
