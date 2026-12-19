module

public import EthLib.Consensus.KeymanagerApi.Settings
import EthLib.Base.Proofs.List

/-!
# Proofs: the settings of a key through the Keymanager API

The statements hold for the fee recipient, the gas limit and the graffiti alike.

A set then a get of the key gives the value set.

A delete then a get of the key gives the default.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography.Bls

namespace Setting

variable {α : Type} {setting : Setting α} {config : ClientConfig} {state : KeyState}
  {pubkey other : BLSPubkey}

/-- A setting whose state gives back the mappings put into it, and keeps the keys of the client. -/
def Lawful (setting : Setting α) : Prop :=
  ∀ state mappings, setting.mappings (setting.withMappings state mappings) = mappings ∧
    (setting.withMappings state mappings).localKeys = state.localKeys ∧
    (setting.withMappings state mappings).remoteKeys = state.remoteKeys

/-- A set then a get of the key gives the value set. -/
theorem get_set (lawful : setting.Lawful) (value : α) :
    setting.get config (setting.set state pubkey value) pubkey = value := by
  rw [get, set, (lawful _ _).1]
  simp

/-- A set on one key leaves the value of every other key unchanged. -/
theorem get_set_of_ne (lawful : setting.Lawful) (value : α) (different : other ≠ pubkey) :
    setting.get config (setting.set state pubkey value) other = setting.get config state other := by
  have : (other == pubkey) = false := by simpa using different
  rw [get, set, (lawful _ _).1, get]
  simp [List.lookup_cons, this, List.lookup_filter_bne_of_ne _ different]

/-- A delete then a get of the key gives the default. -/
theorem get_of_delete {after : KeyState} (lawful : setting.Lawful)
    (deleted : setting.delete state pubkey = .ok after) :
    setting.get config after pubkey = setting.default config := by
  unfold delete at deleted
  split at deleted
  · cases deleted
    rw [get, (lawful _ _).1, List.lookup_filter_bne_self]
    rfl
  · cases deleted

/-- A delete on one key leaves the value of every other key unchanged. -/
theorem get_of_delete_of_ne {after : KeyState} (lawful : setting.Lawful)
    (deleted : setting.delete state pubkey = .ok after) (different : other ≠ pubkey) :
    setting.get config after other = setting.get config state other := by
  unfold delete at deleted
  split at deleted
  · cases deleted
    rw [get, (lawful _ _).1, List.lookup_filter_bne_of_ne _ different, get]
  · cases deleted

/-- A delete on a key that the client does not manage gets HTTP 404. -/
theorem delete_of_isManaged_eq_false (unmanaged : state.isManaged pubkey = false) :
    setting.delete state pubkey = .error notManaged := by
  simp [delete, unmanaged]

/-- A delete on a key that the client manages succeeds, and removes its mappings. -/
theorem delete_of_isManaged (managed : state.isManaged pubkey = true) :
    setting.delete state pubkey =
      .ok (setting.withMappings state ((setting.mappings state).filter (·.1 != pubkey))) := by
  simp [delete, managed]

end Setting

/-- The fee recipient keeps its mappings. -/
theorem feeRecipientSetting_lawful : feeRecipientSetting.Lawful := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- The gas limit keeps its mappings. -/
theorem gasLimitSetting_lawful : gasLimitSetting.Lawful := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- The graffiti keeps its mappings. -/
theorem graffitiSetting_lawful : graffitiSetting.Lawful := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- A call through the API on a key that the client does not manage gets HTTP 404.

The state does not change. -/
theorem handle_of_isManaged_eq_false {α : Type} {calls : SettingCalls α}
    {config : ClientConfig} {state : KeyState} {method : String} {pubkey : BLSPubkey}
    {body : Json} (unmanaged : state.isManaged pubkey = false) :
    calls.handle config state method pubkey body = (Setting.notManaged, state) := by
  simp [SettingCalls.handle, unmanaged]

/-- A set through the API that gets HTTP 202, then a get of the key, answers the value set. -/
theorem handle_get_of_handle_set {α : Type} {calls : SettingCalls α} {config : ClientConfig}
    {state : KeyState} {pubkey : BLSPubkey} {body : Json} {value : α}
    (lawful : calls.setting.Lawful) (managed : state.isManaged pubkey = true)
    (read : calls.read body = .ok value) (allowed : calls.refuse value = none) (other : Json) :
    calls.handle config (calls.handle config state "POST" pubkey body).2 "GET" pubkey other =
      (calls.answer config pubkey value, calls.setting.set state pubkey value) := by
  have stillManaged : (calls.setting.set state pubkey value).isManaged pubkey = true := by
    obtain ⟨-, locals, remotes⟩ := lawful state
      ((pubkey, value) :: (calls.setting.mappings state).filter (·.1 != pubkey))
    simpa [Setting.set, KeyState.isManaged, KeyState.isKnown, KeyState.isActive, KeyState.isRemote,
      locals, remotes] using managed
  simp [SettingCalls.handle, managed, read, allowed, stillManaged, Setting.get_set lawful]

/-- A call through the API on a setting keeps each part of the state that its mappings leave. -/
theorem SettingCalls.field_handle {α β : Type} {calls : SettingCalls α} (field : KeyState → β)
    -- A change of the mappings of the setting keeps that part.
    (kept : ∀ state mappings, field (calls.setting.withMappings state mappings) = field state)
    (config : ClientConfig) (state : KeyState) (method : String) (pubkey : BLSPubkey)
    (body : Json) :
    field (calls.handle config state method pubkey body).2 = field state := by
  unfold SettingCalls.handle
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact kept _ _
    · split
      · rename_i deleted
        unfold Setting.delete at deleted
        split at deleted
        · cases deleted
          exact kept _ _
        · cases deleted
      · rfl
    · rfl

/-- A call through the API on a lawful setting keeps the local keys. -/
theorem SettingCalls.localKeys_handle {α : Type} {calls : SettingCalls α}
    (lawful : calls.setting.Lawful) (config : ClientConfig) (state : KeyState) (method : String)
    (pubkey : BLSPubkey) (body : Json) :
    (calls.handle config state method pubkey body).2.localKeys = state.localKeys :=
  SettingCalls.field_handle KeyState.localKeys (fun state m => (lawful state m).2.1) config state
    method pubkey body

/-- A call through the API on a lawful setting keeps the remote keys. -/
theorem SettingCalls.remoteKeys_handle {α : Type} {calls : SettingCalls α}
    (lawful : calls.setting.Lawful) (config : ClientConfig) (state : KeyState) (method : String)
    (pubkey : BLSPubkey) (body : Json) :
    (calls.handle config state method pubkey body).2.remoteKeys = state.remoteKeys :=
  SettingCalls.field_handle KeyState.remoteKeys (fun state m => (lawful state m).2.2) config state
    method pubkey body

section

variable {α : Type} {calls : SettingCalls α} {config : ClientConfig} {state : KeyState}
  {pubkey other : BLSPubkey} {body getBody : Json}

/-- A call through the API on a lawful setting keeps the keys that the client manages. -/
theorem SettingCalls.isManaged_handle {method : String} (lawful : calls.setting.Lawful) :
    (calls.handle config state method pubkey body).2.isManaged other = state.isManaged other := by
  simp [KeyState.isManaged, KeyState.isKnown, KeyState.isActive, KeyState.isRemote,
    SettingCalls.localKeys_handle lawful, SettingCalls.remoteKeys_handle lawful]

/-- A get on a key that the client manages answers its value, and keeps the state. -/
theorem SettingCalls.handle_get_of_isManaged (managed : state.isManaged pubkey = true) :
    calls.handle config state "GET" pubkey getBody =
      (calls.answer config pubkey (calls.setting.get config state pubkey), state) := by
  simp [SettingCalls.handle, managed]

/-- A delete on a managed key answers HTTP 204, even if the key has no mapping. -/
theorem handle_delete_of_isManaged (managed : state.isManaged pubkey = true) :
    (calls.handle config state "DELETE" pubkey body).1 = { status := 204, body := .null } := by
  simp [SettingCalls.handle, managed, Setting.delete_of_isManaged managed]

/-- For a lawful setting, a delete on a managed key, then a get of the key, answers the default. -/
theorem handle_get_of_handle_delete (lawful : calls.setting.Lawful)
    (managed : state.isManaged pubkey = true) :
    (calls.handle config (calls.handle config state "DELETE" pubkey body).2
      "GET" pubkey getBody).1 = calls.answer config pubkey (calls.setting.default config) := by
  have deleted := Setting.delete_of_isManaged (setting := calls.setting) managed
  rw [SettingCalls.handle_get_of_isManaged ((SettingCalls.isManaged_handle lawful).trans managed)]
  simp [SettingCalls.handle, managed, deleted, Setting.get_of_delete lawful deleted]

/-- For a lawful setting, a delete on one key leaves the get of every other key unchanged. -/
theorem handle_get_of_handle_delete_of_ne (lawful : calls.setting.Lawful)
    (different : other ≠ pubkey) :
    (calls.handle config (calls.handle config state "DELETE" pubkey body).2
      "GET" other getBody).1 = (calls.handle config state "GET" other getBody).1 := by
  -- A delete on a key that the client does not manage keeps the state.
  cases managed : state.isManaged pubkey
  · simp only [handle_of_isManaged_eq_false managed]
  -- A key that the client does not manage gets HTTP 404 before and after.
  cases otherManaged : state.isManaged other
  · rw [handle_of_isManaged_eq_false ((SettingCalls.isManaged_handle lawful).trans otherManaged),
      handle_of_isManaged_eq_false otherManaged]
  have deleted := Setting.delete_of_isManaged (setting := calls.setting) managed
  rw [SettingCalls.handle_get_of_isManaged
      ((SettingCalls.isManaged_handle lawful).trans otherManaged),
    SettingCalls.handle_get_of_isManaged otherManaged]
  simp [SettingCalls.handle, managed, deleted, Setting.get_of_delete_of_ne lawful deleted different]

end

/-- A set of the zero fee recipient on a managed key gets HTTP 400 and changes nothing. -/
theorem handle_feeRecipient_zero {config : ClientConfig} {state : KeyState}
    {pubkey : BLSPubkey} {body : Json} (managed : state.isManaged pubkey = true)
    (zero : feeRecipientCalls.read body = .ok (Vector.replicate 20 0)) :
    feeRecipientCalls.handle config state "POST" pubkey body =
      (badRequest "Cannot specify the 0x00 fee recipient address through the API", state) := by
  have read : requiredField "" "ethaddress" readEthAddress body = .ok (Vector.replicate 20 0) :=
    zero
  simp [SettingCalls.handle, feeRecipientCalls, read, managed]

end EthLib.Consensus.KeymanagerApi
