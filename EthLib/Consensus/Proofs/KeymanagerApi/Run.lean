module

public import EthLib.Consensus.KeymanagerApi.Server
public import EthLib.Consensus.Proofs.KeymanagerApi.BuilderConfig

/-!
# Proofs: a property that every call keeps holds after every run of calls

A run of calls is a sequence of states, each the one that a call leaves from the state before it.

A property of the keys alone holds after a call if each of the four calls on keys keeps it.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean

/-- A call on the key that a segment of a path names keeps what the call keeps for every key.

A segment that names no key leaves the state as it was. -/
theorem KeyState.of_withPubkey {holds : KeyState → Prop} {state : KeyState} (start : holds state)
    {segment : String} {call : Cryptography.Bls.BLSPubkey → Response × KeyState}
    (step : ∀ pubkey, holds (call pubkey).2) : holds (withPubkey segment state call).2 := by
  unfold withPubkey
  split
  · exact step _
  · exact start

/-- A property of the keys that the four calls on keys keep holds after every call. -/
theorem KeyState.of_handleRequest {holds : KeyState → Prop} {state : KeyState}
    -- Every state with the local and remote keys of `state` has the property.
    (kept : ∀ after : KeyState, after.localKeys = state.localKeys →
      after.remoteKeys = state.remoteKeys → holds after)
    -- Each import of keystores gives a state with the property.
    (postLocal : ∀ text limits body, holds (postKeystores text limits state body).2)
    -- Each deletion of keystores gives a state with the property.
    (deleteLocal : ∀ text body, holds (deleteKeystores text state body).2)
    -- Each import of remote keys gives a state with the property.
    (postRemote : ∀ body, holds (postRemoteKeys state body).2)
    -- Each deletion of remote keys gives a state with the property.
    (deleteRemote : ∀ body, holds (deleteRemoteKeysCall state body).2)
    -- A call: its JSON reader and printer, the client configuration, a chain view, and the request.
    (text : JsonText) (config : ClientConfig) (chain : Option ChainView) (method path : String)
    (body : Json) :
    -- The state that the call leaves has the property.
    holds (handleRequest text config chain state method path body).2 := by
  -- A call that leaves the state as it was keeps the property.
  have start : holds state := kept state rfl rfl
  -- A call on the setting of a key changes only the mappings of that setting.
  have setting : ∀ {α : Type} (calls : SettingCalls α), calls.setting.Lawful →
      ∀ method pubkey body, holds (calls.handle config state method pubkey body).2 :=
    fun _ lawful method pubkey body =>
      kept _ (SettingCalls.localKeys_handle lawful config state method pubkey body)
        (SettingCalls.remoteKeys_handle lawful config state method pubkey body)
  unfold handleRequest
  dsimp only
  split
  · exact start
  · exact postLocal _ _ _
  · exact deleteLocal _ _
  · exact start
  · exact postRemote _
  · exact deleteRemote _
  · exact KeyState.of_withPubkey start fun _ => setting _ feeRecipientSetting_lawful _ _ body
  · exact KeyState.of_withPubkey start fun _ => setting _ gasLimitSetting_lawful _ _ body
  · exact KeyState.of_withPubkey start fun _ => setting _ graffitiSetting_lawful _ _ body
  · exact KeyState.of_withPubkey start fun _ => setting _ builderConfigSetting_lawful _ _ body
  · exact KeyState.of_withPubkey start fun _ => start
  · exact start

/-- A property that every call of the Keymanager API keeps holds after a run of calls.

Each state of the run is the one that a call leaves from the state before it. -/
theorem KeyState.of_run {holds : KeyState → Prop}
    (step : ∀ state, holds state → ∀ text client chain method path body,
      holds (handleRequest text client chain state method path body).2)
    {states : Nat → KeyState} {k : Nat} (start : holds (states 0))
    (run : ∀ i < k, ∃ text client chain method path body,
      states (i + 1) = (handleRequest text client chain (states i) method path body).2) :
    holds (states k) := by
  induction k with
  | zero => exact start
  | succ n ih =>
    obtain ⟨text, client, chain, method, path, body, next⟩ := run n (Nat.lt_succ_self n)
    rw [next]
    exact step _ (ih fun i hi => run i (Nat.lt_succ_of_lt hi)) text client chain method path body

end EthLib.Consensus.KeymanagerApi
