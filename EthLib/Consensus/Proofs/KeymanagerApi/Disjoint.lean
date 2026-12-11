module

public import EthLib.Consensus.Proofs.KeymanagerApi.RemoteKeys

/-!
# Proofs: no key is both a local and a remote key

Each import refuses a key that the client already knows, local or remote.

So every call, and every run of calls, keeps the local and the remote keys apart.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography Cryptography.Bls

variable {text : JsonText} {limits : Keystore.KdfLimits} {file : Option Interchange}

/-- No key of the client is both a local key and a remote key. -/
def KeyState.Disjoint (state : KeyState) : Prop :=
  ∀ pubkey, state.isActive pubkey = true → state.isRemote pubkey = false

/-- A state whose local and remote keys are among those of a disjoint state is disjoint. -/
theorem KeyState.Disjoint.mono {state after : KeyState} (disjoint : state.Disjoint)
    (locals : ∀ pubkey, after.isActive pubkey = true → state.isActive pubkey = true)
    (remotes : ∀ pubkey, after.isRemote pubkey = true → state.isRemote pubkey = true) :
    after.Disjoint := by
  intro pubkey active
  cases remote : after.isRemote pubkey
  · rfl
  · have := disjoint pubkey (locals pubkey active)
    rw [remotes pubkey remote] at this
    cases this

/-! ## Local keys -/

/-- Importing one keystore keeps the local and the remote keys disjoint. -/
theorem disjoint_importKeystore {state : KeyState} (disjoint : state.Disjoint)
    (keystore password : String) :
    (importKeystore text limits file state keystore password).2.Disjoint := by
  intro pubkey active
  rw [isRemote_importKeystore]
  rcases isActive_importKeystore.mp active with held | ⟨imported, key, decoded, rfl⟩
  · exact disjoint _ held
  · -- An imported key was not known, so it is no remote key.
    obtain ⟨other, decodedOther, unknown, -⟩ := importKeystore_eq_imported_iff.mp imported
    rw [decoded, Except.ok.injEq] at decodedOther
    subst decodedOther
    simp only [KeyState.isKnown, Bool.or_eq_false_iff] at unknown
    exact unknown.2

/-- Importing keystores one after another keeps the local and the remote keys disjoint. -/
theorem disjoint_importKeystorePairs {state : KeyState} (disjoint : state.Disjoint)
    (pairs : List (String × String)) :
    (importKeystorePairs text limits file state pairs).2.Disjoint := by
  induction pairs generalizing state with
  | nil => exact disjoint
  | cons head rest ih =>
    obtain ⟨keystore, password⟩ := head
    exact ih (disjoint_importKeystore disjoint keystore password)

/-- A request to import keystores keeps the local and the remote keys disjoint. -/
theorem disjoint_importKeystores {state new : KeyState} {request : ImportKeystoresRequest}
    {statuses : List ImportStatus} (disjoint : state.Disjoint)
    (call : importKeystores text limits state request = .ok (statuses, new)) : new.Disjoint := by
  obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
  rw [show new = _ from congrArg Prod.snd eq]
  exact disjoint_importKeystorePairs disjoint _

/-- The call that imports keystores keeps the local and the remote keys disjoint. -/
theorem disjoint_postKeystores {state : KeyState} (disjoint : state.Disjoint) (body : Json) :
    (postKeystores text limits state body).2.Disjoint := by
  unfold postKeystores
  split
  · exact disjoint
  · split
    · exact disjoint
    · exact disjoint
    · rename_i call
      exact disjoint_importKeystores disjoint call

/-- A delete of local keys keeps the local and the remote keys disjoint. -/
theorem disjoint_deleteKeys {state : KeyState} (disjoint : state.Disjoint)
    (request : DeleteKeysRequest) : (deleteKeys state request).2.Disjoint := by
  have same : (deleteKeys state request).2 = (deleteLocalKeys state request.pubkeys).2 := by
    simp [deleteKeys]
  rw [same]
  refine disjoint.mono (fun _ active => isActive_of_isActive_deleteLocalKeys active)
    fun other remote => ?_
  rwa [isRemote_deleteLocalKeys] at remote

/-! ## Remote keys -/

/-- An import of one remote key keeps the local and the remote keys disjoint. -/
theorem disjoint_importRemoteKey {state : KeyState} (disjoint : state.Disjoint)
    (definition : ImportRemoteSignerDefinition) :
    (importRemoteKey state definition).2.Disjoint := by
  unfold importRemoteKey
  split
  · exact disjoint
  · rename_i known
    -- A key that the client does not know is no local key.
    have notActive : state.isActive definition.pubkey = false := by
      simp only [KeyState.isKnown, Bool.or_eq_true, not_or, Bool.not_eq_true] at known
      exact known.1
    intro pubkey active
    have held : state.isActive pubkey = true := active
    simp only [KeyState.isRemote, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff]
    refine ⟨disjoint pubkey held, ?_⟩
    cases same : (definition.pubkey == pubkey)
    · rfl
    · rw [beq_iff_eq] at same
      subst same
      rw [notActive] at held
      cases held

/-- An import of remote keys keeps the local and the remote keys disjoint. -/
theorem disjoint_importRemoteKeys {state : KeyState} (disjoint : state.Disjoint)
    (definitions : List ImportRemoteSignerDefinition) :
    (importRemoteKeys state definitions).2.Disjoint := by
  induction definitions generalizing state with
  | nil => exact disjoint
  | cons definition rest ih => exact ih (disjoint_importRemoteKey disjoint definition)

/-- A delete of one remote key keeps the local and the remote keys disjoint. -/
private theorem disjoint_deleteRemoteKey {state : KeyState} (disjoint : state.Disjoint)
    (pubkey : BLSPubkey) : (deleteRemoteKey state pubkey).2.Disjoint := by
  unfold deleteRemoteKey
  split
  · exact disjoint
  · split
    · -- The delete keeps the local keys, and removes remote keys only.
      refine disjoint.mono (fun _ active => active) fun other remote => ?_
      simp only [KeyState.isRemote, List.any_eq_true, List.mem_filter] at remote ⊢
      obtain ⟨key, ⟨member, -⟩, same⟩ := remote
      exact ⟨key, member, same⟩
    · exact disjoint

/-- A delete of remote keys keeps the local and the remote keys disjoint. -/
theorem disjoint_deleteRemoteKeys {state : KeyState} (disjoint : state.Disjoint)
    (pubkeys : List BLSPubkey) : (deleteRemoteKeys state pubkeys).2.Disjoint := by
  induction pubkeys generalizing state with
  | nil => exact disjoint
  | cons pubkey rest ih => exact ih (disjoint_deleteRemoteKey disjoint pubkey)

/-! ## Every call -/

/-- Every call of the Keymanager API keeps the local and the remote keys disjoint. -/
theorem disjoint_handleRequest {state : KeyState} (disjoint : state.Disjoint)
    (text : JsonText) (config : ClientConfig) (chain : Option ChainView) (method path : String)
    (body : Json) : (handleRequest text config chain state method path body).2.Disjoint := by
  -- A call that keeps both kinds of keys keeps them disjoint.
  refine KeyState.of_handleRequest (holds := KeyState.Disjoint)
    (fun after locals remotes =>
      disjoint.mono (fun _ active => by simpa only [KeyState.isActive, locals] using active)
        fun _ remote => by simpa only [KeyState.isRemote, remotes] using remote)
    (fun _ _ body => disjoint_postKeystores disjoint body) (fun _ body => ?_) (fun body => ?_)
    (fun body => ?_) text config chain method path body
  · unfold deleteKeystores
    split
    · exact disjoint
    · exact disjoint_deleteKeys disjoint _
  · unfold postRemoteKeys
    split
    · exact disjoint
    · exact disjoint_importRemoteKeys disjoint _
  · unfold deleteRemoteKeysCall
    split
    · exact disjoint
    · exact disjoint_deleteRemoteKeys disjoint _

/-- After a run of calls, no key of the client is both a local key and a remote key.

The client starts with disjoint keys, and each state of the run is the one that a call leaves. -/
theorem disjoint_of_run {states : Nat → KeyState} {k : Nat} (start : (states 0).Disjoint)
    (run : ∀ i < k, ∃ text client chain method path body,
      states (i + 1) = (handleRequest text client chain (states i) method path body).2) :
    (states k).Disjoint :=
  KeyState.of_run (fun _ disjoint => disjoint_handleRequest disjoint) start run

end EthLib.Consensus.KeymanagerApi
