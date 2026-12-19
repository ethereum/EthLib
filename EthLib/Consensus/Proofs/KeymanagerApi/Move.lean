module

public import EthLib.Consensus.Proofs.KeymanagerApi.DeleteKeys
public import EthLib.Consensus.Proofs.KeymanagerApi.LocalKeys

/-!
# Proofs: a key moved between two validator clients keeps its slashing protection

A tool moves a key with two calls of the Keymanager API, as the [use case] "Move a key" says.

It deletes the key from the old client, and imports it with the returned data into the new one.

The new client then refuses every block and every vote of the key that the old client refused.

So the move opens no window in which the key can sign a slashable message.

The statement covers one key and one move.

Across two chains the import imports no key, so the statement speaks only of clients of one chain.

The data passes from one call to the other as a value, so the step through JSON text is not covered.

[use case]: https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/use-cases/README.md#move-a-key
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography Cryptography.Bls

variable {text : JsonText} {limits : Keystore.KdfLimits}
  {old old' new new' : KeyState} {pubkey : BLSPubkey} {response : DeleteKeysResponse}
  {keystore password : String} {key : LocalKey} {statuses : List ImportStatus}

/-- A local key, neither read-only nor remote, is deleted when a request names it alone. -/
theorem data_deleteKeys_singleton (active : old.isActive pubkey = true)
    (notReadonly : old.isReadonly pubkey = false) (notRemote : old.isRemote pubkey = false)
    (deleted : deleteKeys old ⟨[pubkey]⟩ = (response, old')) :
    response.data[0]? = some .deleted := by
  rw [getElem?_data_deleteKeys deleted]
  simp [deleteLocalKeys, deleteLocalKey, notReadonly, notRemote, active, finalStatus]

/-- After a move, the new client accepts a block of the key only if the old client accepted it. -/
theorem checkBlock_of_move {slot : Slot} {root : Root}
    -- The old client holds the key locally.
    (active : old.isActive pubkey = true)
    -- The key is not read-only there.
    (notReadonly : old.isReadonly pubkey = false)
    -- The key is not a remote key there.
    (notRemote : old.isRemote pubkey = false)
    -- A request to delete that key alone answers `response` and leaves the state `old'`.
    (deleted : deleteKeys old ⟨[pubkey]⟩ = (response, old'))
    -- The new client imports the keystore with the slashing protection data of that answer.
    (imported : importKeystores text limits new
      { keystores := [keystore]
        passwords := [password]
        slashingProtection := some (.ok response.slashingProtection) } = .ok (statuses, new'))
    -- The keystore gets the status imported.
    (status : statuses = [.imported])
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- That key is the moved key.
    (same : key.pubkey = pubkey)
    -- After the import, the new client accepts a block of the key at `slot` with root `root`.
    (passed : new'.slashingProtection.checkBlock pubkey slot root = .ok ()) :
    -- The old client accepted that block.
    old.slashingProtection.checkBlock pubkey slot root = .ok () := by
  subst same
  have signed := checkBlockSigning_of_importKeystores (i := 0) imported rfl rfl
    (by rw [status]; rfl) rfl decoded passed
  rwa [blocksOf_slashingProtection_deleteKeys deleted (i := 0) rfl
    (data_deleteKeys_singleton active notReadonly notRemote deleted) rfl] at signed

/-- After a move, the new client accepts a vote of the key only if the old client accepted it. -/
theorem checkAttestation_of_move {source target : Epoch} {root : Root}
    -- The old client holds the key locally.
    (active : old.isActive pubkey = true)
    -- The key is not read-only there.
    (notReadonly : old.isReadonly pubkey = false)
    -- The key is not a remote key there.
    (notRemote : old.isRemote pubkey = false)
    -- A request to delete that key alone answers `response` and leaves the state `old'`.
    (deleted : deleteKeys old ⟨[pubkey]⟩ = (response, old'))
    -- The new client imports the keystore with the slashing protection data of that answer.
    (imported : importKeystores text limits new
      { keystores := [keystore]
        passwords := [password]
        slashingProtection := some (.ok response.slashingProtection) } = .ok (statuses, new'))
    -- The keystore gets the status imported.
    (status : statuses = [.imported])
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- That key is the moved key.
    (same : key.pubkey = pubkey)
    -- After the import, the new client accepts a vote of the key from `source` to `target`.
    (passed : new'.slashingProtection.checkAttestation pubkey source target root = .ok ()) :
    -- The old client accepted that vote.
    old.slashingProtection.checkAttestation pubkey source target root = .ok () := by
  subst same
  have signed := checkAttestationSigning_of_importKeystores (i := 0) imported rfl rfl
    (by rw [status]; rfl) rfl decoded passed
  rwa [attestationsOf_slashingProtection_deleteKeys deleted (i := 0) rfl
    (data_deleteKeys_singleton active notReadonly notRemote deleted) rfl] at signed

/-- After a move, the old client no longer holds the key as a local key. -/
theorem isActive_of_move (notReadonly : old.isReadonly pubkey = false)
    (notRemote : old.isRemote pubkey = false)
    (deleted : deleteKeys old ⟨[pubkey]⟩ = (response, old')) :
    old'.isActive pubkey = false := by
  cases active : old'.isActive pubkey
  · rfl
  · have := isReadonly_or_isRemote_of_isActive_deleteKeys deleted (List.mem_singleton_self pubkey)
      active
    rw [notReadonly, notRemote] at this
    simp at this

end EthLib.Consensus.KeymanagerApi
