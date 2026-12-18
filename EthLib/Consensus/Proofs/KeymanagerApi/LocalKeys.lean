module

public import EthLib.Consensus.KeymanagerApi.LocalKeys
public import EthLib.Consensus.Proofs.SlashingProtection
public import EthLib.Cryptography.Proofs.Keystore

/-!
# Proofs: importing keystores through the Keymanager API

A call that succeeds gives one status for each keystore.

A key with the status imported is held afterwards, and no key held before is removed.

The record refuses afterwards every message that it refused before.

A key imported with slashing protection data refuses every message that its entries refuse.

Data of another chain imports no key and leaves the state as it was.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography Cryptography.Bls

variable {text : JsonText} {limits : Keystore.KdfLimits} {file : Option Interchange}

/-! ## The public key of a keystore -/

/-- A keystore that decodes to a key passes each step of the decoding. -/
theorem steps_of_decodeKeystore {keystore password : String} {key : LocalKey}
    -- The keystore decodes, with the password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key) :
    -- The keystore reads as a document.
    ∃ document store secret secretKey, readKeystore text "" (.str keystore) = .ok document ∧
      -- The document reads as a store.
      Keystore.readStore document = .ok store ∧
      -- The store decrypts to a secret.
      Keystore.decryptStore limits store password = .ok secret ∧
      -- The secret is a BLS secret key.
      Signatures.SecretKey.fromBytes secret = .ok secretKey ∧
      -- The `pubkey` field of the store holds the public key of that secret key.
      store.metadata.pubkey = some (Signatures.skToPk secretKey) ∧
      -- The key that it gives holds that secret key.
      key.secretKey = secretKey ∧
      -- It holds the public key of that secret key.
      key.pubkey = Signatures.skToPk secretKey := by
  unfold decodeKeystore at decoded
  split at decoded
  · rename_i document read
    -- Each step that fails gives an error, so each one succeeds.
    cases stored : Keystore.readStore document with
    | error _ => simp [stored, Except.mapError, bind, Except.bind] at decoded
    | ok store =>
      cases decrypted : Keystore.decryptStore limits store password with
      | error _ => simp [stored, decrypted, Except.mapError, bind, Except.bind] at decoded
      | ok secret =>
        cases isKey : Signatures.SecretKey.fromBytes secret with
        | error _ =>
          simp [stored, decrypted, isKey, Except.mapError, bind, Except.bind] at decoded
        | ok secretKey =>
          cases check : Keystore.checkPubkey secret store.metadata
          · simp [stored, decrypted, isKey, check, Except.mapError, bind, Except.bind] at decoded
          · simp only [stored, decrypted, isKey, check, Except.mapError, bind, Except.bind,
              ↓reduceIte, pure, Except.pure, Except.ok.injEq] at decoded
            subst decoded
            -- The check holds, so the field is the public key of the secret key.
            exact ⟨document, store, secret, secretKey, read, stored, decrypted, isKey,
              (Keystore.checkPubkey_eq_true_iff isKey).mp check, rfl, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at decoded

/-- A keystore that decodes to a key holds the public key of that key in its `pubkey` field. -/
theorem pubkey_eq_of_decodeKeystore {keystore password : String} {key : LocalKey}
    (decoded : decodeKeystore text limits keystore password = .ok key) :
    ∃ document store, readKeystore text "" (.str keystore) = .ok document ∧
      Keystore.readStore document = .ok store ∧ store.metadata.pubkey = some key.pubkey := by
  obtain ⟨document, store, _, _, read, stored, _, _, held, _, pubkey⟩ :=
    steps_of_decodeKeystore decoded
  exact ⟨document, store, read, stored, pubkey ▸ held⟩

/-- A keystore whose `pubkey` field is missing or holds another key gets the error that says so. -/
theorem decodeKeystore_eq_error_of_pubkey_ne
    -- A keystore, its password, and what each step of the decoding gives.
    {keystore password : String} {document : Json}
    {store : Keystore.Store} {secret : ByteArray} {secretKey : Signatures.SecretKey}
    -- The keystore reads as a document.
    (read : readKeystore text "" (.str keystore) = .ok document)
    -- The document reads as a store.
    (stored : Keystore.readStore document = .ok store)
    -- The store decrypts to a secret.
    (decrypted : Keystore.decryptStore limits store password = .ok secret)
    -- The secret is a BLS secret key.
    (isKey : Signatures.SecretKey.fromBytes secret = .ok secretKey)
    -- The `pubkey` field is missing, or holds another key than that of the secret key.
    (other : store.metadata.pubkey ≠ some (Signatures.skToPk secretKey)) :
    -- The decoding fails with the error that says so.
    decodeKeystore text limits keystore password =
      .error "the keystore does not hold the public key of its secret" := by
  -- The check of the field fails: it is missing, or its key differs from that of the secret.
  have check : Keystore.checkPubkey secret store.metadata = false := by
    rw [← Bool.not_eq_true, Keystore.checkPubkey_eq_true_iff isKey]
    exact other
  simp [decodeKeystore, read, stored, decrypted, isKey, check, Except.mapError, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A keystore written with the public key of its secret key decodes to that secret key. -/
theorem decodeKeystore_of_encrypt
    -- A keystore, its password, the parameters of its encryption, and a secret.
    {keystore password : String} {kdf : Keystore.Kdf}
    {iv : Aes.Block} {metadata : Keystore.Metadata} {secret : ByteArray} {json : Json}
    {secretKey : Signatures.SecretKey}
    -- The secret is a BLS secret key.
    (isKey : Signatures.SecretKey.fromBytes secret = .ok secretKey)
    -- The secret is encrypted to `json`, with the public key of the secret key in its metadata.
    (written : Keystore.encrypt kdf iv
      { metadata with pubkey := some (Signatures.skToPk secretKey) } password secret = .ok json)
    -- The key derivation, with this password, fits the limits.
    (admitted : limits.admits (Keystore.passwordBytes password).size kdf = true)
    -- The keystore reads as `json`.
    (read : readKeystore text "" (.str keystore) = .ok json) :
    -- The keystore decodes to a key.
    ∃ key, decodeKeystore text limits keystore password = .ok key ∧
      -- That key holds the secret key.
      key.secretKey = secretKey := by
  obtain ⟨store, stored, check⟩ := Keystore.checkPubkey_encrypt isKey written
  -- Decryption reads the same store, then decrypts the secret.
  have decrypted : Keystore.decryptStore limits store password = .ok secret := by
    simpa [Keystore.decrypt, stored, bind, Except.bind] using
      Keystore.decrypt_encrypt written admitted
  refine ⟨⟨Signatures.skToPk secretKey, secretKey,
    ((json.getObjVal? "path").bind Json.getStr?).toOption.getD "", false⟩, ?_, rfl⟩
  simp only [decodeKeystore, read, stored, decrypted, isKey, check, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  rfl

/-! ## One keystore after another -/

/-- One status for each keystore. -/
theorem length_importKeystorePairs (state : KeyState) (pairs : List (String × String)) :
    (importKeystorePairs text limits file state pairs).1.length = pairs.length := by
  induction pairs generalizing state with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨keystore, password⟩ := pair
    simp [importKeystorePairs, ih]

/-- The keys held before one keystore are held after it, in the same order, first. -/
theorem localKeys_prefix_importKeystore (state : KeyState) (keystore password : String) :
    state.localKeys <+: (importKeystore text limits file state keystore password).2.localKeys := by
  unfold importKeystore
  split
  · exact List.prefix_refl _
  · split
    · exact List.prefix_refl _
    · split
      · exact List.prefix_refl _
      · exact List.prefix_append _ _

/-- The keys held before the keystores are held after them, in the same order, first. -/
theorem localKeys_prefix_importKeystorePairs (state : KeyState) (pairs : List (String × String)) :
    state.localKeys <+: (importKeystorePairs text limits file state pairs).2.localKeys := by
  induction pairs generalizing state with
  | nil => exact List.prefix_refl _
  | cons pair rest ih =>
    obtain ⟨keystore, password⟩ := pair
    exact (localKeys_prefix_importKeystore state keystore password).trans (ih _)

/-- An import of one keystore leaves the remote keys as they were. -/
theorem remoteKeys_importKeystore (state : KeyState) (keystore password : String) :
    (importKeystore text limits file state keystore password).2.remoteKeys = state.remoteKeys := by
  unfold importKeystore
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- An import of one keystore keeps the remote keys, so each key is remote as before. -/
theorem isRemote_importKeystore (state : KeyState) (keystore password : String)
    (pubkey : BLSPubkey) :
    (importKeystore text limits file state keystore password).2.isRemote pubkey =
      state.isRemote pubkey := by
  simp [KeyState.isRemote, remoteKeys_importKeystore]

/-- An import of keystores leaves the remote keys as they were. -/
theorem remoteKeys_importKeystorePairs (state : KeyState) (pairs : List (String × String)) :
    (importKeystorePairs text limits file state pairs).2.remoteKeys = state.remoteKeys := by
  induction pairs generalizing state with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨keystore, password⟩ := head
    simp only [importKeystorePairs]
    rw [ih, remoteKeys_importKeystore]

/-- The status of one keystore is imported exactly when it decrypts to a key not known.

The data, when sent, must also be of the chain of the record. -/
theorem importKeystore_eq_imported_iff {state : KeyState} {keystore password : String} :
    (importKeystore text limits file state keystore password).1 = .imported ↔
      ∃ key, decodeKeystore text limits keystore password = .ok key ∧
        state.isKnown key.pubkey = false ∧ file.all state.slashingProtection.sameChain = true := by
  unfold importKeystore
  split
  · simp_all
  · rename_i key decoded
    split
    · simp_all
    · split <;> simp_all

/-- A keystore of a key not known, with data of another chain, has the status error.

The state is left as it was. -/
theorem importKeystore_of_sameChain_eq_false {state : KeyState} {keystore password : String}
    {key : LocalKey} (decoded : decodeKeystore text limits keystore password = .ok key)
    (unknown : state.isKnown key.pubkey = false)
    (other : file.all state.slashingProtection.sameChain = false) :
    importKeystore text limits file state keystore password =
      (.error "the slashing protection data is of another chain", state) := by
  simp [importKeystore, decoded, unknown, other]

/-- With data of another chain, the keystores leave the state as it was. -/
theorem importKeystorePairs_of_sameChain_eq_false {state : KeyState}
    (other : file.all state.slashingProtection.sameChain = false) (pairs : List (String × String)) :
    (importKeystorePairs text limits file state pairs).2 = state := by
  induction pairs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨keystore, password⟩ := head
    have same : (importKeystore text limits file state keystore password).2 = state := by
      unfold importKeystore
      split
      · rfl
      · split
        · rfl
        · simp_all
    simp only [importKeystorePairs, same, ih]

/-- A keystore keeps the genesis validators root of the record. -/
theorem genesisValidatorsRoot_importKeystore (state : KeyState) (keystore password : String) :
    (importKeystore text limits file state
        keystore password).2.slashingProtection.genesisValidatorsRoot =
      state.slashingProtection.genesisValidatorsRoot := by
  unfold importKeystore loadProtection
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · dsimp only
          split <;> rfl
        · rfl

/-- The keystores keep the genesis validators root of the record.

So each keystore of a call is checked against the root that the record had before the call. -/
theorem genesisValidatorsRoot_importKeystorePairs (state : KeyState)
    (pairs : List (String × String)) :
    (importKeystorePairs text limits file state pairs).2.slashingProtection.genesisValidatorsRoot =
      state.slashingProtection.genesisValidatorsRoot := by
  induction pairs generalizing state with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨keystore, password⟩ := head
    simp only [importKeystorePairs]
    rw [ih, genesisValidatorsRoot_importKeystore]

/-- The status of one keystore is a duplicate exactly when it decrypts to a key already known. -/
theorem importKeystore_eq_duplicate_iff {state : KeyState} {keystore password : String} :
    (importKeystore text limits file state keystore password).1 = .duplicate ↔
      ∃ key, decodeKeystore text limits keystore password = .ok key ∧
        state.isKnown key.pubkey = true := by
  unfold importKeystore
  split
  · simp_all
  · rename_i key decoded
    split
    · simp_all
    · split <;> simp_all

/-- A key is active after one keystore exactly when it was before, or that keystore imported it. -/
theorem isActive_importKeystore {state : KeyState} {keystore password : String}
    {pubkey : BLSPubkey} :
    (importKeystore text limits file state keystore password).2.isActive pubkey = true ↔
      state.isActive pubkey = true ∨
        ((importKeystore text limits file state keystore password).1 = .imported ∧
          ∃ key, decodeKeystore text limits keystore password = .ok key ∧ key.pubkey = pubkey) := by
  unfold importKeystore
  split
  · simp_all
  · rename_i key decoded
    split
    · simp_all
    · split
      · simp_all
      · simp_all [KeyState.isActive, List.any_append]

/-- A key is known after one keystore exactly when it was before, or that keystore imported it. -/
theorem isKnown_importKeystore {state : KeyState} {keystore password : String}
    {pubkey : BLSPubkey} :
    (importKeystore text limits file state keystore password).2.isKnown pubkey = true ↔
      state.isKnown pubkey = true ∨
        ((importKeystore text limits file state keystore password).1 = .imported ∧
          ∃ key, decodeKeystore text limits keystore password = .ok key ∧ key.pubkey = pubkey) := by
  -- The remote keys stay, so only the local keys can make the key known.
  simp only [KeyState.isKnown, KeyState.isRemote, remoteKeys_importKeystore, Bool.or_eq_true,
    isActive_importKeystore]
  constructor
  · rintro ((active | imported) | remote)
    · exact .inl (.inl active)
    · exact .inr imported
    · exact .inl (.inr remote)
  · rintro ((active | remote) | imported)
    · exact .inl (.inl active)
    · exact .inr remote
    · exact .inl (.inr imported)

/-- A key is active after the keystores exactly when it was before, or one of them imported it. -/
theorem isActive_importKeystorePairs (state : KeyState) (pairs : List (String × String))
    (pubkey : BLSPubkey) :
    (importKeystorePairs text limits file state pairs).2.isActive pubkey = true ↔
      state.isActive pubkey = true ∨
        ∃ (i : Nat) (pair : String × String) (key : LocalKey), pairs[i]? = some pair ∧
          (importKeystorePairs text limits file state pairs).1[i]? = some ImportStatus.imported ∧
          decodeKeystore text limits pair.1 pair.2 = .ok key ∧ key.pubkey = pubkey := by
  induction pairs generalizing state with
  | nil => simp [importKeystorePairs]
  | cons pair rest ih =>
    obtain ⟨keystore, password⟩ := pair
    simp only [importKeystorePairs]
    rw [ih, isActive_importKeystore]
    constructor
    · rintro ((held | ⟨imported, key, decoded, rfl⟩) | ⟨i, pair, key, found, status, decoded, rfl⟩)
      · exact .inl held
      · exact .inr ⟨0, (keystore, password), key, rfl, by simp [imported], decoded, rfl⟩
      · exact .inr ⟨i + 1, pair, key, by simpa using found, by simpa using status, decoded, rfl⟩
    · rintro (held | ⟨i, pair, key, found, status, decoded, rfl⟩)
      · exact .inl (.inl held)
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found status
          subst found
          exact .inl (.inr ⟨status, key, decoded, rfl⟩)
        | succ i =>
          exact .inr ⟨i, pair, key, by simpa using found, by simpa using status, decoded, rfl⟩

/-- A keystore is a duplicate exactly when its key was known or an earlier keystore imported it. -/
theorem duplicate_iff_importKeystorePairs
    -- The state of the keys before the import.
    (state : KeyState)
    -- The keystores with their passwords, and the position `i` of one of them.
    (pairs : List (String × String)) (i : Nat)
    -- The keystore at `i`, with its password, is `pair`.
    (pair : String × String) (found : pairs[i]? = some pair) :
    -- The keystore at `i` gets the status duplicate exactly when the following holds.
    (importKeystorePairs text limits file state pairs).1[i]? = some .duplicate ↔
      -- It decodes to a key.
      ∃ key, decodeKeystore text limits pair.1 pair.2 = .ok key ∧
        -- That key was known before the keystores.
        (state.isKnown key.pubkey = true ∨
          -- Or the keystores hold, at a position `j` before `i`, a keystore `earlier`.
          ∃ j < i, ∃ earlier other, pairs[j]? = some earlier ∧
            -- That keystore got the status imported.
            (importKeystorePairs text limits file state pairs).1[j]? = some .imported ∧
            -- And it decodes to a key with the same public key.
            decodeKeystore text limits earlier.1 earlier.2 = .ok other ∧
            other.pubkey = key.pubkey) := by
  induction pairs generalizing state i with
  | nil => simp at found
  | cons first rest ih =>
    obtain ⟨keystore, password⟩ := first
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp only [importKeystorePairs, List.getElem?_cons_zero, Option.some.injEq,
        importKeystore_eq_duplicate_iff, Nat.not_lt_zero, false_and, exists_false, or_false]
    | succ i =>
      simp only [List.getElem?_cons_succ] at found
      simp only [importKeystorePairs, List.getElem?_cons_succ]
      rw [ih _ i found]
      constructor
      · rintro ⟨key, decoded, active | ⟨j, lt, earlier, other, at_j, status, decodedOther, same⟩⟩
        · refine ⟨key, decoded, ?_⟩
          rcases isKnown_importKeystore.mp active with held | ⟨imported, other, decodedOther, same⟩
          · exact .inl held
          · exact .inr ⟨0, Nat.zero_lt_succ _, (keystore, password), other, rfl,
              by simp [imported], decodedOther, same⟩
        · exact ⟨key, decoded, .inr ⟨j + 1, Nat.succ_lt_succ lt, earlier, other,
            by simpa using at_j,
            by simpa using status, decodedOther, same⟩⟩
      · rintro ⟨key, decoded, active | ⟨j, lt, earlier, other, at_j, status, decodedOther, same⟩⟩
        · refine ⟨key, decoded, .inl (isKnown_importKeystore.mpr (.inl active))⟩
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at at_j status
            subst at_j
            exact ⟨key, decoded, .inl (isKnown_importKeystore.mpr
              (.inr ⟨status, other, decodedOther, same⟩))⟩
          | succ j =>
            exact ⟨key, decoded, .inr ⟨j, Nat.lt_of_succ_lt_succ lt, earlier, other,
              by simpa using at_j, by simpa using status, decodedOther, same⟩⟩

/-- A keystore of the request with the status imported holds a key that is active afterwards. -/
theorem exists_mem_localKeys_importKeystorePairs (state : KeyState)
    (pairs : List (String × String)) (i : Nat)
    (pair : String × String) (found : pairs[i]? = some pair)
    (imported : (importKeystorePairs text limits file state pairs).1[i]? = some .imported) :
    ∃ key, decodeKeystore text limits pair.1 pair.2 = .ok key ∧
      key ∈ (importKeystorePairs text limits file state pairs).2.localKeys := by
  induction pairs generalizing state i with
  | nil => simp at found
  | cons first rest ih =>
    obtain ⟨keystore, password⟩ := first
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp only [importKeystorePairs, List.getElem?_cons_zero, Option.some.injEq] at imported
      obtain ⟨key, decoded, unknown, same⟩ := importKeystore_eq_imported_iff.mp imported
      refine ⟨key, decoded, (localKeys_prefix_importKeystorePairs _ rest).subset ?_⟩
      simp [decoded, unknown, same]
    | succ i =>
      simp only [List.getElem?_cons_succ] at found
      simp only [importKeystorePairs, List.getElem?_cons_succ] at imported ⊢
      exact ih _ i found imported

/-! ## The record -/

/-- The record after a key is imported accepts a block only if the record before accepts it. -/
theorem checkBlock_of_loadProtection {held : Interchange} {owner pubkey : BLSPubkey} {slot : Slot}
    {root : Root} (passed : (loadProtection file owner held).checkBlock pubkey slot root = .ok ()) :
    held.checkBlock pubkey slot root = .ok () := by
  cases file with
  | none => exact passed
  | some data =>
    simp only [loadProtection] at passed
    split at passed
    · exact passed
    · exact EthLib.Consensus.checkBlock_of_importFile passed

/-- The record after a key is imported accepts a vote only if the record before accepts it. -/
theorem checkAttestation_of_loadProtection {held : Interchange} {owner pubkey : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (loadProtection file owner held).checkAttestation pubkey source target root =
      .ok ()) :
    held.checkAttestation pubkey source target root = .ok () := by
  cases file with
  | none => exact passed
  | some data =>
    simp only [loadProtection] at passed
    split at passed
    · exact passed
    · exact EthLib.Consensus.checkAttestation_of_importFile passed

/-- The record after one keystore is the record before it, or that record after a key's import. -/
theorem slashingProtection_importKeystore (state : KeyState) (keystore password : String) :
    (importKeystore text limits file state keystore password).2.slashingProtection =
        state.slashingProtection ∨
      ∃ key, (importKeystore text limits file state keystore password).1 = .imported ∧
        decodeKeystore text limits keystore password = .ok key ∧
        (importKeystore text limits file state keystore password).2.slashingProtection =
          loadProtection file key.pubkey state.slashingProtection := by
  unfold importKeystore
  split
  · exact .inl rfl
  · rename_i key decoded
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact .inr ⟨key, rfl, decoded, rfl⟩

/-- The record after a keystore with the status imported is the record after its key's import. -/
theorem slashingProtection_importKeystore_of_imported {state : KeyState}
    {keystore password : String}
    {key : LocalKey}
    (imported : (importKeystore text limits file state keystore password).1 = .imported)
    (decoded : decodeKeystore text limits keystore password = .ok key) :
    (importKeystore text limits file state keystore password).2.slashingProtection =
      loadProtection file key.pubkey state.slashingProtection := by
  simp only [importKeystore, decoded] at imported ⊢
  split at imported
  · simp_all
  · split at imported <;> simp_all

/-- A property of records that each import of a key keeps backwards holds before the keystores.

It holds there whenever it holds after them. -/
theorem accepts_of_importKeystorePairs {accepts : Interchange → Prop}
    (back : ∀ owner held, accepts (loadProtection file owner held) → accepts held)
    {state : KeyState} {pairs : List (String × String)}
    (passed : accepts (importKeystorePairs text limits file state pairs).2.slashingProtection) :
    accepts state.slashingProtection := by
  induction pairs generalizing state with
  | nil => exact passed
  | cons first rest ih =>
    obtain ⟨keystore, password⟩ := first
    have earlier := ih (state := (importKeystore text limits file state keystore password).2) passed
    rcases slashingProtection_importKeystore (text := text) (limits := limits) (file := file) state
      keystore password with same | ⟨key, -, -, loaded⟩
    · rwa [same] at earlier
    · rw [loaded] at earlier
      exact back _ _ earlier

/-- After the keystores, the record accepts a block only if the record before accepts it. -/
theorem checkBlock_of_importKeystorePairs {state : KeyState} {pairs : List (String × String)}
    {pubkey : BLSPubkey} {slot : Slot} {root : Root}
    (passed : (importKeystorePairs text limits file state pairs).2.slashingProtection.checkBlock
      pubkey slot root = .ok ()) :
    state.slashingProtection.checkBlock pubkey slot root = .ok () :=
  accepts_of_importKeystorePairs
    (accepts := fun record => record.checkBlock pubkey slot root = .ok ())
    (fun _ _ accepted => checkBlock_of_loadProtection accepted) passed

/-- After the keystores, the record accepts a vote only if the record before accepts it. -/
theorem checkAttestation_of_importKeystorePairs {state : KeyState} {pairs : List (String × String)}
    {pubkey : BLSPubkey} {source target : Epoch} {root : Root}
    (passed :
      (importKeystorePairs text limits file state pairs).2.slashingProtection.checkAttestation
        pubkey source target root = .ok ()) :
    state.slashingProtection.checkAttestation pubkey source target root = .ok () :=
  accepts_of_importKeystorePairs
    (accepts := fun record => record.checkAttestation pubkey source target root = .ok ())
    (fun _ _ accepted => checkAttestation_of_loadProtection accepted) passed

/-- A property each import keeps backwards, true after the keystores, holds after each import. -/
theorem exists_loadProtection_of_importKeystorePairs
    -- A property of the record, and the slashing protection data sent.
    {accepts : Interchange → Prop}
    {data : Interchange}
    -- If the property holds after the data is loaded for a key, it held on the record before.
    (back : ∀ owner held, accepts (loadProtection (some data) owner held) → accepts held)
    -- The state of the keys, the keystores, a position `i`, a keystore and a key.
    {state : KeyState} {pairs : List (String × String)} {i : Nat} {pair : String × String}
    {key : LocalKey}
    -- The keystore at position `i` is `pair`.
    (found : pairs[i]? = some pair)
    -- That keystore gets the status imported.
    (imported : (importKeystorePairs text limits (some data) state pairs).1[i]? = some .imported)
    -- It decodes to the key `key`.
    (decoded : decodeKeystore text limits pair.1 pair.2 = .ok key)
    -- The property holds on the record after the keystores.
    (passed : accepts
        (importKeystorePairs text limits (some data) state pairs).2.slashingProtection) :
    -- The property holds on some record once the data is loaded into it for that key.
    ∃ held, accepts (loadProtection (some data) key.pubkey held) := by
  induction pairs generalizing state i with
  | nil => simp at found
  | cons first rest ih =>
    obtain ⟨keystore, password⟩ := first
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp only [importKeystorePairs, List.getElem?_cons_zero, Option.some.injEq] at imported passed
      have earlier := accepts_of_importKeystorePairs back passed
      rw [slashingProtection_importKeystore_of_imported imported decoded] at earlier
      exact ⟨_, earlier⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at found
      simp only [importKeystorePairs, List.getElem?_cons_succ] at imported passed
      exact ih found imported passed

/-- After a key is imported with data, the record limits the blocks of that key.

A block that it accepts meets conditions 1 and 2 of EIP-3076 against those blocks in the data. -/
theorem checkBlockSigning_of_loadProtection {data held : Interchange} {pubkey : BLSPubkey}
    {slot : Slot} {root : Root}
    (passed : (loadProtection (some data) pubkey held).checkBlock pubkey slot root = .ok ()) :
    checkBlockSigning (data.blocksOf pubkey) slot root = .ok () := by
  rw [← blocksOf_entriesOf (keys := [pubkey]) (List.mem_singleton_self pubkey)]
  simp only [loadProtection] at passed
  split at passed
  · rename_i empty
    have none : (data.entriesOf [pubkey]).data = [] := List.isEmpty_iff.mp empty
    simp [Interchange.blocksOf, none, checkBlockSigning, checkBlockSlot, minBlockSlot, ensure,
      bind, Except.bind]
  · exact checkBlockSigning_of_foldl_importFile (files := [data.entriesOf [pubkey]]) passed _
      (by simp)

/-- After a key is imported with data, the record limits the votes of that key.

A vote that it accepts meets conditions 3, 4 and 5 of EIP-3076 against those votes in the data. -/
theorem checkAttestationSigning_of_loadProtection {data held : Interchange} {pubkey : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (loadProtection (some data) pubkey held).checkAttestation pubkey source target root =
      .ok ()) :
    checkAttestationSigning (data.attestationsOf pubkey) source target root = .ok () := by
  rw [← attestationsOf_entriesOf (keys := [pubkey]) (List.mem_singleton_self pubkey)]
  simp only [loadProtection] at passed
  split at passed
  · rename_i empty
    have none : (data.entriesOf [pubkey]).data = [] := List.isEmpty_iff.mp empty
    simp [Interchange.attestationsOf, none, checkAttestationSigning, checkSourceEpoch,
      checkTargetEpoch, minSourceEpoch, minTargetEpoch, ensure, bind, Except.bind]
  · exact checkAttestationSigning_of_foldl_importFile (files := [data.entriesOf [pubkey]]) passed _
      (by simp)

/-- After a key is imported with data, a block that the record accepts is after the key's blocks.

Those are the blocks of the key in the data. -/
theorem lt_slot_of_loadProtection {data held : Interchange} {pubkey : BLSPubkey} {slot : Slot}
    {root : Root}
    (passed : (loadProtection (some data) pubkey held).checkBlock pubkey slot root = .ok ()) :
    ∀ old ∈ data.blocksOf pubkey, old.slot < slot := by
  rw [← blocksOf_entriesOf (keys := [pubkey]) (List.mem_singleton_self pubkey)]
  simp only [loadProtection] at passed
  split at passed
  · rename_i empty
    have none : (data.entriesOf [pubkey]).data = [] := List.isEmpty_iff.mp empty
    simp [Interchange.blocksOf, none]
  · intro old member
    exact lt_slot_of_importFile passed old (List.mem_append_right _ member)

/-- After a key is imported with data, a vote that the record accepts has a source at least each.

Each is the source of a vote of the key in the data. -/
theorem le_sourceEpoch_of_loadProtection {data held : Interchange} {pubkey : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (loadProtection (some data) pubkey held).checkAttestation pubkey source target root =
      .ok ()) :
    ∀ old ∈ data.attestationsOf pubkey, old.sourceEpoch ≤ source := by
  rw [← attestationsOf_entriesOf (keys := [pubkey]) (List.mem_singleton_self pubkey)]
  simp only [loadProtection] at passed
  split at passed
  · rename_i empty
    have none : (data.entriesOf [pubkey]).data = [] := List.isEmpty_iff.mp empty
    simp [Interchange.attestationsOf, none]
  · intro old member
    exact le_sourceEpoch_of_importFile passed old (List.mem_append_right _ member)

/-- After a key is imported with data, a vote that the record accepts has a target after each.

Each is the target of a vote of the key in the data. -/
theorem lt_targetEpoch_of_loadProtection {data held : Interchange} {pubkey : BLSPubkey}
    {source target : Epoch} {root : Root}
    (passed : (loadProtection (some data) pubkey held).checkAttestation pubkey source target root =
      .ok ()) :
    ∀ old ∈ data.attestationsOf pubkey, old.targetEpoch < target := by
  rw [← attestationsOf_entriesOf (keys := [pubkey]) (List.mem_singleton_self pubkey)]
  simp only [loadProtection] at passed
  split at passed
  · rename_i empty
    have none : (data.entriesOf [pubkey]).data = [] := List.isEmpty_iff.mp empty
    simp [Interchange.attestationsOf, none]
  · intro old member
    exact lt_targetEpoch_of_importFile passed old (List.mem_append_right _ member)

/-! ## The call -/

variable {state new : KeyState} {request : ImportKeystoresRequest} {statuses : List ImportStatus}

/-- A request whose lists of keystores and passwords differ in length is refused. -/
theorem importKeystores_eq_error_of_length_ne
    (mismatch : request.keystores.length ≠ request.passwords.length) :
    importKeystores text limits state request =
      .error (.lengthMismatch request.keystores.length request.passwords.length) := by
  simp [importKeystores, mismatch, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A call that succeeds had lists of equal length, and processed each keystore in order.

The data that it loads is the slashing protection data of the request, when a keystore is sent. -/
theorem importKeystores_eq_ok
    (call : importKeystores text limits state request = .ok (statuses, new)) :
    request.keystores.length = request.passwords.length ∧
      ∃ file, (statuses, new) =
          importKeystorePairs text limits file state (request.keystores.zip request.passwords) ∧
        (request.keystores ≠ [] → ∀ data, request.slashingProtection = some (.ok data) →
          file = some data) := by
  unfold importKeystores at call
  by_cases equal : request.keystores.length = request.passwords.length
  · refine ⟨equal, ?_⟩
    by_cases empty : request.keystores = []
    · have noPasswords : request.passwords.length = 0 := by simpa [empty] using equal.symm
      simp [empty, noPasswords, pure, Except.pure] at call
      obtain ⟨rfl, rfl⟩ := call
      exact ⟨none, by simp [empty, importKeystorePairs], fun nonempty => absurd empty nonempty⟩
    · cases sent : request.slashingProtection with
      | none =>
        simp [equal, empty, sent, bind, Except.bind, pure, Except.pure] at call
        exact ⟨none, call.symm, fun _ data absent => by simp at absent⟩
      | some read =>
        cases read with
        | error error => simp [equal, empty, sent, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at call
        | ok data =>
          simp [equal, empty, sent, bind, Except.bind, pure, Except.pure] at call
          refine ⟨some data, call.symm, fun _ other present => ?_⟩
          simp only [Option.some.injEq, Except.ok.injEq] at present
          subst present
          rfl
  · simp [equal, bind, Except.bind] at call

/-- A call that succeeds gives one status for each keystore. -/
theorem length_of_importKeystores
    (call : importKeystores text limits state request = .ok (statuses, new)) :
    statuses.length = request.keystores.length := by
  obtain ⟨equal, file, eq, -⟩ := importKeystores_eq_ok call
  have := length_importKeystorePairs (text := text) (limits := limits) (file := file) state
    (request.keystores.zip request.passwords)
  rw [← eq] at this
  simpa [List.length_zip, equal] using this

/-- A call that succeeds removes no key: the keys held before come first, in the same order. -/
theorem localKeys_prefix_of_importKeystores
    (call : importKeystores text limits state request = .ok (statuses, new)) :
    state.localKeys <+: new.localKeys := by
  obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
  have := localKeys_prefix_importKeystorePairs (text := text) (limits := limits)
      (file := file) state
    (request.keystores.zip request.passwords)
  rwa [← eq] at this

/-- A call with slashing protection data of another chain leaves the state as it was.

So the client holds no new key, and its record does not change. -/
theorem eq_of_importKeystores_of_genesisValidatorsRoot_ne {data : Interchange}
    (call : importKeystores text limits state request = .ok (statuses, new))
    (sent : request.slashingProtection = some (.ok data))
    (other : data.genesisValidatorsRoot ≠ state.slashingProtection.genesisValidatorsRoot) :
    new = state := by
  obtain ⟨-, file, eq, loaded⟩ := importKeystores_eq_ok call
  have kept :
      (importKeystorePairs text limits file state (request.keystores.zip request.passwords)).2 =
      state := by
    by_cases empty : request.keystores = []
    · simp [empty, importKeystorePairs]
    · rw [loaded empty data sent]
      exact importKeystorePairs_of_sameChain_eq_false
          (by simpa [Interchange.sameChain] using other) _
  rw [← eq] at kept
  exact kept

/-- A keystore with the status imported holds a key that the client holds afterwards. -/
theorem mem_localKeys_of_importKeystores {i : Nat} {keystore password : String}
    (call : importKeystores text limits state request = .ok (statuses, new))
    (atKeystore : request.keystores[i]? = some keystore)
    (atPassword : request.passwords[i]? = some password)
    (imported : statuses[i]? = some .imported) :
    ∃ key, decodeKeystore text limits keystore password = .ok key ∧ key ∈ new.localKeys := by
  obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
  have found : (request.keystores.zip request.passwords)[i]? = some (keystore, password) := by
    simp [List.getElem?_zip_eq_some, atKeystore, atPassword]
  have := exists_mem_localKeys_importKeystorePairs (text := text) (limits := limits)
      (file := file) state _ i
    _ found
  rw [← eq] at this
  exact this imported

/-- A keystore is a duplicate exactly when its key was known or an earlier keystore imported it. -/
theorem duplicate_iff_of_importKeystores {i : Nat} {keystore password : String}
    -- The call succeeds with the statuses `statuses` and the new state `new`.
    (call : importKeystores text limits state request = .ok (statuses, new))
    -- The request holds the keystore `keystore` at position `i`.
    (atKeystore : request.keystores[i]? = some keystore)
    -- It holds the password `password` at the same position.
    (atPassword : request.passwords[i]? = some password) :
    -- The keystore at `i` gets the status duplicate exactly when the following holds.
    statuses[i]? = some .duplicate ↔
      -- It decodes to a key.
      ∃ key, decodeKeystore text limits keystore password = .ok key ∧
        -- That key was known before the call, held locally or remote.
        (state.isKnown key.pubkey = true ∨
          -- Or the request holds, at a position `j` before `i`, a keystore and its password.
          ∃ j < i, ∃ earlierKeystore earlierPassword other,
            request.keystores[j]? = some earlierKeystore ∧
            request.passwords[j]? = some earlierPassword ∧
            -- That keystore got the status imported.
            statuses[j]? = some .imported ∧
            -- And it decodes to a key with the same public key.
            decodeKeystore text limits earlierKeystore earlierPassword = .ok other ∧
            other.pubkey = key.pubkey) := by
  obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
  have found : (request.keystores.zip request.passwords)[i]? = some (keystore, password) := by
    simp [List.getElem?_zip_eq_some, atKeystore, atPassword]
  have := duplicate_iff_importKeystorePairs (text := text) (limits := limits) (file := file)
      state _ i _ found
  rw [← eq] at this
  rw [this]
  simp only [List.getElem?_zip_eq_some, Prod.exists]
  constructor
  · rintro ⟨key, decoded, held | ⟨j, lt, earlierKeystore, earlierPassword, other, ⟨atK, atP⟩,
      status, decodedOther, same⟩⟩
    · exact ⟨key, decoded, .inl held⟩
    · exact ⟨key, decoded, .inr ⟨j, lt, earlierKeystore, earlierPassword, other, atK, atP, status,
        decodedOther, same⟩⟩
  · rintro ⟨key, decoded, held | ⟨j, lt, earlierKeystore, earlierPassword, other, atK, atP,
      status, decodedOther, same⟩⟩
    · exact ⟨key, decoded, .inl held⟩
    · exact ⟨key, decoded, .inr ⟨j, lt, earlierKeystore, earlierPassword, other, ⟨atK, atP⟩,
        status, decodedOther, same⟩⟩

/-- After a call that succeeds, the record refuses every block that it refused before. -/
theorem checkBlock_of_importKeystores {pubkey : BLSPubkey} {slot : Slot} {root : Root}
    (call : importKeystores text limits state request = .ok (statuses, new))
    (passed : new.slashingProtection.checkBlock pubkey slot root = .ok ()) :
    state.slashingProtection.checkBlock pubkey slot root = .ok () := by
  obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
  have : new =
      (importKeystorePairs text limits file state (request.keystores.zip request.passwords)).2 := by
    rw [← eq]
  subst this
  exact checkBlock_of_importKeystorePairs passed

/-- After a call that succeeds, the record refuses every vote that it refused before. -/
theorem checkAttestation_of_importKeystores {pubkey : BLSPubkey} {source target : Epoch}
    {root : Root} (call : importKeystores text limits state request = .ok (statuses, new))
    (passed : new.slashingProtection.checkAttestation pubkey source target root = .ok ()) :
    state.slashingProtection.checkAttestation pubkey source target root = .ok () := by
  obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
  have : new =
      (importKeystorePairs text limits file state (request.keystores.zip request.passwords)).2 := by
    rw [← eq]
  subst this
  exact checkAttestation_of_importKeystorePairs passed

/-- After a call, a property that each import keeps backwards holds after a data import. -/
private theorem exists_loadProtection_of_importKeystores {accepts : Interchange → Prop}
    -- A property of the record, the data sent, and the keystore at position `i`.
    {data : Interchange} {i : Nat} {keystore password : String} {key : LocalKey}
    -- If the property holds after the data is loaded for a key, it held on the record before.
    (back : ∀ owner held, accepts (loadProtection (some data) owner held) → accepts held)
    -- The call succeeds with the statuses `statuses` and the new state `new`.
    (call : importKeystores text limits state request = .ok (statuses, new))
    -- The request holds the keystore `keystore` at position `i`.
    (atKeystore : request.keystores[i]? = some keystore)
    -- It holds the password `password` at the same position.
    (atPassword : request.passwords[i]? = some password)
    -- That keystore gets the status imported.
    (imported : statuses[i]? = some .imported)
    -- The request sends slashing protection data that reads as `data`.
    (sent : request.slashingProtection = some (.ok data))
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- The property holds on the record after the call.
    (passed : accepts new.slashingProtection) :
    -- The property holds on some record once the data is loaded into it for that key.
    ∃ held, accepts (loadProtection (some data) key.pubkey held) := by
  obtain ⟨-, file, eq, loads⟩ := importKeystores_eq_ok call
  have nonempty : request.keystores ≠ [] := by
    intro empty
    simp [empty] at atKeystore
  have := loads nonempty data sent
  subst this
  have found : (request.keystores.zip request.passwords)[i]? = some (keystore, password) := by
    simp [List.getElem?_zip_eq_some, atKeystore, atPassword]
  rw [show statuses = (importKeystorePairs text limits (some data) state _).1 by rw [← eq]]
    at imported
  rw [show new = (importKeystorePairs text limits (some data) state _).2 by rw [← eq]] at passed
  exact exists_loadProtection_of_importKeystorePairs back found imported decoded passed

/-- After a call, a block the record accepts, of a key imported with data, meets two rules. -/
theorem checkBlockSigning_of_importKeystores {i : Nat} {keystore password : String}
    {data : Interchange} {key : LocalKey} {slot : Slot} {root : Root}
    -- The call succeeds with the statuses `statuses` and the new state `new`.
    (call : importKeystores text limits state request = .ok (statuses, new))
    -- The request holds the keystore `keystore` at position `i`.
    (atKeystore : request.keystores[i]? = some keystore)
    -- It holds the password `password` at the same position.
    (atPassword : request.passwords[i]? = some password)
    -- That keystore gets the status imported.
    (imported : statuses[i]? = some .imported)
    -- The request sends slashing protection data that reads as `data`.
    (sent : request.slashingProtection = some (.ok data))
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- After the call, the record accepts a block of the key at `slot` with root `root`.
    (passed : new.slashingProtection.checkBlock key.pubkey slot root = .ok ()) :
    -- The block meets conditions 1 and 2 of EIP-3076 against the blocks of the key in the data.
    checkBlockSigning (data.blocksOf key.pubkey) slot root = .ok () := by
  obtain ⟨_, accepted⟩ := exists_loadProtection_of_importKeystores
    (accepts := fun record => record.checkBlock key.pubkey slot root = .ok ())
    (fun _ _ accepted => checkBlock_of_loadProtection accepted) call atKeystore atPassword
    imported sent decoded passed
  exact checkBlockSigning_of_loadProtection accepted

/-- After a call, a block the record accepts, of a key imported with data, is after its blocks. -/
theorem lt_slot_of_importKeystores {i : Nat} {keystore password : String}
    {data : Interchange} {key : LocalKey} {slot : Slot} {root : Root}
    -- The call succeeds with the statuses `statuses` and the new state `new`.
    (call : importKeystores text limits state request = .ok (statuses, new))
    -- The request holds the keystore `keystore` at position `i`.
    (atKeystore : request.keystores[i]? = some keystore)
    -- It holds the password `password` at the same position.
    (atPassword : request.passwords[i]? = some password)
    -- That keystore gets the status imported.
    (imported : statuses[i]? = some .imported)
    -- The request sends slashing protection data that reads as `data`.
    (sent : request.slashingProtection = some (.ok data))
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- After the call, the record accepts a block of the key at `slot` with root `root`.
    (passed : new.slashingProtection.checkBlock key.pubkey slot root = .ok ()) :
    -- The slot of each block of the key in the data is less than `slot`.
    ∀ old ∈ data.blocksOf key.pubkey, old.slot < slot := by
  obtain ⟨_, accepted⟩ := exists_loadProtection_of_importKeystores
    (accepts := fun record => record.checkBlock key.pubkey slot root = .ok ())
    (fun _ _ accepted => checkBlock_of_loadProtection accepted) call atKeystore atPassword
    imported sent decoded passed
  exact lt_slot_of_loadProtection accepted

/-- After a call, a vote the record accepts, of a key imported with data, meets three rules. -/
theorem checkAttestationSigning_of_importKeystores {i : Nat} {keystore password : String}
    {data : Interchange} {key : LocalKey} {source target : Epoch} {root : Root}
    -- The call succeeds with the statuses `statuses` and the new state `new`.
    (call : importKeystores text limits state request = .ok (statuses, new))
    -- The request holds the keystore `keystore` at position `i`.
    (atKeystore : request.keystores[i]? = some keystore)
    -- It holds the password `password` at the same position.
    (atPassword : request.passwords[i]? = some password)
    -- That keystore gets the status imported.
    (imported : statuses[i]? = some .imported)
    -- The request sends slashing protection data that reads as `data`.
    (sent : request.slashingProtection = some (.ok data))
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- After the call, the record accepts a vote of the key from `source` to `target`.
    (passed : new.slashingProtection.checkAttestation key.pubkey source target root = .ok ()) :
    -- The vote meets conditions 3, 4 and 5 of EIP-3076 against the votes of the key in the data.
    checkAttestationSigning (data.attestationsOf key.pubkey) source target root = .ok () := by
  obtain ⟨_, accepted⟩ := exists_loadProtection_of_importKeystores
    (accepts := fun record => record.checkAttestation key.pubkey source target root = .ok ())
    (fun _ _ accepted => checkAttestation_of_loadProtection accepted) call atKeystore atPassword
    imported sent decoded passed
  exact checkAttestationSigning_of_loadProtection accepted

/-- After a call, a vote the record accepts, of a key imported with data, is after its votes. -/
theorem sourceEpoch_targetEpoch_of_importKeystores {i : Nat} {keystore password : String}
    {data : Interchange} {key : LocalKey} {source target : Epoch} {root : Root}
    -- The call succeeds with the statuses `statuses` and the new state `new`.
    (call : importKeystores text limits state request = .ok (statuses, new))
    -- The request holds the keystore `keystore` at position `i`.
    (atKeystore : request.keystores[i]? = some keystore)
    -- It holds the password `password` at the same position.
    (atPassword : request.passwords[i]? = some password)
    -- That keystore gets the status imported.
    (imported : statuses[i]? = some .imported)
    -- The request sends slashing protection data that reads as `data`.
    (sent : request.slashingProtection = some (.ok data))
    -- The keystore decodes, with its password, to the key `key`.
    (decoded : decodeKeystore text limits keystore password = .ok key)
    -- After the call, the record accepts a vote of the key from `source` to `target`.
    (passed : new.slashingProtection.checkAttestation key.pubkey source target root = .ok ()) :
    -- Each vote of the key in the data has source at most `source` and target below `target`.
    ∀ old ∈ data.attestationsOf key.pubkey,
      old.sourceEpoch ≤ source ∧ old.targetEpoch < target := by
  obtain ⟨_, accepted⟩ := exists_loadProtection_of_importKeystores
    (accepts := fun record => record.checkAttestation key.pubkey source target root = .ok ())
    (fun _ _ accepted => checkAttestation_of_loadProtection accepted) call atKeystore atPassword
    imported sent decoded passed
  exact fun old member => ⟨le_sourceEpoch_of_loadProtection accepted old member,
    lt_targetEpoch_of_loadProtection accepted old member⟩

/-- A request with no keystore succeeds with no status, whatever its slashing protection data. -/
theorem importKeystores_of_keystores_eq_nil (empty : request.keystores = [])
    (noPasswords : request.passwords = []) :
    importKeystores text limits state request = .ok ([], state) := by
  simp [importKeystores, empty, noPasswords, pure, Except.pure]

/-! ## The response -/

/-- A request whose lists differ in length gets HTTP 400, and the state does not change. -/
theorem postKeystores_of_length_ne {body : Json}
    (read : readImportKeystoresRequest text body = .ok request)
    (mismatch : request.keystores.length ≠ request.passwords.length) :
    (postKeystores text limits state body).1.status = 400 ∧
      (postKeystores text limits state body).2 = state := by
  simp [postKeystores, read, importKeystores_eq_error_of_length_ne mismatch, badRequest]

/-- The call that imports keystores leaves the remote keys as they were. -/
theorem remoteKeys_postKeystores (state : KeyState) (body : Json) :
    (postKeystores text limits state body).2.remoteKeys = state.remoteKeys := by
  unfold postKeystores
  split
  · rfl
  · split
    · rfl
    · rfl
    · rename_i call
      obtain ⟨-, file, eq, -⟩ := importKeystores_eq_ok call
      rw [show _ = _ from congrArg Prod.snd eq]
      exact remoteKeys_importKeystorePairs state _

end EthLib.Consensus.KeymanagerApi
