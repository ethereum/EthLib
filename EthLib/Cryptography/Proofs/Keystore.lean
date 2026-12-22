module

public import EthLib.Base.Proofs.ByteList
public import EthLib.Base.Proofs.Bytes
public import EthLib.Base.Proofs.Hex
public import EthLib.Base.Proofs.Json.Object
public import EthLib.Base.Proofs.MapM
public import EthLib.Cryptography.Keystore
public import EthLib.Cryptography.Proofs.Aes.Ctr
public import EthLib.Cryptography.Proofs.Bls.KeyPath
public import EthLib.Cryptography.Proofs.Hash.Pbkdf2
public import EthLib.Cryptography.Proofs.Hash.Scrypt
public import EthLib.Cryptography.Proofs.Hash.Sha256
import EthLib.Cryptography.Proofs.Unicode
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: ERC-2335 decryption

What verification and decryption accept and refuse, and the password bytes that the reader prepares.

A written keystore reads back, decrypts to its secret and passes the public key check.
-/

@[expose] public section

namespace EthLib.Cryptography.Keystore

/-- Comparing 32-byte checksums gives the same mismatch result as comparing their bytes. -/
theorem passwordChecksum_bne_eq (key message : ByteArray) (checksum : Vector UInt8 32) :
    (passwordChecksum key message != checksum) =
      (Hash.Sha256.hash (key.extract 16 32 ++ message) != Base.bytesOfVector checksum) := by
  change (!(passwordChecksum key message == checksum)) =
    !((passwordChecksum key message).toArray == checksum.toArray)
  rw [Vector.toArray_beq_toArray]

/-- A short intermediate key is refused before either cryptographic step reads it. -/
theorem decryptWithKey_of_short (store : Store) (key : ByteArray) (h : key.size < 32) :
    decryptWithKey store key = .error (.shortKey key.size) := by
  simp [decryptWithKey, Nat.not_le.mpr h]
  rfl

/-- A checksum mismatch prevents the AES step. -/
theorem decryptWithKey_of_checksum_mismatch (store : Store) (key : ByteArray)
    (hsize : 32 ≤ key.size)
    (hcheck : (passwordChecksum key store.message != store.checksum) = true) :
    decryptWithKey store key = .error .checksumMismatch := by
  simp [decryptWithKey, hsize, hcheck]
  rfl

/-- The SHA-256 compressions of an HMAC call do not decrease as its key grows. -/
theorem hmacBlocks_mono {key key' : Nat} (message : Nat) (h : key ≤ key') :
    hmacBlocks key message ≤ hmacBlocks key' message := by
  unfold hmacBlocks shaBlocks
  have : (key + 9).ceilDiv 64 ≤ (key' + 9).ceilDiv 64 := Nat.div_le_div_right (by omega)
  split <;> split <;> omega

/-- The SHA-256 compressions of PBKDF2 do not decrease as the password grows. -/
theorem pbkdf2Blocks_mono {password password' : Nat} (salt iterations length : Nat)
    (h : password ≤ password') :
    pbkdf2Blocks password salt iterations length ≤
      pbkdf2Blocks password' salt iterations length := by
  unfold pbkdf2Blocks
  apply Nat.mul_le_mul_left
  have := hmacBlocks_mono (salt + 4) h
  have := Nat.mul_le_mul_left (iterations - 1) (hmacBlocks_mono 32 h)
  omega

/-- The work of a key derivation does not decrease as the password grows. -/
theorem Kdf.work_mono (kdf : Kdf) {password password' : Nat} (h : password ≤ password') :
    kdf.work password ≤ kdf.work password' := by
  cases kdf with
  | pbkdf2 iterations length salt => exact pbkdf2Blocks_mono _ _ _ h
  | scrypt n r p length salt =>
    have := pbkdf2Blocks_mono salt.size 1 (128 * r * p) h
    have := pbkdf2Blocks_mono (128 * r * p) 1 length h
    simp only [Kdf.work]
    omega

/-- Limits that admit a key derivation for a password admit it for a shorter one. -/
theorem KdfLimits.admits_of_le {limits : KdfLimits} {kdf : Kdf} {password password' : Nat}
    (h : password ≤ password') (admitted : limits.admits password' kdf = true) :
    limits.admits password kdf = true := by
  simp only [KdfLimits.admits, Bool.and_eq_true, decide_eq_true_eq] at admitted ⊢
  exact ⟨admitted.1, Nat.le_trans (kdf.work_mono h) admitted.2⟩

/-- A key derivation that the limits refuse for an empty password gives the limit error.

The error gives the work of an empty password, for any password, checksum and ciphertext. -/
theorem decryptStore_of_not_admits_empty (limits : KdfLimits) (store : Store) (password : String)
    (h : limits.admits 0 store.kdf = false) :
    decryptStore limits store password =
      .error (.limitExceeded store.kdf.memory (store.kdf.work 0)) := by
  simp [decryptStore, h]
  rfl

/-- A key derivation beyond the limits gives the limit error, for any checksum and ciphertext.

When some password fits, the error gives the work for the prepared password. -/
theorem decryptStore_of_not_admits (limits : KdfLimits) (store : Store) (password : String)
    (fits : limits.admits 0 store.kdf = true)
    (h : limits.admits (passwordBytes password).size store.kdf = false) :
    decryptStore limits store password =
      .error (.limitExceeded store.kdf.memory (store.kdf.work (passwordBytes password).size)) := by
  simp [decryptStore, fits, h]
  rfl

/-! ## What verification accepts -/

/-- A key of at least 32 bytes whose checksum matches the ciphertext passes verification.

With the short-key and checksum refusals, nothing else stops the AES step of this function.
-/
theorem exists_decryptWithKey_eq_ok (store : Store) (key : ByteArray)
    (hsize : 32 ≤ key.size)
    (hcheck : (passwordChecksum key store.message != store.checksum) = false) :
    ∃ secret, decryptWithKey store key = .ok secret := by
  simp [decryptWithKey, hsize, hcheck]
  exact ⟨_, rfl⟩

/-- A successful verification read a key of at least 32 bytes and a matching checksum. -/
theorem decryptWithKey_ok_inv {store : Store} {key secret : ByteArray}
    (h : decryptWithKey store key = .ok secret) :
    32 ≤ key.size ∧
      (passwordChecksum key store.message != store.checksum) = false := by
  by_cases hsize : 32 ≤ key.size
  · refine ⟨hsize, ?_⟩
    by_cases hcheck : (passwordChecksum key store.message != store.checksum) = true
    · rw [decryptWithKey_of_checksum_mismatch store key hsize hcheck] at h
      nomatch h
    · simpa using hcheck
  · rw [decryptWithKey_of_short store key (Nat.lt_of_not_le hsize)] at h
    nomatch h

/-- Verification accepts exactly a key of at least 32 bytes whose checksum matches. -/
theorem exists_decryptWithKey_eq_ok_iff (store : Store) (key : ByteArray) :
    (∃ secret, decryptWithKey store key = .ok secret) ↔
      32 ≤ key.size ∧
        (passwordChecksum key store.message != store.checksum) = false :=
  ⟨fun ⟨_, h⟩ => decryptWithKey_ok_inv h,
    fun ⟨hsize, hcheck⟩ => exists_decryptWithKey_eq_ok store key hsize hcheck⟩

/-- Decryption returns as many bytes as the ciphertext holds.

It neither pads the secret nor cuts it to a key length.
-/
theorem decryptWithKey_size {store : Store} {key secret : ByteArray}
    (h : decryptWithKey store key = .ok secret) : secret.size = store.message.size := by
  obtain ⟨hsize, hcheck⟩ := decryptWithKey_ok_inv h
  simp [decryptWithKey, hsize, hcheck] at h
  simp only [Pure.pure, Except.pure] at h
  obtain rfl := Except.ok.inj h
  exact Aes.size_ctr _ _ _ _

/-! ## The derived key is long enough -/

/-- A successful derivation gives at least the 32 bytes that password verification reads.

PBKDF2 and scrypt return exactly the requested length, and one below 32 bytes is refused first.
-/
theorem le_size_of_deriveKey {password key : ByteArray} {kdf : Kdf}
    (h : deriveKey password kdf = .ok key) : 32 ≤ key.size := by
  unfold deriveKey at h
  split at h <;> split at h
  · nomatch h
  · rw [Base.mapError_ok_iff] at h
    rw [Hash.Pbkdf2.pbkdf2Sha256_size h]
    omega
  · nomatch h
  · rw [Base.mapError_ok_iff] at h
    rw [Hash.Scrypt.scrypt_size h]
    omega

/-- Password verification never refuses a derived key as too short.

So a short-key error never reports the size of a key that derivation produced.
-/
theorem decryptWithKey_ne_shortKey_of_deriveKey {password key : ByteArray} {kdf : Kdf}
    (hkey : deriveKey password kdf = .ok key) (store : Store) (size : Nat) :
    decryptWithKey store key ≠ .error (.shortKey size) := by
  by_cases hcheck : (passwordChecksum key store.message != store.checksum) = true
  · rw [decryptWithKey_of_checksum_mismatch store key (le_size_of_deriveKey hkey) hcheck]
    simp
  · obtain ⟨secret, hok⟩ :=
      exists_decryptWithKey_eq_ok store key (le_size_of_deriveKey hkey) (by simpa using hcheck)
    rw [hok]
    simp

/-! ## Shorter derived keys -/

/-- The requested key length in bytes, `dklen` in ERC-2335, "Decryption key". -/
def Kdf.keyLength : Kdf → Nat
  | .pbkdf2 _ length _ | .scrypt _ _ _ length _ => length

/-- Change only the requested length of the derived key. -/
def Kdf.withLength (kdf : Kdf) (length : Nat) : Kdf :=
  match kdf with
  | .pbkdf2 iterations _ salt => .pbkdf2 iterations length salt
  | .scrypt n r p _ salt => .scrypt n r p length salt

/-- A key of at most the original length takes no more memory in the buffer model. -/
theorem Kdf.memory_withLength_le (kdf : Kdf) {m : Nat} (le : m ≤ kdf.keyLength) :
    (kdf.withLength m).memory ≤ kdf.memory := by
  -- The only buffers that change hold the whole output blocks and the key cut from them.
  cases kdf <;> simp only [keyLength, withLength, memory, Nat.ceilDiv] at le ⊢ <;> omega

/-- A key of at most the original length needs no more modeled work, for any password size. -/
theorem Kdf.work_withLength_le (kdf : Kdf) (password : Nat) {m : Nat} (le : m ≤ kdf.keyLength) :
    (kdf.withLength m).work password ≤ kdf.work password := by
  -- Each output block costs the same, and fewer bytes need no more blocks.
  have blocks := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right le 31)
  cases kdf <;> simp only [keyLength, withLength, work, pbkdf2Blocks] at blocks ⊢
  · exact Nat.mul_le_mul_right _ blocks
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ blocks) _

/-- The same limits admit a key of at most the original length, at the same password size. -/
theorem KdfLimits.admits_withLength {limits : KdfLimits} {kdf : Kdf} {password m : Nat}
    (admitted : limits.admits password kdf = true) (le : m ≤ kdf.keyLength) :
    limits.admits password (kdf.withLength m) = true := by
  simp only [KdfLimits.admits, Bool.and_eq_true, decide_eq_true_eq] at admitted ⊢
  exact ⟨Nat.le_trans (kdf.memory_withLength_le le) admitted.1,
    Nat.le_trans (kdf.work_withLength_le password le) admitted.2⟩

/-- If derivation succeeds, a length from 32 bytes to the original gives the prefix of the key. -/
theorem deriveKey_withLength {password key : ByteArray} {kdf : Kdf} {m : Nat}
    (derived : deriveKey password kdf = .ok key) (long : 32 ≤ m) (le : m ≤ kdf.keyLength) :
    deriveKey password (kdf.withLength m) = .ok (key.extract 0 m) := by
  have original := Nat.le_trans long le
  have positive : 0 < m := by omega
  cases kdf <;> simp only [Kdf.keyLength] at original le <;>
    simp only [Kdf.withLength, deriveKey, Nat.not_lt.mpr long, Nat.not_lt.mpr original,
      ↓reduceIte, Base.mapError_ok_iff] at derived ⊢
  · exact Hash.Pbkdf2.pbkdf2Sha256_prefix derived positive le
  · exact Hash.Scrypt.scrypt_prefix derived positive le

/-- Cutting a key to at least 32 bytes leaves verification and decryption unchanged. -/
theorem decryptWithKey_extract (store : Store) (key : ByteArray) {m : Nat} (long : 32 ≤ m) :
    decryptWithKey store (key.extract 0 m) = decryptWithKey store key := by
  by_cases size : 32 ≤ key.size
  · have enough : 32 ≤ (key.extract 0 m).size := by rw [ByteArray.size_extract]; omega
    -- ERC-2335, "Password verification", step 0: take bytes 16 through 31.
    have checksum : passwordChecksum (key.extract 0 m) store.message =
        passwordChecksum key store.message := by
      simp only [passwordChecksum, ByteArray.extract_extract, Nat.zero_add, Nat.min_eq_left long]
    -- ERC-2335, "Secret decryption": AES-128 uses bytes 0 through 15.
    have same : aesKey (key.extract 0 m) enough = aesKey key size := by
      ext i hi
      simp only [aesKey, Vector.getElem_ofFn, ByteArray.getElem_extract, Nat.zero_add]
    simp only [decryptWithKey, dite_eq_left enough, dite_eq_left size, checksum, same]
  · -- A key shorter than 32 bytes is shorter than `m`, so the cut keeps all of it.
    have whole : key.extract 0 m = key := ByteArray.ext <| by
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by simp; omega)
    rw [whole]

/-- Lowering the derived key length to at least 32 bytes keeps the secret under the same limits. -/
theorem decryptStore_withLength {limits : KdfLimits} {store : Store} {password : String}
    {secret : ByteArray} {m : Nat} (decrypted : decryptStore limits store password = .ok secret)
    (long : 32 ≤ m) (le : m ≤ store.kdf.keyLength) :
    decryptStore limits { store with kdf := store.kdf.withLength m } password = .ok secret := by
  -- Both checks passed, first for an empty password and then for the prepared password.
  cases fits : limits.admits 0 store.kdf with
  | false => rw [decryptStore_of_not_admits_empty _ _ _ fits] at decrypted; cases decrypted
  | true =>
    cases admitted : limits.admits (passwordBytes password).size store.kdf with
    | false => rw [decryptStore_of_not_admits _ _ _ fits admitted] at decrypted; cases decrypted
    | true =>
      simp only [decryptStore, fits, ↓reduceIte, admitted, Base.bind_ok_iff] at decrypted
      obtain ⟨key, derived, ok⟩ := decrypted
      -- Verification and decryption do not read the key derivation.
      have kdf : ∀ k, decryptWithKey { store with kdf := store.kdf.withLength m } k =
          decryptWithKey store k := fun _ => rfl
      -- The limit checks still pass, and the shorter key keeps both slices.
      simpa [decryptStore, kdf, KdfLimits.admits_withLength fits le,
        KdfLimits.admits_withLength admitted le, deriveKey_withLength derived long le,
        Base.ok_bind, decryptWithKey_extract _ _ long] using ok

/-! ## CTR undoes itself -/

/-- Encrypting the decrypted secret again gives back the stored ciphertext.

The AES step is CTR under one key and counter, and CTR is its own inverse.

The second store holds the checksum of the secret, so its verification passes.
-/
theorem decryptWithKey_decryptWithKey {store : Store} {key secret : ByteArray}
    (h : decryptWithKey store key = .ok secret) :
    decryptWithKey { store with message := secret, checksum := passwordChecksum key secret } key =
      .ok store.message := by
  obtain ⟨hsize, hmatch⟩ := decryptWithKey_ok_inv h
  simp [decryptWithKey, hsize, hmatch] at h
  simp only [Pure.pure, Except.pure] at h
  obtain rfl := Except.ok.inj h
  simp [decryptWithKey, hsize, Aes.ctr_ctr]
  rfl

/-! ## The password that the reader prepares -/

/-- The prepared bytes are the UTF-8 encoding of a subsequence of the NFKD form of the password.

That subsequence holds no control code of ERC-2335, "Password requirements".

It keeps every other character as often as the NFKD form holds it.

These three facts determine the prepared string. -/
theorem exists_passwordBytes_eq_toUTF8 (password : String) :
    ∃ prepared : String, passwordBytes password = prepared.toUTF8 ∧
      prepared.toList.Sublist (Unicode.nfkd password).toList ∧
      (∀ c ∈ prepared.toList, isControl c = false) ∧
      ∀ c, isControl c = false →
        prepared.toList.count c = (Unicode.nfkd password).toList.count c := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [String.toList_ofList]
    exact List.filter_sublist
  · intro c hc
    rw [String.toList_ofList] at hc
    simpa using (List.mem_filter.mp hc).2
  · intro c hc
    rw [String.toList_ofList]
    exact List.count_filter (by simp [hc])

/-- A password already in NFKD form and free of control codes prepares to its own UTF-8 bytes. -/
theorem passwordBytes_eq_toUTF8 {password : String}
    (hn : Unicode.nfkd password = password)
    (hc : ∀ c ∈ password.toList, isControl c = false) :
    passwordBytes password = password.toUTF8 := by
  unfold passwordBytes
  rw [hn, List.filter_eq_self.mpr (by simpa using hc), String.ofList_toList]

/-- An ASCII password free of control codes prepares to its own UTF-8 bytes. -/
theorem passwordBytes_eq_toUTF8_of_ascii {password : String}
    (ascii : ∀ c ∈ password.toList, c.toNat < 0x80 ∧ isControl c = false) :
    passwordBytes password = password.toUTF8 :=
  -- ASCII lies below U+00A0, so the text is already in NFKD form.
  passwordBytes_eq_toUTF8 (Unicode.nfkd_of_lt fun c hc => by have := (ascii c hc).1; omega)
    fun c hc => (ascii c hc).2

/-! ## What the reader refuses -/

/-- A well-formed key derivation other than PBKDF2 and scrypt is refused as unsupported.

No field of its parameters is read, so an unsupported function is reported before any of them. -/
theorem readKdf_eq_error_of_unsupported {value : Lean.Json} {name : String}
    {params message : Lean.Json}
    (h : moduleFields "kdf" value = .ok (name, params, message))
    (hp : name ≠ "pbkdf2") (hs : name ≠ "scrypt") :
    readKdf value = .error (.unsupportedFunction "kdf" name) := by
  simp [readKdf, h, hp, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A store of a version other than 4 is refused before any other field is read.

ERC-2335 fixes the version at 4 under "Version". -/
theorem readStore_eq_error_of_version_ne {value json : Lean.Json} {version : Nat}
    (hf : readField "keystore" value "version" = .ok json)
    (hn : readNat "version" json = .ok version) (hv : version ≠ 4) :
    readStore value = .error (.unsupportedVersion version) := by
  simp [readStore, hf, hn, hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-! ## Writing a keystore -/

/-- A string reads as its own text. -/
theorem readString_str (what text : String) : readString what (.str text) = .ok text := by
  rw [readString, Base.Toolchain.Json.getStr?_eq]
  rfl

/-- Bytes written as hex digits read back as themselves. -/
theorem readHexBytes_hexText (what : String) (data : List UInt8) :
    readHexBytes what (.str (hexText data)) = .ok ⟨data.toArray⟩ := by
  -- Two digits per byte, so the number of digits is even.
  have even := Base.length_flatMap_byteHexDigits data
  simp only [readHexBytes, readString_str, hexText, bind, Except.bind, String.toList_ofList, even,
    Nat.mul_mod_right, Base.hexBytes?_flatMap]
  rfl

/-- Bytes of a fixed size written as hex digits read back as themselves. -/
theorem readFixedBytes_hexText (what : String) {n : Nat} (data : Vector UInt8 n) :
    readFixedBytes what n (.str (hexText data.toList)) = .ok data := by
  simp only [readFixedBytes, readHexBytes_hexText, bind, Except.bind, Base.exactBytes,
    Vector.toArray_toList, Base.exactArray_toArray]

/-- A natural number written as JSON reads back as itself. -/
theorem readNat_toJson (what : String) (n : Nat) : readNat what (Lean.toJson n) = .ok n := by
  rw [readNat, Base.Toolchain.Json.getNat?_eq]
  rfl

/-- A field written once into an object reads back as its value. -/
theorem readField_mkObj {what name : String} {pairs : List (String × Lean.Json)} {value : Lean.Json}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (member : (name, value) ∈ pairs) :
    readField what (Lean.Json.mkObj pairs) name = .ok value := by
  rw [readField, Base.Json.getObjVal?_mkObj distinct member]
  rfl

/-- A module reads back as its function, its parameters and its message. -/
theorem moduleFields_moduleJson (what function : String) (params : List (String × Lean.Json))
    (message : String) :
    moduleFields what (moduleJson function params message) =
      .ok (function, Lean.Json.mkObj params, .str message) := by
  simp [moduleFields, moduleJson, readField_mkObj, readString_str, requireObject, bind, Except.bind]
  rw [Base.Toolchain.Json.mkObj_eq, Base.Toolchain.Json.getObj?_eq]
  rfl

/-- A key derivation that runs reads back from the module it writes.

A derivation that runs asks for 32 bytes or more, which the reader requires. -/
theorem readKdf_toJson {kdf : Kdf} {password key : ByteArray}
    (derived : deriveKey password kdf = .ok key) : readKdf kdf.toJson = .ok kdf := by
  cases kdf with
  | pbkdf2 iterations length salt =>
    have long : ¬ length < 32 := fun short => by simp [deriveKey, short] at derived
    simp [readKdf, Kdf.toJson, moduleFields_moduleJson, readField_mkObj, readNat_toJson,
      readString_str, readHexBytes_hexText, long, bind, Except.bind, pure, Except.pure,
      Base.toList_eq_data_toList]
  | scrypt n r p length salt =>
    have long : ¬ length < 32 := fun short => by simp [deriveKey, short] at derived
    simp [readKdf, Kdf.toJson, moduleFields_moduleJson, readField_mkObj, readNat_toJson,
      readHexBytes_hexText, long, bind, Except.bind, pure, Except.pure, Base.toList_eq_data_toList]

/-- A UUID written in its text form reads back as itself. -/
theorem readUuid_uuidText (uuid : Vector UInt8 16) :
    readUuid (.str (uuidText uuid)) = .ok uuid := by
  -- Name the sixteen bytes, so that every digit and hyphen sits at a known place.
  have bytes : uuid.toList = List.ofFn fun i : Fin 16 => uuid[i] := by
    rw [← Vector.toList_ofFn]
    exact congrArg Vector.toList Vector.ofFn_getElem.symm
  -- Each byte is two digits, kept abstract so that the hex reader can be applied at the end.
  obtain ⟨high, low, digits⟩ : ∃ high low : UInt8 → Char,
      ∀ byte, Base.byteHexDigits byte = [high byte, low byte] := ⟨_, _, fun _ => rfl⟩
  have read : Base.hexBytes? ((List.ofFn fun i : Fin 16 => uuid[i]).flatMap Base.byteHexDigits) =
      some ⟨uuid.toArray⟩ := by
    rw [← bytes, Base.hexBytes?_flatMap]
    rfl
  simp [List.ofFn_succ, digits] at read
  simp [readUuid, uuidText, hexText, bytes, List.ofFn_succ, readString_str, bind, Except.bind,
    digits, uuidHyphens, read, Base.exactBytes]

/-- The 32 digit positions around the four hyphens of an RFC 4122 UUID string. -/
private def uuidDigits (chars : List Char) : List Char :=
  chars.take 8 ++ (chars.drop 9).take 4 ++ (chars.drop 14).take 4 ++
    (chars.drop 19).take 4 ++ chars.drop 24

/-- Insert the four RFC 4122 hyphens into 32 digit characters. -/
private def insertUuidHyphens (digits : List Char) : List Char :=
  digits.take 8 ++ '-' :: (digits.drop 8).take 4 ++ '-' :: (digits.drop 12).take 4 ++
    '-' :: (digits.drop 16).take 4 ++ '-' :: digits.drop 20

/-- Removing the four hyphens from a 36-character string leaves 32 characters. -/
private theorem length_uuidDigits {chars : List Char} (h : chars.length = 36) :
    (uuidDigits chars).length = 32 := by
  simp [uuidDigits, h]

/-- Inserting the four hyphens into 32 digits produces 36 characters. -/
private theorem length_insertUuidHyphens {digits : List Char} (h : digits.length = 32) :
    (insertUuidHyphens digits).length = 36 := by
  simp [insertUuidHyphens, h]

/-- Extracting the digit positions after inserting hyphens recovers the 32 digits. -/
private theorem uuidDigits_insertUuidHyphens {digits : List Char} (h : digits.length = 32) :
    uuidDigits (insertUuidHyphens digits) = digits := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 32
  · have cases32 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
      i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
      i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases cases32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      simp [uuidDigits, insertUuidHyphens, h]
  · have hlen := length_uuidDigits (length_insertUuidHyphens h)
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Canonical UUID text is the 32 lowercase hex digits with hyphens inserted. -/
private theorem toList_uuidText (uuid : Vector UInt8 16) :
    (uuidText uuid).toList = insertUuidHyphens (uuid.toList.flatMap Base.byteHexDigits) := by
  have bytes : uuid.toList = List.ofFn fun i : Fin 16 => uuid[i] := by
    rw [← Vector.toList_ofFn]
    exact congrArg Vector.toList Vector.ofFn_getElem.symm
  simp [uuidText, hexText, bytes, List.ofFn_succ, insertUuidHyphens, Base.byteHexDigits]

/-- Any 36-character string with hyphens at the four RFC 4122 positions rebuilds from its digits. -/
private theorem chars_eq_insertUuidHyphens {chars : List Char} (hlen : chars.length = 36)
    (h8 : chars[8]? = some '-') (h13 : chars[13]? = some '-')
    (h18 : chars[18]? = some '-') (h23 : chars[23]? = some '-') :
    chars = insertUuidHyphens (uuidDigits chars) := by
  have c8 : chars[8]'(by omega) = '-' :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h8)
  have c13 : chars[13]'(by omega) = '-' :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h13)
  have c18 : chars[18]'(by omega) = '-' :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h18)
  have c23 : chars[23]'(by omega) = '-' :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h23)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 36
  · have cases36 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
      i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
      i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
    rcases cases36 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [uuidDigits, insertUuidHyphens, hlen, c8, c13, c18, c23]
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by rw [length_insertUuidHyphens (length_uuidDigits hlen)]; omega)]

/-- Lowercasing commutes with inserting the four RFC 4122 hyphens. -/
private theorem map_toLower_insertUuidHyphens (digits : List Char) :
    (insertUuidHyphens digits).map Char.toLower = insertUuidHyphens (digits.map Char.toLower) := by
  simp [insertUuidHyphens, List.map_append, List.map_take, List.map_drop]

/-- Lowercasing commutes with extracting the 32 digit positions. -/
private theorem uuidDigits_map_toLower (chars : List Char) :
    uuidDigits (chars.map Char.toLower) = (uuidDigits chars).map Char.toLower := by
  simp [uuidDigits, List.map_append, List.map_take, List.map_drop]

/-- Only a hyphen lowercases to a hyphen. -/
private theorem eq_hyphen_of_toLower {c : Char} (h : c.toLower = '-') : c = '-' := by
  rcases Char.eq_toLower_or_eq_toUpper_toLower c with hc | hc
  · exact hc.trans h
  · rw [hc, h]
    decide

/-- A JSON value reads as a UUID exactly when it is a string whose lowercase characters match. -/
theorem readUuid_eq_ok_iff {value : Lean.Json} {uuid : Vector UInt8 16} :
    -- The reader accepts `value` as `uuid`
    readUuid value = .ok uuid ↔
      -- exactly when `value` is a string whose lowercase characters match its UUID text.
      ∃ text : String, value = .str text ∧
        text.toList.map Char.toLower = (uuidText uuid).toList := by
  constructor
  · intro accepted
    cases value with
    | str text =>
      refine ⟨text, rfl, ?_⟩
      simp only [readUuid, readString_str, bind, Except.bind] at accepted
      split at accepted
      · rename_i form
        simp only [Bool.and_eq_true, decide_eq_true_eq, uuidHyphens, List.all_cons, List.all_nil,
          Bool.and_true, beq_iff_eq] at form
        obtain ⟨hlen, h8, h13, h18, h23⟩ := form
        cases hhex : Base.hexBytes? (uuidDigits text.toList) with
        | none =>
          simp [uuidDigits] at hhex
          simp [hhex] at accepted
        | some data =>
          have hhex' : Base.hexBytes? (text.toList.take 8 ++ (text.toList.drop 9).take 4 ++
              (text.toList.drop 14).take 4 ++ (text.toList.drop 19).take 4 ++
              text.toList.drop 24) = some data := hhex
          rw [hhex'] at accepted
          obtain ⟨xs, hdata, hmap⟩ := Base.map_toLower_of_hexBytesFrom? hhex
          have hdata' : data = ⟨xs.toArray⟩ := by
            rw [hdata]
            apply ByteArray.ext
            simp
          subst hdata'
          simp only [Base.exactBytes, Base.exactArray, Base.exactArray?] at accepted
          split at accepted
          · rename_i hxs16
            cases accepted
            split at hxs16
            · cases hxs16
              rw [chars_eq_insertUuidHyphens hlen h8 h13 h18 h23, map_toLower_insertUuidHyphens,
                hmap, toList_uuidText]
              rfl
            · cases hxs16
          · cases accepted
      · cases accepted
    | null | bool _ | num _ | arr _ | obj _ =>
      simp [readUuid, readString, Base.Toolchain.Json.getStr?_eq, bind, Except.bind,
        Except.mapError] at accepted
  · rintro ⟨text, rfl, hlower⟩
    have hlen32 : (uuid.toList.flatMap Base.byteHexDigits).length = 32 := by
      rw [Base.length_flatMap_byteHexDigits]
      simp
    have hlen : text.toList.length = 36 := by
      have h := congrArg List.length hlower
      simp only [List.length_map, toList_uuidText, length_insertUuidHyphens hlen32] at h
      exact h
    have hyphenAt : ∀ i : Nat, (insertUuidHyphens (uuid.toList.flatMap Base.byteHexDigits))[i]? =
        some '-' → text.toList[i]? = some '-' := by
      intro i hi
      have hget := congrArg (fun l : List Char => l[i]?) hlower
      rw [List.getElem?_map, toList_uuidText, hi] at hget
      cases hc : text.toList[i]? with
      | none => simp [hc] at hget
      | some c =>
        simp only [hc, Option.map_some, Option.some.injEq] at hget
        rw [eq_hyphen_of_toLower hget]
    have h8 : text.toList[8]? = some '-' := hyphenAt 8 (by simp [insertUuidHyphens, hlen32])
    have h13 : text.toList[13]? = some '-' := hyphenAt 13 (by simp [insertUuidHyphens, hlen32])
    have h18 : text.toList[18]? = some '-' := hyphenAt 18 (by simp [insertUuidHyphens, hlen32])
    have h23 : text.toList[23]? = some '-' := hyphenAt 23 (by simp [insertUuidHyphens, hlen32])
    have hdig : (uuidDigits text.toList).map Char.toLower =
        uuid.toList.flatMap Base.byteHexDigits := by
      have h := congrArg uuidDigits hlower
      rw [uuidDigits_map_toLower, toList_uuidText, uuidDigits_insertUuidHyphens hlen32] at h
      exact h
    have hhex : Base.hexBytes? (uuidDigits text.toList) = some ⟨uuid.toArray⟩ := by
      rw [Base.hexBytes?, ← Base.hexBytesFrom?_map_toLower, hdig]
      simpa [Base.hexBytes?] using (Base.hexBytes?_flatMap uuid.toList).trans (by rfl)
    simp only [readUuid, readString_str, bind, Except.bind]
    have hform : (decide (text.toList.length = 36) &&
        uuidHyphens.all fun x => text.toList[x]? == some '-') = true := by
      simp only [uuidHyphens, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      exact ⟨hlen, h8, h13, h18, h23⟩
    rw [ite_eq_left hform]
    have hhex' : Base.hexBytes? (text.toList.take 8 ++ (text.toList.drop 9).take 4 ++
        (text.toList.drop 14).take 4 ++ (text.toList.drop 19).take 4 ++
        text.toList.drop 24) = some ⟨uuid.toArray⟩ := hhex
    rw [hhex']
    simp [Base.exactBytes, Base.exactArray, Base.exactArray?]

/-- A written path reads back as itself, and the empty string as no path. -/
theorem readPath_elim (path : Option Bls.KeyPath.Path) :
    readPath (.str (path.elim "" Bls.KeyPath.Path.toString)) = .ok path := by
  cases path with
  | none => simp [readPath, readString_str, bind, Except.bind, pure, Except.pure]
  | some path =>
    -- A written path starts with `m/`, so it is never the empty string.
    have written : path.toString ≠ "" := by
      simp [Bls.KeyPath.Path.toString]
    simp [readPath, readString_str, written, Bls.KeyPath.parsePath_toString, bind, Except.bind,
      pure, Except.pure]

/-- The metadata fields, beside the cryptographic modules, read back as the metadata. -/
theorem readMetadata_mkObj (crypto : Lean.Json) (metadata : Metadata) :
    readMetadata (Lean.Json.mkObj ([("crypto", crypto)] ++ metadata.fields)) = .ok metadata := by
  -- Each optional field is present or absent, which fixes the names that the object holds.
  obtain ⟨path, uuid, pubkey, description⟩ := metadata
  cases pubkey <;> cases description <;>
    simp [readMetadata, Metadata.fields, readField_mkObj, readPath_elim, readUuid_uuidText,
      readOptionalField, Base.Json.getObjVal?_mkObj, Base.Json.getObjVal?_mkObj_of_not_mem,
      readString_str, readFixedBytes_hexText, bind, Except.bind, pure, Except.pure, Functor.map,
      Except.map]

/-- The document that encryption builds reads back as the store it describes. -/
theorem readStore_mkObj
    -- A key derivation function, a password and a key.
    {kdf : Kdf} {password key : ByteArray}
    -- The function derives `key` from `password`.
    (derived : deriveKey password kdf = .ok key)
    -- The initial value of the cipher, the metadata, the checksum and the encrypted message.
    (iv : Aes.Block) (metadata : Metadata)
    (checksum : Vector UInt8 32) (message : ByteArray) :
    -- The store is read from a document of the cryptographic modules and the metadata fields.
    readStore (Lean.Json.mkObj ([("crypto", Lean.Json.mkObj [
      -- The module of the key derivation.
      ("kdf", kdf.toJson),
      -- The module of the checksum, SHA-256 with the checksum in hex.
      ("checksum", moduleJson "sha256" [] (hexText checksum.toList)),
      -- The module of the cipher, AES-128-CTR with the initial value and the message in hex.
      ("cipher", moduleJson "aes-128-ctr" [("iv", .str (hexText iv.toList))]
        (hexText message.toList))])] ++ metadata.fields)) =
      -- It reads back as the store of these values.
      .ok { kdf, checksum, iv, message, metadata } := by
  have read := readMetadata_mkObj (Lean.Json.mkObj [
    ("kdf", kdf.toJson),
    ("checksum", moduleJson "sha256" [] (hexText checksum.toList)),
    ("cipher", moduleJson "aes-128-ctr" [("iv", .str (hexText iv.toList))]
      (hexText message.toList))]) metadata
  obtain ⟨path, uuid, pubkey, description⟩ := metadata
  -- Each optional field is present or absent, which fixes the names that the object holds.
  cases pubkey <;> cases description <;>
    simp [Metadata.fields, Base.toList_eq_data_toList] at read <;>
    simp [readStore, Metadata.fields, readField_mkObj, readNat_toJson, read,
      readKdf_toJson derived, moduleFields_moduleJson, readFixedBytes_hexText, readHexBytes_hexText,
      Base.toList_eq_data_toList, bind, Except.bind, pure, Except.pure]

/-- What encryption writes, read back: the derived key and the store with its ciphertext. -/
theorem readStore_of_encrypt {kdf : Kdf} {iv : Aes.Block} {metadata : Metadata}
    {password : String} {secret : ByteArray} {json : Lean.Json}
    -- Encryption writes the document `json`.
    (written : encrypt kdf iv metadata password secret = .ok json) :
    -- The password derives a key.
    ∃ key, deriveKey (passwordBytes password) kdf = .ok key ∧
      -- The key has at least 32 bytes.
      ∃ long : 32 ≤ key.size,
      -- The document reads back as a store.
      readStore json = .ok
        -- It keeps the key derivation, the initialization vector and the metadata.
        { kdf, iv, metadata
          -- Its checksum is the SHA-256 digest of key bytes 16 to 31 and the ciphertext.
          checksum :=
            passwordChecksum key (Aes.ctr (Aes.ciph .aes128 (aesKey key long)) 128 iv secret)
          -- Its message is the secret under AES-128-CTR, keyed by the first 16 bytes of the key.
          message := Aes.ctr (Aes.ciph .aes128 (aesKey key long)) 128 iv secret } := by
  unfold encrypt at written
  cases derived : deriveKey (passwordBytes password) kdf with
  | error error =>
    rw [derived] at written
    nomatch written
  | ok key =>
    rw [derived] at written
    have long := le_size_of_deriveKey derived
    simp only [bind, Except.bind, long, ↓reduceDIte, pure, Except.pure, Except.ok.injEq]
      at written
    subst written
    exact ⟨key, rfl, long, readStore_mkObj derived iv metadata _ _⟩

/-- A keystore that encryption writes reads back with its key derivation, IV and metadata. -/
theorem readStore_encrypt {kdf : Kdf} {iv : Aes.Block} {metadata : Metadata}
    {password : String} {secret : ByteArray} {json : Lean.Json}
    (written : encrypt kdf iv metadata password secret = .ok json) :
    ∃ store, readStore json = .ok store ∧ store.kdf = kdf ∧ store.iv = iv ∧
      store.metadata = metadata := by
  obtain ⟨_, _, _, read⟩ := readStore_of_encrypt written
  exact ⟨_, read, rfl, rfl, rfl⟩

/-- Decrypting what encryption wrote gives the secret back.

The password is the same, and the limits admit the key derivation that encryption ran. -/
theorem decrypt_encrypt {limits : KdfLimits} {kdf : Kdf} {iv : Aes.Block}
    {metadata : Metadata} {password : String} {secret : ByteArray} {json : Lean.Json}
    (written : encrypt kdf iv metadata password secret = .ok json)
    (admitted : limits.admits (passwordBytes password).size kdf = true) :
    decrypt limits json password = .ok secret := by
  obtain ⟨key, derived, long, read⟩ := readStore_of_encrypt written
  have fits := KdfLimits.admits_of_le (Nat.zero_le _) admitted
  simp [decrypt, decryptStore, read, fits, admitted, derived, decryptWithKey, long, Aes.ctr_ctr,
    bind, Except.bind, pure, Except.pure]

/-- A keystore written with the public key of its secret passes the public key check. -/
theorem checkPubkey_encrypt {kdf : Kdf} {iv : Aes.Block} {metadata : Metadata}
    {password : String} {secret : ByteArray} {json : Lean.Json}
    {key : Bls.Signatures.SecretKey}
    (secretKey : Bls.Signatures.SecretKey.fromBytes secret = .ok key)
    (written : encrypt kdf iv { metadata with pubkey := some (Bls.Signatures.skToPk key) }
      password secret = .ok json) :
    ∃ store, readStore json = .ok store ∧ checkPubkey secret store.metadata = true := by
  obtain ⟨_, _, _, read⟩ := readStore_of_encrypt written
  exact ⟨_, read, by simp [checkPubkey, secretKey]⟩

/-- Metadata without a public key fails the public key check, whatever the secret. -/
theorem checkPubkey_of_pubkey_eq_none {secret : ByteArray} {metadata : Metadata}
    (absent : metadata.pubkey = none) : checkPubkey secret metadata = false := by
  unfold checkPubkey
  rw [absent]

/-- For a BLS secret key, the check passes exactly when the field holds its public key. -/
theorem checkPubkey_eq_true_iff {secret : ByteArray} {metadata : Metadata}
    {key : Bls.Signatures.SecretKey}
    (secretKey : Bls.Signatures.SecretKey.fromBytes secret = .ok key) :
    checkPubkey secret metadata = true ↔ metadata.pubkey = some (Bls.Signatures.skToPk key) := by
  unfold checkPubkey
  rw [secretKey]
  cases metadata.pubkey <;> simp

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem KeystoreError.code_injective (e₁ e₂ : KeystoreError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective KeystoreError.code

end EthLib.Cryptography.Keystore
