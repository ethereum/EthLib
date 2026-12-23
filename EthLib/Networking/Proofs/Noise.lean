module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Cryptography.Proofs.Hash.Hkdf
public import EthLib.Networking.Noise
public import EthLib.Cryptography.Proofs.ChaCha20Poly1305
import EthLib.Base.Except
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: Noise XX

These theorems are about the XX handshake of [Noise revision 34, §7.5][noise].

They cover HKDF, the handshake errors and messages, the cipher state and the key schedule.

They also cover the transcript and the frame of a transport message.

[noise]: https://noiseprotocol.org/noise_rev34.pdf
-/

@[expose] public section

namespace EthLib.Networking.Noise

open EthLib.Base
open EthLib.Cryptography
open EthLib.Cryptography.Hash

/-- The two outputs are the first 64 bytes of HKDF, with the chaining key as salt and empty info.

[Noise revision 34, §4.3][noise] computes them from HMAC.

Its note calls this function HKDF of [RFC 5869][hkdf].

[noise]: https://noiseprotocol.org/noise_rev34.pdf
[hkdf]: https://www.rfc-editor.org/rfc/rfc5869#section-2
-/
theorem hkdf_eq_hkdf2 (chainingKey : ChainingKey) (input : ByteArray) :
    Hkdf.hkdf (bytesOfVector chainingKey.bytes) input .empty 64 =
      .ok (bytesOfVector (hkdf2 chainingKey input).1 ++
          bytesOfVector (hkdf2 chainingKey input).2) := by
  have hprk : Hkdf.HASH_LEN ≤ (Hkdf.extract (bytesOfVector chainingKey.bytes) input).size := by
    simp [Hkdf.extract, Hkdf.HASH_LEN, Hash.Sha256.DIGEST_SIZE_BYTES]
  rw [Hkdf.hkdf, Hkdf.expand_eq hprk (by decide)]
  simp only [show (64 : Nat).ceilDiv Hkdf.HASH_LEN = 2 from rfl]
  rw [show 64 = (Hkdf.blocks (Hkdf.extract (bytesOfVector chainingKey.bytes) input)
      .empty 2).size by
    rw [Hkdf.blocks_size]; rfl, ByteArray.extract_zero_size]
  -- The two blocks of RFC 5869 are the two outputs, with the empty info dropped.
  congr 1
  simp only [Hkdf.blocks, Hkdf.block, ByteArray.empty_append, ByteArray.append_empty]
  rfl

/-- Two errors with one code are of the same kind. -/
theorem NoiseError.code_injective (e₁ e₂ : NoiseError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective NoiseError.code

/-- Writing keeps the role and the remote static key, and advances the message index by one.

XX writes only message 1 or 3 as initiator, and message 2 as responder, Noise revision 34, §7.5. -/
theorem writeMessage_ok {s next : HandshakeState} {payload message : ByteArray}
    (h : writeMessage s payload = .ok (next, message)) :
    next.initiator = s.initiator ∧ next.messageIndex = s.messageIndex + 1 ∧
      next.remoteStatic = s.remoteStatic ∧
      (s.initiator = true ∧ s.messageIndex = 0 ∨ s.initiator = false ∧ s.messageIndex = 1 ∨
        s.initiator = true ∧ s.messageIndex = 2) := by
  dsimp only [writeMessage, Bind.bind, Pure.pure, Except.bind, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · cases h
  rename_i v hv
  split at h
  · cases h
  cases h
  refine ⟨rfl, rfl, rfl, ?_⟩
  split at hv
  next _ _ hi hs => exact .inl ⟨hi, hs⟩
  next _ _ hi hs => exact .inr (.inl ⟨hi, hs⟩)
  next _ _ hi hs => exact .inr (.inr ⟨hi, hs⟩)
  next => cases hv

/-- Reading keeps the role and advances the message index by one.

XX reads only message 1 or 3 as responder, and message 2 as initiator, Noise revision 34, §7.5. -/
theorem readMessage_ok {s next : HandshakeState} {message payload : ByteArray}
    (h : readMessage s message = .ok (next, payload)) :
    next.initiator = s.initiator ∧ next.messageIndex = s.messageIndex + 1 ∧
      (s.initiator = false ∧ s.messageIndex = 0 ∨ s.initiator = true ∧ s.messageIndex = 1 ∨
        s.initiator = false ∧ s.messageIndex = 2) := by
  dsimp only [readMessage, Bind.bind, Pure.pure, Except.bind, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v hv
  split at h
  · cases h
  cases h
  split at hv
  next _ _ hi hs =>
    (repeat' split at hv) <;> cases hv
    exact ⟨rfl, rfl, .inl ⟨hi, hs⟩⟩
  next _ _ hi hs =>
    (repeat' split at hv) <;> cases hv
    exact ⟨rfl, rfl, .inr (.inl ⟨hi, hs⟩)⟩
  next _ _ hi hs =>
    (repeat' split at hv) <;> cases hv
    exact ⟨rfl, rfl, .inr (.inr ⟨hi, hs⟩)⟩
  next => cases hv

/-- Writing keeps the local keys and the remote ephemeral key. -/
theorem keys_of_writeMessage {s next : HandshakeState} {payload message : ByteArray}
    (h : writeMessage s payload = .ok (next, message)) :
    next.staticKey = s.staticKey ∧ next.ephemeralKey = s.ephemeralKey ∧
      next.remoteEphemeral = s.remoteEphemeral := by
  dsimp only [writeMessage, Bind.bind, Pure.pure, Except.bind, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · cases h
  rename_i v hv
  split at h
  · cases h
  rename_i w hw
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Reading keeps the local keys. -/
theorem keys_of_readMessage {s next : HandshakeState} {message payload : ByteArray}
    (h : readMessage s message = .ok (next, payload)) :
    next.staticKey = s.staticKey ∧ next.ephemeralKey = s.ephemeralKey := by
  dsimp only [readMessage, Bind.bind, Pure.pure, Except.bind, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v hv
  split at h
  · cases h
  rename_i w hw
  cases h
  split at hv <;> (repeat' split at hv) <;> cases hv <;> exact ⟨rfl, rfl⟩

/-- Reading message 1 or 2 stores its first 32 bytes as the remote ephemeral key.

This is the token `e` of Noise revision 34, §5.3.

The responder reads message 1 at message index 0.

The initiator reads message 2 at message index 1. -/
theorem remoteEphemeral_readMessage {s next : HandshakeState}
    {message payload : ByteArray} (h : readMessage s message = .ok (next, payload))
    (hs : s.messageIndex = 0 ∨ s.messageIndex = 1) :
    ∃ hm : 32 ≤ message.size, next.remoteEphemeral = some (readBytes message 0 32 hm) := by
  rcases hs with hs | hs <;> simp only [readMessage, hs] at h <;>
    split at h <;> try contradiction
  -- Both the token pass and the payload operation succeeded.
  all_goals
    obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, -, result⟩ := bind_ok_iff.mp rest
    -- The other role throws, and so does a failed length check.
    split at tokens <;> try contradiction
    split at tokens <;> try contradiction
    cases result
  -- Message 1: the token `e` is the whole token pass.
  · rename_i hm
    cases tokens
    exact ⟨hm, rfl⟩
  -- Message 2: the token `e` comes before the static key and its decryption.
  · obtain ⟨⟨_, _⟩, -, tokens⟩ := bind_ok_iff.mp tokens
    obtain ⟨_, -, tokens⟩ := bind_ok_iff.mp tokens
    cases tokens
    exact ⟨by omega, rfl⟩

private theorem size_append_tag (c : ByteArray) (t : ChaCha20Poly1305.Tag) :
    (c ++ bytesOfVector t).size = c.size + 16 := by
  rw [ByteArray.size_append, size_bytesOfVector]

private theorem extract_append_tag (c : ByteArray) (t : ChaCha20Poly1305.Tag) :
    (c ++ bytesOfVector t).extract 0 c.size = c :=
  ByteArray.extract_append_eq_left rfl

private theorem readBytes_append_tag (c : ByteArray) (t : ChaCha20Poly1305.Tag)
    (h : c.size + 16 ≤ (c ++ bytesOfVector t).size) :
    readBytes (c ++ bytesOfVector t) c.size 16 h = t := by
  apply Vector.ext
  intro i hi
  simp only [readBytes_eq_ofFn_data, Vector.getElem_ofFn, ByteArray.data_append]
  rw [Array.getElem_append_right (by simp)]
  simp [bytesOfVector]

/-! ## The cipher state

The cipher state is [Noise revision 34, §5.1][noise].

A keyed cipher state advances its nonce by one for each message it encrypts or decrypts.

[noise]: https://noiseprotocol.org/noise_rev34.pdf
-/

/-- A key is installed with its nonce at zero. -/
theorem nonce_initializeKey (key : Option ChaCha20Poly1305.Key) :
    (initializeKey key).nonce = 0 := rfl

/-- Under no key, a plaintext within 65535 bytes comes back unchanged, with the same state. -/
theorem encryptWithAd_eq_ok_of_key_eq_none {s : CipherState} {aad plaintext : ByteArray}
    (hk : s.key = none) (hs : ¬plaintext.size > 65535) :
    encryptWithAd s aad plaintext = .ok (s, plaintext) := by
  simp [encryptWithAd, hk, hs, pure, Except.pure]

/-- Under no key, a plaintext above 65535 bytes, the limit of Noise §3, is refused. -/
theorem encryptWithAd_eq_error_of_key_eq_none_of_size {s : CipherState}
    {aad plaintext : ByteArray} (hk : s.key = none) (hs : plaintext.size > 65535) :
    encryptWithAd s aad plaintext = .error (.messageTooLong plaintext.size) := by
  simp [encryptWithAd, hk, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Under a key, a plaintext whose message with its 16-byte tag exceeds 65535 bytes is refused. -/
theorem encryptWithAd_eq_error_of_size {s : CipherState} {aad plaintext : ByteArray}
    {key : ChaCha20Poly1305.Key} (hk : s.key = some key) (hs : plaintext.size + 16 > 65535) :
    encryptWithAd s aad plaintext = .error (.messageTooLong (plaintext.size + 16)) := by
  simp [encryptWithAd, hk, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The greatest nonce never encrypts, as Noise revision 34, §5.1 reserves it for other use. -/
theorem encryptWithAd_eq_error_of_nonce_max {s : CipherState} {aad plaintext : ByteArray}
    {key : ChaCha20Poly1305.Key} (hk : s.key = some key)
    (hs : ¬plaintext.size + 16 > 65535) (hn : s.nonce = 2 ^ 64 - 1) :
    encryptWithAd s aad plaintext = .error .nonceExhausted := by
  simp [encryptWithAd, hk, hs, hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Under a key, an error of the AEAD cipher becomes the error of encrypting.

For a message within 65535 bytes, the cipher refuses only associated data of 2^64 bytes or more. -/
theorem encryptWithAd_eq_error_of_encrypt {s : CipherState} {aad plaintext : ByteArray}
    {key : ChaCha20Poly1305.Key} {error : ChaCha20Poly1305.ChaCha20Poly1305Error}
    (hk : s.key = some key) (hs : ¬plaintext.size + 16 > 65535) (hn : ¬s.nonce = 2 ^ 64 - 1)
    (he : ChaCha20Poly1305.encrypt key (cipherNonce s.nonce) aad plaintext = .error error) :
    encryptWithAd s aad plaintext = .error (.cipher error) := by
  simp [encryptWithAd, hk, hs, hn, he, Except.mapError, Functor.map, Except.map]

/-- Encrypting appends the tag to the ciphertext, keeps the key and advances the nonce by one. -/
theorem encryptWithAd_eq_ok_of_encrypt {s : CipherState} {aad plaintext ciphertext : ByteArray}
    {key : ChaCha20Poly1305.Key} {tag : ChaCha20Poly1305.Tag} (hk : s.key = some key)
    (hs : ¬plaintext.size + 16 > 65535) (hn : ¬s.nonce = 2 ^ 64 - 1)
    (he : ChaCha20Poly1305.encrypt key (cipherNonce s.nonce) aad plaintext =
      .ok (ciphertext, tag)) :
    encryptWithAd s aad plaintext =
      .ok ({ key := some key, nonce := s.nonce + 1 }, ciphertext ++ bytesOfVector tag) := by
  simp [encryptWithAd, hk, hs, hn, he, Except.mapError, Functor.map, Except.map]

/-- A ciphertext above 65535 bytes is refused, with or without a key. -/
theorem decryptWithAd_eq_error_of_size {s : CipherState} {aad ciphertext : ByteArray}
    (hs : ciphertext.size > 65535) :
    decryptWithAd s aad ciphertext = .error (.messageTooLong ciphertext.size) := by
  simp [decryptWithAd, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Under no key, a ciphertext within 65535 bytes comes back unchanged, with the same state. -/
theorem decryptWithAd_eq_ok_of_key_eq_none {s : CipherState} {aad ciphertext : ByteArray}
    (hk : s.key = none) (hs : ¬ciphertext.size > 65535) :
    decryptWithAd s aad ciphertext = .ok (s, ciphertext) := by
  simp [decryptWithAd, hk, hs, pure, Except.pure]

/-- The greatest nonce never decrypts, as Noise revision 34, §5.1 reserves it for other use. -/
theorem decryptWithAd_eq_error_of_nonce_max {s : CipherState} {aad ciphertext : ByteArray}
    {key : ChaCha20Poly1305.Key} (hk : s.key = some key) (hs : ¬ciphertext.size > 65535)
    (hn : s.nonce = 2 ^ 64 - 1) :
    decryptWithAd s aad ciphertext = .error .nonceExhausted := by
  simp [decryptWithAd, hk, hs, hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A message too short to hold a tag is refused as truncated. -/
theorem decryptWithAd_eq_error_of_lt {s : CipherState} {aad ciphertext : ByteArray}
    {key : ChaCha20Poly1305.Key} (hk : s.key = some key) (hs : ¬ciphertext.size > 65535)
    (hn : ¬s.nonce = 2 ^ 64 - 1) (h16 : ciphertext.size < 16) :
    decryptWithAd s aad ciphertext = .error (.truncated 16 ciphertext.size) := by
  simp [decryptWithAd, hk, hs, hn, Nat.not_le.mpr h16, throw, throwThe, MonadExceptOf.throw]

/-- An accepted ciphertext and tag decrypt to the plaintext, and the nonce advances by one. -/
theorem decryptWithAd_eq_ok_of_decrypt {s : CipherState} {aad ciphertext plaintext : ByteArray}
    {key : ChaCha20Poly1305.Key} {tag : ChaCha20Poly1305.Tag} (hk : s.key = some key)
    (hs : ¬(ciphertext ++ bytesOfVector tag).size > 65535) (hn : ¬s.nonce = 2 ^ 64 - 1)
    (hd : ChaCha20Poly1305.decrypt key (cipherNonce s.nonce) aad ciphertext tag = .ok plaintext) :
    decryptWithAd s aad (ciphertext ++ bytesOfVector tag) =
      .ok ({ key := some key, nonce := s.nonce + 1 }, plaintext) := by
  have h16 : 16 ≤ (ciphertext ++ bytesOfVector tag).size := by rw [size_append_tag]; omega
  have hcut : (ciphertext ++ bytesOfVector tag).size - 16 = ciphertext.size := by
    rw [size_append_tag]; omega
  simp only [decryptWithAd, hs, ↓reduceIte, hk, hn, h16, hcut, readBytes_append_tag,
    extract_append_tag, hd, Except.mapError, bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  simp

/-- A ciphertext and tag that the cipher refuses are refused with its error, Noise §5.1.

The refusal returns no cipher state, so the nonce of the caller does not advance. -/
theorem decryptWithAd_eq_error_of_decrypt {s : CipherState} {aad ciphertext : ByteArray}
    {key : ChaCha20Poly1305.Key} {tag : ChaCha20Poly1305.Tag}
    {error : ChaCha20Poly1305.ChaCha20Poly1305Error} (hk : s.key = some key)
    (hs : ¬(ciphertext ++ bytesOfVector tag).size > 65535) (hn : ¬s.nonce = 2 ^ 64 - 1)
    (hd : ChaCha20Poly1305.decrypt key (cipherNonce s.nonce) aad ciphertext tag = .error error) :
    decryptWithAd s aad (ciphertext ++ bytesOfVector tag) = .error (.cipher error) := by
  have h16 : 16 ≤ (ciphertext ++ bytesOfVector tag).size := by rw [size_append_tag]; omega
  have hcut : (ciphertext ++ bytesOfVector tag).size - 16 = ciphertext.size := by
    rw [size_append_tag]; omega
  simp only [decryptWithAd, hs, ↓reduceIte, hk, hn, h16, hcut, readBytes_append_tag,
    extract_append_tag, hd, Except.mapError, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]
  simp

/-- A successful keyed decryption ran the AEAD on all but the last 16 bytes, which are the tag. -/
theorem decrypt_of_decryptWithAd_eq_ok
    -- `s` and `next` are cipher states, and `aad`, `ciphertext` and `plaintext` are byte arrays.
    {s next : CipherState} {aad ciphertext plaintext : ByteArray}
    -- The cipher state has the key `key`.
    {key : ChaCha20Poly1305.Key} (hk : s.key = some key)
    -- Decryption succeeds with the next cipher state `next` and the plaintext.
    (h : decryptWithAd s aad ciphertext = .ok (next, plaintext)) :
    -- The ciphertext holds at least 16 bytes.
    ∃ h16 : 16 ≤ ciphertext.size,
      -- The AEAD under the key, the nonce of the state and the associated data decrypts.
      ChaCha20Poly1305.decrypt key (cipherNonce s.nonce) aad
        -- Its ciphertext is all but the last 16 bytes.
        (ciphertext.extract 0 (ciphertext.size - 16))
        -- Its tag is the last 16 bytes, and it returns the plaintext.
        (readBytes ciphertext (ciphertext.size - 16) 16 (by omega)) = .ok plaintext ∧
      -- The key stays, and the nonce advances by one (Noise §5.1).
      next = { key := some key, nonce := s.nonce + 1 } := by
  by_cases hs : ciphertext.size > 65535
  · rw [decryptWithAd_eq_error_of_size hs] at h
    cases h
  by_cases hn : s.nonce = 2 ^ 64 - 1
  · rw [decryptWithAd_eq_error_of_nonce_max hk hs hn] at h
    cases h
  by_cases h16 : 16 ≤ ciphertext.size
  · refine ⟨h16, ?_⟩
    simp only [decryptWithAd, hs, ↓reduceIte, hk, hn, h16, ↓reduceDIte, bind, Except.bind,
      pure, Except.pure] at h
    cases hd : ChaCha20Poly1305.decrypt key (cipherNonce s.nonce) aad
        (ciphertext.extract 0 (ciphertext.size - 16))
        (readBytes ciphertext (ciphertext.size - 16) 16 (by omega)) with
    | error e => simp [hd, Except.mapError] at h
    | ok p =>
      simp only [hd, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  · rw [decryptWithAd_eq_error_of_lt hk hs hn (by omega)] at h
    cases h

/-! ## Decrypting undoes encrypting -/

/-- Decrypting undoes encrypting, and reaches the cipher state that encrypting reached. -/
theorem decryptWithAd_encryptWithAd {s next : CipherState} {aad plaintext message : ByteArray}
    (h : encryptWithAd s aad plaintext = .ok (next, message)) :
    decryptWithAd s aad message = .ok (next, plaintext) := by
  cases hk : s.key with
  | none =>
    have hs : ¬plaintext.size > 65535 := by
      intro hc
      rw [encryptWithAd_eq_error_of_key_eq_none_of_size hk hc] at h
      cases h
    rw [encryptWithAd_eq_ok_of_key_eq_none hk hs] at h
    cases h
    exact decryptWithAd_eq_ok_of_key_eq_none hk hs
  | some key =>
    have hs : ¬plaintext.size + 16 > 65535 := by
      intro hc
      rw [encryptWithAd_eq_error_of_size hk hc] at h
      cases h
    have hn : ¬s.nonce = 2 ^ 64 - 1 := by
      intro hc
      rw [encryptWithAd_eq_error_of_nonce_max hk hs hc] at h
      cases h
    cases he : ChaCha20Poly1305.encrypt key (cipherNonce s.nonce) aad plaintext with
    | error e =>
      rw [encryptWithAd_eq_error_of_encrypt hk hs hn he] at h
      cases h
    | ok r =>
      obtain ⟨ciphertext, tag⟩ := r
      rw [encryptWithAd_eq_ok_of_encrypt hk hs hn he] at h
      cases h
      exact decryptWithAd_eq_ok_of_decrypt hk
        (by rw [size_append_tag, ChaCha20Poly1305.encrypt_size _ _ _ _ _ _ he]; omega) hn
        (ChaCha20Poly1305.decrypt_encrypt key (cipherNonce s.nonce) aad plaintext ciphertext tag he)

/-- Decrypting a handshake message undoes encrypting it, and reaches the same symmetric state.

Both sides hash the same ciphertext into the transcript, so their transcripts stay in step. -/
theorem decryptAndHash_encryptAndHash {s next : SymmetricState} {plaintext message : ByteArray}
    (h : encryptAndHash s plaintext = .ok (next, message)) :
    decryptAndHash s message = .ok (next, plaintext) := by
  unfold encryptAndHash at h
  unfold decryptAndHash
  cases hc : encryptWithAd s.cipher (bytesOfVector s.hash.bytes) plaintext with
  | error e => simp [hc, bind, Except.bind] at h
  | ok r =>
    obtain ⟨cipher, ciphertext⟩ := r
    simp only [hc, bind, Except.bind, pure, Except.pure] at h
    cases h
    rw [decryptWithAd_encryptWithAd hc]
    rfl

/-! ## One step of the symmetric state

A successful encryption or decryption and hash reads back its output and next state.
-/

/-- A keyed decryption and hash that succeeds ran the AEAD with the handshake hash as AAD. -/
theorem decrypt_of_decryptAndHash_eq_ok
    -- `s` and `next` are symmetric states, and the ciphertext, the plaintext and the key are any.
    {s next : SymmetricState}
    {ciphertext plaintext : ByteArray} {key : ChaCha20Poly1305.Key}
    -- The cipher state has the key `key`.
    (hk : s.cipher.key = some key)
    -- Decryption and hash succeed with the next symmetric state `next` and the plaintext.
    (h : decryptAndHash s ciphertext = .ok (next, plaintext)) :
    -- The ciphertext holds at least 16 bytes.
    ∃ h16 : 16 ≤ ciphertext.size,
      -- The AEAD under the key and the nonce, with the handshake hash as AAD, decrypts.
      ChaCha20Poly1305.decrypt key (cipherNonce s.cipher.nonce) (bytesOfVector s.hash.bytes)
        -- Its ciphertext is all but the last 16 bytes.
        (ciphertext.extract 0 (ciphertext.size - 16))
        -- Its tag is the last 16 bytes, and it returns the plaintext.
        (readBytes ciphertext (ciphertext.size - 16) 16 (by omega)) = .ok plaintext ∧
      -- The nonce advances by one, then the ciphertext is mixed into the hash (Noise §§5.1, 5.2).
      next = mixHash { s with cipher := { key := some key, nonce := s.cipher.nonce + 1 } }
          ciphertext := by
  unfold decryptAndHash at h
  obtain ⟨⟨cipher, p⟩, hd, result⟩ := bind_ok_iff.mp h
  cases result
  obtain ⟨h16, hdec, rfl⟩ := decrypt_of_decryptWithAd_eq_ok hk hd
  exact ⟨h16, hdec, rfl⟩

/-- An unkeyed decryption and hash returns the ciphertext and mixes it into the hash, Noise §5.2. -/
theorem mixHash_of_decryptAndHash_eq_ok_of_key_eq_none {s next : SymmetricState}
    {ciphertext plaintext : ByteArray}
    (hk : s.cipher.key = none) (h : decryptAndHash s ciphertext = .ok (next, plaintext)) :
    next = mixHash s ciphertext ∧ plaintext = ciphertext := by
  by_cases hs : ciphertext.size > 65535
  · simp [decryptAndHash, decryptWithAd_eq_error_of_size hs, bind, Except.bind] at h
  simp only [decryptAndHash, decryptWithAd_eq_ok_of_key_eq_none hk hs, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- An unkeyed encryption and hash that succeeds sends the plaintext and mixes it into the hash. -/
theorem mixHash_of_encryptAndHash_eq_ok_of_key_eq_none {s next : SymmetricState}
    {plaintext ciphertext : ByteArray}
    (hk : s.cipher.key = none) (h : encryptAndHash s plaintext = .ok (next, ciphertext)) :
    next = mixHash s ciphertext ∧ ciphertext = plaintext := by
  by_cases hs : plaintext.size > 65535
  · simp [encryptAndHash, encryptWithAd_eq_error_of_key_eq_none_of_size hk hs, bind,
      Except.bind] at h
  simp only [encryptAndHash, encryptWithAd_eq_ok_of_key_eq_none hk hs, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- A keyed encryption and hash that succeeds sends 16 more bytes than the plaintext.

It mixes them into the hash and advances the nonce by one, Noise §§5.1 and 5.2. -/
theorem mixHash_of_encryptAndHash_eq_ok_of_key_eq_some {s next : SymmetricState}
    {plaintext ciphertext : ByteArray} {key : ChaCha20Poly1305.Key} (hk : s.cipher.key = some key)
    (h : encryptAndHash s plaintext = .ok (next, ciphertext)) :
    next =
        mixHash { s with cipher := { key := some key, nonce := s.cipher.nonce + 1 } } ciphertext ∧
      ciphertext.size = plaintext.size + 16 := by
  by_cases hs : plaintext.size + 16 > 65535
  · simp [encryptAndHash, encryptWithAd_eq_error_of_size hk hs, bind, Except.bind] at h
  by_cases hn : s.cipher.nonce = 2 ^ 64 - 1
  · simp [encryptAndHash, encryptWithAd_eq_error_of_nonce_max hk hs hn, bind, Except.bind] at h
  cases he : ChaCha20Poly1305.encrypt key (cipherNonce s.cipher.nonce)
      (bytesOfVector s.hash.bytes) plaintext with
  | error e =>
    simp [encryptAndHash, encryptWithAd_eq_error_of_encrypt hk hs hn he, bind, Except.bind] at h
  | ok r =>
    obtain ⟨c, t⟩ := r
    simp only [encryptAndHash, encryptWithAd_eq_ok_of_encrypt hk hs hn he, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    rw [ByteArray.size_append, size_bytesOfVector, ChaCha20Poly1305.encrypt_size _ _ _ _ _ _ he]

/-! ## The key schedule

The chaining key starts as the protocol name, and each key mix of Noise revision 34, §5.2 is HKDF.

At message index 3, the transport ciphers are the two HKDF outputs of the chaining key.
-/

/-- The first chaining key is the protocol name itself, Noise revision 34, §5.2.

That name has exactly 32 bytes, so it is neither padded nor hashed. -/
theorem chainingKey_initializeSymmetric :
    bytesOfVector initializeSymmetric.chainingKey.bytes = protocolName := by
  decide

/-- Mixing a key sets the chaining key to the first HKDF output of the chaining key and that key.

This is `MixKey` of Noise revision 34, §5.2. -/
theorem chainingKey_mixKey (s : SymmetricState) (input : Key) :
    (mixKey s input).chainingKey = ⟨(hkdf2 s.chainingKey (bytesOfVector input)).1⟩ := rfl

/-- Mixing a key installs the second HKDF output as the cipher key, with nonce 0.

This is `MixKey` of Noise revision 34, §5.2. -/
theorem mixKey_cipher (s : SymmetricState) (input : Key) :
    (mixKey s input).cipher =
        { key := some (hkdf2 s.chainingKey (bytesOfVector input)).2, nonce := 0 } := rfl

/-- The transport succeeds exactly at message index 3, with the two HKDF outputs at nonce 0.

They are the outputs of the chaining key and empty input, by `Split` of §5.2.

By §5, the initiator sends with the first and receives with the second.

The responder does the reverse. -/
theorem transport_eq_ok_iff {s : HandshakeState} {send receive : CipherState} :
    transport s = .ok (send, receive) ↔ s.messageIndex = 3 ∧
      (send, receive) = (if s.initiator then
        ({ key := some (hkdf2 s.symmetric.chainingKey .empty).1, nonce := 0 },
          { key := some (hkdf2 s.symmetric.chainingKey .empty).2, nonce := 0 })
      else ({ key := some (hkdf2 s.symmetric.chainingKey .empty).2, nonce := 0 },
          { key := some (hkdf2 s.symmetric.chainingKey .empty).1, nonce := 0 })) := by
  unfold transport split
  by_cases hs : s.messageIndex = 3
  · simp only [hs, ↓reduceIte, Except.ok.injEq, true_and]
    cases s.initiator <;> exact eq_comm
  · simp [hs]

/-! ## The transcript of the handshake

A run of transcript mixes of Noise §5.2 leaves the chaining key and the cipher, however long.

Two mixes that end at one handshake hash started at one handshake hash and mixed the same bytes.

Otherwise their two inputs to SHA-256 differ and hash alike, so that pair is a collision.
-/

/-- A run of transcript mixes leaves the chaining key, however long the run. -/
theorem chainingKey_foldl_mixHash (s : SymmetricState) (l : List ByteArray) :
    (l.foldl mixHash s).chainingKey = s.chainingKey := by
  induction l generalizing s with
  | nil => rfl
  | cons b t ih => exact ih (mixHash s b)

/-- A run of transcript mixes leaves the cipher, so it changes no key and no nonce. -/
theorem cipher_foldl_mixHash (s : SymmetricState) (l : List ByteArray) :
    (l.foldl mixHash s).cipher = s.cipher := by
  induction l generalizing s with
  | nil => rfl
  | cons b t ih => exact ih (mixHash s b)

/-- Two mixes that end at one handshake hash started at one such hash and mixed the same bytes.

Otherwise the two inputs to SHA-256, each an old hash and the bytes mixed, collide. -/
theorem eq_or_collision_of_hash_mixHash_eq {s t : SymmetricState} {a b : ByteArray}
    (h : (mixHash s a).hash = (mixHash t b).hash) :
    (s.hash = t.hash ∧ a = b) ∨
      (bytesOfVector s.hash.bytes ++ a ≠ bytesOfVector t.hash.bytes ++ b ∧
        Hash.Sha256.hash32 (bytesOfVector s.hash.bytes ++ a)
          = Hash.Sha256.hash32 (bytesOfVector t.hash.bytes ++ b)) := by
  by_cases he : bytesOfVector s.hash.bytes ++ a = bytesOfVector t.hash.bytes ++ b
  · -- Both transcripts are 32 bytes, so equal inputs split into equal parts.
    have hp := ByteArray.append_inj_left he (by simp)
    rw [hp, ByteArray.append_right_inj] at he
    exact .inl ⟨congrArg HandshakeHash.mk (bytesOfVector_injective hp), he⟩
  · exact .inr ⟨he, congrArg HandshakeHash.bytes h⟩

/-! ## The frame of a transport message

The frame is the one of the noise-libp2p "Wire Format": a 16-bit big-endian length, then the body.
-/

/-- Fewer than two bytes hold no length, and are refused as truncated. -/
theorem unframe_eq_error_of_size_lt {bytes : ByteArray} (h : bytes.size < 2) :
    unframe bytes = .error (.truncated 2 bytes.size) := by
  simp [unframe, Nat.not_le.mpr h, throw, throwThe, MonadExceptOf.throw]

/-- Bytes whose leading two declare another length for the rest are refused. -/
theorem unframe_eq_error_of_length_ne {bytes : ByteArray} (h : 2 ≤ bytes.size)
    (hne : ByteOrder.ofBE (readBytes bytes 0 2 h).toList + 2 ≠ bytes.size) :
    unframe bytes =
      .error (.frameLength (ByteOrder.ofBE (readBytes bytes 0 2 h).toList) (bytes.size - 2)) := by
  simp [unframe, h, hne, throw, throwThe, MonadExceptOf.throw]

/-- Reading back a written frame returns the message it was written from. -/
theorem unframe_frame {message bytes : ByteArray} (h : frame message = .ok bytes) :
    unframe bytes = .ok message := by
  unfold frame at h
  split at h
  · rename_i hm
    cases h
    have hlen := ByteOrder.length_toList_toBE 2 message.size
    have hs : 2 ≤ (⟨(ByteOrder.toBE 2 message.size).toArray⟩ ++ message : ByteArray).size := by
      rw [ByteArray.size_append]
      show 2 ≤ (ByteOrder.toBE 2 message.size).toArray.size + message.size
      simp
    have hread : (readBytes (⟨(ByteOrder.toBE 2 message.size).toArray⟩ ++ message) 0 2 hs).toList
        = (ByteOrder.toBE 2 message.size).toList := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [readBytes_eq_ofFn_data, Vector.toList_ofFn, List.getElem_ofFn, Nat.zero_add,
          ByteArray.data_append]
        rw [Array.getElem_append_left (by simp; simp at h1; omega)]
        simp
    have hval : ByteOrder.ofBE ((ByteOrder.toBE 2 message.size).toList) = message.size :=
      ByteOrder.ofBE_toBE_of_lt (by omega)
    have hp : (⟨(ByteOrder.toBE 2 message.size).toArray⟩ : ByteArray).size = 2 := by
      show (ByteOrder.toBE 2 message.size).toArray.size = 2
      simp
    unfold unframe
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    simp only [hread, hval, ByteArray.size_append, hp]
    rw [ite_eq_left (by omega)]
    exact congrArg Except.ok (ByteArray.extract_append_eq_right hp.symm (by rw [hp]))
  · cases h

end EthLib.Networking.Noise
