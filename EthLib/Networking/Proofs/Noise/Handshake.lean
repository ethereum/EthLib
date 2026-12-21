module

import EthLib.Base.Except
public import EthLib.Networking.Proofs.Noise
public import EthLib.Cryptography.Proofs.X25519.Agreement

/-!
# Proofs: the Noise XX handshake and its keys

The XX pattern of [Noise revision 34, §7.5][noise] sends three messages.

- `-> e`
- `<- e, ee, s, es`
- `-> s, se`

Each peer's transport keys come from the protocol name and the three X25519 values.

[noise]: https://noiseprotocol.org/noise_rev34.pdf
-/

@[expose] public section

namespace EthLib.Networking.Noise

open EthLib.Base
open EthLib.Cryptography

/-- The AEAD accepts a plaintext of at most `(2 ^ 32 - 1) * 64` bytes, the reach of its counter.

It also accepts associated data below `2 ^ 64` bytes. -/
private theorem encrypt_ok (key : ChaCha20Poly1305.Key) (nonce : ChaCha20Poly1305.Nonce)
    (aad plaintext : ByteArray) (ha : aad.size < 2 ^ 64)
    (hp : plaintext.size ≤ (2 ^ 32 - 1) * 64) :
    ∃ c t, ChaCha20Poly1305.encrypt key nonce aad plaintext = .ok (c, t) := by
  unfold ChaCha20Poly1305.encrypt ChaCha20Poly1305.checkLengths ChaCha20Poly1305.crypt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp [Nat.ceilDiv]; omega)]
  exact ⟨_, _, rfl⟩

/-- Without a key, a payload within 65535 bytes is sent as is and hashed. -/
private theorem encryptAndHash_of_key_none {s : SymmetricState} {p : ByteArray}
    (hk : s.cipher.key = none) (hp : p.size ≤ 65535) :
    encryptAndHash s p = .ok (mixHash s p, p) := by
  unfold encryptAndHash
  rw [encryptWithAd_eq_ok_of_key_eq_none hk (by omega)]
  rfl

/-- Under a key and a nonce below the reserved one, a short plaintext encrypts to 16 more bytes. -/
private theorem encryptAndHash_of_key_some {s : SymmetricState} {p : ByteArray}
    {key : ChaCha20Poly1305.Key} (hk : s.cipher.key = some key)
    (hn : ¬s.cipher.nonce = 2 ^ 64 - 1) (hp : p.size + 16 ≤ 65535) :
    ∃ next c, c.size = p.size + 16 ∧
      next.cipher = { key := some key, nonce := s.cipher.nonce + 1 } ∧
      encryptAndHash s p = .ok (next, c) := by
  obtain ⟨c, t, he⟩ := encrypt_ok key (cipherNonce s.cipher.nonce) (bytesOfVector s.hash.bytes) p
    (by simp) (by omega)
  refine ⟨mixHash { s with cipher := ⟨some key, s.cipher.nonce + 1⟩ } (c ++ bytesOfVector t),
    c ++ bytesOfVector t, ?_, rfl, ?_⟩
  · rw [ByteArray.size_append, size_bytesOfVector, ChaCha20Poly1305.encrypt_size _ _ _ _ _ _ he]
  · unfold encryptAndHash
    rw [encryptWithAd_eq_ok_of_encrypt hk (by omega) hn he]
    rfl

/-- Nonce 0 is not the reserved greatest nonce. -/
private theorem zero_ne_max : ¬(0 : UInt64) = 2 ^ 64 - 1 := by decide +kernel

/-- The nonce after one message is not the reserved greatest nonce. -/
private theorem one_ne_max : ¬(0 + 1 : UInt64) = 2 ^ 64 - 1 := by decide +kernel

/-- A 32-byte key read back from its bytes is that key. -/
private theorem readKey_bytesOfVector (v : Key) : readKey (bytesOfVector v) = .ok v := by
  unfold readKey
  rw [exactBytes_of_size_eq _ (size_bytesOfVector v)]
  rfl

/-- The first 32 bytes of a key followed by other bytes are that key. -/
private theorem readBytes_bytesOfVector_append (v : Key) (q : ByteArray) (h) :
    readBytes (bytesOfVector v ++ q) 0 32 h = v := by
  apply Vector.ext
  intro i hi
  simp only [readBytes_eq_ofFn_data, Vector.getElem_ofFn, ByteArray.data_append]
  rw [Array.getElem_append_left (by simp [bytesOfVector]; omega)]
  simp [bytesOfVector]

/-- The first 32 bytes of a key followed by two other byte arrays are that key. -/
private theorem readBytes_bytesOfVector_append_append (v : Key) (q r : ByteArray) (h) :
    readBytes (bytesOfVector v ++ q ++ r) 0 32 h = v := by
  apply Vector.ext
  intro i hi
  simp only [readBytes_eq_ofFn_data, Vector.getElem_ofFn, ByteArray.data_append]
  rw [Array.getElem_append_left (by simp [bytesOfVector]; omega),
    Array.getElem_append_left (by simp [bytesOfVector]; omega)]
  simp [bytesOfVector]

/-- The middle part of three appended byte arrays is cut out by its bounds. -/
private theorem extract_append_append_mid {a b c : ByteArray} {i j : Nat} (hi : i = a.size)
    (hj : j = a.size + b.size) : (a ++ b ++ c).extract i j = b := by
  have h := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  rw [Nat.add_zero] at h
  rw [hi, hj, ByteArray.append_assoc, h, ByteArray.extract_append_eq_left rfl]

/-- Two honest peers complete XX, and each returns the payload that the other wrote. -/
theorem handshake_complete
    -- The secrets `si`, `ei` are those of the initiator, and `sr`, `er` those of the responder.
    (si ei sr er : Key)
    -- Both peers hash the same prologue, and `p₁`, `p₂`, `p₃` are the payloads of the messages.
    (prologue p₁ p₂ p₃ : ByteArray)
    -- Payload 1 and the ephemeral key fit in a message of at most 65535 bytes.
    (h₁ : p₁.size + 32 ≤ 65535)
    -- Payload 2, the ephemeral key, the encrypted static key and two tags fit in 65535 bytes.
    (h₂ : p₂.size + 96 ≤ 65535)
    -- Payload 3, the encrypted static key and two tags fit in 65535 bytes.
    (h₃ : p₃.size + 64 ≤ 65535) :
    -- The peers pass through six states, exchange three messages and end with two ciphers.
    ∃ (i₁ i₂ i₃ r₁ r₂ r₃ : HandshakeState) (m₁ m₂ m₃ : ByteArray) (c₁ c₂ : CipherState),
      -- The initiator writes message 1 with payload `p₁`.
      writeMessage (initializeHandshake true si ei prologue) p₁ = .ok (i₁, m₁) ∧
      -- The responder reads message 1 and returns `p₁`.
      readMessage (initializeHandshake false sr er prologue) m₁ = .ok (r₁, p₁) ∧
      -- The responder writes message 2 with payload `p₂`.
      writeMessage r₁ p₂ = .ok (r₂, m₂) ∧
      -- The initiator reads message 2 and returns `p₂`.
      readMessage i₁ m₂ = .ok (i₂, p₂) ∧
      -- The initiator writes message 3 with payload `p₃`.
      writeMessage i₂ p₃ = .ok (i₃, m₃) ∧
      -- The responder reads message 3 and returns `p₃`.
      readMessage r₂ m₃ = .ok (r₃, p₃) ∧
      -- Both peers end with the same symmetric state.
      i₃.symmetric = r₃.symmetric ∧
      -- The initiator stores the static public key of the responder.
      i₃.remoteStatic = some (X25519.publicKey sr) ∧
      -- The responder stores the static public key of the initiator.
      r₃.remoteStatic = some (X25519.publicKey si) ∧
      -- The transport of the initiator returns `c₁` to send and `c₂` to receive.
      transport i₃ = .ok (c₁, c₂) ∧
      -- The transport of the responder returns the same ciphers, swapped.
      transport r₃ = .ok (c₂, c₁) := by
  -- Message 1 carries the ephemeral key of the initiator and the payload, unencrypted.
  have he₁ := encryptAndHash_of_key_none
    (s := mixHash (mixHash initializeSymmetric prologue) (bytesOfVector (X25519.publicKey ei)))
    (p := p₁) rfl (by omega)
  have hw₁ : writeMessage (initializeHandshake true si ei prologue) p₁ = .ok
      (⟨true, si, ei, none, none, 1, mixHash (mixHash (mixHash initializeSymmetric prologue)
        (bytesOfVector (X25519.publicKey ei))) p₁⟩, bytesOfVector (X25519.publicKey ei) ++ p₁) := by
    simp only [writeMessage, initializeHandshake, show ¬(p₁.size + 32 > 65535) by omega,
      ite_false, bind, Except.bind, pure, Except.pure, he₁]
  have hr₁ : readMessage (initializeHandshake false sr er prologue)
      (bytesOfVector (X25519.publicKey ei) ++ p₁) = .ok
      (⟨false, sr, er, none, some (X25519.publicKey ei), 1, mixHash (mixHash
        (mixHash initializeSymmetric prologue) (bytesOfVector (X25519.publicKey ei))) p₁⟩, p₁) := by
    have hs : (bytesOfVector (X25519.publicKey ei) ++ p₁).size = 32 + p₁.size := by
      rw [ByteArray.size_append, size_bytesOfVector]
    have hx : (bytesOfVector (X25519.publicKey ei) ++ p₁).extract 32 (32 + p₁.size) = p₁ :=
      ByteArray.extract_append_eq_right (size_bytesOfVector _).symm (by rw [size_bytesOfVector])
    simp only [readMessage, initializeHandshake, hs, show ¬(32 + p₁.size > 65535) by omega,
      show 32 ≤ 32 + p₁.size by omega, ite_false, dite_true, bind, Except.bind, pure, Except.pure,
      readBytes_bytesOfVector_append, hx, decryptAndHash_encryptAndHash he₁]
  generalize mixHash (mixHash (mixHash initializeSymmetric prologue)
    (bytesOfVector (X25519.publicKey ei))) p₁ = S₁ at hw₁ hr₁
  -- Each token `ee`, `es` and `se` mixes one X25519 shared secret into the chaining key.
  --
  -- The two peers compute it from opposite ends.
  --
  -- X25519 key agreement makes the two values equal.
  --
  -- Message 2: both peers mix the same `ee`, then the same `es` after the encrypted static key.
  have hag₁ := X25519.x25519_agree ei er
  have hag₂ := X25519.x25519_agree ei sr
  obtain ⟨B, cs₂, hcs₂, -, hes₂⟩ := encryptAndHash_of_key_some
    (p := bytesOfVector (X25519.publicKey sr))
    (s := mixKey (mixHash S₁ (bytesOfVector (X25519.publicKey er))) (X25519.x25519 er
      (X25519.publicKey ei))) (by rw [mixKey_cipher]) (by rw [mixKey_cipher]; exact zero_ne_max)
    (by rw [size_bytesOfVector]; omega)
  obtain ⟨D, cp₂, hcp₂, hD, hep₂⟩ := encryptAndHash_of_key_some (p := p₂)
    (s := mixKey B (X25519.x25519 sr (X25519.publicKey ei))) (by rw [mixKey_cipher])
    (by rw [mixKey_cipher]; exact zero_ne_max) (by omega)
  have hw₂ : writeMessage ⟨false, sr, er, none, some (X25519.publicKey ei), 1, S₁⟩ p₂ = .ok
      (⟨false, sr, er, none, some (X25519.publicKey ei), 2, D⟩,
        bytesOfVector (X25519.publicKey er) ++ cs₂ ++ cp₂) := by
    simp only [writeMessage, show ¬(p₂.size + 96 > 65535) by omega, ite_false, requireKey,
      bind, Except.bind, pure, Except.pure, hes₂, hep₂]
  have hr₂ : readMessage ⟨true, si, ei, none, none, 1, S₁⟩
      (bytesOfVector (X25519.publicKey er) ++ cs₂ ++ cp₂) = .ok
      (⟨true, si, ei, some (X25519.publicKey sr), some (X25519.publicKey er), 2, D⟩, p₂) := by
    have hs : (bytesOfVector (X25519.publicKey er) ++ cs₂ ++ cp₂).size = p₂.size + 96 := by
      simp only [ByteArray.size_append, size_bytesOfVector]
      rw [size_bytesOfVector] at hcs₂
      omega
    have hx₁ : (bytesOfVector (X25519.publicKey er) ++ cs₂ ++ cp₂).extract 32 80 = cs₂ :=
      extract_append_append_mid (size_bytesOfVector _).symm
        (by rw [size_bytesOfVector, hcs₂, size_bytesOfVector])
    have hx₂ : (bytesOfVector (X25519.publicKey er) ++ cs₂ ++ cp₂).extract 80
        (bytesOfVector (X25519.publicKey er) ++ cs₂ ++ cp₂).size = cp₂ :=
      ByteArray.extract_append_eq_right
        (by rw [ByteArray.size_append, size_bytesOfVector, hcs₂, size_bytesOfVector])
        ByteArray.size_append
    rw [hs] at hx₂
    simp only [readMessage, show ¬(p₂.size + 96 > 65535) by omega, hs,
      show 96 ≤ p₂.size + 96 by omega, ite_false, dite_true, bind, Except.bind, pure,
      Except.pure, readBytes_bytesOfVector_append_append, hag₁, hx₁,
      decryptAndHash_encryptAndHash hes₂, readKey_bytesOfVector, hag₂,
      hx₂, decryptAndHash_encryptAndHash hep₂]
  -- Message 3: both peers mix the same `se` after the encrypted static key of the initiator.
  have hag₃ := X25519.x25519_agree er si
  obtain ⟨E, cs₃, hcs₃, -, hes₃⟩ := encryptAndHash_of_key_some (s := D)
    (p := bytesOfVector (X25519.publicKey si)) (by rw [hD])
    (by rw [hD, mixKey_cipher]; exact one_ne_max) (by rw [size_bytesOfVector]; omega)
  obtain ⟨G, cp₃, hcp₃, -, hep₃⟩ := encryptAndHash_of_key_some (p := p₃)
    (s := mixKey E (X25519.x25519 si (X25519.publicKey er))) (by rw [mixKey_cipher])
    (by rw [mixKey_cipher]; exact zero_ne_max) (by omega)
  have hw₃ : writeMessage ⟨true, si, ei, some (X25519.publicKey sr), some (X25519.publicKey er),
      2, D⟩ p₃ = .ok (⟨true, si, ei, some (X25519.publicKey sr), some (X25519.publicKey er),
        3, G⟩, cs₃ ++ cp₃) := by
    simp only [writeMessage, show ¬(p₃.size + 64 > 65535) by omega, ite_false, requireKey,
      bind, Except.bind, pure, Except.pure, hes₃, hep₃]
  have hr₃ : readMessage ⟨false, sr, er, none, some (X25519.publicKey ei), 2, D⟩
      (cs₃ ++ cp₃) = .ok
      (⟨false, sr, er, some (X25519.publicKey si), some (X25519.publicKey ei), 3, G⟩, p₃) := by
    rw [size_bytesOfVector] at hcs₃
    have hs : (cs₃ ++ cp₃).size = p₃.size + 64 := by
      rw [ByteArray.size_append]
      omega
    have hx₁ : (cs₃ ++ cp₃).extract 0 48 = cs₃ :=
      ByteArray.extract_append_eq_left hcs₃.symm
    have hx₂ : (cs₃ ++ cp₃).extract 48 (p₃.size + 64) = cp₃ :=
      ByteArray.extract_append_eq_right hcs₃.symm (by omega)
    simp only [readMessage, show ¬(p₃.size + 64 > 65535) by omega, hs,
      show 64 ≤ p₃.size + 64 by omega, ite_false, ite_true, bind, Except.bind, pure,
      Except.pure, hx₁, decryptAndHash_encryptAndHash hes₃, readKey_bytesOfVector, hag₃,
      hx₂, decryptAndHash_encryptAndHash hep₃]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, hw₁, hr₁, hw₂, hr₂, hw₃, hr₃, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The chaining key of each message

For each message of XX, the theorems below name the X25519 outputs that the chaining key mixes.

They give the local key of each token, and the field of the state that holds its remote key.

A token that used another local key or remote field would make the theorem of its message false.
-/

/-- Encrypting and hashing keeps the chaining key. -/
private theorem chainingKey_of_encryptAndHash {s next : SymmetricState} {p c : ByteArray}
    (h : encryptAndHash s p = .ok (next, c)) : next.chainingKey = s.chainingKey := by
  unfold encryptAndHash at h
  cases hc : encryptWithAd s.cipher (bytesOfVector s.hash.bytes) p with
  | error e => simp [hc, bind, Except.bind] at h
  | ok r =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl

/-- Decrypting and hashing keeps the chaining key. -/
private theorem chainingKey_of_decryptAndHash {s next : SymmetricState} {c p : ByteArray}
    (h : decryptAndHash s c = .ok (next, p)) : next.chainingKey = s.chainingKey := by
  unfold decryptAndHash at h
  cases hc : decryptWithAd s.cipher (bytesOfVector s.hash.bytes) c with
  | error e => simp [hc, bind, Except.bind] at h
  | ok r =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl

/-- A remote key that the handshake required is present in the state. -/
private theorem eq_some_of_requireKey_eq_ok {key : Option Key} {k : Key}
    (h : requireKey key = .ok k) : key = some k := by
  cases key <;> cases h
  rfl

/-- Writing message 1 keeps the chaining key, since its one token `e` mixes only into the hash. -/
theorem chainingKey_writeMessage_of_messageIndex_eq_zero {s next : HandshakeState}
    {payload message : ByteArray} (h : writeMessage s payload = .ok (next, message))
    (hs : s.messageIndex = 0) : next.symmetric.chainingKey = s.symmetric.chainingKey := by
  -- `hs` fixes the message pattern, so only the role of the sender is left to match.
  simp only [writeMessage, hs] at h
  -- Both the token pass and the payload operation succeeded.
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> cases tokens
  cases result
  exact (chainingKey_of_encryptAndHash payloadOk).trans rfl

/-- Reading message 1 keeps the chaining key, since its one token `e` mixes only into the hash. -/
theorem chainingKey_readMessage_of_messageIndex_eq_zero {s next : HandshakeState}
    {message payload : ByteArray} (h : readMessage s message = .ok (next, payload))
    (hs : s.messageIndex = 0) : next.symmetric.chainingKey = s.symmetric.chainingKey := by
  -- `hs` fixes the message pattern; a message over 65535 bytes is an error.
  simp only [readMessage, hs] at h
  split at h <;> try contradiction
  -- Both the token pass and the payload operation succeeded.
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> cases tokens
  cases result
  exact (chainingKey_of_decryptAndHash payloadOk).trans rfl

/-- Writing message 2 mixes `ee`, then `es`, into the chaining key, Noise §§5.3, 7.5.

The responder computes `ee` from its ephemeral key and `es` from its static key.

Both take the remote ephemeral key, which the state must hold. -/
theorem chainingKey_writeMessage_of_messageIndex_eq_one {s next : HandshakeState}
    {payload message : ByteArray} (h : writeMessage s payload = .ok (next, message))
    (hs : s.messageIndex = 1) :
    ∃ re, s.remoteEphemeral = some re ∧ next.symmetric.chainingKey =
      ⟨(hkdf2 ⟨(hkdf2 s.symmetric.chainingKey (bytesOfVector (X25519.x25519 s.ephemeralKey re))).1⟩
        (bytesOfVector (X25519.x25519 s.staticKey re))).1⟩ := by
  -- `hs` fixes the message pattern, so only the role of the sender is left to match.
  simp only [writeMessage, hs] at h
  -- Both the token pass and the payload operation succeeded.
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  obtain ⟨re, key, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨⟨_, _⟩, staticOk, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  -- The token pass read the remote ephemeral key, so the state holds it.
  refine ⟨re, eq_some_of_requireKey_eq_ok key, ?_⟩
  rw [chainingKey_of_encryptAndHash payloadOk, chainingKey_mixKey,
    chainingKey_of_encryptAndHash staticOk, chainingKey_mixKey]
  rfl

/-- Reading message 2 mixes `ee`, then `es`, into the chaining key, Noise §§5.3, 7.5. -/
theorem chainingKey_readMessage_of_messageIndex_eq_one {s next : HandshakeState}
    {message payload : ByteArray}
    -- Reading `message` from the state `s` succeeds with the state `next` and `payload`.
    (h : readMessage s message = .ok (next, payload))
    -- `s` is at message index 1, so a successful read is the initiator's read of message 2.
    (hs : s.messageIndex = 1) :
    -- The new state stores the remote ephemeral key `re`.
    ∃ re rs, next.remoteEphemeral = some re ∧
      -- The new state stores the remote static key `rs`.
      next.remoteStatic = some rs ∧
      -- The new chaining key mixes two X25519 outputs into the chaining key of `s`.
      next.symmetric.chainingKey =
        -- The first chaining key is that of `s`.
        ⟨(hkdf2 ⟨(hkdf2 s.symmetric.chainingKey
            -- `ee` pairs the ephemeral key of the initiator with `re`.
            (bytesOfVector (X25519.x25519 s.ephemeralKey re))).1⟩
          -- `es` pairs the ephemeral key of the initiator with `rs`.
          (bytesOfVector (X25519.x25519 s.ephemeralKey rs))).1⟩ := by
  -- `hs` fixes the message pattern; a message over 65535 bytes is an error.
  simp only [readMessage, hs] at h
  split at h <;> try contradiction
  -- Both the token pass and the payload operation succeeded.
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  obtain ⟨⟨_, _⟩, staticOk, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨_, _, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [chainingKey_of_decryptAndHash payloadOk, chainingKey_mixKey,
    chainingKey_of_decryptAndHash staticOk, chainingKey_mixKey]
  rfl

/-- Writing message 3 mixes `se` into the chaining key, Noise §§5.3, 7.5.

The initiator computes it from its static key and the remote ephemeral key that the state holds. -/
theorem chainingKey_writeMessage_of_messageIndex_eq_two {s next : HandshakeState}
    {payload message : ByteArray} (h : writeMessage s payload = .ok (next, message))
    (hs : s.messageIndex = 2) :
    ∃ re, s.remoteEphemeral = some re ∧ next.symmetric.chainingKey =
      ⟨(hkdf2 s.symmetric.chainingKey (bytesOfVector (X25519.x25519 s.staticKey re))).1⟩ := by
  -- `hs` fixes the message pattern, so only the role of the sender is left to match.
  simp only [writeMessage, hs] at h
  -- Both the token pass and the payload operation succeeded.
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  obtain ⟨re, key, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨⟨_, _⟩, staticOk, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  -- The token pass read the remote ephemeral key, so the state holds it.
  refine ⟨re, eq_some_of_requireKey_eq_ok key, ?_⟩
  rw [chainingKey_of_encryptAndHash payloadOk, chainingKey_mixKey,
    chainingKey_of_encryptAndHash staticOk]

/-- Reading message 3 mixes `se` into the chaining key, Noise §§5.3, 7.5.

The responder computes it from its ephemeral key and the remote static key, which it then stores.

The stored remote ephemeral key stays as it was. -/
theorem chainingKey_readMessage_of_messageIndex_eq_two {s next : HandshakeState}
    {message payload : ByteArray} (h : readMessage s message = .ok (next, payload))
    (hs : s.messageIndex = 2) :
    next.remoteEphemeral = s.remoteEphemeral ∧ ∃ rs, next.remoteStatic = some rs ∧
      next.symmetric.chainingKey =
        ⟨(hkdf2 s.symmetric.chainingKey (bytesOfVector (X25519.x25519 s.ephemeralKey rs))).1⟩ := by
  -- `hs` fixes the message pattern; a message over 65535 bytes is an error.
  simp only [readMessage, hs] at h
  split at h <;> try contradiction
  -- Both the token pass and the payload operation succeeded.
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  obtain ⟨⟨_, _⟩, staticOk, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨_, _, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  refine ⟨rfl, _, rfl, ?_⟩
  rw [chainingKey_of_decryptAndHash payloadOk, chainingKey_mixKey,
    chainingKey_of_decryptAndHash staticOk]

/-- After message 3, the initiator's chaining key has mixed `ee`, `es` and `se`, in that order. -/
theorem chainingKey_writeMessage_readMessage_writeMessage {si ei : Key}
    {prologue p₁ p₂ p₃ m₁ m₂ m₃ : ByteArray} {i₁ i₂ i₃ : HandshakeState}
    -- The initiator, with secrets `si`, `ei` and any prologue, writes message 1.
    (h₁ : writeMessage (initializeHandshake true si ei prologue) p₁ = .ok (i₁, m₁))
    -- The initiator then reads message 2.
    (h₂ : readMessage i₁ m₂ = .ok (i₂, p₂))
    -- The initiator then writes message 3.
    (h₃ : writeMessage i₂ p₃ = .ok (i₃, m₃)) :
    -- The final state stores the remote ephemeral key `re`.
    ∃ re rs, i₃.remoteEphemeral = some re ∧
      -- The final state stores the remote static key `rs`.
      i₃.remoteStatic = some rs ∧
      -- The final chaining key mixes three X25519 outputs into the first one, in order.
      i₃.symmetric.chainingKey =
        -- The first chaining key is the one that the protocol name sets, Noise §5.2.
        ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
          -- `ee` pairs the ephemeral key of the initiator with the remote ephemeral key.
          (bytesOfVector (X25519.x25519 ei re))).1⟩
          -- `es` pairs the ephemeral key of the initiator with the remote static key.
          (bytesOfVector (X25519.x25519 ei rs))).1⟩
          -- `se` pairs the static key of the initiator with the remote ephemeral key.
          (bytesOfVector (X25519.x25519 si re))).1⟩ := by
  have c₁ := chainingKey_writeMessage_of_messageIndex_eq_zero h₁ rfl
  have k₁ := keys_of_writeMessage h₁
  have s₁ := (writeMessage_ok h₁).2.1
  obtain ⟨re, rs, hre, hrs, c₂⟩ := chainingKey_readMessage_of_messageIndex_eq_one h₂ s₁
  have k₂ := keys_of_readMessage h₂
  have s₂ := (readMessage_ok h₂).2.1
  obtain ⟨re', hre', c₃⟩ := chainingKey_writeMessage_of_messageIndex_eq_two h₃ (by rw [s₂, s₁]; rfl)
  rw [hre] at hre'
  cases hre'
  refine ⟨re, rs, by rw [(keys_of_writeMessage h₃).2.2, hre],
    by rw [(writeMessage_ok h₃).2.2.1, hrs], ?_⟩
  rw [c₃, c₂, c₁, k₂.1, k₁.1, k₁.2.1]
  rfl

/-- After message 3, the responder's chaining key has mixed `ee`, `es` and `se`, in that order. -/
theorem chainingKey_readMessage_writeMessage_readMessage {sr er : Key}
    {prologue p₁ p₂ p₃ m₁ m₂ m₃ : ByteArray} {r₁ r₂ r₃ : HandshakeState}
    -- The responder, with secrets `sr`, `er` and any prologue, reads message 1.
    (h₁ : readMessage (initializeHandshake false sr er prologue) m₁ = .ok (r₁, p₁))
    -- The responder then writes message 2.
    (h₂ : writeMessage r₁ p₂ = .ok (r₂, m₂))
    -- The responder then reads message 3.
    (h₃ : readMessage r₂ m₃ = .ok (r₃, p₃)) :
    -- The final state stores the remote ephemeral key `re`.
    ∃ re rs, r₃.remoteEphemeral = some re ∧
      -- The final state stores the remote static key `rs`.
      r₃.remoteStatic = some rs ∧
      -- The final chaining key mixes three X25519 outputs into the first one, in order.
      r₃.symmetric.chainingKey =
        -- The first chaining key is the one that the protocol name sets, Noise §5.2.
        ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
          -- `ee` pairs the ephemeral key of the responder with the remote ephemeral key.
          (bytesOfVector (X25519.x25519 er re))).1⟩
          -- `es` pairs the static key of the responder with the remote ephemeral key.
          (bytesOfVector (X25519.x25519 sr re))).1⟩
          -- `se` pairs the ephemeral key of the responder with the remote static key.
          (bytesOfVector (X25519.x25519 er rs))).1⟩ := by
  have c₁ := chainingKey_readMessage_of_messageIndex_eq_zero h₁ rfl
  have k₁ := keys_of_readMessage h₁
  have s₁ := (readMessage_ok h₁).2.1
  obtain ⟨re, hre, c₂⟩ := chainingKey_writeMessage_of_messageIndex_eq_one h₂ s₁
  have k₂ := keys_of_writeMessage h₂
  have s₂ := (writeMessage_ok h₂).2.1
  obtain ⟨he₃, rs, hrs, c₃⟩ :=
    chainingKey_readMessage_of_messageIndex_eq_two h₃ (by rw [s₂, s₁]; rfl)
  refine ⟨re, rs, by rw [he₃, k₂.2.2, hre], hrs, ?_⟩
  rw [c₃, c₂, c₁, k₂.2.1, k₁.1, k₁.2]
  rfl

/-- After message 3, the initiator's transport returns the HKDF outputs of its chaining key. -/
theorem transport_writeMessage_readMessage_writeMessage {si ei : Key}
    {prologue p₁ p₂ p₃ m₁ m₂ m₃ : ByteArray} {i₁ i₂ i₃ : HandshakeState}
    -- The initiator, with secrets `si`, `ei` and any prologue, writes message 1.
    (h₁ : writeMessage (initializeHandshake true si ei prologue) p₁ = .ok (i₁, m₁))
    -- The initiator then reads message 2.
    (h₂ : readMessage i₁ m₂ = .ok (i₂, p₂))
    -- The initiator then writes message 3.
    (h₃ : writeMessage i₂ p₃ = .ok (i₃, m₃)) :
    -- Message 2 has at least 32 bytes, and `re` is its first 32 bytes.
    ∃ re rs, (∃ hm : 32 ≤ m₂.size, re = readBytes m₂ 0 32 hm) ∧
      -- `rs` is the remote static key that the state stores, not tied here to message 2.
      i₃.remoteStatic = some rs ∧
      -- The transport succeeds with two ciphers, each at nonce 0.
      transport i₃ = .ok
        -- The initiator sends with the first HKDF output of its final chaining key, Noise §5.
        ({ key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            -- That chaining key mixes `ee` of `ei` and `re`, then `es` of `ei` and `rs`.
            (bytesOfVector (X25519.x25519 ei re))).1⟩ (bytesOfVector (X25519.x25519 ei rs))).1⟩
            -- Last, it mixes `se` of `si` and `re`.
            (bytesOfVector (X25519.x25519 si re))).1⟩ .empty).1
           nonce := 0 },
        -- The initiator receives with the second HKDF output of the same chaining key.
        { key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            (bytesOfVector (X25519.x25519 ei re))).1⟩ (bytesOfVector (X25519.x25519 ei rs))).1⟩
            (bytesOfVector (X25519.x25519 si re))).1⟩ .empty).2
          nonce := 0 }) := by
  obtain ⟨re, rs, hre, hrs, ck⟩ := chainingKey_writeMessage_readMessage_writeMessage h₁ h₂ h₃
  -- The stored remote ephemeral key is the one that message 2 carried.
  obtain ⟨hm, read⟩ := remoteEphemeral_readMessage h₂ (.inr (writeMessage_ok h₁).2.1)
  rw [(keys_of_writeMessage h₃).2.2, read] at hre
  obtain rfl := Option.some.inj hre
  have initiator : i₃.initiator = true := by
    rw [(writeMessage_ok h₃).1, (readMessage_ok h₂).1, (writeMessage_ok h₁).1, initializeHandshake]
  have hindex : i₃.messageIndex = 3 := by
    rw [(writeMessage_ok h₃).2.1, (readMessage_ok h₂).2.1, (writeMessage_ok h₁).2.1,
      initializeHandshake]
  refine ⟨_, rs, ⟨hm, rfl⟩, hrs, transport_eq_ok_iff.mpr ⟨hindex, ?_⟩⟩
  rw [initiator, ck]
  rfl

/-- After message 3, the responder's transport returns the HKDF outputs of its chaining key. -/
theorem transport_readMessage_writeMessage_readMessage {sr er : Key}
    {prologue p₁ p₂ p₃ m₁ m₂ m₃ : ByteArray} {r₁ r₂ r₃ : HandshakeState}
    -- The responder, with secrets `sr`, `er` and any prologue, reads message 1.
    (h₁ : readMessage (initializeHandshake false sr er prologue) m₁ = .ok (r₁, p₁))
    -- The responder then writes message 2.
    (h₂ : writeMessage r₁ p₂ = .ok (r₂, m₂))
    -- The responder then reads message 3.
    (h₃ : readMessage r₂ m₃ = .ok (r₃, p₃)) :
    -- Message 1 has at least 32 bytes, and `re` is its first 32 bytes.
    ∃ re rs, (∃ hm : 32 ≤ m₁.size, re = readBytes m₁ 0 32 hm) ∧
      -- `rs` is the remote static key that the state stores, not tied here to message 3.
      r₃.remoteStatic = some rs ∧
      -- The transport succeeds with two ciphers, each at nonce 0.
      transport r₃ = .ok
        -- The responder sends with the second HKDF output of its final chaining key, Noise §5.
        ({ key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            -- That chaining key mixes `ee` of `er` and `re`, then `es` of `sr` and `re`.
            (bytesOfVector (X25519.x25519 er re))).1⟩ (bytesOfVector (X25519.x25519 sr re))).1⟩
            -- Last, it mixes `se` of `er` and `rs`.
            (bytesOfVector (X25519.x25519 er rs))).1⟩ .empty).2
           nonce := 0 },
        -- The responder receives with the first HKDF output of the same chaining key.
        { key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            (bytesOfVector (X25519.x25519 er re))).1⟩ (bytesOfVector (X25519.x25519 sr re))).1⟩
            (bytesOfVector (X25519.x25519 er rs))).1⟩ .empty).1
          nonce := 0 }) := by
  obtain ⟨re, rs, hre, hrs, ck⟩ := chainingKey_readMessage_writeMessage_readMessage h₁ h₂ h₃
  -- The stored remote ephemeral key is the one that message 1 carried.
  obtain ⟨hm, read⟩ := remoteEphemeral_readMessage h₁ (.inl rfl)
  have s₂ : r₂.messageIndex = 2 := by
    rw [(writeMessage_ok h₂).2.1, (readMessage_ok h₁).2.1, initializeHandshake]
  rw [(chainingKey_readMessage_of_messageIndex_eq_two h₃ s₂).1, (keys_of_writeMessage h₂).2.2, read]
    at hre
  obtain rfl := Option.some.inj hre
  have responder : r₃.initiator = false := by
    rw [(readMessage_ok h₃).1, (writeMessage_ok h₂).1, (readMessage_ok h₁).1, initializeHandshake]
  refine ⟨_, rs, ⟨hm, rfl⟩, hrs,
    transport_eq_ok_iff.mpr ⟨by rw [(readMessage_ok h₃).2.1, s₂], ?_⟩⟩
  rw [responder, ck]
  rfl

/-! ## The remote static key and its ciphertext

The token `s` of Noise revision 34, §5.3 carries a static key as a ChaCha20-Poly1305 ciphertext.

Its AAD is the handshake hash, which mixes each earlier piece of the transcript, by §5.2.
-/

/-- A 32-byte head and its tail are cut back out of the bytes they make. -/
private theorem extract_append_head {a b : ByteArray} (ha : a.size = 32) :
    (a ++ b).extract 0 32 = a ∧ (a ++ b).extract 32 (a ++ b).size = b :=
  ⟨ByteArray.extract_append_eq_left ha.symm,
    ByteArray.extract_append_eq_right ha.symm (by rw [ByteArray.size_append])⟩

/-- A 32-byte head, a 48-byte middle and a tail are cut back out of the bytes they make. -/
private theorem extract_append_head_mid {a b c : ByteArray} (ha : a.size = 32) (hb : b.size = 48) :
    (a ++ b ++ c).extract 0 32 = a ∧ (a ++ b ++ c).extract 32 80 = b ∧
      (a ++ b ++ c).extract 80 (a ++ b ++ c).size = c := by
  refine ⟨?_, extract_append_append_mid ha.symm (by omega), ?_⟩
  · rw [ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_left ha.symm
  · exact ByteArray.extract_append_eq_right (by rw [ByteArray.size_append]; omega)
      (by rw [ByteArray.size_append])

/-- Reading message 2 stores as `rs` the decryption of its bytes 32 to 80, Noise §§5.3, 7.5. -/
theorem remoteStatic_readMessage_of_messageIndex_eq_one {s next : HandshakeState}
    {message payload : ByteArray}
    -- Reading `message` from the state `s` succeeds with the state `next` and `payload`.
    (h : readMessage s message = .ok (next, payload))
    -- `s` is at message index 1, so a successful read is the initiator's read of message 2.
    (hs : s.messageIndex = 1) :
    -- The message has at least 96 bytes.
    ∃ (hm : 96 ≤ message.size) (rs : Key),
      -- The new state stores the remote static key `rs`.
      next.remoteStatic = some rs ∧
      -- ChaCha20-Poly1305 decrypts bytes 32 to 80 of the message to `rs`.
      ChaCha20Poly1305.decrypt
        -- The key is the cipher key of the `MixKey` of `ee`, from the chaining key of `s`.
        (hkdf2 s.symmetric.chainingKey
          (bytesOfVector (X25519.x25519 s.ephemeralKey (readBytes message 0 32 (by omega))))).2
        -- The nonce is 0.
        (cipherNonce 0)
        -- The AAD is the hash after the remote ephemeral key, the first 32 bytes, is mixed in.
        (bytesOfVector (mixHash s.symmetric (message.extract 0 32)).hash.bytes)
        -- The ciphertext is bytes 32 to 64, and the tag is bytes 64 to 80.
        (message.extract 32 64) (readBytes message 64 16 (by omega)) =
        -- The plaintext is the bytes of `rs`.
        .ok (bytesOfVector rs) := by
  -- `hs` fixes the message pattern; a message over 65535 bytes is an error.
  simp only [readMessage, hs] at h
  split at h <;> try contradiction
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, -, result⟩ := bind_ok_iff.mp rest
  -- The other role throws, and so does a failed length check.
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  rename_i hm
  obtain ⟨⟨_, staticBytes⟩, staticOk, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨rs, keyOk, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  refine ⟨hm, rs, rfl, ?_⟩
  -- The token `ee` installed its key at nonce 0, so the token `s` decrypts under it.
  obtain ⟨_, hd, -⟩ := decrypt_of_decryptAndHash_eq_ok (key := (hkdf2 _ _).2) rfl staticOk
  rw [bytesOfVector_of_exactBytes_eq_ok keyOk, ← hd]
  have hsize : (message.extract 32 80).size = 48 := by simp; omega
  simp only [hsize, ByteArray.extract_extract,
    readBytes_extract message 32 80 32 16 (by omega) (by omega), bytesOfVector_readBytes]
  rfl

/-- Writing message 1 mixes its key bytes, then its payload bytes, into the hash, Noise §§5.2, 5.3.

It assumes that the state holds no cipher key, as at the start of a handshake.

It leaves the rest of the symmetric state as it was. -/
theorem symmetric_writeMessage_of_messageIndex_eq_zero {s next : HandshakeState}
    {payload message : ByteArray} (h : writeMessage s payload = .ok (next, message))
    (hs : s.messageIndex = 0) (hk : s.symmetric.cipher.key = none) :
    next.symmetric =
      mixHash (mixHash s.symmetric (message.extract 0 32)) (message.extract 32 message.size) := by
  simp only [writeMessage, hs] at h
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  cases tokens
  cases result
  -- Message 1 has no key, so the payload goes as it is.
  obtain ⟨rfl, rfl⟩ :=
    mixHash_of_encryptAndHash_eq_ok_of_key_eq_none (s := mixHash s.symmetric _) hk payloadOk
  obtain ⟨h1, h2⟩ := extract_append_head (b := _) (size_bytesOfVector
    (X25519.publicKey s.ephemeralKey))
  dsimp only
  rw [h1, h2]

/-- Reading message 1 mixes its key bytes, then its payload bytes, into the hash, Noise §§5.2, 5.3.

It assumes that the state holds no cipher key, as at the start of a handshake.

It leaves the rest of the symmetric state as it was. -/
theorem symmetric_readMessage_of_messageIndex_eq_zero {s next : HandshakeState}
    {message payload : ByteArray} (h : readMessage s message = .ok (next, payload))
    (hs : s.messageIndex = 0) (hk : s.symmetric.cipher.key = none) :
    next.symmetric =
      mixHash (mixHash s.symmetric (message.extract 0 32)) (message.extract 32 message.size) := by
  simp only [readMessage, hs] at h
  split at h <;> try contradiction
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  cases tokens
  cases result
  -- Message 1 has no key, so the payload is read as it is.
  obtain ⟨rfl, -⟩ :=
    mixHash_of_decryptAndHash_eq_ok_of_key_eq_none (s := mixHash s.symmetric _) hk payloadOk
  dsimp only
  rw [bytesOfVector_readBytes]

/-- Writing message 2 mixes its three parts into the hash, and leaves the key of `es` at nonce 1. -/
theorem cipher_hash_writeMessage_of_messageIndex_eq_one {s next : HandshakeState}
    {payload message : ByteArray}
    -- Writing `payload` from the state `s` succeeds with the state `next` and `message`.
    (h : writeMessage s payload = .ok (next, message))
    -- `s` is at message index 1, so a successful write is the responder's write of message 2.
    (hs : s.messageIndex = 1) :
    -- The state `s` holds the remote ephemeral key `re`.
    ∃ re : Key, s.remoteEphemeral = some re ∧
      -- The new cipher holds the key of `es` at nonce 1, after it encrypted the payload at 0.
      next.symmetric.cipher =
        -- The key of `es` is the second HKDF output of the chaining key after `ee`.
        { key := some (hkdf2 ⟨(hkdf2 s.symmetric.chainingKey
            (bytesOfVector (X25519.x25519 s.ephemeralKey re))).1⟩
            (bytesOfVector (X25519.x25519 s.staticKey re))).2
          nonce := 1 } ∧
      -- The new hash mixes the three parts of the message into the hash of `s`, Noise §§5.2, 5.3.
      next.symmetric.hash =
        -- The parts are the key, the encrypted static key and the encrypted payload.
        (mixHash (mixHash (mixHash s.symmetric (message.extract 0 32)) (message.extract 32 80))
          (message.extract 80 message.size)).hash := by
  simp only [writeMessage, hs] at h
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, payloadOk, result⟩ := bind_ok_iff.mp rest
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  obtain ⟨re, key, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨⟨_, static⟩, staticOk, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  -- The static key is encrypted under the key of `ee` at nonce 0, and the payload under `es`.
  obtain ⟨rfl, hstatic⟩ :=
    mixHash_of_encryptAndHash_eq_ok_of_key_eq_some (key := (hkdf2 _ _).2) rfl staticOk
  obtain ⟨rfl, -⟩ :=
    mixHash_of_encryptAndHash_eq_ok_of_key_eq_some (key := (hkdf2 _ _).2) rfl payloadOk
  rw [size_bytesOfVector] at hstatic
  have he := size_bytesOfVector (X25519.publicKey s.ephemeralKey)
  obtain ⟨h1, h2, h3⟩ := extract_append_head_mid (c := _) he hstatic
  refine ⟨re, eq_some_of_requireKey_eq_ok key, rfl, ?_⟩
  dsimp only
  rw [h1, h2, h3]
  rfl

/-- Reading message 3 stores as `rs` the decryption of its first 48 bytes, Noise §§5.3, 7.5. -/
theorem remoteStatic_readMessage_of_messageIndex_eq_two {s next : HandshakeState}
    {message payload : ByteArray}
    -- Reading `message` from the state `s` succeeds with the state `next` and `payload`.
    (h : readMessage s message = .ok (next, payload))
    -- `s` is at message index 2, so a successful read is the responder's read of message 3.
    (hs : s.messageIndex = 2) :
    -- The message has at least 64 bytes.
    ∃ (hm : 64 ≤ message.size) (key : ChaCha20Poly1305.Key) (rs : Key),
      -- The state `s` has a cipher key, as the 48 bytes of the token do not read as a key in clear.
      s.symmetric.cipher.key = some key ∧
      -- The new state stores the remote static key `rs`.
      next.remoteStatic = some rs ∧
      -- Under the key and the nonce of `s`, ChaCha20-Poly1305 decrypts the first 48 bytes to `rs`.
      ChaCha20Poly1305.decrypt key (cipherNonce s.symmetric.cipher.nonce)
        -- The AAD is the handshake hash of `s`.
        (bytesOfVector s.symmetric.hash.bytes)
        -- The ciphertext is bytes 0 to 32.
        (message.extract 0 32)
        -- The tag is bytes 32 to 48, and the plaintext is the bytes of `rs`.
        (readBytes message 32 16 (by omega)) = .ok (bytesOfVector rs) := by
  simp only [readMessage, hs] at h
  split at h <;> try contradiction
  obtain ⟨⟨_, _⟩, tokens, rest⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, -, result⟩ := bind_ok_iff.mp rest
  split at tokens <;> try contradiction
  split at tokens <;> try contradiction
  rename_i hm
  obtain ⟨⟨_, staticBytes⟩, staticOk, rest⟩ := bind_ok_iff.mp tokens
  obtain ⟨rs, keyOk, tokenResult⟩ := bind_ok_iff.mp rest
  cases tokenResult
  cases result
  have hsize : (message.extract 0 48).size = 48 := by simp; omega
  cases hk : s.symmetric.cipher.key with
  | none =>
    -- Unencrypted, the static key keeps its 48 bytes, which do not read as a key.
    obtain ⟨-, rfl⟩ := mixHash_of_decryptAndHash_eq_ok_of_key_eq_none hk staticOk
    have := congrArg ByteArray.size (bytesOfVector_of_exactBytes_eq_ok keyOk).symm
    rw [hsize, size_bytesOfVector] at this
    cases this
  | some key =>
    obtain ⟨_, hd, -⟩ := decrypt_of_decryptAndHash_eq_ok hk staticOk
    refine ⟨hm, key, rs, rfl, rfl, ?_⟩
    rw [bytesOfVector_of_exactBytes_eq_ok keyOk, ← hd]
    simp only [hsize, ByteArray.extract_extract,
      readBytes_extract message 0 48 32 16 (by omega) (by omega)]
    rfl

/-- After message 2, the initiator's `rs` is the decryption of bytes 32 to 80 of message 2. -/
theorem remoteStatic_writeMessage_readMessage {si ei : Key}
    {prologue p₁ p₂ m₁ m₂ : ByteArray} {i₁ i₂ : HandshakeState}
    -- The initiator, with secrets `si`, `ei` and any prologue, writes message 1.
    (h₁ : writeMessage (initializeHandshake true si ei prologue) p₁ = .ok (i₁, m₁))
    -- The initiator then reads message 2.
    (h₂ : readMessage i₁ m₂ = .ok (i₂, p₂)) :
    -- Message 2 has at least 96 bytes.
    ∃ (hm : 96 ≤ m₂.size) (rs : Key),
      -- The initiator stores the remote static key `rs`.
      i₂.remoteStatic = some rs ∧
      -- ChaCha20-Poly1305 decrypts bytes 32 to 80 of message 2 to `rs`, Noise §§5.2, 5.3.
      ChaCha20Poly1305.decrypt
        -- The key is the cipher key of `ee`, from the chaining key of the protocol name.
        (hkdf2 initializeSymmetric.chainingKey
          -- `ee` pairs the initiator's ephemeral key with the first 32 bytes of message 2.
          (bytesOfVector (X25519.x25519 ei (readBytes m₂ 0 32 (by omega))))).2
        -- The nonce is 0.
        (cipherNonce 0)
        -- The AAD is the hash of the prologue, message 1 and the first 32 bytes of message 2.
        (bytesOfVector ([m₁.extract 0 32, m₁.extract 32 m₁.size, m₂.extract 0 32].foldl mixHash
          (mixHash initializeSymmetric prologue)).hash.bytes)
        -- The ciphertext is bytes 32 to 64, the tag bytes 64 to 80, and the plaintext `rs`.
        (m₂.extract 32 64) (readBytes m₂ 64 16 (by omega)) = .ok (bytesOfVector rs) := by
  have sym₁ := symmetric_writeMessage_of_messageIndex_eq_zero h₁ rfl rfl
  have e₁ : i₁.ephemeralKey = ei := (keys_of_writeMessage h₁).2.1
  obtain ⟨hm, rs, hrs, hd⟩ :=
    remoteStatic_readMessage_of_messageIndex_eq_one h₂ (writeMessage_ok h₁).2.1
  refine ⟨hm, rs, hrs, ?_⟩
  rw [sym₁, e₁] at hd
  exact hd

/-- After message 3, the responder's `rs` is the decryption of the first 48 bytes of message 3. -/
theorem remoteStatic_readMessage_writeMessage_readMessage {sr er : Key}
    {prologue p₁ p₂ p₃ m₁ m₂ m₃ : ByteArray} {r₁ r₂ r₃ : HandshakeState}
    -- The responder, with secrets `sr`, `er` and any prologue, reads message 1.
    (h₁ : readMessage (initializeHandshake false sr er prologue) m₁ = .ok (r₁, p₁))
    -- The responder then writes message 2.
    (h₂ : writeMessage r₁ p₂ = .ok (r₂, m₂))
    -- The responder then reads message 3.
    (h₃ : readMessage r₂ m₃ = .ok (r₃, p₃)) :
    -- Message 1 has at least 32 bytes, and message 3 at least 64 bytes.
    ∃ (hm₁ : 32 ≤ m₁.size) (hm₃ : 64 ≤ m₃.size) (rs : Key),
      -- The responder stores the remote static key `rs`.
      r₃.remoteStatic = some rs ∧
      -- ChaCha20-Poly1305 decrypts the first 48 bytes of message 3 to `rs`, Noise §§5.2, 5.3.
      ChaCha20Poly1305.decrypt
        -- The key is that of `es`, after `ee` of `er` and `re`, the first 32 bytes of message 1.
        (hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            (bytesOfVector (X25519.x25519 er (readBytes m₁ 0 32 hm₁)))).1⟩
          -- `es` pairs the responder's static key `sr` with the same `re`.
          (bytesOfVector (X25519.x25519 sr (readBytes m₁ 0 32 hm₁)))).2
        -- The nonce is 1, since the payload of message 2 used nonce 0 of this key.
        (cipherNonce 1)
        -- The AAD is the hash of the prologue, message 1 and the three parts of message 2.
        (bytesOfVector ([m₁.extract 0 32, m₁.extract 32 m₁.size, m₂.extract 0 32,
            m₂.extract 32 80, m₂.extract 80 m₂.size].foldl mixHash
          (mixHash initializeSymmetric prologue)).hash.bytes)
        -- The ciphertext is bytes 0 to 32, the tag bytes 32 to 48, and the plaintext `rs`.
        (m₃.extract 0 32) (readBytes m₃ 32 16 (by omega)) = .ok (bytesOfVector rs) := by
  have sym₁ := symmetric_readMessage_of_messageIndex_eq_zero h₁ rfl rfl
  -- `ee` and `es` take the remote ephemeral key that message 1 carried.
  obtain ⟨hm₁, re₁⟩ := remoteEphemeral_readMessage h₁ (.inl rfl)
  have s₁ : r₁.messageIndex = 1 := (readMessage_ok h₁).2.1
  have k₁ := keys_of_readMessage h₁
  obtain ⟨re, hre, cipher₂, hash₂⟩ := cipher_hash_writeMessage_of_messageIndex_eq_one h₂ s₁
  rw [re₁] at hre
  obtain rfl := Option.some.inj hre
  -- Nonce 0 of the key of `es` encrypted the payload of message 2, so message 3 reads at 1.
  obtain ⟨hm₃, key, rs, hk, hrs, hd⟩ :=
    remoteStatic_readMessage_of_messageIndex_eq_two h₃ (by rw [(writeMessage_ok h₂).2.1, s₁])
  refine ⟨hm₁, hm₃, rs, hrs, ?_⟩
  rw [cipher₂] at hk
  cases hk
  rw [cipher₂, hash₂, sym₁, k₁.1, k₁.2] at hd
  exact hd

end EthLib.Networking.Noise
