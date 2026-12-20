module

public import EthLib.Networking.Proofs.Noise.Handshake
public import EthLib.Networking.Proofs.Noise.Identity

/-!
# Proofs: the libp2p Noise handshake completes with keys bound to an identity

The libp2p suite of [noise-libp2p][libp2p] runs XX with an identity payload in messages 2 and 3.

Each payload holds a secp256k1 identity key and its signature over the sender's prefixed static key.

Two honest peers complete it, and each returns the identity of the other.

For one peer alone, after its own three steps succeed, its keys come from the static key it read.

[libp2p]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/noise/README.md#the-libp2p-handshake-payload
-/

@[expose] public section

namespace EthLib.Networking.Noise

open EthLib.Base
open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1 (Fn Point)

/-- A payload that is made has a nonzero secret.

It encodes the key of that secret and a signature over the prefixed static key. -/
private theorem makePayload_eq {k : Fn} {staticKey : Key} {x : Option ByteArray}
    {q : ByteArray} (h : makePayload k staticKey x = .ok q) :
    k ≠ 0 ∧ ∃ signature, Libp2p.sign k (signedStatic staticKey) = .ok signature ∧
      encodePayload
          { publicKey := Libp2p.encodePublicKey (Point.mul k .generator)
            signature
            extensions := x } = .ok q := by
  unfold makePayload Libp2p.publicKey at h
  by_cases hk : k = 0
  · simp [hk, Except.mapError, bind, Except.bind] at h
  · refine ⟨hk, ?_⟩
    cases hs : Libp2p.sign k (signedStatic staticKey) with
    | error e => simp [hk, hs, Except.mapError, bind, Except.bind] at h
    | ok sig => exact ⟨sig, rfl, by simpa [hk, hs, Except.mapError, bind, Except.bind] using h⟩

/-- A payload that a secret makes authenticates to the key of that secret, with its extensions. -/
private theorem authenticatePayload_of_makePayload {k : Fn} {staticKey : Key}
    {x : Option ByteArray} {q : ByteArray} (h : makePayload k staticKey x = .ok q) :
    ∃ signature, authenticatePayload staticKey q =
      .ok { staticKey, identityKey := Point.mul k .generator, signature, extensions := x } := by
  obtain ⟨hk, sig, hs, he⟩ := makePayload_eq h
  refine ⟨sig, ?_⟩
  have hv := Proofs.Libp2p.PeerId.verify_sign hs
  have hd := Proofs.Libp2p.PeerId.decodePublicKey_encodePublicKey
    (Point.isOnCurve_mul k Point.isOnCurve_generator)
    (Secp256k1.Ecdsa.mul_generator_ne_infinity hk)
  simp [authenticatePayload, decodePayload_encodePayload he, hv, hd, bind, Except.bind, pure,
    Except.pure]

/-- Two honest libp2p peers complete XX, and each returns the identity of the other. -/
theorem libp2p_complete
    -- The secrets `si`, `ei` are those of the initiator, and `sr`, `er` those of the responder.
    (si ei sr er : Key)
    -- The identity secret `ki` is that of the initiator, and `kr` that of the responder.
    (ki kr : Fn)
    -- `x₂`, `x₃` are the extensions, and `q₂`, `q₃` the identity payloads of messages 2 and 3.
    (x₂ x₃ : Option ByteArray) (q₂ q₃ : ByteArray)
    -- Making the payload `q₂` of message 2 from `kr`, `x₂` and the responder's static key succeeds.
    (hq₂ : makePayload kr (X25519.publicKey sr) x₂ = .ok q₂)
    -- Making the payload `q₃` of message 3 from `ki`, `x₃` and the initiator's static key succeeds.
    (hq₃ : makePayload ki (X25519.publicKey si) x₃ = .ok q₃)
    -- Payload `q₂`, the ephemeral key, the encrypted static key and two tags fit in 65535 bytes.
    (h₂ : q₂.size + 96 ≤ 65535)
    -- Payload `q₃`, the encrypted static key and two tags fit in 65535 bytes.
    (h₃ : q₃.size + 64 ≤ 65535) :
    -- The peers pass through six states and three messages, and end with remotes and ciphers.
    ∃ (i₁ i₂ i₃ r₁ r₂ r₃ : Libp2pState) (m₁ m₂ m₃ : ByteArray)
      (remoteR remoteI : Remote) (c₁ c₂ : CipherState),
      -- The initiator writes message 1, empty since noise-libp2p puts no identity in it.
      writeLibp2p (initializeLibp2p true si ei) ki none = .ok (i₁, m₁) ∧
      -- The responder reads message 1.
      readLibp2p (initializeLibp2p false sr er) m₁ = .ok r₁ ∧
      -- The responder writes message 2 with its identity and the extensions `x₂`.
      writeLibp2p r₁ kr x₂ = .ok (r₂, m₂) ∧
      -- The initiator reads message 2.
      readLibp2p i₁ m₂ = .ok i₂ ∧
      -- The initiator writes message 3 with its identity and the extensions `x₃`.
      writeLibp2p i₂ ki x₃ = .ok (i₃, m₃) ∧
      -- The responder reads message 3.
      readLibp2p r₂ m₃ = .ok r₃ ∧
      -- The initiator completes with the remote `remoteR`, sending with `c₁`, receiving with `c₂`.
      complete i₃ = .ok (remoteR, c₁, c₂) ∧
      -- The responder completes with the remote `remoteI` and the same ciphers, swapped.
      complete r₃ = .ok (remoteI, c₂, c₁) ∧
      -- The initiator's remote has the static public key of the responder.
      remoteR.staticKey = X25519.publicKey sr ∧
      -- The initiator's remote has the identity key of the responder's secret `kr`.
      remoteR.identityKey = Point.mul kr .generator ∧
      -- The initiator's remote has the extensions `x₂` of the responder.
      remoteR.extensions = x₂ ∧
      -- The responder's remote has the static public key of the initiator.
      remoteI.staticKey = X25519.publicKey si ∧
      -- The responder's remote has the identity key of the initiator's secret `ki`.
      remoteI.identityKey = Point.mul ki .generator ∧
      -- The responder's remote has the extensions `x₃` of the initiator.
      remoteI.extensions = x₃ := by
  obtain ⟨I₁, I₂, I₃, R₁, R₂, R₃, m₁, m₂, m₃, c₁, c₂, hw₁, hr₁, hw₂, hr₂, hw₃, hr₃, -, hsI, hsR,
    htI, htR⟩ := handshake_complete si ei sr er .empty .empty q₂ q₃ (by simp) h₂ h₃
  -- Making a payload fails on the zero secret, so both identity secrets are nonzero.
  obtain ⟨hkr, -⟩ := makePayload_eq hq₂
  obtain ⟨hki, -⟩ := makePayload_eq hq₃
  obtain ⟨g₂, ha₂⟩ := authenticatePayload_of_makePayload hq₂
  obtain ⟨g₃, ha₃⟩ := authenticatePayload_of_makePayload hq₃
  obtain ⟨-, sI₁, -⟩ := writeMessage_ok hw₁
  obtain ⟨-, sR₁, -⟩ := readMessage_ok hr₁
  obtain ⟨-, sR₂, -⟩ := writeMessage_ok hw₂
  obtain ⟨-, sI₂, -⟩ := readMessage_ok hr₂
  obtain ⟨-, sI₃, hsI₂, -⟩ := writeMessage_ok hw₃
  obtain ⟨-, sR₃, -⟩ := readMessage_ok hr₃
  have e₁ : I₁.messageIndex = 1 := by rw [sI₁]; rfl
  have e₂ : I₂.messageIndex = 2 := by rw [sI₂, e₁]
  have f₁ : R₁.messageIndex = 1 := by rw [sR₁]; rfl
  have f₂ : R₂.messageIndex = 2 := by rw [sR₂, f₁]
  have f₃ : R₃.messageIndex = 3 := by rw [sR₃, f₂]
  have kR₁ : R₁.staticKey = sr := (keys_of_readMessage hr₁).1
  have kI₂ : I₂.staticKey = si :=
    (keys_of_readMessage hr₂).1.trans (keys_of_writeMessage hw₁).1
  have hdec : decodePayload .empty = .ok {} := rfl
  let remoteR : Remote := ⟨X25519.publicKey sr, Point.mul kr .generator, g₂, x₂⟩
  let remoteI : Remote := ⟨X25519.publicKey si, Point.mul ki .generator, g₃, x₃⟩
  refine ⟨⟨I₁, none⟩, ⟨I₂, some remoteR⟩, ⟨I₃, some remoteR⟩, ⟨R₁, none⟩, ⟨R₂, none⟩,
    ⟨R₃, some remoteI⟩, m₁, m₂, m₃, remoteR, remoteI, c₁, c₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h0 : (initializeHandshake true si ei ByteArray.empty).messageIndex = 0 := rfl
    simp only [writeLibp2p, initializeLibp2p, hki, h0, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true, bind, Except.bind, pure, Except.pure, hw₁]
  · simp [readLibp2p, initializeLibp2p, hr₁, f₁, hdec, bind, Except.bind, pure, Except.pure]
  · simp [writeLibp2p, hkr, f₁, kR₁, hq₂, hw₂, bind, Except.bind, pure, Except.pure]
  · simp [readLibp2p, hr₂, e₂, ← hsI₂, hsI, requireKey, ha₂, remoteR, bind, Except.bind, pure,
      Except.pure]
  · simp [writeLibp2p, hki, e₂, kI₂, hq₃, hw₃, bind, Except.bind, pure, Except.pure]
  · simp [readLibp2p, hr₃, f₃, hsR, requireKey, ha₃, remoteI, bind, Except.bind, pure,
      Except.pure]
  · simp [complete, htI, hsI, remoteR, bind, Except.bind, pure, Except.pure]
  · simp [complete, htR, hsR, remoteI, bind, Except.bind, pure, Except.pure]

/-- After its write, read and write, the initiator completes with the remote of message 2. -/
theorem libp2p_transport_initiator {si ei : Key} {k₁ k₃ : Fn} {x₁ x₃ : Option ByteArray}
    {i₁ i₂ i₃ : Libp2pState} {m₁ m₂ m₃ : ByteArray}
    -- The initiator, with secrets `si` and `ei`, writes message 1.
    (h₁ : writeLibp2p (initializeLibp2p true si ei) k₁ x₁ = .ok (i₁, m₁))
    -- The initiator then reads message 2, which can be any bytes that the read accepts.
    (h₂ : readLibp2p i₁ m₂ = .ok i₂)
    -- The initiator then writes message 3.
    (h₃ : writeLibp2p i₂ k₃ x₃ = .ok (i₃, m₃)) :
    -- Message 2 has at least 96 bytes.
    ∃ (hm : 96 ≤ m₂.size) (remote : Remote),
      -- `re` is the first 32 bytes of message 2.
      let re := readBytes m₂ 0 32 (by omega)
      -- After message 2, the initiator keeps `remote`.
      i₂.remote = some remote ∧
      -- ChaCha20-Poly1305 decrypts bytes 32 to 80 of message 2 to the static key of the remote.
      ChaCha20Poly1305.decrypt
        -- The key is the cipher key of `ee` of `ei` and `re`, from the protocol name.
        (hkdf2 initializeSymmetric.chainingKey (bytesOfVector (X25519.x25519 ei re))).2
        -- The nonce is 0.
        (cipherNonce 0)
        -- The AAD is the hash of the empty prologue, message 1 and `re`.
        (bytesOfVector ([m₁.extract 0 32, m₁.extract 32 m₁.size, m₂.extract 0 32].foldl mixHash
          (mixHash initializeSymmetric .empty)).hash.bytes)
        -- The ciphertext is bytes 32 to 64, and the tag is bytes 64 to 80.
        (m₂.extract 32 64) (readBytes m₂ 64 16 (by omega)) =
        -- The plaintext is the static key of the remote.
        .ok (bytesOfVector remote.staticKey) ∧
      -- The identity key verifies the signature over `noise-libp2p-static-key:` and the static key.
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      -- The public key encoded from the identity key decodes back to it.
      Libp2p.decodePublicKey remote.publicKey = .ok remote.identityKey ∧
      -- After message 3, completion returns `remote` and two ciphers, each at nonce 0.
      complete i₃ = .ok (remote,
        -- The initiator sends with the first HKDF output of its final chaining key.
        { key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            -- That chaining key mixes `ee` of `ei` and `re` first.
            (bytesOfVector (X25519.x25519 ei re))).1⟩
            -- It then mixes `es` of `ei` and the static key of the remote.
            (bytesOfVector (X25519.x25519 ei remote.staticKey))).1⟩
            -- Last, it mixes `se` of `si` and `re`.
            (bytesOfVector (X25519.x25519 si re))).1⟩ .empty).1
          nonce := 0 },
        -- The initiator receives with the second HKDF output of the same chaining key.
        { key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            (bytesOfVector (X25519.x25519 ei re))).1⟩
            (bytesOfVector (X25519.x25519 ei remote.staticKey))).1⟩
            (bytesOfVector (X25519.x25519 si re))).1⟩ .empty).2
          nonce := 0 }) := by
  have produced : Produced i₃ := .write (.read (.write (.init true si ei) h₁) h₂) h₃
  obtain ⟨_, H1, w1, rfl⟩ := writeLibp2p_ok h₁
  obtain ⟨⟨_, r₂⟩, -⟩ := readLibp2p_ok h₂
  obtain ⟨_, H3, w3, rfl⟩ := writeLibp2p_ok h₃
  obtain ⟨re, rs, ⟨_, rfl⟩, hrs, keys⟩ := transport_writeMessage_readMessage_writeMessage w1 r₂ w3
  obtain ⟨hm, rs', hrs', hd⟩ := remoteStatic_writeMessage_readMessage w1 r₂
  -- Writing message 3 keeps the remote static key that reading message 2 decrypted.
  rw [← (writeMessage_ok w3).2.2.1, hrs] at hrs'
  obtain rfl := Option.some.inj hrs'
  -- Completion after message 3 succeeds and returns the remote whose signature the read verified.
  have hindex : H3.messageIndex = 3 := by
    rw [(writeMessage_ok w3).2.1, (readMessage_ok r₂).2.1, (writeMessage_ok w1).2.1]
    rfl
  cases hc : complete { i₂ with handshake := H3 } with
  | error e =>
    have := produced.complete_isOk hindex
    rw [hc] at this
    cases this
  | ok result =>
    obtain ⟨remote, send, receive⟩ := result
    obtain ⟨split, static, verified, decoded⟩ := produced.complete_authenticates hc
    -- The remote static key that `es` mixes is the remote's static key.
    rw [static] at hrs
    obtain rfl := Option.some.inj hrs
    rw [keys] at split
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj split).symm
    exact ⟨hm, remote, (complete_ok hc).1, hd, verified, decoded, rfl⟩

/-- After its read, write and read, the responder completes with the remote of message 3. -/
theorem libp2p_transport_responder {sr er : Key} {k₂ : Fn} {x₂ : Option ByteArray}
    {r₁ r₂ r₃ : Libp2pState} {m₁ m₂ m₃ : ByteArray}
    -- The responder, with secrets `sr` and `er`, reads message 1, which can be any accepted bytes.
    (h₁ : readLibp2p (initializeLibp2p false sr er) m₁ = .ok r₁)
    -- The responder then writes message 2.
    (h₂ : writeLibp2p r₁ k₂ x₂ = .ok (r₂, m₂))
    -- The responder then reads message 3, which can be any bytes that the read accepts.
    (h₃ : readLibp2p r₂ m₃ = .ok r₃) :
    -- Message 1 has at least 32 bytes, and message 3 at least 64 bytes.
    ∃ (hm₁ : 32 ≤ m₁.size) (hm₃ : 64 ≤ m₃.size) (remote : Remote),
      -- `re` is the first 32 bytes of message 1.
      let re := readBytes m₁ 0 32 hm₁
      -- After message 3, the responder keeps `remote`.
      r₃.remote = some remote ∧
      -- ChaCha20-Poly1305 decrypts the first 48 bytes of message 3 to the static key of the remote.
      ChaCha20Poly1305.decrypt
        -- The key is that of `es`, after `ee` of `er` and `re` from the protocol name.
        (hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey (bytesOfVector (X25519.x25519 er re))).1⟩
          -- `es` pairs the responder's static key `sr` with `re`.
          (bytesOfVector (X25519.x25519 sr re))).2
        -- The nonce is 1, since the payload of message 2 used nonce 0 of this key.
        (cipherNonce 1)
        -- The AAD is the hash of the empty prologue, message 1 and the three parts of message 2.
        (bytesOfVector ([m₁.extract 0 32, m₁.extract 32 m₁.size, m₂.extract 0 32,
            m₂.extract 32 80, m₂.extract 80 m₂.size].foldl mixHash
          (mixHash initializeSymmetric .empty)).hash.bytes)
        -- The ciphertext is bytes 0 to 32, and the tag is bytes 32 to 48.
        (m₃.extract 0 32) (readBytes m₃ 32 16 (by omega)) =
        -- The plaintext is the static key of the remote.
        .ok (bytesOfVector remote.staticKey) ∧
      -- The identity key verifies the signature over `noise-libp2p-static-key:` and the static key.
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      -- The public key encoded from the identity key decodes back to it.
      Libp2p.decodePublicKey remote.publicKey = .ok remote.identityKey ∧
      -- After message 3, completion returns `remote` and two ciphers, each at nonce 0.
      complete r₃ = .ok (remote,
        -- The responder sends with the second HKDF output of its final chaining key.
        { key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            -- That chaining key mixes `ee` of `er` and `re`, then `es` of `sr` and `re`.
            (bytesOfVector (X25519.x25519 er re))).1⟩ (bytesOfVector (X25519.x25519 sr re))).1⟩
            -- Last, it mixes `se` of `er` and the static key of the remote.
            (bytesOfVector (X25519.x25519 er remote.staticKey))).1⟩ .empty).2
          nonce := 0 },
        -- The responder receives with the first HKDF output of the same chaining key.
        { key := some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
            (bytesOfVector (X25519.x25519 er re))).1⟩ (bytesOfVector (X25519.x25519 sr re))).1⟩
            (bytesOfVector (X25519.x25519 er remote.staticKey))).1⟩ .empty).1
          nonce := 0 }) := by
  have produced : Produced r₃ := .read (.write (.read (.init false sr er) h₁) h₂) h₃
  obtain ⟨⟨_, r₁'⟩, -⟩ := readLibp2p_ok h₁
  obtain ⟨_, H2, w2, rfl⟩ := writeLibp2p_ok h₂
  obtain ⟨⟨_, r₃'⟩, -⟩ := readLibp2p_ok h₃
  obtain ⟨re, rs, ⟨_, rfl⟩, hrs, keys⟩ := transport_readMessage_writeMessage_readMessage r₁' w2 r₃'
  obtain ⟨hm₁, hm₃, rs', hrs', hd⟩ := remoteStatic_readMessage_writeMessage_readMessage r₁' w2 r₃'
  rw [hrs] at hrs'
  obtain rfl := Option.some.inj hrs'
  -- Completion after message 3 succeeds and returns the remote whose signature the read verified.
  have hindex : r₃.handshake.messageIndex = 3 := by
    rw [(readMessage_ok r₃').2.1, (writeMessage_ok w2).2.1, (readMessage_ok r₁').2.1]
    rfl
  cases hc : complete r₃ with
  | error e =>
    have := produced.complete_isOk hindex
    rw [hc] at this
    cases this
  | ok result =>
    obtain ⟨remote, send, receive⟩ := result
    obtain ⟨split, static, verified, decoded⟩ := produced.complete_authenticates hc
    -- The remote static key that `se` mixes is the remote's static key.
    rw [static] at hrs
    obtain rfl := Option.some.inj hrs
    rw [keys] at split
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj split).symm
    exact ⟨hm₁, hm₃, remote, (complete_ok hc).1, hd, verified, decoded, rfl⟩

end EthLib.Networking.Noise
