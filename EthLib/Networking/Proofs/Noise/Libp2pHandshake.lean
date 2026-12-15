module

public import EthLib.Networking.Proofs.Noise.Handshake
public import EthLib.Networking.Proofs.Noise.Identity

/-!
# Proofs: the libp2p Noise handshake completes with keys bound to an identity

The libp2p suite of [noise-libp2p][libp2p] runs XX with an identity payload in messages 2 and 3.

Each payload holds a secp256k1 identity key and its signature over the sender's prefixed static key.

Two honest peers complete it, and each returns the identity of the other.

For one peer alone, after its own three steps succeed, its keys come from the static key it read.

[libp2p]: https://github.com/libp2p/specs/blob/dbb98ec63ed3e371e56151dfea694319ab65ed87/noise/README.md#the-libp2p-handshake-payload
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
      encodePayload ⟨Libp2p.encodePublicKey (Point.mul k .generator), signature, x⟩ = .ok q := by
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
      .ok ⟨staticKey, Point.mul k .generator, signature, x⟩ := by
  obtain ⟨hk, sig, hs, he⟩ := makePayload_eq h
  refine ⟨sig, ?_⟩
  have hv := Proofs.Libp2p.PeerId.verify_sign hs
  have hd := Proofs.Libp2p.PeerId.decodePublicKey_encodePublicKey
    (Point.isOnCurve_mul k Point.isOnCurve_generator)
    (Secp256k1.Ecdsa.mul_generator_ne_infinity hk)
  simp [authenticatePayload, decodePayload_encodePayload he, hv, hd, bind, Except.bind, pure,
    Except.pure]

/-- Two honest libp2p peers complete XX, and each returns the identity of the other.

The initiator's remote has the responder's static key, identity key and extensions.

The responder's remote has the initiator's, and the two pairs of ciphers are swapped. -/
theorem libp2p_complete (si ei sr er : Key) (ki kr : Fn)
    (x₂ x₃ : Option ByteArray) (q₂ q₃ : ByteArray)
    -- Making each identity payload must succeed.
    (hq₂ : makePayload kr (X25519.publicKey sr) x₂ = .ok q₂)
    (hq₃ : makePayload ki (X25519.publicKey si) x₃ = .ok q₃)
    -- Each payload must fit in a message of at most 65535 bytes.
    --
    -- The keys and tags of its message count toward that bound.
    (h₂ : q₂.size + 96 ≤ 65535) (h₃ : q₃.size + 64 ≤ 65535) :
    ∃ (i₁ i₂ i₃ r₁ r₂ r₃ : Libp2pState) (m₁ m₂ m₃ : ByteArray)
      (remoteR remoteI : Remote) (c₁ c₂ : CipherState),
      -- The secrets `si`, `ei` and the identity secret `ki` are those of the initiator.
      --
      -- The secrets `sr`, `er` and the identity secret `kr` are those of the responder.
      --
      -- Message 1 carries an empty payload, since noise-libp2p puts no identity in it.
      writeLibp2p (initializeLibp2p true si ei) ki none = .ok (i₁, m₁) ∧
      readLibp2p (initializeLibp2p false sr er) m₁ = .ok r₁ ∧
      writeLibp2p r₁ kr x₂ = .ok (r₂, m₂) ∧
      readLibp2p i₁ m₂ = .ok i₂ ∧
      writeLibp2p i₂ ki x₃ = .ok (i₃, m₃) ∧
      readLibp2p r₂ m₃ = .ok r₃ ∧
      complete i₃ = .ok (remoteR, c₁, c₂) ∧
      complete r₃ = .ok (remoteI, c₂, c₁) ∧
      remoteR.staticKey = X25519.publicKey sr ∧
      remoteR.key = Point.mul kr .generator ∧
      remoteR.extensions = x₂ ∧
      remoteI.staticKey = X25519.publicKey si ∧
      remoteI.key = Point.mul ki .generator ∧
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
  have e₁ : I₁.step = 1 := by rw [sI₁]; rfl
  have e₂ : I₂.step = 2 := by rw [sI₂, e₁]
  have f₁ : R₁.step = 1 := by rw [sR₁]; rfl
  have f₂ : R₂.step = 2 := by rw [sR₂, f₁]
  have f₃ : R₃.step = 3 := by rw [sR₃, f₂]
  have kR₁ : R₁.staticKey = sr := (keys_of_readMessage hr₁).1
  have kI₂ : I₂.staticKey = si :=
    (keys_of_readMessage hr₂).1.trans (keys_of_writeMessage hw₁).1
  have hdec : decodePayload .empty = .ok {} := rfl
  let remoteR : Remote := ⟨X25519.publicKey sr, Point.mul kr .generator, g₂, x₂⟩
  let remoteI : Remote := ⟨X25519.publicKey si, Point.mul ki .generator, g₃, x₃⟩
  refine ⟨⟨I₁, none⟩, ⟨I₂, some remoteR⟩, ⟨I₃, some remoteR⟩, ⟨R₁, none⟩, ⟨R₂, none⟩,
    ⟨R₃, some remoteI⟩, m₁, m₂, m₃, remoteR, remoteI, c₁, c₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h0 : (initializeHandshake true si ei ByteArray.empty).step = 0 := rfl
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

/-- After its write, read and write succeed, the initiator completes with the remote of message 2.

The remote's static key is the decryption of bytes 32 to 80 of message 2.

The public key encoded from the returned identity key decodes back to it.

The returned signature verifies under it over `noise-libp2p-static-key:` and that static key.

It takes no premise on the responder: message 2 is any bytes that the read accepts. -/
theorem libp2p_transport_initiator {si ei : Key} {k₁ k₃ : Fn} {x₁ x₃ : Option ByteArray}
    {i₁ i₂ i₃ : Libp2pState} {m₁ m₂ m₃ : ByteArray}
    (h₁ : writeLibp2p (initializeLibp2p true si ei) k₁ x₁ = .ok (i₁, m₁))
    (h₂ : readLibp2p i₁ m₂ = .ok i₂) (h₃ : writeLibp2p i₂ k₃ x₃ = .ok (i₃, m₃)) :
    ∃ (hm : 96 ≤ m₂.size) (remote : Remote),
      let re := readBytes m₂ 0 32 (by omega)
      i₂.remote = some remote ∧
      ChaCha20Poly1305.decrypt
        (hkdf2 initializeSymmetric.chainingKey (bytesOfVector (X25519.x25519 ei re))).2
        (cipherNonce 0)
        (bytesOfVector ([m₁.extract 0 32, m₁.extract 32 m₁.size, m₂.extract 0 32].foldl mixHash
          (mixHash initializeSymmetric .empty)).hash.bytes)
        (m₂.extract 32 64) (readBytes m₂ 64 16 (by omega)) =
        .ok (bytesOfVector remote.staticKey) ∧
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      Libp2p.decodePublicKey remote.publicKey = .ok remote.key ∧
      complete i₃ = .ok (remote,
        ⟨some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
          (bytesOfVector (X25519.x25519 ei re))).1⟩
          (bytesOfVector (X25519.x25519 ei remote.staticKey))).1⟩
          (bytesOfVector (X25519.x25519 si re))).1⟩ .empty).1, 0⟩,
        ⟨some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
          (bytesOfVector (X25519.x25519 ei re))).1⟩
          (bytesOfVector (X25519.x25519 ei remote.staticKey))).1⟩
          (bytesOfVector (X25519.x25519 si re))).1⟩ .empty).2, 0⟩) := by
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
  have step : H3.step = 3 := by
    rw [(writeMessage_ok w3).2.1, (readMessage_ok r₂).2.1, (writeMessage_ok w1).2.1]
    rfl
  cases hc : complete { i₂ with handshake := H3 } with
  | error e =>
    have := produced.complete_isOk step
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

/-- After its read, write and read succeed, the responder completes with the remote of message 3.

The remote's static key is the decryption of the first 48 bytes of message 3.

The public key encoded from the returned identity key decodes back to it.

The returned signature verifies under it over `noise-libp2p-static-key:` and that static key.

It takes no premise on the initiator: messages 1 and 3 are any bytes that the reads accept. -/
theorem libp2p_transport_responder {sr er : Key} {k₂ : Fn} {x₂ : Option ByteArray}
    {r₁ r₂ r₃ : Libp2pState} {m₁ m₂ m₃ : ByteArray}
    (h₁ : readLibp2p (initializeLibp2p false sr er) m₁ = .ok r₁)
    (h₂ : writeLibp2p r₁ k₂ x₂ = .ok (r₂, m₂)) (h₃ : readLibp2p r₂ m₃ = .ok r₃) :
    ∃ (hm₁ : 32 ≤ m₁.size) (hm₃ : 64 ≤ m₃.size) (remote : Remote),
      let re := readBytes m₁ 0 32 hm₁
      r₃.remote = some remote ∧
      ChaCha20Poly1305.decrypt
        (hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey (bytesOfVector (X25519.x25519 er re))).1⟩
          (bytesOfVector (X25519.x25519 sr re))).2
        (cipherNonce 1)
        (bytesOfVector ([m₁.extract 0 32, m₁.extract 32 m₁.size, m₂.extract 0 32,
            m₂.extract 32 80, m₂.extract 80 m₂.size].foldl mixHash
          (mixHash initializeSymmetric .empty)).hash.bytes)
        (m₃.extract 0 32) (readBytes m₃ 32 16 (by omega)) =
        .ok (bytesOfVector remote.staticKey) ∧
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      Libp2p.decodePublicKey remote.publicKey = .ok remote.key ∧
      complete r₃ = .ok (remote,
        ⟨some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
          (bytesOfVector (X25519.x25519 er re))).1⟩ (bytesOfVector (X25519.x25519 sr re))).1⟩
          (bytesOfVector (X25519.x25519 er remote.staticKey))).1⟩ .empty).2, 0⟩,
        ⟨some (hkdf2 ⟨(hkdf2 ⟨(hkdf2 ⟨(hkdf2 initializeSymmetric.chainingKey
          (bytesOfVector (X25519.x25519 er re))).1⟩ (bytesOfVector (X25519.x25519 sr re))).1⟩
          (bytesOfVector (X25519.x25519 er remote.staticKey))).1⟩ .empty).1, 0⟩) := by
  have produced : Produced r₃ := .read (.write (.read (.init false sr er) h₁) h₂) h₃
  obtain ⟨⟨_, r₁'⟩, -⟩ := readLibp2p_ok h₁
  obtain ⟨_, H2, w2, rfl⟩ := writeLibp2p_ok h₂
  obtain ⟨⟨_, r₃'⟩, -⟩ := readLibp2p_ok h₃
  obtain ⟨re, rs, ⟨_, rfl⟩, hrs, keys⟩ := transport_readMessage_writeMessage_readMessage r₁' w2 r₃'
  obtain ⟨hm₁, hm₃, rs', hrs', hd⟩ := remoteStatic_readMessage_writeMessage_readMessage r₁' w2 r₃'
  rw [hrs] at hrs'
  obtain rfl := Option.some.inj hrs'
  -- Completion after message 3 succeeds and returns the remote whose signature the read verified.
  have step : r₃.handshake.step = 3 := by
    rw [(readMessage_ok r₃').2.1, (writeMessage_ok w2).2.1, (readMessage_ok r₁').2.1]
    rfl
  cases hc : complete r₃ with
  | error e =>
    have := produced.complete_isOk step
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
