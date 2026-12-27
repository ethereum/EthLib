module

public import EthLib.Networking.Quic.Tls
public import EthLib.Cryptography.Proofs.Hash.Tls13

/-!
# Proofs: the SHA-256 TLS key schedule

The no-PSK key schedule succeeds for every shared secret and pair of transcripts.

Its result is exactly its seven derivations, each by Derive-Secret, Extract or both.

The key schedule reads each transcript only through its SHA-256 hash.

These statements do not establish the authenticity of a transcript or a Diffie-Hellman agreement.

Conformance with the RFC rests on the RFC 8448 §3 trace of the Python suite.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls

open EthLib.Base
open EthLib.Cryptography.Hash
open Tls13 (Secret)

/-- Derive-Secret succeeds for every label within the bounds of RFC 9846 §7.1. -/
theorem deriveSecret_ok (secret : Secret) (label messages : ByteArray)
    (hlabel : 0 < label.size ∧ label.size ≤ 249) :
    ∃ output, deriveSecret secret label messages = .ok output :=
  Tls13.expandLabel_ok _ _ _ _ hlabel (by
    change (Sha256.hash32 messages).toArray.size ≤ 255
    rw [Vector.size_toArray]
    decide) (by decide)

/-- Mixing the shared secret into the no-PSK key schedule always succeeds. -/
theorem handshakeSecret_ok (sharedSecret : ByteArray) :
    ∃ output, handshakeSecret sharedSecret = .ok output := by
  obtain ⟨derived, hd⟩ := deriveSecret_ok earlySecret "derived".toUTF8 .empty
    (by simp; decide)
  refine ⟨Tls13.extract (bytesOfVector derived) sharedSecret, ?_⟩
  simp only [handshakeSecret, hd, bind, Except.bind, pure, Except.pure]

/-- Deriving the Main Secret always succeeds. -/
theorem mainSecret_ok (handshake : Secret) :
    ∃ output, mainSecret handshake = .ok output := by
  obtain ⟨derived, hd⟩ := deriveSecret_ok handshake "derived".toUTF8 .empty
    (by simp; decide)
  refine ⟨Tls13.extract (bytesOfVector derived) (bytesOfVector zeros), ?_⟩
  simp only [mainSecret, hd, bind, Except.bind, pure, Except.pure]

/-- The no-PSK key schedule computes every secret for every shared secret and transcript pair. -/
theorem keySchedule_ok (sharedSecret helloTranscript serverTranscript : ByteArray) :
    ∃ output, keySchedule sharedSecret helloTranscript serverTranscript = .ok output := by
  obtain ⟨handshake, hh⟩ := handshakeSecret_ok sharedSecret
  obtain ⟨main, hm⟩ := mainSecret_ok handshake
  obtain ⟨ch, hch⟩ := deriveSecret_ok handshake "c hs traffic".toUTF8 helloTranscript
    (by simp; decide)
  obtain ⟨sh, hsh⟩ := deriveSecret_ok handshake "s hs traffic".toUTF8 helloTranscript
    (by simp; decide)
  obtain ⟨ca, hca⟩ := deriveSecret_ok main "c ap traffic".toUTF8 serverTranscript
    (by simp; decide)
  obtain ⟨sa, hsa⟩ := deriveSecret_ok main "s ap traffic".toUTF8 serverTranscript
    (by simp; decide)
  refine ⟨⟨earlySecret, handshake, main, ch, sh, ca, sa⟩, ?_⟩
  simp only [keySchedule, hh, hm, hch, hsh, hca, hsa, bind, Except.bind, pure, Except.pure]

/-- A key schedule returns exactly the early, handshake, main and four labelled traffic secrets. -/
theorem keySchedule_eq_ok_iff
    -- The shared secret is any, and the transcripts run through ServerHello and server Finished.
    (sharedSecret helloTranscript serverTranscript : ByteArray)
    -- `out` is a candidate set of secrets.
    (out : KeySchedule) :
    -- The key schedule returns `out` exactly when each secret below is derived.
    keySchedule sharedSecret helloTranscript serverTranscript = .ok out ↔
      -- The early secret is the one without a pre-shared key.
      out.early = earlySecret ∧
      -- The handshake secret mixes the shared secret into the early secret.
      handshakeSecret sharedSecret = .ok out.handshake ∧
      -- The main secret comes from the handshake secret.
      mainSecret out.handshake = .ok out.main ∧
      -- The client handshake traffic secret uses "c hs traffic" over the hello transcript.
      deriveSecret out.handshake "c hs traffic".toUTF8 helloTranscript =
        .ok out.clientHandshake ∧
      -- The server handshake traffic secret uses "s hs traffic" over the hello transcript.
      deriveSecret out.handshake "s hs traffic".toUTF8 helloTranscript =
        .ok out.serverHandshake ∧
      -- The client application traffic secret uses "c ap traffic" over the server transcript.
      deriveSecret out.main "c ap traffic".toUTF8 serverTranscript =
        .ok out.clientApplication ∧
      -- The server application traffic secret uses "s ap traffic" over the server transcript.
      deriveSecret out.main "s ap traffic".toUTF8 serverTranscript =
        .ok out.serverApplication := by
  simp only [keySchedule, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨hs, hh, ms, hm, ch, hch, sh, hsh, ca, hca, sa, hsa, rfl⟩
    exact ⟨rfl, hh, hm, hch, hsh, hca, hsa⟩
  · rintro ⟨he, hh, hm, hch, hsh, hca, hsa⟩
    refine ⟨out.handshake, hh, out.main, hm, out.clientHandshake, hch,
      out.serverHandshake, hsh, out.clientApplication, hca, out.serverApplication, hsa, ?_⟩
    cases out
    simp_all

/-- Transcripts with equal SHA-256 hashes give equal key schedules. -/
theorem keySchedule_congr_hash (shared hello hello' server server' : ByteArray)
    (hhello : Sha256.hash32 hello = Sha256.hash32 hello')
    (hserver : Sha256.hash32 server = Sha256.hash32 server') :
    keySchedule shared hello server = keySchedule shared hello' server' := by
  simp only [keySchedule, deriveSecret, hhello, hserver]

/-- The handshake, main and handshake traffic secrets ignore the server-Finished transcript. -/
theorem keySchedule_handshake_fields_eq
    {shared hello server server' : ByteArray} {a b : KeySchedule}
    -- One key schedule over `hello` and the server transcript `server` gives `a`.
    (ha : keySchedule shared hello server = .ok a)
    -- One over the same inputs but any server transcript `server'` gives `b`.
    (hb : keySchedule shared hello server' = .ok b) :
    -- They agree on the handshake secret,
    a.handshake = b.handshake ∧
      -- the main secret,
      a.main = b.main ∧
      -- the client handshake traffic secret,
      a.clientHandshake = b.clientHandshake ∧
      -- and the server handshake traffic secret.
      a.serverHandshake = b.serverHandshake := by
  obtain ⟨_, haHandshake, haMain, haClient, haServer, _, _⟩ :=
    (keySchedule_eq_ok_iff shared hello server a).mp ha
  obtain ⟨_, hbHandshake, hbMain, hbClient, hbServer, _, _⟩ :=
    (keySchedule_eq_ok_iff shared hello server' b).mp hb
  have hhand : a.handshake = b.handshake := Except.ok.inj (haHandshake.symm.trans hbHandshake)
  rw [hhand] at haMain haClient haServer
  exact ⟨hhand, Except.ok.inj (haMain.symm.trans hbMain),
    Except.ok.inj (haClient.symm.trans hbClient), Except.ok.inj (haServer.symm.trans hbServer)⟩

/-- The Finished value of RFC 9846 §4.5.3 exists for every SHA-256 traffic secret and transcript. -/
theorem finishedVerifyData_ok (secret : Secret) (transcript : ByteArray) :
    ∃ output, finishedVerifyData secret transcript = .ok output := by
  obtain ⟨key, hk⟩ := Tls13.expandLabel_ok secret "finished".toUTF8 .empty 32
    (by simp; decide) (by decide) (by decide)
  refine ⟨Hmac.hmacSha256 (bytesOfVector key) (bytesOfVector (Sha256.hash32 transcript)), ?_⟩
  simp only [finishedVerifyData, hk, bind, Except.bind, pure, Except.pure]

end EthLib.Networking.Quic.Tls
