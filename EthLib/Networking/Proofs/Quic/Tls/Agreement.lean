module

import EthLib.Networking.Proofs.Quic.Tls
public import EthLib.Networking.Proofs.Quic.Tls.Handshake

/-!
# Proofs: ECDHE agreement of the first flights

After fresh starts, the client's step on the first message of the server agrees with the server.

Unless the server asks for a retry, both hold the same cipher suite, group and ECDHE secret.

They also save the same hello transcript and handshake, main and handshake traffic secrets.

The proof uses the X25519 and P-256 computations and assumes no agreement of the secrets.

It does not cover a completed handshake.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.Agreement

open EthLib
open EthLib.Base
open EthLib.Networking
open EthLib.Networking.Quic
open EthLib.Networking.Quic.Tls
open EthLib.Networking.Quic.Tls.Crypto
open EthLib.Networking.Quic.Tls.Handshake
open Wire

/-! ## Encoded extension payloads -/

/-- An encoded payload carries the extension type of its form. -/
theorem encodedPayload_kind {payload : Payload} {extension : Extension}
    (accepted : encodedPayload payload = .ok extension) :
    extension.kind = payload.form.type := by
  have accepted := mapError_ok_iff.mp accepted
  simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨data, hdata, bound, hbound, rfl⟩ := accepted
  rfl

/-- An encoded payload decodes to the payload that produced it. -/
private theorem encodedPayload_decode {payload : Payload} {extension : Extension}
    (accepted : encodedPayload payload = .ok extension) :
    decodePayload payload.form extension = .ok payload :=
  EthLib.Networking.Quic.Tls.decodePayload_encodePayload (mapError_ok_iff.mp accepted)

/-- Encoded payloads keep the extension types of their forms, in order. -/
theorem map_kind_of_mapM_encodedPayload {payloads : List Payload} {extensions : List Extension}
    (encoded : payloads.mapM encodedPayload = .ok extensions) :
    extensions.map (·.kind) = payloads.map (·.form.type) :=
  map_of_mapM_ok (fun _ _ => encodedPayload_kind) encoded

/-- Each payload reads back from a block of encoded payloads without a repeated type. -/
theorem payload_of_mapM_encodedPayload {payloads : List Payload} {extensions : List Extension}
    (encoded : payloads.mapM encodedPayload = .ok extensions)
    (distinct : (payloads.map (·.form.type)).Nodup) {value : Payload} (member : value ∈ payloads) :
    payload value.form extensions = .ok value := by
  induction payloads generalizing extensions with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨first, rest, hfirst, hrest, rfl⟩ := mapM_cons_ok.mp encoded
    have kind := encodedPayload_kind hfirst
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with rfl | member
    · simp [payload, extension, kind, required, liftWireError, encodedPayload_decode hfirst, bind,
        Except.bind]
    · -- The first extension has another type, so the search goes on to the rest.
      have other : head.form.type ≠ value.form.type := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem member)
      simpa [payload, extension, kind, other] using ih hrest distinct.2 member

/-- Payloads without a repeated type encode as one block when its length is within bounds.

Each payload comes with the length of its body, and its extension adds four bytes. -/
theorem encodeExtensions_ok_of_payloads {minimum : Nat} (sized : List (Payload × Nat))
    -- Each body encodes, with the given length.
    (written : ∀ entry ∈ sized, ∃ data, encodePayloadBody entry.1 = .ok data ∧
      data.length = entry.2)
    -- No extension type repeats.
    (distinct : (sized.map (·.1.form.type)).Nodup)
    -- The extensions take at least the minimum.
    (lower : minimum ≤ (sized.map (4 + ·.2)).sum)
    -- They take at most `2 ^ 16 - 1` bytes.
    (upper : (sized.map (4 + ·.2)).sum ≤ 65535) :
    -- The payloads encode as extensions, and the extensions as one block.
    ∃ extensions block, (sized.map (·.1)).mapM encodedPayload = .ok extensions ∧
      encodeExtensions minimum extensions = .ok block ∧
      -- The block is its two-byte length and the extensions.
      block.length = 2 + (sized.map (4 + ·.2)).sum := by
  have encoded : ∃ extensions, (sized.map (·.1)).mapM encodedPayload = .ok extensions ∧
      extensions.map (4 + ·.data.size) = sized.map (4 + ·.2) := by
    clear distinct lower
    induction sized with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons entry rest ih =>
      rw [List.map_cons, List.sum_cons] at upper
      obtain ⟨data, hdata, length⟩ := written entry List.mem_cons_self
      obtain ⟨extensions, hrest, sizes⟩ :=
        ih (fun other member => written other (List.mem_cons_of_mem _ member)) (by omega)
      exact ⟨_, mapM_cons_ok.mpr ⟨_, _, mapError_ok_iff.mpr
        (encodePayload_eq_ok hdata (by omega)), hrest, rfl⟩, by simp [sizes, length]⟩
  obtain ⟨extensions, made, sizes⟩ := encoded
  have kinds : extensions.map (·.kind) = sized.map (·.1.form.type) := by
    simpa [Function.comp_def] using map_kind_of_mapM_encodedPayload made
  obtain ⟨block, hblock, length⟩ :=
    encodeExtensions_ok (kinds ▸ distinct) (sizes ▸ lower) (sizes ▸ upper)
  exact ⟨extensions, block, made, hblock, sizes ▸ length⟩

/-! ## The client's ClientHello -/

/-- What a server reads from a generated ClientHello is the client's configuration. -/
theorem makeClientHello_read {config : Config} {hello : ClientHello}
    -- The client generates the ClientHello `hello`.
    (made : makeClientHello config = .ok hello) :
    -- The configured shares of the initial groups are `keyShares`.
    ∃ keyShares, config.initialShares.mapM (localShare config) = .ok keyShares ∧
      -- The session ID is empty, and the suites are those of the policy.
      hello.legacySessionId = .empty ∧ hello.cipherSuites = config.policy.cipherSuites ∧
      -- The six extensions have these types, in order.
      hello.extensions.map (·.kind) = [43, 10, 13, 51, 16, 57] ∧
      -- The one version is 0x0304, TLS 1.3 (RFC 9846 §4.3.1).
      payload .supportedVersions hello.extensions = .ok (.supportedVersions [0x0304]) ∧
      -- The groups are those of the policy,
      groups hello.extensions = .ok config.policy.groups ∧
      -- and so are the signature schemes.
      offeredSignatureSchemes hello.extensions = .ok config.policy.signatureSchemes ∧
      -- The key shares are `keyShares`.
      shares hello.extensions = .ok keyShares ∧
      -- The one application protocol is libp2p.
      alpn hello.extensions = .ok [libp2pAlpn] ∧
      -- The QUIC transport parameters are the configured ones.
      payload .quicTransportParameters hello.extensions =
        .ok (.quicTransportParameters config.transportParameters) := by
  simp only [makeClientHello, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨keyShares, shared, extensions, encoded, rfl⟩ := made
  have read := fun value member => payload_of_mapM_encodedPayload encoded
    (by simp [Payload.form, PayloadForm.type]) (value := value) member
  refine ⟨keyShares, shared, rfl, rfl, map_kind_of_mapM_encodedPayload encoded,
    read (.supportedVersions _) (by simp),
    bind_ok_iff.mpr ⟨_, read (.supportedGroups _) (by simp), rfl⟩,
    bind_ok_iff.mpr ⟨_, read (.signatureAlgorithms _) (by simp), rfl⟩,
    bind_ok_iff.mpr ⟨_, read (.clientKeyShare _) (by simp), rfl⟩, ?_,
    read (.quicTransportParameters _) (by simp)⟩
  -- ALPN reads its extension with another error for an absent one.
  obtain ⟨_, present, decoded⟩ := bind_ok_iff.mp (read (.alpn [libp2pAlpn]) (by simp))
  exact bind_ok_iff.mpr ⟨_, (required_eq_ok_iff ..).mpr ((required_eq_ok_iff ..).mp present),
    bind_ok_iff.mpr ⟨_, decoded, rfl⟩⟩

/-- The key shares of a generated ClientHello are the configured shares of its initial groups. -/
theorem shares_makeClientHello {config : Config} {hello : ClientHello}
    (made : makeClientHello config = .ok hello) :
    shares hello.extensions = config.initialShares.mapM (localShare config) := by
  obtain ⟨keyShares, shared, _, _, _, _, _, _, read, _⟩ := makeClientHello_read made
  rw [read, shared]

/-- An accepted local share names the group whose key generated it. -/
theorem localShare_group {config : Config} {group : Wire.CodePoint}
    {share : KeyShareEntry} (accepted : localShare config group = .ok share) :
    share.group = group := by
  simp only [localShare, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨secret, hsecret, key, hkey, same⟩ := accepted
  cases same
  rfl

/-! ## ECDHE agreement of two local shares -/

private theorem localShare_keyShare {config : Config} {group : Wire.CodePoint}
    {secret : Vector UInt8 32} {share : KeyShareEntry}
    (ephemeralAccepted : ephemeral config group = .ok secret)
    (localAccepted : localShare config group = .ok share) :
    Crypto.keyShare group secret = .ok share.keyExchange := by
  simp only [localShare, ephemeralAccepted, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at localAccepted
  obtain ⟨bytes, sameSecret, key, keyAccepted, sameShare⟩ := localAccepted
  cases sameSecret
  cases sameShare
  exact mapError_ok_iff.mp keyAccepted

/-- Two local shares of one group give both sides the same accepted ECDHE secret.

It holds for X25519 and P-256, the groups with a backend. -/
theorem sharedSecret_agree_of_localShares
    {clientConfig serverConfig : Config} {group : Wire.CodePoint}
    {clientSecret serverSecret : Vector UInt8 32}
    {clientShare serverShare : KeyShareEntry} {clientShared serverShared : Vector UInt8 32}
    -- The client's configured key of `group` is `clientSecret`.
    (clientEphemeral : ephemeral clientConfig group = .ok clientSecret)
    -- The server's configured key of `group` is `serverSecret`.
    (serverEphemeral : ephemeral serverConfig group = .ok serverSecret)
    -- The client's key share of `group` is `clientShare`.
    (clientLocal : localShare clientConfig group = .ok clientShare)
    -- The server's key share of `group` is `serverShare`.
    (serverLocal : localShare serverConfig group = .ok serverShare)
    -- The client accepts ECDHE of its key and the server share, with the result `clientShared`.
    (clientComputed :
      Crypto.sharedSecret group clientSecret serverShare.keyExchange = .ok clientShared)
    -- The server accepts ECDHE of its key and the client share, with the result `serverShared`.
    (serverComputed :
      Crypto.sharedSecret group serverSecret clientShare.keyExchange = .ok serverShared) :
    -- The two results are equal.
    clientShared = serverShared := by
  obtain ⟨_, client, server⟩ := Crypto.sharedSecret_agree
    (localShare_keyShare clientEphemeral clientLocal)
    (localShare_keyShare serverEphemeral serverLocal)
  exact Except.ok.inj
    (clientComputed.symm.trans (client.trans (server.symm.trans serverComputed)))

/-! ## The negotiated values of the steps -/

/-- Sending CertificateVerify keeps the negotiated parameters. -/
theorem sendCertificateVerify_negotiated {config : Config} {server : Bool}
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    (sent : sendCertificateVerify config server offered state = .ok (after, output)) :
    after.negotiated = state.negotiated := by
  simp only [sendCertificateVerify, bind_ok_iff] at sent
  obtain ⟨_, _, _, _, emitted⟩ := sent
  obtain ⟨_, rfl⟩ := emit_eq emitted
  rfl

private theorem sendFinished_negotiated {server : Bool} {state after : State}
    {output : FlightMessage} (sent : sendFinished server state = .ok (after, output)) :
    after.negotiated = state.negotiated := by
  simp only [sendFinished, bind_ok_iff] at sent
  obtain ⟨_, _, _, _, emitted⟩ := sent
  obtain ⟨_, rfl⟩ := emit_eq emitted
  rfl

/-- An accepted server flight exposes its six emissions and all intermediate states. -/
theorem serverFlight_emissions
    {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight accepts the client share with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The existential witnesses include the server's ECDHE values and own share.
    ∃ (serverSecret serverShared : Vector UInt8 32) (ownShare : KeyShareEntry)
      -- They also include the encoded extensions of each server message.
      (serverHelloExtensions eeExtensions requestExtensions : List Extension)
      -- They include the offered signature schemes and every intermediate state.
      (offered : List Wire.CodePoint)
      (serverHelloState eeState requestState certificateState certificateVerifyState
        finishedState boundaryState : State)
      -- Finally, they include each emitted message and the negotiated state.
      (serverHello ee cr cert cv fin : FlightMessage) (negotiatedState : State),
      -- The server's ephemeral key is `serverSecret`.
      ephemeral config group = .ok serverSecret ∧
      -- ECDHE of that key and the client's share is `serverShared`.
      Crypto.sharedSecret group serverSecret share.keyExchange = .ok serverShared ∧
      -- The server's own key share is `ownShare`.
      localShare config group = .ok ownShare ∧
      -- The ServerHello extensions encode version 0x0304 (RFC 9846 §4.3.1) and `ownShare`.
      List.mapM encodedPayload [Payload.selectedVersion 0x0304, .serverKeyShare ownShare] =
        .ok serverHelloExtensions ∧
      -- The server emits that ServerHello from the incoming state.
      emit state .initial (.serverHello
        { random := config.random, legacySessionIdEcho := hello.legacySessionId,
          cipherSuite := suite, extensions := serverHelloExtensions }) =
        .ok (serverHelloState, serverHello) ∧
      -- The server negotiates the selected suite, group and shared secret.
      negotiate serverHelloState suite group serverShared = .ok negotiatedState ∧
      -- The EncryptedExtensions encode ALPN and QUIC transport parameters.
      List.mapM encodedPayload
        [Payload.alpn [libp2pAlpn], .quicTransportParameters config.transportParameters] =
        .ok eeExtensions ∧
      -- The server emits EncryptedExtensions.
      emit negotiatedState .handshake (.encryptedExtensions eeExtensions) =
        .ok (eeState, ee) ∧
      -- The CertificateRequest extensions encode the server's signature schemes.
      List.mapM encodedPayload [Payload.signatureAlgorithms config.policy.signatureSchemes] =
        .ok requestExtensions ∧
      -- The server emits CertificateRequest.
      emit { eeState with request := some { context := .empty, extensions := requestExtensions } }
          .handshake (.certificateRequest { context := .empty, extensions := requestExtensions }) =
        .ok (requestState, cr) ∧
      -- The server emits its Certificate message.
      emit requestState .handshake (certificateMessage config) = .ok (certificateState, cert) ∧
      -- The ClientHello offers the signature schemes used by CertificateVerify.
      offeredSignatureSchemes hello.extensions = .ok offered ∧
      -- The server emits CertificateVerify.
      sendCertificateVerify config true offered certificateState =
        .ok (certificateVerifyState, cv) ∧
      -- The server emits Finished.
      sendFinished true certificateVerifyState = .ok (finishedState, fin) ∧
      -- The boundary after Finished saves the final server-flight secrets.
      serverBoundary finishedState = .ok boundaryState ∧
      -- The accepted step exposes the six emitted messages in order.
      step.output = [serverHello, ee, cr, cert, cv, fin] ∧
      -- The accepted step waits for the client's Certificate.
      step.state = { boundaryState with phase := .clientCertificate } := by
  simp only [serverFlight, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨serverSecret, hserverSecret, serverShared, hserverShared, ownShare, hownShare,
    serverHelloExtensions, hserverHelloExtensions, serverHelloState, hserverHello,
    negotiatedState, hnegotiated, eeExtensions, heeExtensions, eeState, hee,
    requestExtensions, hrequestExtensions, requestState, hrequest,
    certificateState, hcertificate, offered, hoffered, certificateVerifyState,
    hcertificateVerify, finishedState, hfinished, boundaryState, hboundary, hfinal⟩ := accepted
  have output := congrArg (fun value : Step => value.output) hfinal
  have state := congrArg (fun value : Step => value.state) hfinal
  have outputEq : step.output =
      [serverHelloState.2, eeState.2, requestState.2, certificateState.2,
        certificateVerifyState.2, finishedState.2] := by
    simpa using output.symm
  have stateEq : step.state = { boundaryState with phase := .clientCertificate } := by
    simpa using state.symm
  refine ⟨serverSecret, serverShared, ownShare, serverHelloExtensions, eeExtensions,
    requestExtensions, offered, serverHelloState.1, eeState.1, requestState.1,
    certificateState.1, certificateVerifyState.1, finishedState.1, boundaryState,
    serverHelloState.2, eeState.2, requestState.2, certificateState.2,
    certificateVerifyState.2, finishedState.2, negotiatedState,
    hserverSecret, mapError_ok_iff.mp hserverShared, hownShare, hserverHelloExtensions,
    hserverHello, hnegotiated, heeExtensions, hee, hrequestExtensions,
    hrequest, hcertificate, hoffered, hcertificateVerify, hfinished, hboundary,
    outputEq, stateEq⟩

/-- An accepted server flight saves its hello transcript and handshake traffic secrets.

The saved secrets also hold the application secrets, derived from the whole server flight. -/
theorem serverFlight_handshake_fields
    {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight for the client share `share` answers with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The first output is `input`, and the saved negotiated state is `negotiated`.
    ∃ (input : FlightMessage) (negotiated : Negotiated),
      step.output.head? = some input ∧
      step.state.negotiated = some negotiated ∧
      -- The saved suite is `suite`.
      negotiated.suite = suite ∧
      -- The saved group is `group`.
      negotiated.group = group ∧
      -- An ordinary first output extends the saved hello transcript.
      (config.random ≠ retryRandom →
        negotiated.helloTranscript = state.transcript.bytes ++ input.data) ∧
      -- The server's configured key of `group` is `secret`.
      ∃ (shared secret : Vector UInt8 32) (initial : KeySchedule),
        ephemeral config group = .ok secret ∧
        -- ECDHE of `secret` and the client share gives `shared`.
        Crypto.sharedSecret group secret share.keyExchange = .ok shared ∧
        -- The saved ECDHE secret is `shared`.
        negotiated.sharedSecret = shared ∧
        -- The key schedule of `shared` over the saved hello transcript is `initial`.
        keySchedule (bytesOfVector shared) negotiated.helloTranscript ByteArray.empty =
          .ok initial ∧
        -- The saved handshake secret is that of `initial`,
        initial.handshake = negotiated.secrets.handshake ∧
        -- and so are the saved main secret,
        initial.main = negotiated.secrets.main ∧
        -- the client handshake traffic secret,
        initial.clientHandshake = negotiated.secrets.clientHandshake ∧
        -- and the server handshake traffic secret.
        initial.serverHandshake = negotiated.secrets.serverHandshake := by
  obtain ⟨secret, shared, _, _, _, _, _, serverHelloState, eeState, requestState,
    certificateState, certificateVerifyState, finishedState, boundaryState,
    serverHelloEmitted, eeEmitted, requestEmitted, certificateEmitted,
    certificateVerifyEmitted, finishedEmitted, negotiatedState, hsecret, hshared,
    _, _, hserverHelloEmitted, hnegotiated, _, heeEmitted, _, hrequestEmitted,
    hcertificateEmitted, _, hcertificateVerifyEmitted, hfinishedEmitted, hboundary,
    outputEq, stateEq⟩ := serverFlight_emissions accepted
  have head : step.output.head? = some serverHelloEmitted := by
    rw [outputEq]
    simp
  have emittedTranscript : config.random ≠ retryRandom →
      serverHelloState.transcript.bytes =
        state.transcript.bytes ++ serverHelloEmitted.data := by
    intro not_retry
    have emittedState := emit_eq_of_not_retry
      (message := .serverHello
        { random := config.random, legacySessionIdEcho := hello.legacySessionId,
          cipherSuite := suite, extensions := _ })
      (not_retry := by simp [Message.isRetry, not_retry]) hserverHelloEmitted
    simp [emittedState]
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hboundary
  obtain ⟨savedNegotiated, hsaved, finalSecrets, hfinalSecrets, boundaryEq⟩ := hboundary
  obtain ⟨initialSecrets, hinitial, negotiatedFields⟩ :=
    negotiate_negotiated hnegotiated
  have hEmit : eeState.negotiated = negotiatedState.negotiated := by
    rw [emit_eq_of_not_retry (by simp [Message.isRetry]) heeEmitted]
  have hRequest : requestState.negotiated = eeState.negotiated := by
    rw [emit_eq_of_not_retry (by simp [Message.isRetry]) hrequestEmitted]
  have hCertificate : certificateState.negotiated = requestState.negotiated := by
    rw [emit_eq_of_not_retry (by simp [certificateMessage, Message.isRetry]) hcertificateEmitted]
  have hCertificateVerify := sendCertificateVerify_negotiated hcertificateVerifyEmitted
  have hFinished := sendFinished_negotiated hfinishedEmitted
  have hFinishedNegotiated :
      finishedState.negotiated =
        some (Negotiated.mk suite group shared serverHelloState.transcript.bytes ByteArray.empty
          initialSecrets) := by
    rw [hFinished, hCertificateVerify, hCertificate, hRequest, hEmit]
    exact negotiatedFields
  have hsaved' : finishedState.negotiated = some savedNegotiated :=
    (saved_eq_ok_iff _ _).mp hsaved
  have hSaved : savedNegotiated =
      Negotiated.mk suite group shared serverHelloState.transcript.bytes ByteArray.empty
        initialSecrets := by
    exact (Option.some.inj (hFinishedNegotiated.symm.trans hsaved')).symm
  have hFinalSchedule : keySchedule (bytesOfVector shared)
      serverHelloState.transcript.bytes finishedState.transcript.bytes = .ok finalSecrets := by
    rw [hSaved] at hfinalSecrets
    exact mapError_ok_iff.mp hfinalSecrets
  have hInitialFinal := keySchedule_handshake_fields_eq hinitial hFinalSchedule
  rw [hSaved] at boundaryEq
  have hBoundaryNegotiated : boundaryState.negotiated = some
      (Negotiated.mk suite group shared serverHelloState.transcript.bytes
        finishedState.transcript.bytes finalSecrets) := by
    have h := congrArg (fun value : State => value.negotiated) boundaryEq
    simpa using h.symm
  have hStepNegotiated : step.state.negotiated = boundaryState.negotiated := by
    rw [stateEq]
  refine ⟨serverHelloEmitted,
    Negotiated.mk suite group shared serverHelloState.transcript.bytes
      finishedState.transcript.bytes finalSecrets,
    head, hStepNegotiated.trans hBoundaryNegotiated, rfl, rfl, ?_, shared,
    secret, initialSecrets, hsecret, hshared, rfl, hinitial, hInitialFinal⟩
  intro not_retry
  simpa using emittedTranscript not_retry

/-- An accepted server flight negotiates its suite, its group, and ECDHE with the client share.

The ECDHE secret takes the server's configured key of that group. -/
theorem serverFlight_negotiated {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight for the client share `share` answers with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The server's configured key of `group` is `secret`.
    ∃ secret shared : Vector UInt8 32, ephemeral config group = .ok secret ∧
      -- ECDHE of `secret` and the client share gives `shared`.
      Crypto.sharedSecret group secret share.keyExchange = .ok shared ∧
      -- The new state holds `suite`, `group` and `shared`.
      step.state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
        some (suite, group, shared) := by
  obtain ⟨_, negotiated, _, hnegotiated, hSuite, hGroup, _, shared, secret, _, hsecret,
    hshared, hShared, _, _, _, _⟩ := serverFlight_handshake_fields accepted
  refine ⟨secret, shared, hsecret, hshared, ?_⟩
  simp [hnegotiated, hSuite, hGroup, hShared]

private theorem clientServerHello_retry_negotiated {config : Config} {state : State}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (retry : server.random = retryRandom)
    (accepted : clientServerHello config state server input = .ok step) :
    step.state.negotiated = state.negotiated := by
  simp only [clientServerHello, retry, ↓reduceIte, bind_ok_iff] at accepted
  obtain ⟨_, _, hello, _, _, _, _, _, accepted⟩ := accepted
  simp only [clientRetry, bind_ok_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rest⟩ := accepted
  split at rest
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, received, hreceived, emitted, hemitted, rfl⟩ := rest
    obtain ⟨_, hemittedState⟩ := emit_eq hemitted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rw [hemittedState]
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, received, hreceived, emitted, hemitted, rfl⟩ :=
      rest
    obtain ⟨_, hemittedState⟩ := emit_eq hemitted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rw [hemittedState]

/-- A first ClientHello gets the server flight of an offered share, or a HelloRetryRequest. -/
theorem serverClientHello_cases {config : Config} {state : State} {hello : ClientHello}
    {input : FlightMessage} {step : Step}
    -- The server sent no HelloRetryRequest before.
    (retry_none : state.retry = none)
    -- The server accepts `hello` with the result `step`.
    (accepted : serverClientHello config state hello input = .ok step) :
    -- Either the client offered a share `share` of the selected group `group`,
    (∃ keyShares suite group share received,
      shares hello.extensions = .ok keyShares ∧
      keyShares.find? (fun share => share.group == group) = some share ∧
      -- and the server flight for that share answers.
      appendReceived state input = .ok received ∧
      serverFlight config { received with hello := some hello } hello suite group share =
        .ok step) ∨
    -- Or the server keeps its negotiated values,
    (step.state.negotiated = state.negotiated ∧
      -- and sends only a ServerHello with the random of a retry.
      ∃ (retry : ServerHello) (prior : State) (sent : FlightMessage),
        retry.random = retryRandom ∧
        emit prior .initial (.serverHello retry) = .ok (step.state, sent) ∧
        step.output = [sent]) := by
  simp only [serverClientHello, retry_none, bind_ok_iff, pure, Except.pure]
    at accepted
  obtain ⟨_, _, _, _, _, _, _, _, keyShares, hkeyShares, suite, _, _, _, group, _, _, _,
    received, hreceived, rest⟩ := accepted
  generalize foundValue : keyShares.find? (fun share => share.group == group) = found at rest
  cases found with
  | some share =>
    exact Or.inl ⟨keyShares, suite, group, share, received, hkeyShares, foundValue, hreceived,
      rest⟩
  | none =>
    simp only [bind_ok_iff, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, emitted, hemitted, rfl⟩ := rest
    refine Or.inr ⟨?_, _, _, emitted.2, rfl, hemitted, rfl⟩
    obtain ⟨_, hemittedState⟩ := emit_eq hemitted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rw [hemittedState]

/-- After fresh starts and without a retry, both sides save the same ClientHello-ServerHello bytes.

They also hold the same suite, group, ECDHE, handshake, main and handshake traffic secrets. -/
theorem handshake_agree_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer : Step} {serverState : State}
    {clientHello serverHello : FlightMessage}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts in the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- Its flight begins with `serverHello`.
    (serverSent : serverAnswer.output.head? = some serverHello)
    -- The client accepts `serverHello` in the state that its start left.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer) :
    -- Either the client saved `clientNegotiated` and the server saved `serverNegotiated`,
    (∃ clientNegotiated serverNegotiated,
      clientAnswer.state.negotiated = some clientNegotiated ∧
      serverAnswer.state.negotiated = some serverNegotiated ∧
      -- with the same cipher suite,
      clientNegotiated.suite = serverNegotiated.suite ∧
      -- the same group,
      clientNegotiated.group = serverNegotiated.group ∧
      -- the same ECDHE secret,
      clientNegotiated.sharedSecret = serverNegotiated.sharedSecret ∧
      -- the same hello transcript: the bytes of `clientHello`, then those of `serverHello`,
      clientNegotiated.helloTranscript = clientHello.data ++ serverHello.data ∧
      serverNegotiated.helloTranscript = clientHello.data ++ serverHello.data ∧
      -- the same handshake secret,
      clientNegotiated.secrets.handshake = serverNegotiated.secrets.handshake ∧
      -- the same main secret,
      clientNegotiated.secrets.main = serverNegotiated.secrets.main ∧
      -- the same client handshake traffic secret,
      clientNegotiated.secrets.clientHandshake = serverNegotiated.secrets.clientHandshake ∧
      -- and the same server handshake traffic secret.
      clientNegotiated.secrets.serverHandshake = serverNegotiated.secrets.serverHandshake) ∨
    -- or the server sent a HelloRetryRequest, and neither side has negotiated.
    (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
      retry.random = retryRandom ∧
      clientAnswer.state.negotiated = none ∧ serverAnswer.state.negotiated = none) := by
  -- The client sent its ClientHello `hello` from a fresh state.
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted_ok
  obtain ⟨_, _, hello, made, emitted, hemitted, rfl⟩ := clientStarted_ok
  have sentEq : emitted.2 = clientHello := by simpa using clientSent
  subst sentEq
  have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello)
    (not_retry := by simp [Message.isRetry]) hemitted
  have clientTranscript : emitted.1.transcript.bytes = emitted.2.data := by
    rw [clientStateEq]
    simp [initialState]
  -- The server starts fresh, with a random other than that of a retry.
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted
  obtain ⟨_, _, _, notRetryRandom, rfl⟩ := serverStarted
  -- The server reads the ClientHello that the client sent.
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted
  obtain ⟨message, hread, serverRest⟩ := serverAccepted
  cases readMessage_emit hemitted hread
  -- The client reads the first message of the server.
  have clientPhase : emitted.1.phase = .serverHello := by rw [clientStateEq]; rfl
  have clientRetry : emitted.1.retry = none := by rw [clientStateEq]; rfl
  simp only [clientStep, clientPhase, bind_ok_iff] at clientAccepted
  obtain ⟨clientMessage, hclientRead, clientRest⟩ := clientAccepted
  rcases serverClientHello_cases rfl serverRest with
    ⟨keyShares, suite, group, share, received, hkeyShares, hfound, hreceived, hflight⟩ |
    ⟨serverNegotiated, retry, prior, sent, hrandom, hemitRetry, houtput⟩
  · -- The server sent ServerHello with its own share of the group of the client share `share`.
    cases clientMessage with
    | serverHello server =>
      obtain ⟨ownShare, ownLocal, serverRandom, _, serverSuite, serverPayload⟩ :=
        serverHello_fields hflight serverSent hclientRead
      have notRetry : server.random ≠ retryRandom := serverRandom ▸ notRetryRandom
      have serverConfigNotRetry : serverConfig.random ≠ retryRandom := by
        intro same
        exact notRetry (serverRandom.trans same)
      obtain ⟨receivedShare, clientSecret, clientShared, clientSecrets, clientPayload,
        clientEphemeral, clientComputed, clientKeySchedule, clientNegotiatedEq⟩ :=
        clientServerHello_negotiated notRetry clientRetry hclientRead clientRest
      have receivedEq : receivedShare = ownShare := by
        have same := clientPayload.symm.trans serverPayload
        simp only [Except.ok.injEq, Payload.serverKeyShare.injEq] at same
        exact same
      subst receivedEq
      have ownGroup : receivedShare.group = group := localShare_group ownLocal
      obtain ⟨serverInput, serverNegotiated, hserverInput, serverNegotiatedState, serverSuiteEq,
        serverGroupEq, serverHelloTranscript_of_not_retry, serverShared, serverSecret,
        _, serverEphemeral, serverComputed, serverSharedEq, serverKeySchedule,
        serverHandshakeEq, serverMainEq, serverClientHandshakeEq, serverServerHandshakeEq⟩ :=
        serverFlight_handshake_fields hflight
      have serverInputEq : serverInput = serverHello := by
        apply Option.some.inj
        exact hserverInput.symm.trans serverSent
      subst serverInput
      have serverHelloTranscript := serverHelloTranscript_of_not_retry serverConfigNotRetry
      -- The client share `share` is the configured share of its group.
      have sharesEq := (shares_makeClientHello made).symm.trans hkeyShares
      obtain ⟨sourceGroup, _, sourceLocal⟩ :=
        mapM_ok_mem sharesEq share (List.mem_of_find?_eq_some hfound)
      have shareGroup : share.group = group := by
        simpa using (List.find?_eq_some_iff_getElem.mp hfound).1
      have sourceEq : sourceGroup = group := (localShare_group sourceLocal).symm.trans shareGroup
      subst sourceEq
      rw [ownGroup] at clientEphemeral clientComputed clientNegotiatedEq
      have sharedEq := sharedSecret_agree_of_localShares clientEphemeral serverEphemeral
        sourceLocal ownLocal clientComputed serverComputed
      have clientNegotiatedValue : clientAnswer.state.negotiated = some
          (Negotiated.mk suite sourceGroup clientShared
            (emitted.1.transcript.bytes ++ serverHello.data)
            ByteArray.empty clientSecrets) := by
        simpa [serverSuite, ownGroup] using clientNegotiatedEq
      have receivedTranscript : received.transcript.bytes = emitted.2.data := by
        have receivedState := appendReceived_eq_of_read hread (by simp [Message.isRetry])
          hreceived
        rw [receivedState]
        simp
      have helloTranscriptEq : emitted.1.transcript.bytes ++ serverHello.data =
          serverNegotiated.helloTranscript := by
        rw [serverHelloTranscript]
        simp [clientTranscript, receivedTranscript]
      have clientKeySchedule' := clientKeySchedule
      rw [sharedEq, helloTranscriptEq] at clientKeySchedule'
      obtain ⟨handshakeEq, mainEq, clientHandshakeEq, serverHandshakeEq'⟩ :=
        keySchedule_handshake_fields_eq clientKeySchedule' serverKeySchedule
      have serverTranscriptValue :
          serverNegotiated.helloTranscript = emitted.2.data ++ serverHello.data := by
        rw [← helloTranscriptEq, clientTranscript]
      refine Or.inl ⟨_, serverNegotiated, clientNegotiatedValue, serverNegotiatedState,
        serverSuiteEq.symm, serverGroupEq.symm, sharedEq.trans serverSharedEq.symm,
        by rw [clientTranscript], serverTranscriptValue, handshakeEq.trans serverHandshakeEq,
        mainEq.trans serverMainEq, clientHandshakeEq.trans serverClientHandshakeEq,
        serverHandshakeEq'.trans serverServerHandshakeEq⟩
    | _ => simp at clientRest
  · -- The server sent a HelloRetryRequest, and neither side negotiated.
    have sentEq : sent = serverHello := by simpa [houtput] using serverSent
    subst sentEq
    cases readMessage_emit hemitRetry hclientRead
    refine Or.inr ⟨retry, hclientRead, hrandom, ?_, ?_⟩
    · rw [clientServerHello_retry_negotiated hrandom clientRest, clientStateEq]
      rfl
    · rw [serverNegotiated]

/-- After fresh starts, the client's step on the server's first message agrees with the server.

Both hold the same suite, group and ECDHE secret, unless the server asked for a retry.

After a HelloRetryRequest, neither side has negotiated yet. -/
theorem negotiated_agree_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer : Step} {serverState : State}
    {clientHello serverHello : FlightMessage}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts in the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- Its flight begins with `serverHello`.
    (serverSent : serverAnswer.output.head? = some serverHello)
    -- The client accepts `serverHello` in the state that its start left.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer) :
    -- Either both hold the same suite, group and ECDHE secret,
    (∃ suite group shared,
      clientAnswer.state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
        some (suite, group, shared) ∧
      serverAnswer.state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
        some (suite, group, shared)) ∨
    -- or the server sent a HelloRetryRequest, and neither side has negotiated.
    (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
      retry.random = retryRandom ∧
      clientAnswer.state.negotiated = none ∧ serverAnswer.state.negotiated = none) := by
  rcases handshake_agree_of_start clientStarted_ok clientSent serverStarted serverAccepted
      serverSent clientAccepted with
    ⟨clientNegotiated, serverNegotiated, hclient, hserver, hSuite, hGroup, hShared,
      -, -, -, -, -, -⟩ |
      retry
  · refine Or.inl ⟨clientNegotiated.suite, clientNegotiated.group, clientNegotiated.sharedSecret,
      ?_, ?_⟩
    · rw [hclient]
      rfl
    · simp [hserver, hSuite, hGroup, hShared]
  · exact Or.inr retry

end EthLib.Networking.Proofs.Quic.Tls.Agreement
