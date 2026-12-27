module

public import EthLib.Networking.Proofs.Quic.Tls
public import EthLib.Networking.Proofs.Quic.Tls.Agreement

/-!
# Lemmas for client acceptance of the server TLS flight

This module proves client-side state transitions for server-flight messages.

It includes Finished verification.

It does not compose a fresh start.

It does not compose server emission.

It does not compose the client's return flight.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.ServerFlight

open EthLib
open EthLib.Base
open EthLib.Networking
open EthLib.Networking.Quic
open EthLib.Networking.Quic.Tls
open EthLib.Networking.Quic.Tls.Crypto
open EthLib.Networking.Quic.Tls.Handshake
open EthLib.Networking.Proofs.Quic.Tls.Agreement
open Wire

/-- Receiving a message keeps the saved hello, retry, chain and request fields. -/
private theorem appendReceived_inputs {state after : State} {input : FlightMessage}
    (accepted : appendReceived state input = .ok after) :
    after.hello = state.hello ∧ after.retry = state.retry ∧
      after.peerChain = state.peerChain ∧ after.request = state.request := by
  simp only [appendReceived, bind_ok_iff, liftWireError, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, rfl⟩ := accepted
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A non-retry emission appends its bytes and preserves the negotiated values. -/
theorem emit_transcript_and_negotiated_of_not_retry
    {state after : State} {level : Level} {message : Message} {output : FlightMessage}
    (not_retry : message.isRetry = false)
    (emitted : emit state level message = .ok (after, output)) :
    after.transcript.bytes = state.transcript.bytes ++ output.data ∧
      after.negotiated = state.negotiated := by
  rw [emit_eq_of_not_retry not_retry emitted]
  exact ⟨rfl, rfl⟩

/-- Negotiation keeps the saved hello, retry, chain and request fields. -/
private theorem negotiate_inputs {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (accepted : negotiate state suite group shared = .ok after) :
    after.hello = state.hello ∧ after.retry = state.retry ∧
      after.peerChain = state.peerChain ∧ after.request = state.request := by
  simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, rfl⟩ := accepted
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A non-retry ServerHello step keeps the saved input fields and enters EncryptedExtensions. -/
theorem clientServerHello_inputs {config : Config} {state : State}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (not_retry : server.random ≠ retryRandom) (retry_none : state.retry = none)
    (accepted : clientServerHello config state server input = .ok step) :
    step.state.phase = .encryptedExtensions ∧ step.state.hello = state.hello ∧
      step.state.retry = state.retry ∧ step.state.peerChain = state.peerChain ∧
      step.state.request = state.request := by
  have accepted' := accepted
  simp only [clientServerHello, not_retry, retry_none, ↓reduceIte, bind_ok_iff, pure,
    Except.pure] at accepted'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, payload, hpayload, rest⟩ := accepted'
  cases payload with
  | serverKeyShare serverShare =>
    simp only [bind_ok_iff, Except.ok.injEq] at rest
    obtain ⟨selectedShare, sameShare, _, _, _, _, secret, hsecret, shared,
      hshared, received, hreceived, negotiated, hnegotiated, final⟩ := rest
    have receivedInputs := appendReceived_inputs hreceived
    have inputs := negotiate_inputs hnegotiated
    cases final
    exact ⟨rfl, inputs.1.trans receivedInputs.1, inputs.2.1.trans receivedInputs.2.1,
      inputs.2.2.1.trans receivedInputs.2.2.1, inputs.2.2.2.trans receivedInputs.2.2.2⟩
  | _ => simp [bind, Except.bind] at rest

/-- A non-retry ServerHello appends exactly its input bytes to the transcript. -/
theorem clientServerHello_transcript {config : Config} {state : State}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (not_retry : server.random ≠ retryRandom) (retry_none : state.retry = none)
    (read : readMessage .initial input = .ok (.serverHello server))
    (accepted : clientServerHello config state server input = .ok step) :
    step.state.transcript.bytes = state.transcript.bytes ++ input.data := by
  simp only [clientServerHello, not_retry, retry_none, ↓reduceIte, bind_ok_iff, pure,
    Except.pure] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, payload, hpayload, rest⟩ := accepted
  cases payload with
  | serverKeyShare serverShare =>
    simp only [bind_ok_iff, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, received, hreceived, _, hnegotiated, final⟩ := rest
    have receivedTranscript := appendReceived_eq_of_read read
      (by simp [Message.isRetry, not_retry]) hreceived
    simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hnegotiated
    obtain ⟨_, _, rfl⟩ := hnegotiated
    cases final
    rw [receivedTranscript]
  | _ => simp [bind, Except.bind] at rest

/-- A client accepts the encoded EncryptedExtensions emitted by a matching server. -/
theorem clientEncryptedExtensions_emitted {config : Config} {client : State}
    {hello : ClientHello} {extensions : List Extension} {input : FlightMessage}
    -- The client saved the ClientHello `hello`.
    (helloSaved : client.hello = some hello)
    -- The ClientHello offered ALPN.
    (offerAlpn : ∃ ext, ext ∈ hello.extensions ∧ ext.kind = PayloadForm.alpn.type)
    -- The ClientHello offered QUIC transport parameters.
    (offerTransport : ∃ ext, ext ∈ hello.extensions ∧
      ext.kind = PayloadForm.quicTransportParameters.type)
    -- The server encoded the two EncryptedExtensions payloads.
    (encoded : List.mapM encodedPayload
      [Payload.alpn [libp2pAlpn], .quicTransportParameters config.transportParameters] =
        .ok extensions)
    -- The input reads as those EncryptedExtensions.
    (read : readMessage .handshake input = .ok (.encryptedExtensions extensions)) :
    -- The client accepts the input and returns `next`.
    ∃ next, clientEncryptedExtensions client extensions input = .ok next ∧
      -- The next phase waits for CertificateRequest.
      next.state.phase = .certificateRequest ∧
      -- The next transcript appends the input bytes.
      next.state.transcript.bytes = client.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = client.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = client.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = client.negotiated ∧
      -- The authenticated peer chain is unchanged.
      next.state.peerChain = client.peerChain ∧
      -- The saved CertificateRequest is unchanged.
      next.state.request = client.request := by
  simp [List.mapM, List.mapM.loop, encodedPayload, bind_ok_iff] at encoded
  obtain ⟨alpnExt, halpn, transportExt, htransport, rfl⟩ := encoded
  have alpnDecoded : decodePayload PayloadForm.alpn alpnExt =
      .ok (Payload.alpn [libp2pAlpn]) := by
    simpa [Payload.form, PayloadForm.type] using
      decodePayload_encodePayload (mapError_ok_iff.mp halpn)
  have transportDecoded : decodePayload PayloadForm.quicTransportParameters transportExt =
      .ok (.quicTransportParameters config.transportParameters) := by
    simpa [Payload.form, PayloadForm.type] using
      decodePayload_encodePayload (mapError_ok_iff.mp htransport)
  have alpnWireKind : alpnExt.kind = PayloadForm.alpn.type := by
    have h := mapError_ok_iff.mp halpn
    simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  have transportWireKind : transportExt.kind = PayloadForm.quicTransportParameters.type := by
    have h := mapError_ok_iff.mp htransport
    simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  have alpnAllowed : allowedExtension Context.encryptedExtensions PayloadForm.alpn.type = true := by
    decide
  have transportAllowed :
      allowedExtension Context.encryptedExtensions
        PayloadForm.quicTransportParameters.type = true := by
    decide
  have formsDistinct : PayloadForm.alpn.type ≠ PayloadForm.quicTransportParameters.type := by
    decide
  have appended : appendReceived client input = .ok
      { client with transcript :=
        { bytes := client.transcript.bytes ++ input.data,
          retried := client.transcript.retried } } := by
    have read' := read
    simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read'
    obtain ⟨_, _, decoded⟩ := read'
    simp only [appendReceived, liftWireError,
      append_eq_ok_of_not_retry _ _ _ decoded (by simp [Message.isRetry]),
      Except.mapError, bind, Except.bind, pure, Except.pure]
  obtain ⟨alpnExtension, alpnMem, alpnKind⟩ := offerAlpn
  obtain ⟨transportExtension, transportMem, transportKind⟩ := offerTransport
  have alpnTypeOffered : ∃ x ∈ hello.extensions, x.kind = PayloadForm.alpn.type :=
    ⟨alpnExtension, alpnMem, alpnKind⟩
  have transportTypeOffered :
      ∃ x ∈ hello.extensions, x.kind = PayloadForm.quicTransportParameters.type :=
    ⟨transportExtension, transportMem, transportKind⟩
  have transportFind :
      List.find? (fun e => e.kind == PayloadForm.quicTransportParameters.type)
        [alpnExt, transportExt] = some transportExt := by
    simp [alpnWireKind, transportWireKind, formsDistinct]
  let received : State := { client with transcript :=
    { bytes := client.transcript.bytes ++ input.data,
      retried := client.transcript.retried } }
  let nextState : State :=
    { phase := .certificateRequest, transcript := received.transcript,
      hello := received.hello, retry := received.retry, negotiated := received.negotiated,
      peerChain := received.peerChain, request := received.request }
  let next : Step := { state := nextState, output := [], completion := none }
  have eeAccepted : clientEncryptedExtensions client [alpnExt, transportExt] input = .ok next := by
    simp [clientEncryptedExtensions, helloSaved, saved, checkExtensions, ensure, alpn, payload,
      extension, alpnWireKind, transportWireKind, alpnAllowed, transportAllowed,
      alpnTypeOffered, transportTypeOffered, transportFind, libp2pAlpn, required,
      liftWireError, alpnDecoded, transportDecoded, appended, received, next, nextState,
      bind, Except.bind, Except.pure, Pure.pure]
  refine ⟨next, eeAccepted, ?_⟩
  simp [next, nextState, received]

/-- A validated configuration has a nonempty signature-scheme list whose members are 0x0403. -/
theorem validateConfig_signatureSchemes {config : Config}
    (accepted : validateConfig config = .ok ()) :
    config.policy.signatureSchemes ≠ [] ∧
      ∀ algorithm ∈ config.policy.signatureSchemes, algorithm.val = 0x0403 := by
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff, pure, Except.pure] at accepted
  obtain ⟨_, hnonempty, _, hall, _, _, _, _, _, _, _, _, _, _⟩ := accepted
  refine ⟨hnonempty.2.2, ?_⟩
  intro algorithm member
  have supported := (List.all_eq_true.mp hall.2.2) algorithm member
  simpa [supportedSignatureScheme] using supported

/-- A selected signature scheme in a validated configuration is 0x0403. -/
theorem select_signatureScheme_eq_of_validateConfig {config : Config}
    {offered : List Wire.CodePoint} {algorithm : Wire.CodePoint}
    (valid : validateConfig config = .ok ())
    (selected : select config.policy.signatureSchemes offered = .ok algorithm) :
    algorithm.val = 0x0403 := by
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff, pure, Except.pure] at valid
  obtain ⟨_, _, _, hall, _, _, _, _, _, _, _, _, _, _⟩ := valid
  unfold select required at selected
  cases hfind : List.find? (fun value => value ∈ offered) config.policy.signatureSchemes with
  | none => simp [hfind] at selected
  | some value =>
    simp only [hfind] at selected
    have same : value = algorithm := Except.ok.inj selected
    subst algorithm
    have member : value ∈ config.policy.signatureSchemes :=
      List.mem_of_find?_eq_some hfind
    have supported := (List.all_eq_true.mp hall.2.2) value member
    simpa [supportedSignatureScheme] using supported

/-- A matching signing key exposes the scalar and certificate point used by P-256. -/
theorem publicKeyMatches_fields {key : Vector UInt8 32} {spki : ByteArray}
    (accepted : Crypto.publicKeyMatches key spki = true) :
    ∃ secret point, Crypto.readScalar key .privateKey = .ok secret ∧
      Libp2p.Tls.readP256 spki = .ok point ∧
      point = EthLib.Cryptography.Secp256r1.Point.mul secret .generator := by
  unfold Crypto.publicKeyMatches at accepted
  cases hs : Crypto.readScalar key .privateKey with
  | error e => simp [hs] at accepted
  | ok secret =>
    cases hp : Libp2p.Tls.readP256 spki with
    | error e => simp [hs, hp] at accepted
    | ok point =>
      refine ⟨secret, point, rfl, rfl, ?_⟩
      have hsame : EthLib.Cryptography.Secp256r1.Point.mul secret .generator = point := by
        simpa [hs, hp] using accepted
      exact hsame.symm

/-- A validated server certificate uses the configured signing key. -/
theorem authenticated_publicKeyMatches {config clientConfig : Config} {expected : ByteArray}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    (valid : validateConfig config = .ok ())
    (auth : authenticate clientConfig (some expected) config.certificates = .ok peer) :
    Crypto.publicKeyMatches config.signingKey peer.certificate.spki = true := by
  have valid' := valid
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff, pure, Except.pure] at valid'
  obtain ⟨_, _, rest1⟩ := valid'
  obtain ⟨_, _, rest2⟩ := rest1
  obtain ⟨_, _, rest3⟩ := rest2
  obtain ⟨_, _, rest4⟩ := rest3
  obtain ⟨certificate, hcertificate, rest5⟩ := rest4
  obtain ⟨_, _, rest6⟩ := rest5
  obtain ⟨_, _, rest7⟩ := rest6
  have auth' := auth
  simp only [authenticate, bind_ok_iff, pure, Except.pure] at auth'
  obtain ⟨_, hremote, rest⟩ := auth'
  obtain ⟨_, _, same⟩ := rest
  cases same
  have clientAuth := mapError_ok_iff.mp hremote
  simp only [Libp2p.Tls.authenticatePeer, bind_ok_iff, ensure_ok_iff, pure, Except.pure]
    at clientAuth
  obtain ⟨_, hclientAuth, rest⟩ := clientAuth
  obtain ⟨_, _, samePeer⟩ := rest
  cases samePeer
  have remote' : Libp2p.Tls.authenticate clientConfig.policy.certificates clientConfig.now
      config.certificates = .ok peer := hclientAuth
  obtain ⟨bytes, cert, chain, parsed, sameCert⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticate_ok_iff.mp remote'
  have serverAuth : Libp2p.Tls.authenticate config.policy.certificates config.now
      config.certificates = .ok certificate := mapError_ok_iff.mp hcertificate
  obtain ⟨bytes', cert', chain', parsed', sameCert'⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticate_ok_iff.mp serverAuth
  have bytesEq : bytes = bytes' := by
    rw [chain] at chain'
    cases chain'
    rfl
  subst bytesEq
  have certEq : cert = cert' := by
    rw [parsed] at parsed'
    exact Except.ok.inj parsed'
  subst certEq
  have peerCert : peer.certificate = cert := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, samePeer⟩ :=
      EthLib.Networking.Proofs.Libp2p.Tls.authenticateCertificate_ok_iff.mp sameCert
    exact congrArg (fun p : Libp2p.Tls.AuthenticatedPeer => p.certificate) samePeer.symm
  have serverCert : certificate.certificate = cert := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, samePeer⟩ :=
      EthLib.Networking.Proofs.Libp2p.Tls.authenticateCertificate_ok_iff.mp sameCert'
    exact (congrArg (fun p : Libp2p.Tls.AuthenticatedPeer => p.certificate) samePeer).symm
  rw [peerCert, ← serverCert]
  exact rest7

/-- A selected signature scheme was present in the peer's offered list. -/
theorem select_signatureScheme_mem {offered : List Wire.CodePoint}
    {policy : List Wire.CodePoint} {algorithm : Wire.CodePoint}
    (selected : select policy offered = .ok algorithm) : algorithm ∈ offered := by
  unfold select required at selected
  cases hfind : List.find? (fun value => value ∈ offered) policy with
  | none => simp [hfind] at selected
  | some value =>
    have offeredMember : value ∈ offered := by
      simpa using List.find?_some hfind
    have sameResult :
        (.ok value : Except EthLib.Networking.Quic.Tls.Handshake.Error Wire.CodePoint) =
          .ok algorithm := by
      simpa [hfind] using selected
    have same : value = algorithm := Except.ok.inj sameResult
    subst algorithm
    exact offeredMember

/-- A client accepts the encoded CertificateRequest emitted by a validated server. -/
theorem clientCertificateRequest_emitted {clientConfig serverConfig : Config}
    {client : State} {request : CertificateRequest} {extensions : List Extension}
    {input : FlightMessage}
    -- The client configuration validates.
    (clientValid : validateConfig clientConfig = .ok ())
    -- The server configuration validates.
    (serverValid : validateConfig serverConfig = .ok ())
    -- The server encoded its signature-schemes extension.
    (encoded : List.mapM encodedPayload
      [Payload.signatureAlgorithms serverConfig.policy.signatureSchemes] = .ok extensions)
    -- The decoded request contains those extensions.
    (requestExt : request.extensions = extensions)
    -- The request context is empty.
    (contextEmpty : request.context = ByteArray.empty)
    -- The input reads as that CertificateRequest.
    (read : readMessage .handshake input = .ok (.certificateRequest request)) :
    -- The client accepts the input and returns `next`.
    ∃ next, clientCertificateRequest clientConfig client request input = .ok next ∧
      -- The next phase waits for Certificate.
      next.state.phase = .serverCertificate ∧
      -- The next transcript appends the input bytes.
      next.state.transcript.bytes = client.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = client.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = client.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = client.negotiated ∧
      -- The authenticated peer chain is unchanged.
      next.state.peerChain = client.peerChain ∧
      -- The request is saved for the client's Certificate.
      next.state.request = some request := by
  simp [List.mapM, List.mapM.loop, encodedPayload] at encoded
  obtain ⟨signatureExt, hsignature, rfl⟩ := encoded
  have signatureDecoded : decodePayload PayloadForm.signatureAlgorithms signatureExt =
      .ok (.signatureAlgorithms serverConfig.policy.signatureSchemes) := by
    simpa [Payload.form, PayloadForm.type] using
      decodePayload_encodePayload (mapError_ok_iff.mp hsignature)
  have signatureKind : signatureExt.kind = PayloadForm.signatureAlgorithms.type := by
    have h := mapError_ok_iff.mp hsignature
    simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  have signatureAllowed :
      allowedExtension Context.certificateRequest PayloadForm.signatureAlgorithms.type = true := by
    decide
  have clientSchemes := validateConfig_signatureSchemes clientValid
  have serverSchemes := validateConfig_signatureSchemes serverValid
  obtain ⟨clientHead, clientTail, clientListEq⟩ :=
    List.exists_cons_of_ne_nil clientSchemes.1
  obtain ⟨serverHead, serverTail, serverListEq⟩ :=
    List.exists_cons_of_ne_nil serverSchemes.1
  have clientHeadVal := clientSchemes.2 clientHead (by rw [clientListEq]; simp)
  have serverHeadVal := serverSchemes.2 serverHead (by rw [serverListEq]; simp)
  have equal : clientHead = serverHead := by
    ext
    omega
  have selected : select clientConfig.policy.signatureSchemes serverConfig.policy.signatureSchemes =
      .ok clientHead := by
    rw [clientListEq, serverListEq]
    simp [select, required, equal]
  have appended : appendReceived client input = .ok
      { client with transcript :=
        { bytes := client.transcript.bytes ++ input.data,
          retried := client.transcript.retried } } := by
    have read' := read
    simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read'
    obtain ⟨_, _, decoded⟩ := read'
    simp only [appendReceived, liftWireError,
      append_eq_ok_of_not_retry _ _ _ decoded (by simp [Message.isRetry]),
      Except.mapError, bind, Except.bind, pure, Except.pure]
  let received : State := { client with transcript :=
    { bytes := client.transcript.bytes ++ input.data,
      retried := client.transcript.retried } }
  let nextState : State :=
    { phase := .serverCertificate, transcript := received.transcript,
      hello := received.hello, retry := received.retry, negotiated := received.negotiated,
      peerChain := received.peerChain, request := some request }
  let next : Step := { state := nextState, output := [], completion := none }
  have crAccepted : clientCertificateRequest clientConfig client request input = .ok next := by
    simp [clientCertificateRequest, requestExt, contextEmpty, checkExtensions, ensure,
      offeredSignatureSchemes, payload, extension, required, liftWireError, signatureKind,
      signatureAllowed, signatureDecoded, selected, appended, received, next, nextState,
      bind, Except.bind, Except.pure, Pure.pure]
  refine ⟨next, crAccepted, ?_⟩
  simp [next, nextState, received]

/-- A client accepts the encoded Certificate emitted by an authenticated server. -/
theorem clientCertificate_emitted {clientConfig serverConfig : Config}
    {expected : ByteArray} {client : State} {hello : ClientHello} {input : FlightMessage}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The client is waiting for the server's Certificate.
    (phase : client.phase = .serverCertificate)
    -- The client saved the ClientHello `hello`.
    (helloSaved : client.hello = some hello)
    -- The client's policy authenticates the server chain as `peer`.
    (authenticated : authenticate clientConfig (some expected) serverConfig.certificates = .ok peer)
    -- The server sent a nonempty certificate chain.
    (certNonempty : serverConfig.certificates ≠ [])
    -- The input reads as the server's encoded Certificate.
    (read : readMessage .handshake input = .ok (certificateMessage serverConfig)) :
    -- The client accepts the input and returns `next`.
    ∃ next, clientStep clientConfig expected client input = .ok next ∧
      -- The next phase waits for CertificateVerify.
      next.state.phase = .serverCertificateVerify ∧
      -- The next transcript appends the input bytes.
      next.state.transcript.bytes = client.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = client.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = client.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = client.negotiated ∧
      -- The authenticated server chain is saved.
      next.state.peerChain = serverConfig.certificates ∧
      -- The saved CertificateRequest is unchanged.
      next.state.request = client.request := by
  have appended : appendReceived client input = .ok
      { client with transcript :=
        { bytes := client.transcript.bytes ++ input.data,
          retried := client.transcript.retried } } := by
    have read' := read
    simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read'
    obtain ⟨_, _, decoded⟩ := read'
    simp only [appendReceived, liftWireError,
      append_eq_ok_of_not_retry _ _ _ decoded (by simp [certificateMessage, Message.isRetry]),
      Except.mapError, bind, Except.bind, pure, Except.pure]
  have chainEq :
      List.map ((fun x : CertificateEntry => x.data) ∘
        fun data : ByteArray => { data, extensions := [] })
        serverConfig.certificates = serverConfig.certificates := by
    induction serverConfig.certificates with
    | nil => rfl
    | cons head tail ih => simp [Function.comp_def]
  have authenticated' : authenticate clientConfig (some expected)
      (List.map ((fun x : CertificateEntry => x.data) ∘
        fun data : ByteArray => { data, extensions := [] })
        serverConfig.certificates) = .ok peer := by
    rw [chainEq]
    exact authenticated
  have forMPure : ∀ {α : Type} (xs : List α),
      List.forM xs (fun _ =>
        (pure PUnit.unit : Except EthLib.Networking.Quic.Tls.Handshake.Error PUnit)) = .ok () := by
    intro α xs
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      change (do
        pure PUnit.unit
        List.forM tail (fun _ : α => pure PUnit.unit)) =
          (Except.ok () : Except EthLib.Networking.Quic.Tls.Handshake.Error PUnit)
      rw [ih]
  have entriesChecked :
      List.forM
        (List.map (fun data : ByteArray =>
          ({ data, extensions := [] } : CertificateEntry)) serverConfig.certificates)
        (fun entry : CertificateEntry =>
          checkExtensions .certificate (some hello.extensions) entry.extensions) =
          .ok () := by
    simp [checkExtensions]
    simpa only [← List.forM_eq_forM] using (forMPure serverConfig.certificates)
  have appendedCert :
      appendReceived { client with peerChain := serverConfig.certificates } input = .ok
        { { client with peerChain := serverConfig.certificates } with transcript :=
          { bytes := client.transcript.bytes ++ input.data,
            retried := client.transcript.retried } } := by
    have read' := read
    simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read'
    obtain ⟨_, _, decoded⟩ := read'
    simp only [appendReceived, liftWireError,
      append_eq_ok_of_not_retry _ _ _ decoded (by simp [certificateMessage, Message.isRetry]),
      Except.mapError, bind, Except.bind, pure, Except.pure]
  let received : State := { client with transcript :=
    { bytes := client.transcript.bytes ++ input.data,
      retried := client.transcript.retried } }
  let nextState : State :=
    { phase := .serverCertificateVerify, transcript := received.transcript,
      hello := received.hello, retry := received.retry, negotiated := received.negotiated,
      peerChain := serverConfig.certificates, request := received.request }
  let next : Step := { state := nextState, output := [], completion := none }
  have certAccepted : clientStep clientConfig expected client input = .ok next := by
    simp only [clientStep, phase, read, bind, Except.bind]
    simp only [certificateMessage, saved, helloSaved]
    simp only [receiveCertificate, bind, Except.bind]
    simp [certNonempty, entriesChecked, authenticated, chainEq, appendedCert,
      received, next, nextState, ensure, Except.pure, Pure.pure]
  refine ⟨next, certAccepted, ?_⟩
  simp [next, nextState, received]

/-- A generated ClientHello offers the ALPN, transport-parameter and signature extensions. -/
theorem makeClientHello_offers {config : Config} {hello : ClientHello}
    (made : makeClientHello config = .ok hello) :
    ∃ alpn transport signature, alpn ∈ hello.extensions ∧ transport ∈ hello.extensions ∧
      signature ∈ hello.extensions ∧ alpn.kind = PayloadForm.alpn.type ∧
      transport.kind = PayloadForm.quicTransportParameters.type ∧
      signature.kind = PayloadForm.signatureAlgorithms.type := by
  simp only [makeClientHello, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨localShares, hlocal, extensions, hextensions, rfl⟩ := made
  simp [List.mapM, List.mapM.loop, encodedPayload, bind_ok_iff] at hextensions
  obtain ⟨version, hversion, groups, hgroups, algorithms, halgorithms, keyShares, hkeyShares,
    alpn, halpn, transport, htransport, rfl⟩ := hextensions
  have alpnKind := Agreement.encodedPayload_kind halpn
  have transportKind := Agreement.encodedPayload_kind htransport
  have signatureKind := Agreement.encodedPayload_kind halgorithms
  exact ⟨alpn, transport, algorithms, by simp, by simp, by simp, alpnKind, transportKind,
    signatureKind⟩

/-- A generated ClientHello advertises the configured signature schemes. -/
theorem offeredSignatureSchemes_makeClientHello {config : Config} {hello : ClientHello}
    (made : makeClientHello config = .ok hello) :
    offeredSignatureSchemes hello.extensions = .ok config.policy.signatureSchemes := by
  simp only [makeClientHello, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨localShares, hlocal, extensions, hextensions, rfl⟩ := made
  simp [List.mapM, List.mapM.loop, encodedPayload, bind_ok_iff] at hextensions
  obtain ⟨version, hversion, groups, hgroups, algorithms, halgorithms, keyShares, hkeyShares,
    alpn, halpn, transport, htransport, rfl⟩ := hextensions
  have versionKind := Agreement.encodedPayload_kind hversion
  have groupsKind := Agreement.encodedPayload_kind hgroups
  have algorithmsKind := Agreement.encodedPayload_kind halgorithms
  have algorithmsDecoded : decodePayload PayloadForm.signatureAlgorithms algorithms =
      .ok (.signatureAlgorithms config.policy.signatureSchemes) := by
    simpa [Payload.form, PayloadForm.type] using
      decodePayload_encodePayload (mapError_ok_iff.mp halgorithms)
  have signatureFind :
      List.find? (fun e => e.kind == PayloadForm.signatureAlgorithms.type)
        [version, groups, algorithms, keyShares, alpn, transport] = some algorithms := by
    simp [Payload.form, PayloadForm.type, versionKind, groupsKind, algorithmsKind]
  have algorithmsPayload :
      payload PayloadForm.signatureAlgorithms
          [version, groups, algorithms, keyShares, alpn, transport] =
        .ok (.signatureAlgorithms config.policy.signatureSchemes) := by
    simp [payload, extension, required, liftWireError, signatureFind, algorithmsDecoded,
      bind, Except.bind]
  simp [offeredSignatureSchemes, algorithmsPayload, bind, Except.bind]
  rfl


/-- A client decodes and checks the Finished emitted by the server. -/
theorem clientFinished_emitted
    {client : State} {certificateVerifyState : State} {finishedState : State}
    {input : FlightMessage} {savedNegotiated : Negotiated} {verifyValue : Vector UInt8 32}
    -- The client is waiting for the server's Finished.
    (_phase : client.phase = .serverFinished)
    -- The client's negotiated state is saved as `savedNegotiated`.
    (stored : client.negotiated = some savedNegotiated)
    -- The client transcript is the transcript before Finished.
    (transcript : client.transcript.bytes = certificateVerifyState.transcript.bytes)
    -- The server's Finished value is the expected verify data.
    (verify : Except.mapError (fun _x => Error.configuration)
      (finishedVerifyData savedNegotiated.secrets.serverHandshake
        certificateVerifyState.transcript.bytes) = .ok verifyValue)
    -- The server emitted the Finished message and resulting state.
    (emitted : emit certificateVerifyState .handshake
      (.finished (bytesOfVector verifyValue)) = .ok (finishedState, input))
    -- The emitted input fits the receiver's input bound.
    (small : input.data.size ≤ maxMessageSize) :
    -- The input decodes as the server's Finished value.
    readMessage .handshake input = .ok (.finished (bytesOfVector verifyValue)) ∧
      -- The client's Finished check accepts that value.
      checkFinished true client (bytesOfVector verifyValue) = .ok () := by
  have read := readMessage_emit_of_small emitted small
  have verify' := mapError_ok_iff.mp verify
  refine ⟨read, (checkFinished_eq_ok_iff true client (bytesOfVector verifyValue)).mpr ?_⟩
  refine ⟨savedNegotiated, verifyValue, stored, ?_, rfl⟩
  rw [transcript]
  exact verify'

/-- A client accepts a CertificateVerify whose signature checks on its saved transcript. -/
theorem clientCertificateVerify_emitted {clientConfig : Config} {expected : ByteArray}
    {client : State} {hello : ClientHello} {input : FlightMessage} {algorithm : CodePoint}
    {signature content : ByteArray} {offered : List CodePoint}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The client is waiting for the server's CertificateVerify.
    (phase : client.phase = .serverCertificateVerify)
    -- The client saved the ClientHello `hello`.
    (helloSaved : client.hello = some hello)
    -- The ClientHello offered the signature schemes `offered`.
    (offeredRead : offeredSignatureSchemes hello.extensions = .ok offered)
    -- The server's scheme was offered by the client.
    (algorithmMember : algorithm ∈ offered)
    -- The server's scheme is allowed by the client's policy.
    (policyMember : algorithm ∈ clientConfig.policy.signatureSchemes)
    -- The saved server chain authenticates as `peer`.
    (authenticated : authenticate clientConfig (some expected) client.peerChain = .ok peer)
    -- The signed content is the saved transcript's CertificateVerify input.
    (contentEq : certificateVerifyInput true client.transcript.hash = content)
    -- The signature verifies under the authenticated certificate.
    (verified :
      Crypto.verifyCertificateVerify algorithm peer.certificate.spki content signature = true)
    -- The input reads as that CertificateVerify.
    (read : readMessage .handshake input = .ok (.certificateVerify algorithm signature)) :
    -- The client accepts the input and returns `next`.
    ∃ next, clientStep clientConfig expected client input = .ok next ∧
      -- The next phase waits for Finished.
      next.state.phase = .serverFinished ∧
      -- The next transcript appends the input bytes.
      next.state.transcript.bytes = client.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = client.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = client.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = client.negotiated ∧
      -- The authenticated server chain is unchanged.
      next.state.peerChain = client.peerChain ∧
      -- The saved CertificateRequest is unchanged.
      next.state.request = client.request := by
  have appended : appendReceived client input = .ok
      { client with transcript :=
        { bytes := client.transcript.bytes ++ input.data,
          retried := client.transcript.retried } } := by
    have read' := read
    simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read'
    obtain ⟨_, _, decoded⟩ := read'
    simp only [appendReceived, liftWireError,
      append_eq_ok_of_not_retry _ _ _ decoded (by simp [Message.isRetry]),
      Except.mapError, bind, Except.bind, pure, Except.pure]
  let received : State := { client with transcript :=
    { bytes := client.transcript.bytes ++ input.data,
      retried := client.transcript.retried } }
  let nextState : State :=
    { phase := .serverFinished, transcript := received.transcript,
      hello := received.hello, retry := received.retry, negotiated := received.negotiated,
      peerChain := received.peerChain, request := received.request }
  let next : Step := { state := nextState, output := [], completion := none }
  have cvAccepted : clientStep clientConfig expected client input = .ok next := by
    simp [clientStep, phase, read, helloSaved, offeredRead, checkCertificateVerify,
      algorithmMember, policyMember, authenticated, contentEq, verified, appended, received,
      next, nextState, ensure, saved, bind, Except.bind, Except.pure, Pure.pure]
  refine ⟨next, cvAccepted, ?_⟩
  simp [next, nextState, received]

/-- A server emission supplies the CertificateVerify facts needed by the client lemma. -/
theorem clientCertificateVerify_step {clientConfig serverConfig : Config}
    {expected : ByteArray} {afterCert certificateState : State}
    {hello : ClientHello} {input : FlightMessage} {offered : List CodePoint}
    {peer : Libp2p.Tls.AuthenticatedPeer} {certificateVerifyState : State}
    -- The client configuration validates.
    (clientValid : validateConfig clientConfig = .ok ())
    -- The server configuration validates.
    (serverValid : validateConfig serverConfig = .ok ())
    -- The client is waiting for the server's CertificateVerify.
    (phase : afterCert.phase = .serverCertificateVerify)
    -- The client saved the ClientHello `hello`.
    (helloSaved : afterCert.hello = some hello)
    -- The ClientHello offered the server's signature schemes.
    (offeredRead : offeredSignatureSchemes hello.extensions = .ok offered)
    -- The server certificate chain authenticates as `peer`.
    (authenticated : authenticate clientConfig (some expected)
      serverConfig.certificates = .ok peer)
    -- The client saved the server certificate chain.
    (peerChain : afterCert.peerChain = serverConfig.certificates)
    -- The CertificateVerify transcript is the client's saved transcript.
    (transcript : afterCert.transcript.bytes = certificateState.transcript.bytes)
    -- The server emitted CertificateVerify and its resulting state.
    (emitted : sendCertificateVerify serverConfig true offered certificateState =
      .ok (certificateVerifyState, input))
    -- The emitted input fits the receiver's input bound.
    (small : input.data.size ≤ maxMessageSize) :
    -- The client accepts the emitted CertificateVerify.
    ∃ next, clientStep clientConfig expected afterCert input = .ok next ∧
      -- The next phase waits for Finished.
      next.state.phase = .serverFinished ∧
      -- The next transcript appends CertificateVerify.
      next.state.transcript.bytes = afterCert.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = afterCert.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = afterCert.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = afterCert.negotiated ∧
      -- The authenticated server chain is unchanged.
      next.state.peerChain = afterCert.peerChain ∧
      -- The saved CertificateRequest is unchanged.
      next.state.request = afterCert.request := by
  have hcv := emitted
  simp only [sendCertificateVerify, bind_ok_iff] at hcv
  obtain ⟨selectedAlgorithm, hselected, content, hsign, cvEmit⟩ := hcv
  have read : readMessage .handshake input =
      .ok (.certificateVerify selectedAlgorithm content) :=
    readMessage_emit_of_small cvEmit small
  have publicMatch := authenticated_publicKeyMatches serverValid authenticated
  let algorithm : CodePoint := selectedAlgorithm
  let signature : ByteArray := content
  have algorithmValue := select_signatureScheme_eq_of_validateConfig serverValid hselected
  have selectedAlgorithmEq : selectedAlgorithm = 0x0403 := by
    ext
    exact algorithmValue
  have algorithmEq : algorithm = 0x0403 := by
    simp [algorithm, selectedAlgorithmEq]
  have algorithmMember := select_signatureScheme_mem hselected
  have clientSchemes := validateConfig_signatureSchemes clientValid
  obtain ⟨clientHead, clientTail, clientListEq⟩ :=
    List.exists_cons_of_ne_nil clientSchemes.1
  have clientHeadValue := clientSchemes.2 clientHead (by rw [clientListEq]; simp)
  have clientHeadEq : clientHead = algorithm := by
    ext
    omega
  have policyMember : algorithm ∈ clientConfig.policy.signatureSchemes := by
    rw [clientListEq, clientHeadEq]
    simp
  let cvContent := certificateVerifyInput true certificateState.transcript.hash
  have signedAlgorithm : Crypto.signCertificateVerify 0x0403 serverConfig.signingKey cvContent =
      .ok signature := by
    have signed := mapError_ok_iff.mp hsign
    simpa [cvContent, algorithm, signature, selectedAlgorithmEq] using signed
  obtain ⟨signingSecret, signingPoint, signingKey, signingPublic, signingPointEq⟩ :=
    publicKeyMatches_fields publicMatch
  have signingPublic' : Libp2p.Tls.readP256 peer.certificate.spki =
      .ok (EthLib.Cryptography.Secp256r1.Point.mul signingSecret .generator) := by
    rw [signingPointEq] at signingPublic
    exact signingPublic
  have verified : Crypto.verifyCertificateVerify 0x0403 peer.certificate.spki cvContent
      signature = true :=
    Crypto.verifyCertificateVerify_signCertificateVerify serverConfig.signingKey cvContent
      signature peer.certificate.spki signingSecret signingKey signingPublic' signedAlgorithm
  have contentEq : certificateVerifyInput true afterCert.transcript.hash = cvContent := by
    change certificateVerifyInput true
        (EthLib.Cryptography.Hash.Sha256.hash32 afterCert.transcript.bytes) =
      certificateVerifyInput true
        (EthLib.Cryptography.Hash.Sha256.hash32 certificateState.transcript.bytes)
    rw [transcript]
  have authenticatedAfterCert :
      authenticate clientConfig (some expected) afterCert.peerChain = .ok peer := by
    rw [peerChain]
    exact authenticated
  obtain ⟨next, accepted, nextPhase, nextTranscript, nextHello, nextRetry,
    nextNegotiated, nextPeerChain, nextRequest⟩ := clientCertificateVerify_emitted
      (client := afterCert) (hello := hello) (input := input)
      (algorithm := algorithm) (signature := signature) (content := cvContent)
      phase helloSaved offeredRead algorithmMember policyMember authenticatedAfterCert
      contentEq (by simpa [algorithmEq] using verified) read
  exact ⟨next, accepted, nextPhase, nextTranscript, nextHello, nextRetry,
    nextNegotiated, nextPeerChain, nextRequest⟩
