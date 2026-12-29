module

public import EthLib.Networking.Proofs.Quic.Tls.Agreement

/-!
# Proof: a client accepts the server's TLS flight

The server answers a fresh client with its whole flight and no HelloRetryRequest.

Each message fits the input bound, and the client's policy authenticates the server's chain.

A client that accepts the ServerHello then accepts the next four messages in turn.

The server's Finished then passes the client's check.

The client's own flight and an active attacker are out of scope.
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
private theorem emit_transcript_and_negotiated_of_not_retry
    {state after : State} {level : Level} {message : Message} {output : FlightMessage}
    (not_retry : message.isRetry = false)
    (emitted : emit state level message = .ok (after, output)) :
    after.transcript.bytes = state.transcript.bytes ++ output.data ∧
      after.negotiated = state.negotiated := by
  rw [emit_eq_of_not_retry not_retry emitted]
  exact ⟨rfl, rfl⟩

/-- Receiving a message other than a retry succeeds and extends the transcript. -/
theorem appendReceived_of_read {state : State} {level : Level}
    {input : FlightMessage} {message : Message}
    (read : readMessage level input = .ok message) (not_retry : message.isRetry = false) :
    appendReceived state input = .ok { state with transcript :=
      { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried } } := by
  simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read
  obtain ⟨_, _, decoded⟩ := read
  simp only [appendReceived, liftWireError, append_eq_ok_of_not_retry _ _ _ decoded not_retry,
    Except.mapError, bind, Except.bind, pure, Except.pure]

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
  simp only [clientServerHello, not_retry, retry_none, ↓reduceIte, bind_ok_iff, pure,
    Except.pure] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, payload, hpayload, rest⟩ := accepted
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
private theorem clientServerHello_transcript {config : Config} {state : State}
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
    exact appendReceived_of_read read (by simp [Message.isRetry])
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

/-- A validated configuration lists a signature scheme, and each one is 0x0403.

0x0403 is `ecdsa_secp256r1_sha256` (RFC 9846 §4.3.3), the only scheme with a backend here. -/
theorem validateConfig_signatureSchemes {config : Config}
    (accepted : validateConfig config = .ok ()) :
    -- The policy lists at least one signature scheme,
    config.policy.signatureSchemes ≠ [] ∧
      -- and each one it lists is 0x0403.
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
  unfold select required at selected
  cases hfind : List.find? (fun value => value ∈ offered) config.policy.signatureSchemes with
  | none => simp [hfind] at selected
  | some value =>
    simp only [hfind] at selected
    cases Except.ok.inj selected
    exact (validateConfig_signatureSchemes valid).2 _ (List.mem_of_find?_eq_some hfind)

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

/-- The leaf a client authenticates in a validated server's chain matches its signing key. -/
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

/-- The leaf a listener authenticates in a validated client chain matches its signing key. -/
theorem authenticated_publicKeyMatches_none {config clientConfig : Config}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    (valid : validateConfig config = .ok ())
    (auth : authenticate clientConfig none config.certificates = .ok peer) :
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
  obtain ⟨remote, hremote, rest⟩ := auth'
  obtain ⟨_, _, same⟩ := rest
  cases same
  have remote' : Libp2p.Tls.authenticate clientConfig.policy.certificates clientConfig.now
      config.certificates = .ok peer := mapError_ok_iff.mp hremote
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
    exact appendReceived_of_read read (by simp [Message.isRetry])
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
  -- Authentication rejects an empty chain.
  have certNonempty : serverConfig.certificates ≠ [] := by
    intro empty
    rw [empty] at authenticated
    simp [authenticate, Libp2p.Tls.authenticatePeer, Libp2p.Tls.authenticate, bind,
      Except.bind, Except.mapError] at authenticated
  have chainEq :
      List.map ((fun x : CertificateEntry => x.data) ∘
        fun data : ByteArray => { data, extensions := [] })
        serverConfig.certificates = serverConfig.certificates := by
    simp [Function.comp_def]
  have entriesChecked :
      List.forM
        (List.map (fun data : ByteArray =>
          ({ data, extensions := [] } : CertificateEntry)) serverConfig.certificates)
        (fun entry : CertificateEntry =>
          checkExtensions .certificate (some hello.extensions) entry.extensions) =
          .ok () := by
    simp [checkExtensions, List.forM_map]
    induction serverConfig.certificates with
    | nil => rfl
    | cons _ _ _ => simp_all [List.forM_cons]
  have appendedCert :
      appendReceived { client with peerChain := serverConfig.certificates } input = .ok
        { { client with peerChain := serverConfig.certificates } with transcript :=
          { bytes := client.transcript.bytes ++ input.data,
            retried := client.transcript.retried } } := by
    exact appendReceived_of_read read (by simp [certificateMessage, Message.isRetry])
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
private theorem makeClientHello_offers {config : Config} {hello : ClientHello}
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
    exact appendReceived_of_read read (by simp [Message.isRetry])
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

/-- A client accepts the CertificateVerify that a validated, authenticated server emits. -/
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
  exact clientCertificateVerify_emitted
      (client := afterCert) (hello := hello) (input := input)
      (algorithm := algorithm) (signature := signature) (content := cvContent)
      phase helloSaved offeredRead algorithmMember policyMember authenticatedAfterCert
      contentEq (by simpa [algorithmEq] using verified) read

/-- A fresh client accepts four server-flight messages and checks Finished. -/
theorem serverFlight_accepted_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer : Step} {serverState : State}
    {clientHello serverHello ee cr cert cv fin : FlightMessage}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts with the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- The server sends exactly ServerHello through Finished.
    (serverOutput : serverAnswer.output = [serverHello, ee, cr, cert, cv, fin])
    -- Every emitted message fits the receiver's input bound.
    (serverOutput_small : ∀ message ∈ serverAnswer.output, message.data.size ≤ maxMessageSize)
    -- The client's certificate policy authenticates the server chain as `peer`.
    (authenticated : authenticate clientConfig (some expected) serverConfig.certificates = .ok peer)
    -- The client accepts `serverHello` with the result `clientAnswer`.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer) :
    -- The witnesses are the client's steps on four messages and the Finished value.
    ∃ afterEe afterCr afterCert afterCv value,
      -- The client accepts EncryptedExtensions from the state after ServerHello.
      clientStep clientConfig expected clientAnswer.state ee = .ok afterEe ∧
      -- The client accepts CertificateRequest after EncryptedExtensions.
      clientStep clientConfig expected afterEe.state cr = .ok afterCr ∧
      -- The client accepts Certificate after CertificateRequest.
      clientStep clientConfig expected afterCr.state cert = .ok afterCert ∧
      -- The client accepts CertificateVerify after Certificate.
      clientStep clientConfig expected afterCert.state cv = .ok afterCv ∧
      -- CertificateVerify leaves the client waiting for server Finished.
      afterCv.state.phase = .serverFinished ∧
      -- The client saves the authenticated server chain.
      afterCv.state.peerChain = serverConfig.certificates ∧
      -- The transcript is ClientHello through CertificateVerify, in order.
      afterCv.state.transcript.bytes =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ∧
      -- Finished decodes to `value`.
      readMessage .handshake fin = .ok (.finished value) ∧
      -- The client's Finished check accepts `value`.
      checkFinished true afterCv.state value = .ok () := by
  have clientStarted' := clientStarted_ok
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted'
  obtain ⟨_, clientValid, hello, made, emitted, hemitted, rfl⟩ := clientStarted'
  have sentEq : emitted.2 = clientHello := by simpa using clientSent
  subst sentEq
  have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello)
    (not_retry := by simp [Message.isRetry]) hemitted
  have clientTranscript : emitted.1.transcript.bytes = emitted.2.data := by
    rw [clientStateEq]
    simp [initialState]
  have clientValidUnit : validateConfig clientConfig = .ok () := by simpa using clientValid
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted'
  obtain ⟨_, serverValid, _, notRetryRandom, rfl⟩ := serverStarted'
  have serverValidUnit : validateConfig serverConfig = .ok () := by simpa using serverValid
  have serverSent : serverAnswer.output.head? = some serverHello := by
    simp [serverOutput]
  have agreement := Agreement.handshake_agree_of_start clientStarted_ok clientSent serverStarted
    serverAccepted serverSent clientAccepted
  have serverAccepted' := serverAccepted
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted'
  obtain ⟨message, hread, serverRest⟩ := serverAccepted'
  cases readMessage_emit hemitted hread
  have clientPhase : emitted.1.phase = .serverHello := by rw [clientStateEq]; rfl
  have clientRetry : emitted.1.retry = none := by rw [clientStateEq]; rfl
  have clientAccepted' := clientAccepted
  simp only [clientStep, clientPhase, bind_ok_iff] at clientAccepted'
  obtain ⟨clientMessage, hclientRead, clientRest⟩ := clientAccepted'
  rcases Agreement.serverClientHello_cases rfl serverRest with
    ⟨keyShares, suite, group, share, received, hkeyShares, hfound, hreceived, hflight⟩ |
    ⟨serverNegotiated, retry, prior, sent, hrandom, hemitRetry, houtput⟩
  · cases clientMessage with
    | serverHello server =>
      obtain ⟨_, _, serverRandom, _, _, _⟩ := serverHello_fields hflight serverSent hclientRead
      have notRetry : server.random ≠ retryRandom := serverRandom ▸ notRetryRandom
      have serverConfigNotRetry : serverConfig.random ≠ retryRandom := by
        intro same
        exact notRetry (serverRandom.trans same)
      obtain ⟨serverInput, flightNegotiated, hserverInput, flightNegotiatedState,
        _, _, _, serverShared, serverSecret, serverInitial,
        serverEphemeral, serverComputed, serverSharedEq, serverKeySchedule,
        serverHandshakeEq, _, _, serverServerHandshakeEq⟩ :=
        Agreement.serverFlight_handshake_fields hflight
      have no_retry : ¬ (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
          retry.random = retryRandom ∧ clientAnswer.state.negotiated = none ∧
          serverAnswer.state.negotiated = none) := by
        rintro ⟨_, _, _, _, hserverNone⟩
        have contradiction : (none : Option Negotiated) = some flightNegotiated :=
          hserverNone.symm.trans flightNegotiatedState
        simp at contradiction
      obtain ⟨clientNegotiated, serverNegotiated, hclientNegotiated, hserverNegotiated,
        _, _, _, hClientTranscript, hServerTranscript,
        _, _, _, hServerHandshake⟩ := agreement.resolve_right no_retry
      have serverNegotiatedEq : serverNegotiated = flightNegotiated := by
        apply Option.some.inj
        exact hserverNegotiated.symm.trans flightNegotiatedState
      have serverInputEq : serverInput = serverHello := by
        apply Option.some.inj
        exact hserverInput.symm.trans serverSent
      subst serverInput
      have receivedTranscript : received.transcript.bytes = emitted.2.data := by
        have receivedState := appendReceived_eq_of_read hread (by simp [Message.isRetry])
          hreceived
        rw [receivedState]
        simp
      have helloAgreement : clientNegotiated.helloTranscript = serverNegotiated.helloTranscript :=
        hClientTranscript.trans hServerTranscript.symm
      have helloTranscriptEq : emitted.1.transcript.bytes ++ serverHello.data =
          flightNegotiated.helloTranscript := by
        calc
          emitted.1.transcript.bytes ++ serverHello.data =
              emitted.2.data ++ serverHello.data := by rw [clientTranscript]
          _ = clientNegotiated.helloTranscript := hClientTranscript.symm
          _ = serverNegotiated.helloTranscript := helloAgreement
          _ = flightNegotiated.helloTranscript := by rw [serverNegotiatedEq]
      have serverTranscriptValue : flightNegotiated.helloTranscript =
          emitted.2.data ++ serverHello.data := by
        rw [← helloTranscriptEq, clientTranscript]
      obtain ⟨serverSecretEmission, serverSharedEmission, _, serverHelloExtensions, eeEncoded,
        requestExtensions, offered,
        serverHelloState, eeState, requestState, certificateState, certificateVerifyState,
        finishedState, boundaryState, serverHelloMessage, eeMessage, requestMessage,
        certificateMessageValue, certificateVerifyMessage, finishedMessage, negotiatedState,
        hserverSecretEmission, hserverSharedEmission, _, _, hserverHelloEmission, hnegotiatedState,
        heeEncoded, heeEmission, hrequestEncoded, hrequestEmission, hcertificateEmission,
        offeredRead, hcertificateVerifyEmission, hfinishedEmission, hboundary,
        outputsEq, stateEq⟩ := Agreement.serverFlight_emissions hflight
      have outputEq :
          [serverHelloMessage, eeMessage, requestMessage, certificateMessageValue,
            certificateVerifyMessage, finishedMessage] =
            [serverHello, ee, cr, cert, cv, fin] := by
        rw [← serverOutput]
        exact outputsEq.symm
      cases outputEq
      have eeRead : readMessage .handshake ee = .ok (.encryptedExtensions eeEncoded) :=
        readMessage_emit_of_small heeEmission
          (serverOutput_small ee (by simp [serverOutput]))
      let request : CertificateRequest :=
        { context := .empty, extensions := requestExtensions }
      have crRead : readMessage .handshake cr = .ok (.certificateRequest request) := by
        simpa [request] using readMessage_emit_of_small hrequestEmission
          (serverOutput_small cr (by simp [serverOutput]))
      have certRead : readMessage .handshake cert = .ok (certificateMessage serverConfig) :=
        readMessage_emit_of_small hcertificateEmission
          (serverOutput_small cert (by simp [serverOutput]))
      have clientHelloRest :
          clientServerHello clientConfig emitted.1 server serverHello =
            .ok clientAnswer := by simpa using clientRest
      have clientHelloInputs := clientServerHello_inputs notRetry clientRetry clientHelloRest
      have clientHelloTranscript := clientServerHello_transcript notRetry clientRetry
        hclientRead clientHelloRest
      obtain ⟨alpnExtension, transportExtension, _, alpnMember, transportMember, _, alpnKind,
        transportKind, _⟩ := makeClientHello_offers made
      have offerAlpn : ∃ ext, ext ∈ hello.extensions ∧
          ext.kind = PayloadForm.alpn.type := ⟨alpnExtension, alpnMember, alpnKind⟩
      have offerTransport : ∃ ext, ext ∈ hello.extensions ∧
          ext.kind = PayloadForm.quicTransportParameters.type :=
        ⟨transportExtension, transportMember, transportKind⟩
      have helloSaved : clientAnswer.state.hello = some hello := by
        rw [clientHelloInputs.2.1, clientStateEq]
      obtain ⟨afterEe, eeAccepted, eePhase, eeTranscript, eeHello, eeRetry,
        eeNegotiated, eePeerChain, eeRequest⟩ := clientEncryptedExtensions_emitted
        helloSaved offerAlpn offerTransport heeEncoded eeRead
      have stepEe :
          clientStep clientConfig expected clientAnswer.state ee = .ok afterEe := by
        simp [clientStep, clientHelloInputs.1, eeRead, eeAccepted, bind, Except.bind]
      obtain ⟨afterCr, crAccepted, crPhase, crTranscript, crHello, crRetry,
        crNegotiated, crPeerChain, crRequest⟩ := clientCertificateRequest_emitted
        (client := afterEe.state) clientValidUnit serverValidUnit hrequestEncoded rfl rfl crRead
      have stepCr :
          clientStep clientConfig expected afterEe.state cr = .ok afterCr := by
        simp [clientStep, eePhase, crRead, crAccepted, bind, Except.bind]
      have crHelloSaved : afterCr.state.hello = some hello := by
        rw [crHello, eeHello, helloSaved]
      obtain ⟨afterCert, certAccepted, certPhase, certTranscript, certHello, certRetry,
        certNegotiated, certPeerChain, certRequest⟩ := clientCertificate_emitted
        crPhase crHelloSaved authenticated certRead
      have stepCert :
          clientStep clientConfig expected afterCr.state cert = .ok afterCert := certAccepted
      have serverHelloFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [Message.isRetry, serverConfigNotRetry]) hserverHelloEmission
      have serverHelloTranscript' : serverHelloState.transcript.bytes =
          emitted.2.data ++ serverHello.data := by
        simpa [receivedTranscript] using serverHelloFields.1
      have negotiatedTranscript : negotiatedState.transcript.bytes =
          serverHelloState.transcript.bytes := by
        have h := hnegotiatedState
        simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        rfl
      have eeFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [Message.isRetry]) heeEmission
      have eeServerTranscript : eeState.transcript.bytes =
          negotiatedState.transcript.bytes ++ ee.data := eeFields.1
      have requestFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [Message.isRetry]) hrequestEmission
      have requestServerTranscript : requestState.transcript.bytes =
          eeState.transcript.bytes ++ cr.data := requestFields.1
      have certificateFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [certificateMessage, Message.isRetry]) hcertificateEmission
      have certificateServerTranscript : certificateState.transcript.bytes =
          requestState.transcript.bytes ++ cert.data := certificateFields.1
      have clientServerTranscript : clientAnswer.state.transcript.bytes =
          serverHelloState.transcript.bytes := by
        calc
          clientAnswer.state.transcript.bytes =
              emitted.1.transcript.bytes ++ serverHello.data := clientHelloTranscript
          _ = emitted.2.data ++ serverHello.data := by rw [clientTranscript]
          _ = serverHelloState.transcript.bytes := serverHelloTranscript'.symm
      have afterCertTranscript : afterCert.state.transcript.bytes =
          clientAnswer.state.transcript.bytes ++ ee.data ++
            cr.data ++ cert.data := by
        rw [certTranscript, crTranscript, eeTranscript]
      have serverCertTranscript : certificateState.transcript.bytes =
          serverHelloState.transcript.bytes ++ ee.data ++
            cr.data ++ cert.data := by
        calc
          certificateState.transcript.bytes =
              requestState.transcript.bytes ++ cert.data :=
            certificateServerTranscript
          _ = eeState.transcript.bytes ++ cr.data ++
              cert.data := by rw [requestServerTranscript]
          _ = negotiatedState.transcript.bytes ++ ee.data ++
              cr.data ++ cert.data := by
            rw [eeServerTranscript]
          _ = serverHelloState.transcript.bytes ++ ee.data ++
              cr.data ++ cert.data := by
            rw [negotiatedTranscript]
      have transcriptEq : afterCert.state.transcript.bytes = certificateState.transcript.bytes := by
        rw [afterCertTranscript, clientServerTranscript, serverCertTranscript]
      have certHelloSaved : afterCert.state.hello = some hello := certHello.trans crHelloSaved
      obtain ⟨afterCv, cvAccepted, cvPhase, cvTranscript, cvHello, cvRetry,
        cvNegotiated, cvPeerChain, cvRequest⟩ := clientCertificateVerify_step
        (clientValid := clientValidUnit) (serverValid := serverValidUnit)
        certPhase certHelloSaved offeredRead authenticated certPeerChain transcriptEq
        hcertificateVerifyEmission
        (serverOutput_small cv (by simp [serverOutput]))
      have stepCv :
          clientStep clientConfig expected afterCert.state cv = .ok afterCv := cvAccepted
      have serverSecretEq : serverSecretEmission = serverSecret := by
        exact Except.ok.inj (hserverSecretEmission.symm.trans serverEphemeral)
      have serverSharedEq' : serverSharedEmission = serverShared := by
        rw [serverSecretEq] at hserverSharedEmission
        exact Except.ok.inj (hserverSharedEmission.symm.trans serverComputed)
      have serverHelloToNegotiated : serverHelloState.transcript.bytes =
          flightNegotiated.helloTranscript := by
        exact serverHelloTranscript'.trans serverTranscriptValue.symm
      obtain ⟨initialSecrets, hinitial, negotiatedFields⟩ :=
        negotiate_negotiated hnegotiatedState
      have initialSchedule' : keySchedule (bytesOfVector serverShared)
          serverHelloState.transcript.bytes ByteArray.empty = .ok initialSecrets := by
        simpa [serverSharedEq'] using hinitial
      have serverKeySchedule' := serverKeySchedule
      rw [← serverHelloToNegotiated] at serverKeySchedule'
      have initialEq : serverInitial = initialSecrets := by
        exact Except.ok.inj (serverKeySchedule'.symm.trans initialSchedule')
      have clientInitialHandshake :
          clientNegotiated.secrets.serverHandshake = initialSecrets.serverHandshake := by
        calc
          clientNegotiated.secrets.serverHandshake = serverNegotiated.secrets.serverHandshake :=
            hServerHandshake
          _ = flightNegotiated.secrets.serverHandshake := by rw [serverNegotiatedEq]
          _ = serverInitial.serverHandshake := serverServerHandshakeEq.symm
          _ = initialSecrets.serverHandshake := by rw [initialEq]
      have hEeNegotiated : eeState.negotiated = negotiatedState.negotiated := eeFields.2
      have hRequestNegotiated : requestState.negotiated = eeState.negotiated := requestFields.2
      have hCertificateNegotiated : certificateState.negotiated =
          requestState.negotiated := certificateFields.2
      have hCertificateVerifyNegotiated :=
        sendCertificateVerify_negotiated hcertificateVerifyEmission
      have certificateVerifyNegotiatedEq :
          certificateVerifyState.negotiated = negotiatedState.negotiated :=
        hCertificateVerifyNegotiated.trans
          (hCertificateNegotiated.trans (hRequestNegotiated.trans hEeNegotiated))
      have hfinished := hfinishedEmission
      simp only [sendFinished, bind_ok_iff] at hfinished
      obtain ⟨savedNegotiated, hsaved, verifyValue, hverifyValue, finishedEmit⟩ := hfinished
      have savedOption := (saved_eq_ok_iff _ _).mp hsaved
      have sameOption : some savedNegotiated = negotiatedState.negotiated :=
        savedOption.symm.trans certificateVerifyNegotiatedEq
      have savedOption' := sameOption.trans negotiatedFields
      have savedHandshake : savedNegotiated.secrets.serverHandshake =
          initialSecrets.serverHandshake := by
        have fieldEq := congrArg (fun value : Option Negotiated =>
          value.map (fun n => n.secrets.serverHandshake)) savedOption'
        exact Option.some.inj fieldEq
      have afterCvNegotiated : afterCv.state.negotiated = some clientNegotiated := by
        calc
          afterCv.state.negotiated = afterCert.state.negotiated := cvNegotiated
          _ = afterCr.state.negotiated := certNegotiated
          _ = afterEe.state.negotiated := crNegotiated
          _ = clientAnswer.state.negotiated := eeNegotiated
          _ = _ := hclientNegotiated
      have hcv := hcertificateVerifyEmission
      simp only [sendCertificateVerify, bind_ok_iff] at hcv
      obtain ⟨_, _, _, _, cvEmit⟩ := hcv
      have certificateVerifyServerFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [Message.isRetry]) cvEmit
      have certificateVerifyServerTranscript : certificateVerifyState.transcript.bytes =
          certificateState.transcript.bytes ++ cv.data := certificateVerifyServerFields.1
      have afterCvTranscript : afterCv.state.transcript.bytes =
          certificateVerifyState.transcript.bytes := by
        calc
          afterCv.state.transcript.bytes =
              afterCert.state.transcript.bytes ++ cv.data := cvTranscript
          _ = certificateState.transcript.bytes ++ cv.data := by
            rw [transcriptEq]
          _ = certificateVerifyState.transcript.bytes := certificateVerifyServerTranscript.symm
      have clientSavedHandshake : clientNegotiated.secrets.serverHandshake =
          savedNegotiated.secrets.serverHandshake := by
        exact clientInitialHandshake.trans savedHandshake.symm
      have finRead : readMessage .handshake fin = .ok (.finished (bytesOfVector verifyValue)) :=
        readMessage_emit_of_small finishedEmit (serverOutput_small fin (by simp [serverOutput]))
      have finishedChecked : checkFinished true afterCv.state (bytesOfVector verifyValue) =
          .ok () := by
        refine (checkFinished_eq_ok_iff _ _ _).mpr
          ⟨clientNegotiated, verifyValue, afterCvNegotiated, ?_, rfl⟩
        rw [afterCvTranscript, clientSavedHandshake]
        exact mapError_ok_iff.mp hverifyValue
      refine ⟨afterEe, afterCr, afterCert, afterCv, bytesOfVector verifyValue, stepEe,
        stepCr, stepCert, stepCv, cvPhase, cvPeerChain.trans certPeerChain, ?_, finRead,
        finishedChecked⟩
      rw [cvTranscript, certTranscript, crTranscript, eeTranscript, clientHelloTranscript,
        clientTranscript]
    | _ => simp at clientRest
  · simp [serverOutput] at houtput

end EthLib.Networking.Proofs.Quic.Tls.ServerFlight
