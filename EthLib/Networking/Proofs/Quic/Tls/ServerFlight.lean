module

public import EthLib.Networking.Proofs.Quic.Tls.Agreement
import EthLib.Networking.Proofs.Quic.Tls

/-!
# Proof: a client accepts the server's TLS flight

The server answers a fresh client with its whole flight and no HelloRetryRequest.

Each message fits the input bound, and the client's policy authenticates the server's chain.

The client accepts the ServerHello and the next four messages, and the server's Finished passes.

Certificate, CertificateVerify and Finished encode, and either role sends the last two.

An active attacker is out of scope.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.ServerFlight

open EthLib
open EthLib.Base
open EthLib.Cryptography
open EthLib.Cryptography.Hash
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

/-- A validated configuration has a backend for each suite and group, and a key for each group. -/
theorem validateConfig_algorithms {config : Config} (valid : validateConfig config = .ok ()) :
    -- Each cipher suite has a SHA-256 transcript here.
    (∀ suite ∈ config.policy.cipherSuites, supportedSuite suite = true) ∧
      -- Each group has an ECDHE backend here and an ephemeral key.
      (∀ group ∈ config.policy.groups, supportedGroup group = true ∧
        ∃ secret, ephemeral config group = .ok secret) ∧
      -- The initial shares follow the order of the groups, with at most one per group.
      config.initialShares.Sublist config.policy.groups ∧ config.initialShares.Nodup := by
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff, pure, Except.pure] at valid
  obtain ⟨_, _, _, ⟨suites, groups, _⟩, _, ⟨sublist, _, unique, _⟩, _, keys, _⟩ := valid
  refine ⟨List.all_eq_true.mp suites, fun group member => ⟨List.all_eq_true.mp groups _ member, ?_⟩,
    sublist, by simpa using unique⟩
  obtain ⟨secret, found, _⟩ := bind_ok_iff.mp (forM_ok_iff.mp keys group member)
  exact ⟨secret, found⟩

/-- A selected signature scheme in a validated configuration is 0x0403. -/
private theorem select_signatureScheme_eq_of_validateConfig {config : Config}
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
private theorem publicKeyMatches_fields {key : Vector UInt8 32} {spki : ByteArray}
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

/-- A validated configuration holds one certificate, and a signing key in `[1, n - 1]`. -/
theorem validateConfig_credentials {config : Config} (valid : validateConfig config = .ok ()) :
    ∃ certificate key, config.certificates = [certificate] ∧ 1 ≤ certificate.size ∧
      Crypto.readScalar config.signingKey .privateKey = .ok key := by
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff, pure, Except.pure] at valid
  obtain ⟨_, _, _, _, _, _, _, _, peer, authenticated, _, _, _, _, keyMatches⟩ := valid
  obtain ⟨certificate, _, chain, parsed, _⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticate_ok_iff.mp (mapError_ok_iff.mp authenticated)
  obtain ⟨key, _, read, _⟩ := publicKeyMatches_fields keyMatches
  refine ⟨certificate, key, chain, Nat.one_le_iff_ne_zero.mpr fun empty => ?_, read⟩
  -- Zero bytes hold no DER value, so they read as no certificate.
  obtain rfl := ByteArray.size_eq_zero_iff.mp empty
  have rejected : Libp2p.Tls.readCertificate .empty = .error (.der (.truncated 2 0)) := rfl
  simp [rejected] at parsed

/-- The leaf a peer authenticates in a validated endpoint's chain matches its signing key. -/
theorem authenticated_publicKeyMatches {config peerConfig : Config} {expected : Option ByteArray}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    (valid : validateConfig config = .ok ())
    (auth : authenticate peerConfig expected config.certificates = .ok peer) :
    Crypto.publicKeyMatches config.signingKey peer.certificate.spki = true := by
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff, pure, Except.pure] at valid
  obtain ⟨_, _, _, _, _, _, _, _, own, hown, _, _, _, _, keyMatches⟩ := valid
  -- Both the listener and the dialer run the libp2p authentication on the chain.
  have remote : Libp2p.Tls.authenticate peerConfig.policy.certificates peerConfig.now
      config.certificates = .ok peer := by
    simp only [authenticate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at auth
    obtain ⟨_, hremote, _, _, rfl⟩ := auth
    cases expected with
    | none => exact mapError_ok_iff.mp hremote
    | some id =>
      have checked := mapError_ok_iff.mp hremote
      simp only [Libp2p.Tls.authenticatePeer, bind_ok_iff, ensure_ok_iff, pure, Except.pure]
        at checked
      obtain ⟨_, hauth, _, _, same⟩ := checked
      cases same
      exact hauth
  -- The leaf parses the same way for both policies, so both read one certificate.
  obtain ⟨_, cert, chain, parsed, sameCert⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticate_ok_iff.mp remote
  obtain ⟨_, cert', chain', parsed', sameCert'⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticate_ok_iff.mp (mapError_ok_iff.mp hown)
  rw [chain] at chain'
  cases chain'
  rw [parsed] at parsed'
  cases parsed'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, samePeer⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticateCertificate_ok_iff.mp sameCert
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sameOwn⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticateCertificate_ok_iff.mp sameCert'
  rw [← samePeer]
  rw [← sameOwn] at keyMatches
  exact keyMatches

/-- A selected signature scheme was present in the peer's offered list. -/
private theorem select_signatureScheme_mem {offered : List Wire.CodePoint}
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

/-- A validated policy lists 0x0403, ECDSA with secp256r1 and SHA-256, RFC 9846 §4.3.3. -/
theorem mem_signatureSchemes_of_validateConfig {config : Config}
    (valid : validateConfig config = .ok ()) :
    (0x0403 : Wire.CodePoint) ∈ config.policy.signatureSchemes := by
  obtain ⟨nonempty, onlyP256⟩ := validateConfig_signatureSchemes valid
  obtain ⟨scheme, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  have same : scheme = 0x0403 := by
    ext
    exact onlyP256 scheme member
  exact same ▸ member

/-- Two validated policies select 0x0403, the only signature scheme with a backend here. -/
theorem select_signatureSchemes_eq_ok_of_validateConfig {config peerConfig : Config}
    (valid : validateConfig config = .ok ()) (peerValid : validateConfig peerConfig = .ok ()) :
    select config.policy.signatureSchemes peerConfig.policy.signatureSchemes = .ok 0x0403 := by
  refine (required_eq_ok_iff ..).mpr ?_
  cases found : config.policy.signatureSchemes.find?
      (fun value => value ∈ peerConfig.policy.signatureSchemes) with
  | none =>
    have absent := List.find?_eq_none.mp found _ (mem_signatureSchemes_of_validateConfig valid)
    simp [mem_signatureSchemes_of_validateConfig peerValid] at absent
  | some value =>
    exact congrArg some (Fin.ext
      ((validateConfig_signatureSchemes valid).2 _ (List.mem_of_find?_eq_some found)))

/-- A validated endpoint's CertificateVerify verifies under the leaf that its peer authenticates. -/
theorem sendCertificateVerify_verifies {config peerConfig : Config}
    {expected : Option ByteArray} {server : Bool} {offered : List Wire.CodePoint}
    {state after : State} {output : FlightMessage} {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The sender's configuration validates.
    (valid : validateConfig config = .ok ())
    -- The peer authenticates the sender's chain as `peer`.
    (authenticated : authenticate peerConfig expected config.certificates = .ok peer)
    -- The sender emits CertificateVerify.
    (sent : sendCertificateVerify config server offered state = .ok (after, output)) :
    -- The message carries the offered scheme 0x0403 and some signature.
    ∃ signature, (0x0403 : Wire.CodePoint) ∈ offered ∧
      -- The sender emits that message from `state`.
      emit state .handshake (.certificateVerify 0x0403 signature) = .ok (after, output) ∧
      -- The signature verifies on the sender's transcript under the authenticated leaf.
      Crypto.verifyCertificateVerify 0x0403 peer.certificate.spki
        (certificateVerifyInput server state.transcript.hash) signature = true := by
  simp only [sendCertificateVerify, bind_ok_iff] at sent
  obtain ⟨algorithm, selected, signature, signed, emitted⟩ := sent
  have algorithmEq : algorithm = 0x0403 := by
    ext
    exact select_signatureScheme_eq_of_validateConfig valid selected
  subst algorithmEq
  obtain ⟨secret, _, key, leafPoint, pointEq⟩ :=
    publicKeyMatches_fields (authenticated_publicKeyMatches valid authenticated)
  rw [pointEq] at leafPoint
  exact ⟨signature, select_signatureScheme_mem selected, emitted,
    Crypto.verifyCertificateVerify_signCertificateVerify config.signingKey _ signature
      peer.certificate.spki secret key leafPoint (mapError_ok_iff.mp signed)⟩

/-- An endpoint saves a peer's encoded chain that its policy authenticates. -/
theorem receiveCertificate_certificateMessage {config peerConfig : Config}
    {expected : Option ByteArray} {offered : List Extension} {state : State}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The endpoint's policy authenticates the peer's chain as `peer`.
    (authenticated : authenticate config expected peerConfig.certificates = .ok peer) :
    -- The chain is not empty,
    peerConfig.certificates ≠ [] ∧
      -- and the endpoint accepts the peer's encoded Certificate and saves the chain.
      receiveCertificate config expected offered state
          { context := .empty
            entries := peerConfig.certificates.map fun data => { data, extensions := [] } } =
        .ok { state with peerChain := peerConfig.certificates } := by
  -- Authentication rejects an empty chain.
  have nonempty : peerConfig.certificates ≠ [] := by
    intro empty
    rw [empty] at authenticated
    cases expected <;> simp [authenticate, Libp2p.Tls.authenticatePeer, Libp2p.Tls.authenticate,
      bind, Except.bind, Except.mapError] at authenticated
  -- Each entry carries no extension, so each passes the extension check.
  have entriesChecked :
      List.forM
        (List.map (fun data : ByteArray =>
          ({ data, extensions := [] } : CertificateEntry)) peerConfig.certificates)
        (fun entry : CertificateEntry =>
          checkExtensions .certificate (some offered) entry.extensions) = .ok () := by
    simp only [checkExtensions]
    induction peerConfig.certificates with
    | nil => rfl
    | cons _ _ _ => simp_all [List.forM_cons]
  refine ⟨nonempty, ?_⟩
  simp [receiveCertificate, nonempty, entriesChecked, authenticated, Function.comp_def, ensure,
    bind, Except.bind, pure, Except.pure]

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
  have offered : offeredSignatureSchemes extensions = .ok serverConfig.policy.signatureSchemes :=
    bind_ok_iff.mpr ⟨_, payload_of_mapM_encodedPayload encoded (by simp)
      List.mem_cons_self, rfl⟩
  simp [List.mapM, List.mapM.loop, encodedPayload] at encoded
  obtain ⟨signatureExt, hsignature, rfl⟩ := encoded
  have signatureKind : signatureExt.kind = PayloadForm.signatureAlgorithms.type := by
    have h := mapError_ok_iff.mp hsignature
    simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  have signatureAllowed :
      allowedExtension Context.certificateRequest PayloadForm.signatureAlgorithms.type = true := by
    decide
  have selected := select_signatureSchemes_eq_ok_of_validateConfig clientValid serverValid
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
      signatureKind, signatureAllowed, offered, selected, appended, received, next, nextState,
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
  obtain ⟨_, received⟩ := receiveCertificate_certificateMessage (offered := hello.extensions)
    (state := client) authenticated
  have appended := appendReceived_of_read (state := { client with
    peerChain := serverConfig.certificates }) read rfl
  simp only [certificateMessage] at read
  let transcript : Transcript :=
    { bytes := client.transcript.bytes ++ input.data, retried := client.transcript.retried }
  let next : State := { client with
    phase := .serverCertificateVerify, transcript, peerChain := serverConfig.certificates }
  refine ⟨{ state := next, output := [], completion := none }, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  simp only [clientStep, phase, read, bind, Except.bind]
  rw [helloSaved] at appended
  simp only [saved, helloSaved, received, appended]
  simp [next, transcript, helloSaved, pure, Except.pure]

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
  obtain ⟨signature, algorithmMember, cvEmit, verified⟩ :=
    sendCertificateVerify_verifies serverValid authenticated emitted
  exact clientCertificateVerify_emitted (hello := hello) phase helloSaved offeredRead
    algorithmMember (mem_signatureSchemes_of_validateConfig clientValid)
    (by rw [peerChain]; exact authenticated) (by simp only [Transcript.hash, transcript])
    verified (readMessage_emit_of_small cvEmit small)

/-! ## Sending Certificate, CertificateVerify and Finished -/

/-- Certificate encodes when its body has room for its one certificate.

Its body has the uint24 length of a handshake message, RFC 9846 §4, and the fields of §4.5.1.

The other 9 bytes are the empty context, 1, two lengths, 3 each, and the empty extensions, 2.

With the header of 4 bytes, the message takes 13 bytes more than the certificate. -/
theorem certificateMessage_encodes {config : Config} {certificate : ByteArray}
    -- The configuration holds the one certificate `certificate`.
    (chain : config.certificates = [certificate])
    -- The certificate is not empty.
    (nonempty : 1 ≤ certificate.size)
    -- The body fits the uint24 length of a handshake message.
    (fit : 9 + certificate.size ≤ 2 ^ 24 - 1) :
    -- Certificate encodes as `data`, of 13 bytes more than the certificate.
    ∃ data, encode 32 (certificateMessage config) = .ok data ∧
      data.size = 13 + certificate.size := by
  -- The entry is a three-byte length, the certificate and an empty extension block.
  obtain ⟨entries, hentries, length⟩ := encodePrefixedEntries_ok (width := 3) (minimum := 0)
    (maximum := 2 ^ 24 - 1) (encoder := encodeCertificateEntry)
    (size := fun entry => 5 + entry.data.size)
    (values := [{ data := certificate, extensions := [] }])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      refine ⟨_, bind_ok_iff.mpr ⟨_, (encodeBlob_eq_ok_iff ..).mpr ⟨by simpa using nonempty,
        by simp; omega, by simp; omega, rfl⟩, bind_ok_iff.mpr ⟨[0, 0], rfl, rfl⟩⟩, ?_⟩
      simp
      omega)
    (by simp) (by simp; omega) (by simp; omega)
  obtain ⟨data, hdata, size⟩ := encode_ok (hashLength := 32) (message := certificateMessage config)
    (bind_ok_iff.mpr ⟨[0], rfl, bind_ok_iff.mpr ⟨entries, by simpa [chain] using hentries, rfl⟩⟩)
    (by simp at length ⊢; omega)
  simp at length size
  exact ⟨data, hdata, by omega⟩

/-- CertificateVerify with scheme 0x0403 and a DER signature encodes in at most 80 bytes.

The header takes 4 bytes, the scheme and the signature length 2 each, RFC 9846 §§4 and 4.5.2.

A DER signature of two scalars takes at most 72 bytes. -/
theorem certificateVerify_encodes (r s : Secp256r1.Fn) :
    -- CertificateVerify with the DER encoding of `(r, s)` encodes as `data`,
    ∃ data, encode 32 (.certificateVerify 0x0403
        (Serialization.Der.encodeEcdsaSignature r.val s.val)) = .ok data ∧
      -- of at most 80 bytes.
      data.size ≤ 80 := by
  have small := Serialization.Proofs.Der.size_encodeEcdsaSignature_le
    (Nat.lt_trans r.isLt (by decide)) (Nat.lt_trans s.isLt (by decide))
  obtain ⟨data, encoded, size⟩ := encode_ok (hashLength := 32) (message := .certificateVerify 0x0403
    (Serialization.Der.encodeEcdsaSignature r.val s.val)) (bind_ok_iff.mpr ⟨_,
      (encodeBlob_eq_ok_iff ..).mpr ⟨Nat.zero_le _, by simp; omega, by simp; omega, rfl⟩, rfl⟩)
    (by simp; omega)
  simp at size
  exact ⟨data, encoded, by omega⟩

/-- Finished with an HMAC of 32 bytes encodes in 36 bytes, with a header of 4, RFC 9846 §4.5.3. -/
theorem finished_encodes (verifyData : Vector UInt8 32) :
    -- Finished with `verifyData` encodes as `data`, of 36 bytes.
    ∃ data, encode 32 (.finished (bytesOfVector verifyData)) = .ok data ∧ data.size = 36 := by
  obtain ⟨data, encoded, size⟩ := encode_ok (hashLength := 32)
    (message := .finished (bytesOfVector verifyData)) (bind_ok_iff.mpr
      ⟨(), ensure_ok_iff.mpr (size_bytesOfVector verifyData), rfl⟩) (by simp)
  exact ⟨data, encoded, by simpa using size⟩

/-- Between validated endpoints, CertificateVerify is sent when a nonce gives a signature. -/
theorem sendCertificateVerify_eq_ok_of_sign {config peerConfig : Config} {key : Secp256r1.Fn}
    {server : Bool} {state : State} {r s : Secp256r1.Fn}
    -- The sender's configuration validates.
    (valid : validateConfig config = .ok ())
    -- The peer's configuration validates.
    (peerValid : validateConfig peerConfig = .ok ())
    -- The sender's signing key reads as the scalar `key`.
    (read : Crypto.readScalar config.signingKey .privateKey = .ok key)
    -- A nonce of RFC 6979 gives the signature `(r, s)` of the role's content.
    (signed : Secp256r1.Ecdsa.sign key
      (Sha256.hash32 (certificateVerifyInput server state.transcript.hash)) = some (r, s)) :
    -- CertificateVerify encodes with scheme 0x0403 and the DER encoding of `(r, s)`.
    ∃ data, encode 32 (.certificateVerify 0x0403
        (Serialization.Der.encodeEcdsaSignature r.val s.val)) = .ok data ∧
      -- The sender sends those bytes and appends them to its transcript.
      sendCertificateVerify config server peerConfig.policy.signatureSchemes state =
        .ok ({ state with transcript :=
          { bytes := state.transcript.bytes ++ data, retried := state.transcript.retried } },
          { level := .handshake, data }) := by
  -- Both policies select 0x0403, and the signing key is in range.
  have signs := signCertificateVerify_eq_of_readScalar
    (certificateVerifyInput server state.transcript.hash) read
  rw [signed] at signs
  obtain ⟨data, encoded, _⟩ := certificateVerify_encodes r s
  exact ⟨data, encoded, bind_ok_iff.mpr
    ⟨_, select_signatureSchemes_eq_ok_of_validateConfig valid peerValid, bind_ok_iff.mpr
      ⟨_, mapError_ok_iff.mpr signs, emit_eq_ok_of_encode encoded rfl⟩⟩⟩

/-- Between validated endpoints, sending CertificateVerify fails when no nonce is usable. -/
theorem sendCertificateVerify_eq_error_of_sign {config peerConfig : Config} {key : Secp256r1.Fn}
    {server : Bool} {state : State}
    -- The sender's configuration validates.
    (valid : validateConfig config = .ok ())
    -- The peer's configuration validates.
    (peerValid : validateConfig peerConfig = .ok ())
    -- The sender's signing key reads as the scalar `key`.
    (read : Crypto.readScalar config.signingKey .privateKey = .ok key)
    -- No nonce of RFC 6979 gives a signature of the role's content.
    (unsigned : Secp256r1.Ecdsa.sign key
      (Sha256.hash32 (certificateVerifyInput server state.transcript.hash)) = none) :
    -- Sending fails with the nonce error.
    sendCertificateVerify config server peerConfig.policy.signatureSchemes state =
      .error (.crypto .nonce) := by
  have signs := signCertificateVerify_eq_of_readScalar
    (certificateVerifyInput server state.transcript.hash) read
  rw [unsigned] at signs
  simp [sendCertificateVerify, select_signatureSchemes_eq_ok_of_validateConfig valid peerValid,
    signs, ok_bind, error_bind, Except.mapError]

/-- Sending Finished succeeds in any state that holds negotiated parameters. -/
theorem sendFinished_ok {state : State} {negotiated : Negotiated}
    -- The sender holds `negotiated`, in any role.
    (saved : state.negotiated = some negotiated) (server : Bool) :
    -- The role's handshake traffic secret gives `verifyData` on the transcript.
    ∃ verifyData data, finishedVerifyData (if server then negotiated.secrets.serverHandshake
        else negotiated.secrets.clientHandshake) state.transcript.bytes = .ok verifyData ∧
      -- Finished encodes with it.
      encode 32 (.finished (bytesOfVector verifyData)) = .ok data ∧
      -- The sender sends those bytes and appends them to its transcript.
      sendFinished server state = .ok ({ state with transcript :=
        { bytes := state.transcript.bytes ++ data, retried := state.transcript.retried } },
        { level := .handshake, data }) := by
  obtain ⟨verifyData, made⟩ := finishedVerifyData_ok (if server then
    negotiated.secrets.serverHandshake else negotiated.secrets.clientHandshake)
    state.transcript.bytes
  obtain ⟨data, encoded, _⟩ := finished_encodes verifyData
  exact ⟨verifyData, data, made, encoded, bind_ok_iff.mpr
    ⟨negotiated, (saved_eq_ok_iff ..).mpr saved, bind_ok_iff.mpr
      ⟨verifyData, mapError_ok_iff.mpr made, emit_eq_ok_of_encode encoded rfl⟩⟩⟩

/-- The boundary after server Finished succeeds in any state that holds negotiated parameters. -/
theorem serverBoundary_ok {state : State} {negotiated : Negotiated}
    -- The endpoint holds `negotiated`.
    (saved : state.negotiated = some negotiated) :
    -- The key schedule over the saved inputs and the transcript gives `secrets`.
    ∃ secrets, keySchedule (bytesOfVector negotiated.sharedSecret) negotiated.helloTranscript
        state.transcript.bytes = .ok secrets ∧
      -- The endpoint saves that transcript and those secrets.
      serverBoundary state = .ok { state with negotiated := some { negotiated with
        serverTranscript := state.transcript.bytes, secrets := secrets } } := by
  obtain ⟨secrets, derived⟩ := keySchedule_ok (bytesOfVector negotiated.sharedSecret)
    negotiated.helloTranscript state.transcript.bytes
  exact ⟨secrets, derived, bind_ok_iff.mpr ⟨negotiated, (saved_eq_ok_iff ..).mpr saved,
    bind_ok_iff.mpr ⟨secrets, mapError_ok_iff.mpr derived, rfl⟩⟩⟩

/-! ## The encoding and the client's step of ServerHello -/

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
    simpa [Function.comp_def] using map_of_mapM_ok (fun _ _ => encodedPayload_kind) made
  obtain ⟨block, hblock, length⟩ :=
    encodeExtensions_ok (kinds ▸ distinct) (sizes ▸ lower) (sizes ▸ upper)
  exact ⟨extensions, block, made, hblock, sizes ▸ length⟩

/-- ServerHello encodes with a key share of 1 to 65 bytes, in 58 bytes more than the share.

The layout is that of RFC 9846 §§4, 4.2.3, 4.3, 4.3.1 and 4.3.8. -/
theorem serverHello_encodes (random : Vector UInt8 32) (suite : CodePoint)
    {share : KeyShareEntry}
    -- The key share is nonempty (§4.3.8) and at most a 65-byte uncompressed P-256 point (§4.3.8.2).
    (size : 1 ≤ share.keyExchange.size ∧ share.keyExchange.size ≤ 65) :
    -- The selected version and the key share encode as `extensions`,
    ∃ extensions data,
      [Payload.selectedVersion 0x0304, .serverKeyShare share].mapM encodedPayload =
        .ok extensions ∧
      -- the ServerHello with them and an empty session ID encodes as `data`,
      encode 32 (.serverHello { random, legacySessionIdEcho := .empty, cipherSuite := suite,
                                extensions }) = .ok data ∧
      -- and `data` has 58 bytes more than the share.
      data.size = 58 + share.keyExchange.size := by
  obtain ⟨extensions, block, made, hblock, length⟩ := encodeExtensions_ok_of_payloads (minimum := 6)
    [(.selectedVersion 0x0304, 2), (.serverKeyShare share, 4 + share.keyExchange.size)]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨_, rfl, by simp⟩, _, bind_ok_iff.mpr ⟨_, (encodeBlob_eq_ok_iff ..).mpr
        ⟨by simp; omega, by simp; omega, by simp; omega, rfl⟩, rfl⟩, ?_⟩
      simp
      omega)
    (by simp [Payload.form, PayloadForm.type]) (by simp) (by simp; omega)
  obtain ⟨data, hdata, hsize⟩ := encode_ok (hashLength := 32) (message := .serverHello
    { random, legacySessionIdEcho := .empty, cipherSuite := suite, extensions })
    (bind_ok_iff.mpr ⟨[0], rfl, bind_ok_iff.mpr ⟨block, hblock, rfl⟩⟩) (by simp at length ⊢; omega)
  refine ⟨extensions, data, made, hdata, ?_⟩
  -- 42 bytes before the extensions, then block length 2, version 6 and key share header 8.
  simp at length hsize
  omega

/-- A fresh client accepts the ServerHello of a server that answers with its whole flight.

The hypotheses exclude a HelloRetryRequest, and need no message bound and no authentication. -/
theorem serverHello_accepted_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer : Step} {serverState : State}
    {clientHello serverHello ee cr cert cv fin : FlightMessage}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts with the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- The server sends exactly ServerHello through Finished.
    (serverOutput : serverAnswer.output = [serverHello, ee, cr, cert, cv, fin]) :
    -- The client accepts ServerHello in the state that its start left.
    ∃ clientAnswer,
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer := by
  -- The client generates `hello` and sends it from a fresh state.
  have clientStarted' := clientStarted_ok
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted'
  obtain ⟨_, clientValid, hello, made, emitted, hemitted, rfl⟩ := clientStarted'
  have sentEq : emitted.2 = clientHello := by simpa using clientSent
  subst sentEq
  have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello)
    (by simp [Message.isRetry]) hemitted
  -- The server starts fresh, with a random that is not the one of a retry.
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted'
  obtain ⟨_, _, _, notRetryRandom, rfl⟩ := serverStarted'
  -- The server reads `hello` and answers with the flight for a share of the client.
  have serverAccepted' := serverAccepted
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted'
  obtain ⟨message, hread, serverRest⟩ := serverAccepted'
  cases readMessage_emit hemitted hread
  rcases Agreement.serverClientHello_cases rfl serverRest with
    ⟨keyShares, suite, group, share, received, hkeyShares, hfound, suiteOffered, _, hflight⟩ |
    ⟨_, _, _, _, _, _, houtput⟩
  swap
  · simp [serverOutput] at houtput
  obtain ⟨serverSecret, serverShared, ownShare, serverHelloExtensions, _, _, _,
    serverHelloState, _, _, _, _, _, _, sent, _, _, _, _, _, _,
    hserverSecret, hserverShared, hownShare, hserverHelloExtensions, hserverHelloEmission,
    _, _, _, _, _, _, _, _, _, _, outputsEq, _⟩ := Agreement.serverFlight_emissions hflight
  have sentEq : serverHello = sent := by
    rw [serverOutput] at outputsEq
    simp only [List.cons.injEq] at outputsEq
    exact outputsEq.1
  subst sentEq
  -- The client generated the share `share` of `group` with its own key `clientSecret`.
  have helloShares := hkeyShares
  rw [shares_makeClientHello made] at hkeyShares
  obtain ⟨initialGroup, initialMember, hlocal⟩ :=
    mapM_ok_mem hkeyShares share (List.mem_of_find?_eq_some hfound)
  simp only [localShare, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hlocal
  obtain ⟨clientSecret, hclientSecret, clientBytes, hclientBytes, rfl⟩ := hlocal
  have groupEq : initialGroup = group := by simpa using List.find?_some hfound
  subst groupEq
  -- The server's share of `group` comes from its key `serverSecret`.
  simp only [localShare, hserverSecret, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at hownShare
  obtain ⟨_, rfl, serverBytes, hserverBytes, rfl⟩ := hownShare
  -- So the client's ECDHE gives the server's secret.
  obtain ⟨shared, clientResult, serverResult⟩ :=
    sharedSecret_agree (mapError_ok_iff.mp hclientBytes) (mapError_ok_iff.mp hserverBytes)
  have clientShared : sharedSecret initialGroup clientSecret serverBytes = .ok serverShared := by
    rw [clientResult, Except.ok.inj (serverResult.symm.trans hserverShared)]
  -- The client's policy lists the selected suite and group, and the suite has a backend.
  simp only [validateConfig, bind_ok_iff, ensure_ok_iff] at clientValid
  obtain ⟨_, -, _, ⟨suitesSupported, -⟩, _, ⟨sharesListed, -⟩, -⟩ := clientValid
  have groupListed := sharesListed.subset initialMember
  -- The ServerHello carries the selected version, then the server's key share.
  have serverHelloExtensionsMade := hserverHelloExtensions
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at hserverHelloExtensions
  obtain ⟨versionExtension, hversion, _, ⟨shareExtension, hshare, _, rfl, rfl⟩, rfl⟩ :=
    hserverHelloExtensions
  have versionKind := encodedPayload_kind hversion
  have shareKind := encodedPayload_kind hshare
  unfold encodedPayload liftWireError at hversion hshare
  have versionDecoded := decodePayload_encodePayload (mapError_ok_iff.mp hversion)
  have shareDecoded := decodePayload_encodePayload (mapError_ok_iff.mp hshare)
  -- The ClientHello offers the client's suites, supported versions and key shares.
  simp only [makeClientHello, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, _, helloExtensions, hhelloExtensions, rfl⟩ := made
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at hhelloExtensions
  obtain ⟨offeredVersions, hofferedVersions, _, ⟨_, _, _, ⟨_, _, _, ⟨offeredShares, hofferedShares,
    _, ⟨_, _, _, ⟨_, _, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hhelloExtensions
  have offeredVersionsKind := encodedPayload_kind hofferedVersions
  have offeredSharesKind := encodedPayload_kind hofferedShares
  -- The ServerHello has 58 bytes more than the server's share of 32 or 65 bytes.
  obtain ⟨encodedExtensions, encodedHello, hencodedExtensions, hencodedHello, helloSize⟩ :=
    serverHello_encodes serverConfig.random suite
      (share := { group := initialGroup, keyExchange := serverBytes })
      (by simp only [size_keyShare (mapError_ok_iff.mp hserverBytes)]; split <;> decide)
  cases Except.ok.inj (hencodedExtensions.symm.trans serverHelloExtensionsMade)
  have serverHelloData : serverHello.data = encodedHello := by
    have emittedHello := hserverHelloEmission
    rw [emit_eq_ok_of_encode hencodedHello (by simp [Message.isRetry, notRetryRandom])]
      at emittedHello
    exact (congrArg (fun sent => sent.2.data) (Except.ok.inj emittedHello)).symm
  -- So the client reads the ServerHello that the server encoded.
  have read := readMessage_emit_of_small hserverHelloEmission (by
    rw [serverHelloData, helloSize, size_keyShare (mapError_ok_iff.mp hserverBytes)]
    split <;> decide)
  obtain ⟨secrets, hsecrets⟩ := keySchedule_ok (bytesOfVector serverShared)
    (emitted.2.data ++ serverHello.data) .empty
  change ∃ clientAnswer, clientStep clientConfig expected emitted.1 serverHello = .ok clientAnswer
  rw [clientStateEq]
  have shareMember : ∃ a ∈ keyShares, a.group = initialGroup :=
    ⟨_, List.mem_of_find?_eq_some hfound, rfl⟩
  simp only [Payload.form, PayloadForm.type] at versionKind shareKind versionDecoded shareDecoded
  simp only [Payload.form, PayloadForm.type] at offeredVersionsKind offeredSharesKind
  -- Every check of the client's step then passes.
  simp [clientStep, initialState, read, clientServerHello, checkSelectedVersion, extension,
    payload, versionKind, shareKind, versionDecoded, saved, required, liftWireError,
    bind, Except.bind, pure, Except.pure, ensure, PayloadForm.type, suiteOffered,
    List.all_eq_true.mp suitesSupported suite suiteOffered, notRetryRandom, shareDecoded,
    helloShares, groupListed, hclientSecret, mapError_ok_iff.mpr clientShared,
    appendReceived_of_read read (by simp [Message.isRetry, notRetryRandom]), negotiate, hsecrets,
    checkExtensions, allowedExtension, offeredVersionsKind, offeredSharesKind, shareMember]

/-- A fresh client accepts ServerHello and the next four server-flight messages.

Then it checks Finished. -/
theorem serverFlight_accepted_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer : Step} {serverState : State}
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
    (authenticated :
      authenticate clientConfig (some expected) serverConfig.certificates = .ok peer) :
    -- The witnesses are the client's steps on five messages and the Finished value.
    ∃ clientAnswer afterEe afterCr afterCert afterCv value,
      -- The client accepts ServerHello in the state that its start left.
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer ∧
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
      checkFinished true afterCv.state value = .ok () ∧
      -- The client saves a CertificateRequest that offers the server's signature schemes.
      ∃ request, afterCv.state.request = some request ∧
        offeredSignatureSchemes request.extensions = .ok serverConfig.policy.signatureSchemes := by
  obtain ⟨clientAnswer, clientAccepted⟩ := serverHello_accepted_of_start (expected := expected)
    clientStarted_ok clientSent serverStarted serverAccepted serverOutput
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
    ⟨keyShares, suite, group, share, received, hkeyShares, hfound, -, hreceived, hflight⟩ |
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
      obtain ⟨_, _, _, _, kinds, _⟩ := Agreement.makeClientHello_read made
      have offerAlpn : ∃ ext, ext ∈ hello.extensions ∧ ext.kind = PayloadForm.alpn.type :=
        List.mem_map.mp (kinds ▸ by decide)
      have offerTransport : ∃ ext, ext ∈ hello.extensions ∧
          ext.kind = PayloadForm.quicTransportParameters.type :=
        List.mem_map.mp (kinds ▸ by decide)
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
      refine ⟨clientAnswer, afterEe, afterCr, afterCert, afterCv, bytesOfVector verifyValue,
        clientAccepted, stepEe,
        stepCr, stepCert, stepCv, cvPhase, cvPeerChain.trans certPeerChain, ?_, finRead,
        finishedChecked, request, cvRequest.trans (certRequest.trans crRequest),
        bind_ok_iff.mpr ⟨_, payload_of_mapM_encodedPayload hrequestEncoded (by simp)
          List.mem_cons_self, rfl⟩⟩
      rw [cvTranscript, certTranscript, crTranscript, eeTranscript, clientHelloTranscript,
        clientTranscript]
    | _ => simp at clientRest
  · simp [serverOutput] at houtput

end EthLib.Networking.Proofs.Quic.Tls.ServerFlight
