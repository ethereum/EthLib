module

public import EthLib.Networking.Proofs.Quic.Tls
public import EthLib.Networking.Proofs.Quic.Tls.ServerFlight

/-!
# Proof: a server accepts the client's TLS flight

A client that accepts a server flight emits Certificate, CertificateVerify and Finished.

A server with an authenticated client chain accepts those three messages in order.

The server's completion reports the client's peer ID.

The secrets of the two completions and an active attacker are out of scope.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.ClientFlight

open EthLib
open EthLib.Base
open EthLib.Networking
open EthLib.Networking.Quic
open EthLib.Networking.Quic.Tls
open EthLib.Networking.Quic.Tls.Crypto
open EthLib.Networking.Quic.Tls.Handshake
open EthLib.Networking.Proofs.Quic.Tls.Agreement
open EthLib.Networking.Proofs.Quic.Tls.ServerFlight
open Wire

private theorem readMessage_small_of_ok {level : Level} {input : FlightMessage} {message : Message}
    (read : readMessage level input = .ok message) :
    input.data.size ≤ maxMessageSize := by
  by_contra large
  by_cases rank : level.rank ≤ input.level.rank
  · by_cases same : input.level = level
    · simp [readMessage, checkInput, checkLevel, ensure, same, large, bind, Except.bind]
        at read
    · simp [readMessage, checkInput, checkLevel, ensure, rank, same, bind, Except.bind] at read
  · simp [readMessage, checkInput, checkLevel, ensure, rank, bind, Except.bind] at read

private theorem receiveCertificate_authenticated {config : Config} {expected : Option ByteArray}
    {offered : List Extension} {state after : State} {certificate : CertificateMessage}
    (accepted : receiveCertificate config expected offered state certificate = .ok after) :
    ∃ peer, authenticate config expected (certificate.entries.map (·.data)) = .ok peer := by
  simp only [receiveCertificate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  aesop

/-- A successful client Finished step exposes the three emitted messages and states. -/
private theorem clientFinished_fields
    {config : Config} {expected : ByteArray} {state : State} {input : FlightMessage}
    {step : Step} {value : ByteArray}
    -- The client waits for the server's Finished.
    (phase : state.phase = .serverFinished)
    -- The input reads as a Finished with `value`.
    (read : readMessage .handshake input = .ok (.finished value))
    -- The client accepts the input with `step`.
    (accepted : clientStep config expected state input = .ok step) :
    -- The intermediate states and emitted messages are exposed.
    ∃ received boundary certificateState certificateVerifyState finishedState
      certificate certificateVerify finished,
      -- The client appends the server's Finished.
      appendReceived state input = .ok received ∧
      -- The client derives the final boundary.
      serverBoundary received = .ok boundary ∧
      -- The client emits Certificate.
      emit boundary .handshake (certificateMessage config) =
        .ok (certificateState, certificate) ∧
      -- The saved request and the remaining emissions are exposed.
      ∃ request offered,
        -- The boundary saves the CertificateRequest.
        saved boundary.request = .ok request ∧
        -- The request exposes the offered signature schemes.
        offeredSignatureSchemes request.extensions = .ok offered ∧
        -- The client emits CertificateVerify.
        sendCertificateVerify config false offered certificateState =
          .ok (certificateVerifyState, certificateVerify) ∧
        -- The client emits Finished.
        sendFinished false certificateVerifyState = .ok (finishedState, finished) ∧
        -- The client completes with the three-message output.
        complete config (some expected) finishedState
            [certificate, certificateVerify, finished] = .ok step := by
  simp only [clientStep, phase, read, bind, Except.bind] at accepted
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨checkValue, hcheck, received, happended, boundary, hboundary, request, hrequest,
    offered, hoffered, ⟨certificateState, certificate⟩, certificateSent,
    ⟨certificateVerifyState, certificateVerify⟩, certificateVerifySent,
    ⟨finishedState, finished⟩, finishedSent, done⟩ := accepted
  refine ⟨received, boundary, certificateState, certificateVerifyState, finishedState,
    certificate, certificateVerify, finished, happended, hboundary, certificateSent, ?_⟩
  refine ⟨request, offered, hrequest, hoffered, ?_, ?_, ?_⟩
  · exact certificateVerifySent
  · exact finishedSent
  · exact done

/-- EncryptedExtensions acceptance keeps the negotiated parameters. -/
private theorem clientEncryptedExtensions_negotiated {state : State} {extensions : List Extension}
    {input : FlightMessage} {step : Step}
    (read : readMessage .handshake input = .ok (.encryptedExtensions extensions))
    (accepted : clientEncryptedExtensions state extensions input = .ok step) :
    step.state.phase = .certificateRequest ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request := by
  simp only [clientEncryptedExtensions, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at accepted
  obtain ⟨hello, hhello, rest⟩ := accepted
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨received, hreceived, hstep⟩ := rest
  rw [← hstep, appendReceived_eq_of_read read (by simp [Message.isRetry]) hreceived]
  exact ⟨rfl, rfl, rfl⟩

/-- CertificateRequest acceptance keeps the negotiated parameters. -/
private theorem clientCertificateRequest_negotiated {config : Config} {state : State}
    {request : CertificateRequest} {input : FlightMessage} {step : Step}
    (read : readMessage .handshake input = .ok (.certificateRequest request))
    (accepted : clientCertificateRequest config state request input = .ok step) :
    step.state.phase = .serverCertificate ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = some request := by
  simp only [clientCertificateRequest, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at accepted
  obtain ⟨_, _, rest⟩ := accepted
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨received, hreceived, hstep⟩ := rest
  rw [← hstep, appendReceived_eq_of_read read (by simp [Message.isRetry]) hreceived]
  exact ⟨rfl, rfl, rfl⟩

/-- Certificate acceptance keeps the negotiated parameters. -/
private theorem clientCertificate_negotiated {config : Config} {expected : ByteArray}
    {state : State} {certificate : CertificateMessage} {input : FlightMessage} {step : Step}
    (phase : state.phase = .serverCertificate)
    (read : readMessage .handshake input = .ok (.certificate certificate))
    (accepted : clientStep config expected state input = .ok step) :
    step.state.phase = .serverCertificateVerify ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request := by
  simp only [clientStep, phase, bind_ok_iff] at accepted
  obtain ⟨message, hread, hrest⟩ := accepted
  have messageEq : message = .certificate certificate := by
    apply Except.ok.inj
    exact hread.symm.trans read
  subst message
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hrest
  obtain ⟨_, _, saved, checked, received, appended, hstep⟩ := hrest
  rw [← hstep, appendReceived_eq_of_read read (by simp [Message.isRetry]) appended,
    receiveCertificate_eq checked]
  exact ⟨rfl, rfl, rfl⟩

/-- CertificateVerify acceptance keeps the negotiated parameters. -/
private theorem clientCertificateVerify_negotiated {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .serverCertificateVerify)
    (accepted : clientStep config expected state input = .ok step) :
    step.state.phase = .serverFinished ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request := by
  simp only [clientStep, phase, bind_ok_iff] at accepted
  obtain ⟨message, hread, hrest⟩ := accepted
  cases message with
  | certificateVerify algorithm signature =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hrest
    obtain ⟨hello, hhello, rest⟩ := hrest
    obtain ⟨_, _, rest⟩ := rest
    obtain ⟨_, _, rest⟩ := rest
    obtain ⟨received, hreceived, hstep⟩ := rest
    rw [← hstep, appendReceived_eq_of_read hread (by simp [Message.isRetry]) hreceived]
    exact ⟨rfl, rfl, rfl⟩
  | _ => simp [throw] at hrest

private theorem clientCertificate_authenticated {config : Config} {expected : ByteArray}
    {state : State} {certificate : CertificateMessage} {input : FlightMessage} {step : Step}
    (phase : state.phase = .serverCertificate)
    (read : readMessage .handshake input = .ok (.certificate certificate))
    (accepted : clientStep config expected state input = .ok step) :
    ∃ peer, authenticate config (some expected) (certificate.entries.map (·.data)) = .ok peer := by
  simp only [clientStep, phase, bind_ok_iff] at accepted
  obtain ⟨message, hread, hrest⟩ := accepted
  have messageEq : message = .certificate certificate := by
    apply Except.ok.inj
    exact hread.symm.trans read
  subst message
  simp only [bind_ok_iff] at hrest
  obtain ⟨hello, hhello, received, hreceived, rest⟩ := hrest
  obtain ⟨after, _, _⟩ := rest
  exact receiveCertificate_authenticated hreceived

private theorem clientFinished_state {config : Config} {expected : ByteArray}
    {state : State} {value : ByteArray} {input : FlightMessage} {step : Step}
    -- The client waits for the server's Finished.
    (phase : state.phase = .serverFinished)
    -- The input reads as a Finished with `value`.
    (read : readMessage .handshake input = .ok (.finished value))
    -- The client accepts the input with `step`.
    (accepted : clientStep config expected state input = .ok step)
    -- Every emitted client message fits the input bound.
    (outputSmall : ∀ message ∈ step.output, message.data.size ≤ maxMessageSize) :
    -- The client states, messages and negotiated value are exposed.
    ∃ received boundary certificateState certificateVerifyState finishedState
      certificate certificateVerify finished request offered negotiated,
      -- The client appends the server's Finished.
      appendReceived state input = .ok received ∧
      -- The client derives the final boundary.
      serverBoundary received = .ok boundary ∧
      -- The client emits Certificate.
      emit boundary .handshake (certificateMessage config) = .ok (certificateState, certificate) ∧
      -- The boundary saves the CertificateRequest.
      saved boundary.request = .ok request ∧
      -- The request exposes the offered signature schemes.
      offeredSignatureSchemes request.extensions = .ok offered ∧
      -- The client emits CertificateVerify.
      sendCertificateVerify config false offered certificateState =
        .ok (certificateVerifyState, certificateVerify) ∧
      -- The client emits Finished.
      sendFinished false certificateVerifyState = .ok (finishedState, finished) ∧
      -- The client completes with the three-message output.
      complete config (some expected) finishedState
        [certificate, certificateVerify, finished] = .ok step ∧
      -- The output has exactly those three messages.
      step.output = [certificate, certificateVerify, finished] ∧
      -- Certificate fits the input bound.
      certificate.data.size ≤ maxMessageSize ∧
      -- CertificateVerify fits the input bound.
      certificateVerify.data.size ≤ maxMessageSize ∧
      -- Finished fits the input bound.
      finished.data.size ≤ maxMessageSize ∧
      -- The state after Finished saves `negotiated`.
      finishedState.negotiated = some negotiated ∧
      -- The state after CertificateVerify saves `negotiated`.
      certificateVerifyState.negotiated = some negotiated := by
  obtain ⟨received, boundary, certificateState, certificateVerifyState, finishedState,
    certificate, certificateVerify, finished, clientAppend, clientBoundaryAccepted,
    clientCertificateEmission, clientVerifyAndFinished⟩ := clientFinished_fields phase read accepted
  obtain ⟨request, offered, clientRequestSaved, clientOfferedRead,
    clientCertificateVerifyEmission, clientFinishedEmission, clientComplete⟩ :=
    clientVerifyAndFinished
  have clientComplete' := clientComplete
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientComplete'
  obtain ⟨negotiated, clientSaved, _, _, _, _, clientOutputEq⟩ := clientComplete'
  have clientOutput : step.output = [certificate, certificateVerify, finished] := by
    have output := congrArg (fun value : Step => value.output) clientOutputEq
    simpa using output.symm
  have certificateSmall : certificate.data.size ≤ maxMessageSize := by
    exact outputSmall certificate (by simp [clientOutput])
  have certificateVerifySmall : certificateVerify.data.size ≤ maxMessageSize := by
    exact outputSmall certificateVerify (by simp [clientOutput])
  have finishedSmall : finished.data.size ≤ maxMessageSize := by
    exact outputSmall finished (by simp [clientOutput])
  have finishedNegotiated := sendFinished_negotiated clientFinishedEmission
  have finishedStateNegotiated : finishedState.negotiated = some negotiated :=
    (saved_eq_ok_iff _ _).mp clientSaved
  have certificateVerifyNegotiated :
      certificateVerifyState.negotiated = some negotiated := by
    rw [finishedNegotiated] at finishedStateNegotiated
    exact finishedStateNegotiated
  exact ⟨received, boundary, certificateState, certificateVerifyState, finishedState,
    certificate, certificateVerify, finished, request, offered, negotiated,
    clientAppend, clientBoundaryAccepted, clientCertificateEmission, clientRequestSaved,
    clientOfferedRead, clientCertificateVerifyEmission, clientFinishedEmission, clientComplete,
    clientOutput, certificateSmall, certificateVerifySmall, finishedSmall,
    (saved_eq_ok_iff _ _).mp clientSaved, certificateVerifyNegotiated⟩

private theorem serverFlight_final_state {config : Config} {state : State} {hello : ClientHello}
    {suite group : CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight accepts the client share.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The server's negotiated states and key schedules are exposed.
    ∃ (flightNegotiated : Negotiated) (flightShared : Vector UInt8 32)
      (flightInitial : KeySchedule) (serverFinalNegotiated : Negotiated)
      (finalSecrets : KeySchedule),
      -- The final server state saves the final negotiated values.
      step.state.negotiated = some serverFinalNegotiated ∧
      -- The same state saves the initial flight negotiation.
      step.state.negotiated = some flightNegotiated ∧
      -- The final schedule uses the final server transcript.
      keySchedule (bytesOfVector serverFinalNegotiated.sharedSecret)
        serverFinalNegotiated.helloTranscript serverFinalNegotiated.serverTranscript =
          .ok finalSecrets ∧
      -- The final and initial schedules agree on the client handshake secret.
      serverFinalNegotiated.secrets.clientHandshake = flightInitial.clientHandshake ∧
      -- The negotiated shared secret is `flightShared`.
      flightNegotiated.sharedSecret = flightShared ∧
      -- The initial schedule's client handshake secret is saved in the negotiation.
      flightInitial.clientHandshake = flightNegotiated.secrets.clientHandshake ∧
      -- The initial schedule uses `flightShared` and the hello transcript.
      keySchedule (bytesOfVector flightShared) flightNegotiated.helloTranscript ByteArray.empty =
        .ok flightInitial := by
  obtain ⟨serverSecret, serverShared, ownShare, serverHelloExtensions, eeExtensions,
    requestExtensions, offered, serverHelloState, eeState, requestState, certificateState,
    certificateVerifyState, finishedState, boundaryState, serverHelloMessage, eeMessage,
    requestMessage, serverCertificateMessage, serverCertificateVerifyMessage,
    serverFinishedMessage, negotiatedState, hserverSecret, hserverShared, hownShare,
    hserverHelloExtensions, hserverHelloEmission, hnegotiatedState, heeExtensions,
    heeEmission, hrequestExtensions, hrequestEmission, hcertificateEmission,
    hoffered, hcertificateVerifyEmission, hfinishedEmission, hboundary, outputEq,
    stateEq⟩ := Agreement.serverFlight_emissions accepted
  obtain ⟨serverInput, flightNegotiated, hserverInput, hflightNegotiatedState,
    hflightSuite, hflightGroup, hflightTranscript, flightShared, flightSecret,
    flightInitial, hflightEphemeral, hflightComputed, hflightSharedEq, hflightSchedule,
    hflightHandshake, hflightMain, hflightClientHandshake, hflightServerHandshake⟩ :=
    Agreement.serverFlight_handshake_fields accepted
  have hboundary' := hboundary
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hboundary'
  obtain ⟨boundaryNegotiated, hboundarySaved, finalSecrets, hfinalSchedule, hboundaryEq⟩ :=
    hboundary'
  let serverFinalNegotiated : Negotiated :=
    { suite := boundaryNegotiated.suite, group := boundaryNegotiated.group,
      sharedSecret := boundaryNegotiated.sharedSecret,
      helloTranscript := boundaryNegotiated.helloTranscript,
      serverTranscript := finishedState.transcript.bytes, secrets := finalSecrets }
  have hboundaryStateNegotiated : boundaryState.negotiated = some serverFinalNegotiated := by
    have h := congrArg (fun value : State => value.negotiated) hboundaryEq
    simpa [serverFinalNegotiated] using h.symm
  have hserverFinalNegotiated : step.state.negotiated = some serverFinalNegotiated := by
    rw [stateEq, hboundaryStateNegotiated]
  have hserverFinalEq : serverFinalNegotiated = flightNegotiated := by
    apply Option.some.inj
    exact hserverFinalNegotiated.symm.trans hflightNegotiatedState
  have serverSharedEq : boundaryNegotiated.sharedSecret = flightNegotiated.sharedSecret := by
    have h := congrArg (fun value : Negotiated => value.sharedSecret) hserverFinalEq
    simpa [serverFinalNegotiated] using h
  have serverHelloEq : boundaryNegotiated.helloTranscript = flightNegotiated.helloTranscript := by
    have h := congrArg (fun value : Negotiated => value.helloTranscript) hserverFinalEq
    simpa [serverFinalNegotiated] using h
  have hfinalScheduleRaw :
      keySchedule (bytesOfVector boundaryNegotiated.sharedSecret)
        boundaryNegotiated.helloTranscript finishedState.transcript.bytes = .ok finalSecrets :=
    mapError_ok_iff.mp hfinalSchedule
  have hfinalScheduleAligned :
      keySchedule (bytesOfVector flightShared) flightNegotiated.helloTranscript
        finishedState.transcript.bytes = .ok finalSecrets := by
    simpa [serverSharedEq, serverHelloEq, hflightSharedEq] using hfinalScheduleRaw
  have serverFinalFields := keySchedule_handshake_fields_eq hflightSchedule hfinalScheduleAligned
  have serverHandshakeFinal :
      serverFinalNegotiated.secrets.clientHandshake = flightInitial.clientHandshake := by
    calc
      serverFinalNegotiated.secrets.clientHandshake = finalSecrets.clientHandshake := by
        rfl
      _ = flightInitial.clientHandshake := serverFinalFields.2.2.1.symm
  have serverFinalSchedule :
      keySchedule (bytesOfVector serverFinalNegotiated.sharedSecret)
        serverFinalNegotiated.helloTranscript serverFinalNegotiated.serverTranscript =
          .ok finalSecrets := by
    simpa [serverFinalNegotiated] using hfinalScheduleRaw
  exact ⟨flightNegotiated, flightShared, flightInitial, serverFinalNegotiated, finalSecrets,
    hserverFinalNegotiated, hflightNegotiatedState, serverFinalSchedule, serverHandshakeFinal,
    hflightSharedEq, hflightClientHandshake, hflightSchedule⟩

/-- A server accepts the Certificate emitted by a client with an authenticated chain. -/
theorem serverCertificate_emitted {clientConfig serverConfig : Config}
    {state : State} {request : CertificateRequest} {input : FlightMessage}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The server waits for the client's Certificate.
    (phase : state.phase = .clientCertificate)
    -- The server saved the CertificateRequest.
    (requestSaved : state.request = some request)
    -- The server authenticates the client's configured chain as `peer`.
    (authenticated : authenticate serverConfig none clientConfig.certificates = .ok peer)
    -- The input reads as the client's encoded Certificate.
    (read : readMessage .handshake input = .ok (certificateMessage clientConfig)) :
    -- The server accepts the input and returns `next`.
    ∃ next, serverStep serverConfig state input = .ok next ∧
      -- The next phase waits for CertificateVerify.
      next.state.phase = .clientCertificateVerify ∧
      -- The next transcript appends Certificate.
      next.state.transcript.bytes = state.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = state.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = state.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = state.negotiated ∧
      -- The authenticated client chain is saved.
      next.state.peerChain = clientConfig.certificates ∧
      -- The saved CertificateRequest is unchanged.
      next.state.request = state.request := by
  have certNonempty : clientConfig.certificates ≠ [] := by
    intro empty
    rw [empty] at authenticated
    simp [authenticate, Libp2p.Tls.authenticate, bind, Except.bind, Except.mapError]
      at authenticated
  have chainEq :
      List.map ((fun x : CertificateEntry => x.data) ∘
        fun data : ByteArray => { data, extensions := [] }) clientConfig.certificates =
        clientConfig.certificates := by
    simp [Function.comp_def]
  have entriesChecked :
      List.forM
        (List.map (fun data : ByteArray =>
          ({ data, extensions := [] } : CertificateEntry)) clientConfig.certificates)
        (fun entry : CertificateEntry =>
          checkExtensions .certificate (some request.extensions) entry.extensions) = .ok () := by
    simp [checkExtensions, List.forM_map]
    induction clientConfig.certificates with
    | nil => rfl
    | cons _ _ _ => simp_all [List.forM_cons]
  have appended :
      appendReceived { state with peerChain := clientConfig.certificates } input = .ok
        { { state with peerChain := clientConfig.certificates } with transcript :=
          { bytes := state.transcript.bytes ++ input.data,
            retried := state.transcript.retried } } := by
    exact appendReceived_of_read read (by simp [certificateMessage, Message.isRetry])
  let received : State := { state with transcript :=
    { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried } }
  let nextState : State :=
    { phase := .clientCertificateVerify, transcript := received.transcript,
      hello := received.hello, retry := received.retry, negotiated := received.negotiated,
      peerChain := clientConfig.certificates, request := received.request }
  let next : Step := { state := nextState, output := [], completion := none }
  have receivedCertificate :
      receiveCertificate serverConfig none request.extensions state
        { context := ByteArray.empty,
          entries := clientConfig.certificates.map fun data =>
            { data, extensions := [] } } = .ok
        { state with peerChain := clientConfig.certificates } := by
    simp [receiveCertificate, certNonempty, entriesChecked, authenticated, chainEq, ensure,
      bind, Except.bind, pure, Except.pure]
  have certificateMessageEq : certificateMessage clientConfig =
      Message.certificate
        ({ context := ByteArray.empty,
           entries := List.map (fun data : ByteArray =>
             ({ data, extensions := [] } : CertificateEntry)) clientConfig.certificates } :
          CertificateMessage) := rfl
  have accepted : serverStep serverConfig state input = .ok next := by
    rw [certificateMessageEq] at read
    have appended' := appended
    rw [requestSaved, phase] at appended'
    simp [serverStep, phase, read, requestSaved, certNonempty, receivedCertificate,
      next, nextState, received, ensure, saved, bind, Except.bind, pure, Except.pure]
    rw [appended']
  refine ⟨next, accepted, ?_⟩
  simp [next, nextState, received]

/-- A server accepts the CertificateVerify emitted by a client with a matching key. -/
theorem serverCertificateVerify_emitted {clientConfig serverConfig : Config}
    {state clientCertificateState clientCertificateVerifyState : State}
    {request : CertificateRequest} {input : FlightMessage} {offered : List CodePoint}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The client configuration validates.
    (clientValid : validateConfig clientConfig = .ok ())
    -- The server waits for the client's CertificateVerify.
    (phase : state.phase = .clientCertificateVerify)
    -- The server saved the CertificateRequest.
    (requestSaved : state.request = some request)
    -- The server saved the client's authenticated chain.
    (peerChain : state.peerChain = clientConfig.certificates)
    -- The request's signature algorithms decode to `offered`.
    (offeredRead : offeredSignatureSchemes request.extensions = .ok offered)
    -- The request offers exactly the server's configured algorithms.
    (offeredEq : offered = serverConfig.policy.signatureSchemes)
    -- The server authenticates the client's chain as `peer`.
    (authenticated : authenticate serverConfig none clientConfig.certificates = .ok peer)
    -- The client and server have the same transcript before CertificateVerify.
    (transcript : state.transcript.bytes = clientCertificateState.transcript.bytes)
    -- The client emitted CertificateVerify and its resulting state.
    (emitted : sendCertificateVerify clientConfig false offered clientCertificateState =
      .ok (clientCertificateVerifyState, input))
    -- The emitted input fits the receiver's input bound.
    (small : input.data.size ≤ maxMessageSize) :
    -- The server accepts the input and returns `next`.
    ∃ next, serverStep serverConfig state input = .ok next ∧
      -- The next phase waits for Finished.
      next.state.phase = .clientFinished ∧
      -- The next transcript appends CertificateVerify.
      next.state.transcript.bytes = state.transcript.bytes ++ input.data ∧
      -- The saved ClientHello is unchanged.
      next.state.hello = state.hello ∧
      -- The retry marker is unchanged.
      next.state.retry = state.retry ∧
      -- The negotiated values are unchanged.
      next.state.negotiated = state.negotiated ∧
      -- The authenticated client chain is unchanged.
      next.state.peerChain = state.peerChain ∧
      -- The saved CertificateRequest is unchanged.
      next.state.request = state.request := by
  have hcv := emitted
  simp only [sendCertificateVerify, bind_ok_iff] at hcv
  obtain ⟨selectedAlgorithm, hselected, content, hsign, cvEmit⟩ := hcv
  have read : readMessage .handshake input =
      .ok (.certificateVerify selectedAlgorithm content) :=
    readMessage_emit_of_small cvEmit small
  have algorithmValue := select_signatureScheme_eq_of_validateConfig clientValid hselected
  have algorithmMember := select_signatureScheme_mem hselected
  have policyMember : selectedAlgorithm ∈ serverConfig.policy.signatureSchemes := by
    rw [← offeredEq]
    exact algorithmMember
  have authenticatedKey := authenticated_publicKeyMatches_none clientValid authenticated
  obtain ⟨signingSecret, signingPoint, signingKey, signingPublic, signingPointEq⟩ :=
    publicKeyMatches_fields authenticatedKey
  let contentValue := certificateVerifyInput false clientCertificateState.transcript.hash
  have signedAlgorithm : Crypto.signCertificateVerify 0x0403 clientConfig.signingKey contentValue =
      .ok content := by
    have signed := mapError_ok_iff.mp hsign
    have selectedAlgorithmEq : selectedAlgorithm = 0x0403 := by
      ext
      exact algorithmValue
    simpa [contentValue, selectedAlgorithmEq] using signed
  have signingPublic' : Libp2p.Tls.readP256 peer.certificate.spki =
      .ok (EthLib.Cryptography.Secp256r1.Point.mul signingSecret .generator) := by
    rw [signingPointEq] at signingPublic
    exact signingPublic
  have verified :
      Crypto.verifyCertificateVerify 0x0403 peer.certificate.spki contentValue content = true :=
    Crypto.verifyCertificateVerify_signCertificateVerify
      clientConfig.signingKey contentValue content peer.certificate.spki signingSecret signingKey
      signingPublic' signedAlgorithm
  have contentEq : certificateVerifyInput false state.transcript.hash = contentValue := by
    simp [contentValue, Transcript.hash, transcript]
  have verifiedP256 : Libp2p.Tls.verifyP256 peer.certificate.spki contentValue content = true :=
    (Crypto.verifyCertificateVerify_eq_true_iff
      0x0403 peer.certificate.spki contentValue content).mp verified |>.2
  have authenticatedState : authenticate serverConfig none state.peerChain = .ok peer := by
    rw [peerChain]
    exact authenticated
  have checked : checkCertificateVerify serverConfig none false offered state
      selectedAlgorithm content = .ok () := by
    rw [checkCertificateVerify_eq_ok_iff]
    refine ⟨algorithmMember, policyMember, ?_, ?_⟩
    · exact algorithmValue
    · refine ⟨peer, authenticatedState, ?_⟩
      simpa [contentEq] using verifiedP256
  let received : State := { state with transcript :=
    { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried } }
  let nextState : State := { received with phase := .clientFinished }
  let next : Step := { state := nextState, output := [], completion := none }
  have appended : appendReceived state input = .ok received := by
    exact appendReceived_of_read read (by simp [Message.isRetry])
  have accepted : serverStep serverConfig state input = .ok next := by
    simp [serverStep, phase, read, requestSaved, offeredRead, checked, appended,
      received, next, nextState, bind, Except.bind, saved, pure, Except.pure]
  refine ⟨next, accepted, ?_⟩
  simp [next, nextState, received]

/-- A server accepts the Finished emitted by a client with the agreed handshake secret. -/
theorem serverFinished_emitted {serverConfig : Config}
    {state clientCertificateVerifyState finishedState : State}
    {serverNegotiated clientNegotiated : Negotiated} {input : FlightMessage}
    {finalSecrets : KeySchedule} {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The server waits for the client's Finished.
    (phase : state.phase = .clientFinished)
    -- The server saves `serverNegotiated`.
    (serverNegotiated_eq : state.negotiated = some serverNegotiated)
    -- The client saves `clientNegotiated`.
    (clientNegotiated_eq : clientCertificateVerifyState.negotiated = some clientNegotiated)
    -- The two sides have the same client handshake traffic secret.
    (handshakeSecret : serverNegotiated.secrets.clientHandshake =
      clientNegotiated.secrets.clientHandshake)
    -- The server and client have the same transcript before Finished.
    (transcript : state.transcript.bytes = clientCertificateVerifyState.transcript.bytes)
    -- The client emitted Finished and its resulting state.
    (emitted : sendFinished false clientCertificateVerifyState =
      .ok (finishedState, input))
    -- The emitted input fits the receiver's input bound.
    (small : input.data.size ≤ maxMessageSize)
    -- The key schedule accepts the saved server transcript.
    (finalSchedule : keySchedule (bytesOfVector serverNegotiated.sharedSecret)
      serverNegotiated.helloTranscript serverNegotiated.serverTranscript = .ok finalSecrets)
    -- The server authenticates the client's chain as `peer`.
    (authenticated : authenticate serverConfig none state.peerChain = .ok peer) :
    -- The server accepts the input and returns `next`.
    ∃ next, serverStep serverConfig state input = .ok next ∧
      -- The next phase is complete.
      next.state.phase = .complete ∧
      -- The next transcript appends Finished.
      next.state.transcript.bytes = state.transcript.bytes ++ input.data ∧
      -- The completion identifies the authenticated client chain and peer.
      ∃ result, next.completion = some result ∧ result.peerId = peer.peerId ∧
        result.peerChain = state.peerChain := by
  have hfinished := emitted
  simp only [sendFinished, bind_ok_iff] at hfinished
  obtain ⟨savedNegotiated, hsaved, verifyValue, hverifyValue, finishedEmit⟩ := hfinished
  have savedEq : savedNegotiated = clientNegotiated := by
    have savedOption := (saved_eq_ok_iff _ _).mp hsaved
    exact Option.some.inj (savedOption.symm.trans clientNegotiated_eq)
  have read : readMessage .handshake input = .ok (.finished (bytesOfVector verifyValue)) :=
    readMessage_emit_of_small finishedEmit small
  have checked : checkFinished false state (bytesOfVector verifyValue) = .ok () := by
    rw [checkFinished_eq_ok_iff]
    refine ⟨serverNegotiated, verifyValue, serverNegotiated_eq, ?_, rfl⟩
    rw [transcript, handshakeSecret]
    simpa [savedEq] using mapError_ok_iff.mp hverifyValue
  let received : State := { state with transcript :=
    { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried } }
  let completedNegotiated : Negotiated :=
    { serverNegotiated with secrets := finalSecrets }
  let result : Completion :=
    { peerId := peer.peerId, peerChain := state.peerChain, negotiated := completedNegotiated }
  let nextState : State :=
    { received with phase := .complete, negotiated := some completedNegotiated }
  let next : Step := { state := nextState, output := [], completion := some result }
  have appended : appendReceived state input = .ok received := by
    exact appendReceived_of_read read (by simp [Message.isRetry])
  have scheduleMapped :
      (keySchedule (bytesOfVector serverNegotiated.sharedSecret)
        serverNegotiated.helloTranscript serverNegotiated.serverTranscript).mapError
        (fun _ => Error.configuration) = .ok finalSecrets := by
    exact mapError_ok_iff.mpr finalSchedule
  have completed : complete serverConfig none received [] = .ok next := by
    simp [complete, received, serverNegotiated_eq, scheduleMapped, authenticated,
      completedNegotiated, result, nextState, next, saved, bind, Except.bind, pure, Except.pure]
  have accepted : serverStep serverConfig state input = .ok next := by
    simpa only [serverStep, phase, read, checked, appended, bind, Except.bind, pure,
      Except.pure] using completed
  refine ⟨next, accepted, ?_, ?_, ?_⟩
  · simp [next, nextState]
  · simp [next, nextState, received]
  · exact ⟨result, rfl, rfl, rfl⟩

/-- A server accepts the final flight of a client after accepting the server flight. -/
theorem clientFlight_accepted_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer clientFinal : Step}
    {afterEe afterCr afterCert afterCv : Step} {serverState : State}
    {clientHello serverHello ee cr cert cv fin : FlightMessage}
    {clientPeer : Libp2p.Tls.AuthenticatedPeer}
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
    -- The client accepts `serverHello` with the result `clientAnswer`.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer)
    -- The client accepts EncryptedExtensions after ServerHello.
    (eeAccepted :
      clientStep clientConfig expected clientAnswer.state ee = .ok afterEe)
    -- The client accepts CertificateRequest after EncryptedExtensions.
    (crAccepted :
      clientStep clientConfig expected afterEe.state cr = .ok afterCr)
    -- The client accepts Certificate after CertificateRequest.
    (certAccepted :
      clientStep clientConfig expected afterCr.state cert = .ok afterCert)
    -- The client accepts CertificateVerify after Certificate.
    (cvAccepted :
      clientStep clientConfig expected afterCert.state cv = .ok afterCv)
    -- The client accepts Finished after CertificateVerify with `clientFinal`.
    (finAccepted :
      clientStep clientConfig expected afterCv.state fin = .ok clientFinal)
    -- Every emitted client message fits the receiver's input bound.
    (clientOutput_small : ∀ message ∈ clientFinal.output,
      message.data.size ≤ maxMessageSize)
    -- The server authenticates the client's configured chain as `clientPeer`.
    (serverAuthenticated :
      authenticate serverConfig none clientConfig.certificates = .ok clientPeer) :
    -- The client emits exactly Certificate, CertificateVerify and Finished.
    ∃ clientCert clientCv clientFin s1 s2 s3,
      -- The emitted client flight has those three messages.
      clientFinal.output = [clientCert, clientCv, clientFin] ∧
      -- The server accepts the client's Certificate.
      serverStep serverConfig serverAnswer.state clientCert = .ok s1 ∧
      -- The server accepts the client's CertificateVerify.
      serverStep serverConfig s1.state clientCv = .ok s2 ∧
      -- The server accepts the client's Finished.
      serverStep serverConfig s2.state clientFin = .ok s3 ∧
      -- The final transcript contains every handshake message in order.
      s3.state.transcript.bytes =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
          fin.data ++ clientCert.data ++ clientCv.data ++ clientFin.data ∧
      -- The final server state is complete.
      s3.state.phase = .complete ∧
      -- The completion reports the authenticated client peer and chain.
      ∃ result, s3.completion = some result ∧ result.peerId = clientPeer.peerId ∧
        result.peerChain = clientConfig.certificates := by
  have clientValid : validateConfig clientConfig = .ok () := by
    have started := clientStarted_ok
    simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at started
    obtain ⟨_, valid, _, _, _, _, _⟩ := started
    simpa using valid
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted'
  obtain ⟨_, _, _, notRetryRandom, rfl⟩ := serverStarted'
  have serverAccepted' := serverAccepted
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted'
  obtain ⟨message, hread, serverRest⟩ := serverAccepted'
  cases message with
  | clientHello hello =>
    change serverClientHello serverConfig (initialState .clientHello) hello clientHello =
      .ok serverAnswer at serverRest
    have serverRest' := serverRest
    rcases Agreement.serverClientHello_cases rfl serverRest' with
      ⟨keyShares, suite, group, share, received, hkeyShares, hfound, hreceived, hflight⟩ |
      ⟨serverNegotiated, retry, prior, sent, hrandom, hemitRetry, houtput⟩
    · obtain ⟨serverSecret, serverShared, ownShare, serverHelloExtensions, eeExtensions,
          requestExtensions, offered, serverHelloState, eeState, requestState, certificateState,
          certificateVerifyState, finishedState, boundaryState, serverHelloMessage, eeMessage,
          requestMessage, serverCertificateMessage, serverCertificateVerifyMessage,
          serverFinishedMessage, negotiatedState, hserverSecret, hserverShared, hownShare,
          hserverHelloExtensions, hserverHelloEmission, hnegotiatedState, heeExtensions,
          heeEmission, hrequestExtensions, hrequestEmission, hcertificateEmission,
          hoffered, hcertificateVerifyEmission, hfinishedEmission, hboundary, outputEq,
          stateEq⟩ := Agreement.serverFlight_emissions hflight
      have outputEq' :
          [serverHelloMessage, eeMessage, requestMessage, serverCertificateMessage,
            serverCertificateVerifyMessage, serverFinishedMessage] =
            [serverHello, ee, cr, cert, cv, fin] := by
        rw [← serverOutput]
        exact outputEq.symm
      cases outputEq'
      obtain ⟨flightNegotiated, flightShared, flightInitial, serverFinalNegotiated, finalSecrets,
        hserverFinalNegotiated, hflightNegotiatedState, serverFinalSchedule,
        serverHandshakeFinal, hflightSharedEq, hflightClientHandshake, hflightSchedule⟩ :=
        serverFlight_final_state hflight
      have hboundary' := hboundary
      simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hboundary'
      obtain ⟨_, _, _, _, hboundaryEq⟩ := hboundary'
      have clientStarted' := clientStarted_ok
      simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted'
      obtain ⟨_, clientValid, hello, made, emitted, hemitted, rfl⟩ := clientStarted'
      have sentEq : emitted.2 = clientHello := by simpa using clientSent
      subst sentEq
      have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello)
        (by simp [Message.isRetry]) hemitted
      have clientPhase : emitted.1.phase = .serverHello := by
        rw [clientStateEq]
        rfl
      have clientRetry : emitted.1.retry = none := by
        rw [clientStateEq]
        rfl
      have serverSent : serverAnswer.output.head? = some serverHello := by
        simp [serverOutput]
      have agreement := Agreement.handshake_agree_of_start clientStarted_ok clientSent serverStarted
        serverAccepted serverSent clientAccepted
      have serverAccepted' := serverAccepted
      simp only [serverStep, initialState, bind_ok_iff] at serverAccepted'
      obtain ⟨message, hread, serverRest⟩ := serverAccepted'
      cases readMessage_emit hemitted hread
      have clientAccepted' := clientAccepted
      simp only [clientStep, clientPhase, bind_ok_iff] at clientAccepted'
      obtain ⟨clientMessage, hclientRead, clientRest⟩ := clientAccepted'
      cases clientMessage with
      | serverHello server =>
        obtain ⟨_, _, serverRandom, _, _, _⟩ :=
          serverHello_fields hflight serverSent hclientRead
        have notRetry : server.random ≠ retryRandom := serverRandom ▸ notRetryRandom
        have serverConfigNotRetry : serverConfig.random ≠ retryRandom := by
          intro same
          exact notRetry (serverRandom.trans same)
        have clientHelloRest :
            clientServerHello clientConfig emitted.1 server serverHello = .ok clientAnswer := by
          simpa using clientRest
        have clientHelloInputs :=
          EthLib.Networking.Proofs.Quic.Tls.ServerFlight.clientServerHello_inputs
            notRetry clientRetry clientHelloRest
        have eeAccepted' := eeAccepted
        simp only [clientStep, clientHelloInputs.1, bind_ok_iff] at eeAccepted'
        obtain ⟨_, heeRead, _⟩ := eeAccepted'
        have eeSmall := readMessage_small_of_ok heeRead
        have no_retry : ¬ (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
            retry.random = retryRandom ∧ clientAnswer.state.negotiated = none ∧
            serverAnswer.state.negotiated = none) := by
          rintro ⟨_, _, _, _, hserverNone⟩
          have contradiction : (none : Option Negotiated) = some flightNegotiated :=
            hserverNone.symm.trans hflightNegotiatedState
          simp at contradiction
        obtain ⟨clientInitial, agreementServerInitial, hclientInitialState,
          hagreementServerState, _, _, hclientSharedAgreement, hclientHelloTranscript,
          hserverHelloTranscript, _, _, hclientHandshakeAgreement, _⟩ :=
          agreement.resolve_right no_retry
        have agreementServerEq : agreementServerInitial = flightNegotiated := by
          apply Option.some.inj
          exact hagreementServerState.symm.trans hflightNegotiatedState
        have clientInitialHandshake :
            clientInitial.secrets.clientHandshake = flightInitial.clientHandshake := by
          calc
            clientInitial.secrets.clientHandshake =
              agreementServerInitial.secrets.clientHandshake :=
              hclientHandshakeAgreement
            _ = flightNegotiated.secrets.clientHandshake := by rw [agreementServerEq]
            _ = flightInitial.clientHandshake := hflightClientHandshake.symm
        have clientInitialShared : clientInitial.sharedSecret = flightShared := by
          calc
            clientInitial.sharedSecret = agreementServerInitial.sharedSecret :=
              hclientSharedAgreement
            _ = flightNegotiated.sharedSecret := by rw [agreementServerEq]
            _ = flightShared := hflightSharedEq
        have clientInitialHello :
            clientInitial.helloTranscript = flightNegotiated.helloTranscript := by
          calc
            clientInitial.helloTranscript = agreementServerInitial.helloTranscript :=
              hclientHelloTranscript.trans hserverHelloTranscript.symm
            _ = flightNegotiated.helloTranscript := by rw [agreementServerEq]
        have eeRead : readMessage .handshake ee = .ok (.encryptedExtensions eeExtensions) :=
          readMessage_emit_of_small heeEmission eeSmall
        have eeStep : clientEncryptedExtensions clientAnswer.state eeExtensions ee =
            .ok afterEe := by
          simpa [clientStep, clientHelloInputs.1, eeRead, bind, Except.bind] using eeAccepted
        have eeFields := clientEncryptedExtensions_negotiated eeRead eeStep
        have crAccepted' := crAccepted
        simp only [clientStep, eeFields.1, bind_ok_iff] at crAccepted'
        obtain ⟨_, hcrRead, _⟩ := crAccepted'
        have crSmall := readMessage_small_of_ok hcrRead
        let request : CertificateRequest :=
          { context := ByteArray.empty, extensions := requestExtensions }
        have crRead : readMessage .handshake cr = .ok (.certificateRequest request) := by
          simpa [request] using readMessage_emit_of_small hrequestEmission crSmall
        have crStep : clientCertificateRequest clientConfig afterEe.state request cr =
            .ok afterCr := by
          simpa [clientStep, eeFields.1, crRead, bind, Except.bind] using crAccepted
        have crFields := clientCertificateRequest_negotiated crRead crStep
        have certAccepted' := certAccepted
        simp only [clientStep, crFields.1, bind_ok_iff] at certAccepted'
        obtain ⟨_, hcertRead, _⟩ := certAccepted'
        have certSmall := readMessage_small_of_ok hcertRead
        have certRead : readMessage .handshake cert =
            .ok (certificateMessage serverConfig) :=
          readMessage_emit_of_small hcertificateEmission certSmall
        have certFields := clientCertificate_negotiated crFields.1 certRead certAccepted
        have cvFields := clientCertificateVerify_negotiated certFields.1 cvAccepted
        have cvAccepted' := cvAccepted
        simp only [clientStep, certFields.1, bind_ok_iff] at cvAccepted'
        obtain ⟨_, hcvRead, _⟩ := cvAccepted'
        have cvSmall := readMessage_small_of_ok hcvRead
        have finAccepted' := finAccepted
        simp only [clientStep, cvFields.1, bind_ok_iff] at finAccepted'
        obtain ⟨_, finReadAny, _⟩ := finAccepted'
        have finSmall := readMessage_small_of_ok finReadAny
        have serverOutput_small : ∀ message ∈ serverAnswer.output,
            message.data.size ≤ maxMessageSize := by
          rw [serverOutput]
          intro message hmessage
          simp only [List.mem_cons] at hmessage
          rcases hmessage with rfl | rfl | rfl | rfl | rfl | rfl | hmessage
          · exact readMessage_small_of_ok hclientRead
          · exact eeSmall
          · exact crSmall
          · exact certSmall
          · exact cvSmall
          · exact finSmall
          · simp at hmessage
        obtain ⟨serverPeer, serverAuthenticatedClient⟩ :=
          clientCertificate_authenticated crFields.1 certRead certAccepted
        have serverAuthenticatedClient' :
            authenticate clientConfig (some expected) serverConfig.certificates =
              .ok serverPeer := by
          simpa [certificateMessage, Function.comp_def] using serverAuthenticatedClient
        obtain ⟨afterEe', afterCr', afterCert', afterCv', _, eeAccepted', crAccepted',
          certAccepted', cvAccepted', cvPhase, _, serverTranscript, finRead', _⟩ :=
          serverFlight_accepted_of_start clientStarted_ok clientSent serverStarted serverAccepted
            serverOutput serverOutput_small serverAuthenticatedClient' clientAccepted
        have afterEeEq : afterEe' = afterEe :=
          Except.ok.inj (eeAccepted'.symm.trans eeAccepted)
        cases afterEeEq
        have afterCrEq : afterCr' = afterCr :=
          Except.ok.inj (crAccepted'.symm.trans crAccepted)
        cases afterCrEq
        have afterCertEq : afterCert' = afterCert :=
          Except.ok.inj (certAccepted'.symm.trans certAccepted)
        cases afterCertEq
        have afterCvEq : afterCv' = afterCv :=
          Except.ok.inj (cvAccepted'.symm.trans cvAccepted)
        cases afterCvEq
        obtain ⟨clientReceived, clientBoundary, clientCertificateState,
          clientCertificateVerifyState, clientFinishedState, clientCertificate,
          clientCertificateVerify, clientFinished,
          clientRequest, clientOffered, clientNegotiated, clientAppend, clientBoundaryAccepted,
          clientCertificateEmission, clientRequestSaved, clientOfferedRead,
          clientCertificateVerifyEmission, clientFinishedEmission, clientComplete, clientOutput,
          clientCertificateSmall, clientCertificateVerifySmall, clientFinishedSmall,
          clientFinishedStateNegotiated, clientCertificateVerifyNegotiated⟩ :=
          clientFinished_state cvPhase finRead' finAccepted clientOutput_small
        have clientFinishedNegotiated := sendFinished_negotiated clientFinishedEmission
        have helloSaved : clientAnswer.state.hello = some hello := by
          rw [clientHelloInputs.2.1, clientStateEq]
        have afterCvNegotiated : afterCv.state.negotiated = clientAnswer.state.negotiated := by
          exact cvFields.2.1.trans (certFields.2.1.trans (crFields.2.1.trans eeFields.2.1))
        have clientReceivedNegotiated : clientReceived.negotiated = afterCv.state.negotiated := by
          have receivedEq :=
            appendReceived_eq_of_read finRead' (by simp [Message.isRetry]) clientAppend
          rw [receivedEq]
        have clientReceivedNegotiated' : clientReceived.negotiated = some clientInitial := by
          calc
            clientReceived.negotiated = afterCv.state.negotiated := clientReceivedNegotiated
            _ = clientAnswer.state.negotiated := afterCvNegotiated
            _ = some clientInitial := hclientInitialState
        have clientBoundary' := clientBoundaryAccepted
        simp only [serverBoundary, bind_ok_iff, pure, Except.pure,
          Except.ok.injEq] at clientBoundary'
        obtain ⟨clientBoundaryNegotiated, hclientBoundarySaved, clientFinalSecrets,
          hclientFinalSchedule, hclientBoundaryEq⟩ := clientBoundary'
        have clientBoundaryInput : clientBoundaryNegotiated = clientInitial := by
          have savedOption := (saved_eq_ok_iff _ _).mp hclientBoundarySaved
          exact Option.some.inj (savedOption.symm.trans clientReceivedNegotiated')
        have clientCertificateStateNegotiated :
            clientCertificateState.negotiated = clientBoundary.negotiated := by
          rw [emit_eq_of_not_retry (message := certificateMessage clientConfig)
            (by simp [certificateMessage, Message.isRetry]) clientCertificateEmission]
        have clientVerifyNegotiated := sendCertificateVerify_negotiated
          clientCertificateVerifyEmission
        have clientBoundaryNegotiatedState : clientBoundary.negotiated = some clientNegotiated := by
          calc
            clientBoundary.negotiated = clientCertificateState.negotiated :=
              clientCertificateStateNegotiated.symm
            _ = clientCertificateVerifyState.negotiated := clientVerifyNegotiated.symm
            _ = clientFinishedState.negotiated := clientFinishedNegotiated.symm
            _ = some clientNegotiated := clientFinishedStateNegotiated
        let clientFinalNegotiated : Negotiated :=
          { suite := clientBoundaryNegotiated.suite, group := clientBoundaryNegotiated.group,
            sharedSecret := clientBoundaryNegotiated.sharedSecret,
            helloTranscript := clientBoundaryNegotiated.helloTranscript,
            serverTranscript := clientReceived.transcript.bytes, secrets := clientFinalSecrets }
        have hclientBoundaryStateNegotiated :
            clientBoundary.negotiated = some clientFinalNegotiated := by
          have h := congrArg (fun value : State => value.negotiated) hclientBoundaryEq
          simpa [clientFinalNegotiated] using h.symm
        have hclientFinalNegotiated : clientFinalNegotiated = clientNegotiated := by
          apply Option.some.inj
          exact hclientBoundaryStateNegotiated.symm.trans clientBoundaryNegotiatedState
        have hclientScheduleRaw :
            keySchedule (bytesOfVector clientBoundaryNegotiated.sharedSecret)
              clientBoundaryNegotiated.helloTranscript clientReceived.transcript.bytes =
                .ok clientFinalSecrets :=
          mapError_ok_iff.mp hclientFinalSchedule
        have hclientScheduleAligned :
            keySchedule (bytesOfVector flightShared) flightNegotiated.helloTranscript
              clientReceived.transcript.bytes = .ok clientFinalSecrets := by
          simpa [clientBoundaryInput, clientInitialShared, clientInitialHello]
            using hclientScheduleRaw
        have clientFinalFields :=
          keySchedule_handshake_fields_eq hflightSchedule hclientScheduleAligned
        have clientHandshakeFinal : clientNegotiated.secrets.clientHandshake =
            flightInitial.clientHandshake := by
          calc
            clientNegotiated.secrets.clientHandshake = clientFinalSecrets.clientHandshake := by
              have h := congrArg (fun value : Negotiated => value.secrets.clientHandshake)
                hclientFinalNegotiated
              exact h.symm
            _ = flightInitial.clientHandshake := clientFinalFields.2.2.1.symm
        have serverPhase : serverAnswer.state.phase = .clientCertificate := by
          rw [stateEq]
        have requestStateRequest : requestState.request = some request := by
          have h := emit_eq_of_not_retry (message := .certificateRequest request)
            (by simp [Message.isRetry]) hrequestEmission
          rw [h]
        have certificateStateRequest : certificateState.request = requestState.request := by
          rw [emit_eq_of_not_retry (message := certificateMessage serverConfig)
            (by simp [certificateMessage, Message.isRetry]) hcertificateEmission]
        have hcv := hcertificateVerifyEmission
        simp only [sendCertificateVerify, bind_ok_iff] at hcv
        obtain ⟨_, _, _, _, cvEmit⟩ := hcv
        have certificateVerifyStateRequest :
            certificateVerifyState.request = certificateState.request := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) cvEmit]
        have hfinished := hfinishedEmission
        simp only [sendFinished, bind_ok_iff] at hfinished
        obtain ⟨_, _, _, _, finishedEmit⟩ := hfinished
        have finishedStateRequest : finishedState.request = certificateVerifyState.request := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) finishedEmit]
        have finishedRequest : finishedState.request = some request := by
          calc
            finishedState.request = certificateVerifyState.request := finishedStateRequest
            _ = certificateState.request := certificateVerifyStateRequest
            _ = requestState.request := certificateStateRequest
            _ = some request := requestStateRequest
        have hboundaryRequest : boundaryState.request = finishedState.request := by
          have h := congrArg (fun value : State => value.request) hboundaryEq
          simpa using h.symm
        have serverRequestSaved : serverAnswer.state.request = some request := by
          rw [stateEq, hboundaryRequest, finishedRequest]
        have hboundaryTranscript :
            boundaryState.transcript.bytes = finishedState.transcript.bytes := by
          have h := congrArg (fun value : State => value.transcript.bytes) hboundaryEq
          simpa using h.symm
        have serverAnswerTranscript :
            serverAnswer.state.transcript.bytes = finishedState.transcript.bytes := by
          rw [stateEq, hboundaryTranscript]
        have receivedTranscript : received.transcript.bytes = emitted.2.data := by
          have h := appendReceived_eq_of_read hread (by simp [Message.isRetry]) hreceived
          rw [h]
          simp [initialState]
        have serverHelloTranscript :
            serverHelloState.transcript.bytes = emitted.2.data ++ serverHello.data := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry, serverConfigNotRetry])
            hserverHelloEmission]
          simp [receivedTranscript]
        have negotiatedTranscript :
            negotiatedState.transcript.bytes = serverHelloState.transcript.bytes := by
          have h := hnegotiatedState
          simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          rfl
        have eeTranscript : eeState.transcript.bytes =
            negotiatedState.transcript.bytes ++ ee.data := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) heeEmission]
        have requestTranscript : requestState.transcript.bytes =
            eeState.transcript.bytes ++ cr.data := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) hrequestEmission]
        have certificateTranscript : certificateState.transcript.bytes =
            requestState.transcript.bytes ++ cert.data := by
          rw [emit_eq_of_not_retry (by simp [certificateMessage, Message.isRetry])
            hcertificateEmission]
        have certificateVerifyTranscript : certificateVerifyState.transcript.bytes =
            certificateState.transcript.bytes ++ cv.data := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) cvEmit]
        have finishedTranscript : finishedState.transcript.bytes =
            certificateVerifyState.transcript.bytes ++ fin.data := by
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) finishedEmit]
        have clientBoundaryTranscript :
            clientBoundary.transcript.bytes = clientReceived.transcript.bytes := by
          have h := congrArg (fun value : State => value.transcript.bytes) hclientBoundaryEq
          simpa using h.symm
        have clientReceivedTranscript :
            clientReceived.transcript.bytes = afterCv.state.transcript.bytes ++ fin.data := by
          have h := appendReceived_eq_of_read finRead' (by simp [Message.isRetry]) clientAppend
          rw [h]
        have clientCertificateTranscript : clientCertificateState.transcript.bytes =
            clientBoundary.transcript.bytes ++ clientCertificate.data := by
          rw [emit_eq_of_not_retry (message := certificateMessage clientConfig)
            (by simp [certificateMessage, Message.isRetry]) clientCertificateEmission]
        have clientCertificateVerifyTranscript :
            clientCertificateVerifyState.transcript.bytes =
              clientCertificateState.transcript.bytes ++ clientCertificateVerify.data := by
          have clientHcv := clientCertificateVerifyEmission
          simp only [sendCertificateVerify, bind_ok_iff] at clientHcv
          obtain ⟨_, _, _, _, clientCvEmit⟩ := clientHcv
          rw [emit_eq_of_not_retry (by simp [Message.isRetry]) clientCvEmit]
        have offeredRequest :
            offeredSignatureSchemes request.extensions =
              .ok serverConfig.policy.signatureSchemes := by
          have h := hrequestExtensions
          simp [List.mapM, List.mapM.loop, encodedPayload] at h
          obtain ⟨encoded, hencoded, rfl⟩ := h
          have hencoded' :
              encodedPayload (.signatureAlgorithms serverConfig.policy.signatureSchemes) =
                .ok encoded := by
            simpa [encodedPayload] using hencoded
          have hkind := Agreement.encodedPayload_kind hencoded'
          have hdecoded :
              decodePayload PayloadForm.signatureAlgorithms encoded =
                .ok (.signatureAlgorithms serverConfig.policy.signatureSchemes) := by
            simpa [Payload.form, PayloadForm.type] using
              Agreement.encodedPayload_decode hencoded'
          simp [request, offeredSignatureSchemes, payload, extension, Payload.form,
            PayloadForm.type, hkind, required, liftWireError, hdecoded, bind, Except.bind,
            pure, Except.pure]
        have serverFlightTranscript :
            finishedState.transcript.bytes =
              emitted.2.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
                fin.data := by
          calc
            finishedState.transcript.bytes =
                certificateVerifyState.transcript.bytes ++ fin.data := finishedTranscript
            _ = (certificateState.transcript.bytes ++ cv.data) ++ fin.data := by
              rw [certificateVerifyTranscript]
            _ = (requestState.transcript.bytes ++ cert.data ++ cv.data) ++ fin.data := by
              rw [certificateTranscript]
            _ = (eeState.transcript.bytes ++ cr.data ++ cert.data ++ cv.data) ++ fin.data := by
              rw [requestTranscript]
            _ = (negotiatedState.transcript.bytes ++ ee.data ++ cr.data ++ cert.data ++ cv.data) ++
                fin.data := by
              rw [eeTranscript]
            _ = (serverHelloState.transcript.bytes ++ ee.data ++ cr.data ++ cert.data ++ cv.data) ++
                fin.data := by
              rw [negotiatedTranscript]
            _ = (emitted.2.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++
                cv.data) ++ fin.data := by
              rw [serverHelloTranscript]
        have finishedAfterCvTranscript :
            finishedState.transcript.bytes = afterCv.state.transcript.bytes ++ fin.data := by
          rw [serverTranscript]
          simp [serverFlightTranscript]
        have serverCertificateTranscript :
            serverAnswer.state.transcript.bytes ++ clientCertificate.data =
              clientCertificateState.transcript.bytes := by
          calc
            serverAnswer.state.transcript.bytes ++ clientCertificate.data =
                finishedState.transcript.bytes ++ clientCertificate.data := by
              rw [serverAnswerTranscript]
            _ = (afterCv.state.transcript.bytes ++ fin.data) ++ clientCertificate.data := by
              rw [finishedAfterCvTranscript]
            _ = clientBoundary.transcript.bytes ++ clientCertificate.data := by
              rw [← clientReceivedTranscript, clientBoundaryTranscript]
            _ = clientCertificateState.transcript.bytes := clientCertificateTranscript.symm
        have clientReceivedRequest : clientReceived.request = afterCv.state.request := by
          have h := appendReceived_eq_of_read finRead' (by simp [Message.isRetry]) clientAppend
          rw [h]
        have clientBoundaryRequestEq : clientReceived.request = clientBoundary.request := by
          have h := congrArg (fun value : State => value.request) hclientBoundaryEq
          simpa using h
        have clientBoundaryRequest : clientBoundary.request = some clientRequest := by
          exact (saved_eq_ok_iff _ _).mp clientRequestSaved
        have afterCvRequest : afterCv.state.request = some request := by
          exact cvFields.2.2.trans (certFields.2.2.trans crFields.2.2)
        have clientBoundaryRequestServer : clientBoundary.request = some request := by
          calc
            clientBoundary.request = clientReceived.request := clientBoundaryRequestEq.symm
            _ = afterCv.state.request := clientReceivedRequest
            _ = some request := afterCvRequest
        have clientRequestEq : clientRequest = request := by
          exact Option.some.inj (clientBoundaryRequest.symm.trans clientBoundaryRequestServer)
        have clientOfferedRead' :
            offeredSignatureSchemes request.extensions = .ok clientOffered := by
          simpa [clientRequestEq] using clientOfferedRead
        have clientOfferedEq : clientOffered = serverConfig.policy.signatureSchemes := by
          exact Except.ok.inj (clientOfferedRead'.symm.trans offeredRequest)
        have clientCertRead : readMessage .handshake clientCertificate =
            .ok (certificateMessage clientConfig) :=
          readMessage_emit_of_small clientCertificateEmission clientCertificateSmall
        obtain ⟨serverCertificateState, serverCertificateAccepted, serverCertificatePhase,
          serverCertificateStepTranscript, serverCertificateStepHello, serverCertificateStepRetry,
          serverCertificateStepNegotiated, serverCertificateStepPeerChain,
          serverCertificateStepRequest⟩ :=
          serverCertificate_emitted serverPhase serverRequestSaved serverAuthenticated
            clientCertRead
        have serverCertificateVerifyTranscript :
            serverCertificateState.state.transcript.bytes =
              clientCertificateState.transcript.bytes := by
          exact serverCertificateStepTranscript.trans serverCertificateTranscript
        obtain ⟨serverCertificateVerifyState, serverCertificateVerifyAccepted,
          serverCertificateVerifyPhase, serverCertificateVerifyStepTranscript,
          serverCertificateVerifyStepHello, serverCertificateVerifyStepRetry,
          serverCertificateVerifyStepNegotiated, serverCertificateVerifyStepPeerChain,
          serverCertificateVerifyStepRequest⟩ :=
          serverCertificateVerify_emitted clientValid serverCertificatePhase
            (serverCertificateStepRequest.trans serverRequestSaved)
            serverCertificateStepPeerChain clientOfferedRead' clientOfferedEq serverAuthenticated
            serverCertificateVerifyTranscript clientCertificateVerifyEmission
            clientCertificateVerifySmall
        have serverFinishedTranscript :
            serverCertificateVerifyState.state.transcript.bytes =
              clientCertificateVerifyState.transcript.bytes := by
          calc
            serverCertificateVerifyState.state.transcript.bytes =
                serverCertificateState.state.transcript.bytes ++ clientCertificateVerify.data :=
              serverCertificateVerifyStepTranscript
            _ = (clientCertificateState.transcript.bytes ++ clientCertificateVerify.data) := by
              rw [serverCertificateVerifyTranscript]
            _ = clientCertificateVerifyState.transcript.bytes :=
              clientCertificateVerifyTranscript.symm
        have serverCertificateVerifyNegotiated :
            serverCertificateVerifyState.state.negotiated = some serverFinalNegotiated := by
          calc
            serverCertificateVerifyState.state.negotiated =
              serverCertificateState.state.negotiated :=
              serverCertificateVerifyStepNegotiated
            _ = serverAnswer.state.negotiated := serverCertificateStepNegotiated
            _ = some serverFinalNegotiated := hserverFinalNegotiated
        have handshakeSecret :
            serverFinalNegotiated.secrets.clientHandshake =
              clientNegotiated.secrets.clientHandshake := by
          calc
            serverFinalNegotiated.secrets.clientHandshake = flightInitial.clientHandshake :=
              serverHandshakeFinal
            _ = clientNegotiated.secrets.clientHandshake := clientHandshakeFinal.symm
        have serverFinishedAuthenticated :
            authenticate serverConfig none serverCertificateVerifyState.state.peerChain =
              .ok clientPeer := by
          rw [serverCertificateVerifyStepPeerChain, serverCertificateStepPeerChain]
          exact serverAuthenticated
        obtain ⟨serverFinishedState, serverFinishedAccepted, serverFinishedPhase,
          serverFinishedStepTranscript, serverFinishedStepPeerId,
          serverFinishedStepPeerChain, serverFinishedResult⟩ :=
          serverFinished_emitted (serverConfig := serverConfig) serverCertificateVerifyPhase
            serverCertificateVerifyNegotiated clientCertificateVerifyNegotiated handshakeSecret
            serverFinishedTranscript clientFinishedEmission clientFinishedSmall serverFinalSchedule
            serverFinishedAuthenticated
        refine ⟨clientCertificate, clientCertificateVerify, clientFinished,
          serverCertificateState, serverCertificateVerifyState, serverFinishedState,
          clientOutput, serverCertificateAccepted, serverCertificateVerifyAccepted,
          serverFinishedAccepted, ?_, serverFinishedPhase, ?_⟩
        · calc
            serverFinishedState.state.transcript.bytes =
                serverCertificateVerifyState.state.transcript.bytes ++ clientFinished.data :=
              serverFinishedStepTranscript
            _ = clientCertificateVerifyState.transcript.bytes ++ clientFinished.data := by
              rw [serverFinishedTranscript]
            _ = (clientCertificateState.transcript.bytes ++ clientCertificateVerify.data) ++
                clientFinished.data := by
              rw [clientCertificateVerifyTranscript]
            _ = ((clientBoundary.transcript.bytes ++ clientCertificate.data) ++
                clientCertificateVerify.data) ++ clientFinished.data := by
              rw [clientCertificateTranscript]
            _ = (((afterCv.state.transcript.bytes ++ fin.data) ++ clientCertificate.data) ++
                clientCertificateVerify.data) ++ clientFinished.data := by
              rw [clientBoundaryTranscript, clientReceivedTranscript]
            _ = (emitted.2.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
                fin.data ++ clientCertificate.data ++ clientCertificateVerify.data) ++
                clientFinished.data := by
              rw [serverTranscript]
        · refine ⟨serverFinishedStepPeerId, serverFinishedStepPeerChain,
            serverFinishedResult.1, ?_⟩
          exact serverFinishedResult.2.trans
            (serverCertificateVerifyStepPeerChain.trans serverCertificateStepPeerChain)
      | _ => simp at clientRest
    · simp [serverOutput] at houtput
  | _ => simp at serverRest

end EthLib.Networking.Proofs.Quic.Tls.ClientFlight
