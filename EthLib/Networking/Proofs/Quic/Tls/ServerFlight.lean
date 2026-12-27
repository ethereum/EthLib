module

public import EthLib.Networking.Proofs.Quic.Tls
public import EthLib.Networking.Proofs.Quic.Tls.Agreement
public import EthLib.Networking.Proofs.Quic.Tls.ServerFlight.Lemmas

/-!
# Proof: client acceptance of the server TLS flight

This module composes per-message lemmas for a fresh client.

It receives ServerHello through Finished.

It does not prove the client's return flight.

It does not prove security against an active attacker.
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
    -- The witnesses are the client states after four messages and Finished data.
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
      -- The transcript contains ClientHello through CertificateVerify in order.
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
      let serverHelloEmitted : State × FlightMessage := (serverHelloState, serverHelloMessage)
      let eeEmitted : State × FlightMessage := (eeState, eeMessage)
      let requestEmitted : State × FlightMessage := (requestState, requestMessage)
      let certificateEmitted : State × FlightMessage := (certificateState, certificateMessageValue)
      let certificateVerifyEmitted : State × FlightMessage :=
        (certificateVerifyState, certificateVerifyMessage)
      let finishedEmitted : State × FlightMessage := (finishedState, finishedMessage)
      have hserverHelloEmitted :
          emit { received with hello := some hello } .initial
              (.serverHello
                { random := serverConfig.random, legacySessionIdEcho := hello.legacySessionId,
                  cipherSuite := suite, extensions := serverHelloExtensions }) =
            .ok serverHelloEmitted := by
        simpa [serverHelloEmitted] using hserverHelloEmission
      have heeEmitted : emit negotiatedState .handshake (.encryptedExtensions eeEncoded) =
          .ok eeEmitted := by
        simpa [eeEmitted] using heeEmission
      have hrequestEmitted :
          emit { eeState with
              request := some { context := .empty, extensions := requestExtensions } }
              .handshake
                (.certificateRequest { context := .empty, extensions := requestExtensions }) =
            .ok requestEmitted := by
        simpa [requestEmitted] using hrequestEmission
      have hcertificateEmitted :
          emit requestState .handshake (certificateMessage serverConfig) =
            .ok certificateEmitted := by
        simpa [certificateEmitted] using hcertificateEmission
      have hcertificateVerifyEmitted :
          sendCertificateVerify serverConfig true offered certificateState =
            .ok certificateVerifyEmitted := by
        simpa [certificateVerifyEmitted] using hcertificateVerifyEmission
      have hfinishedEmitted : sendFinished true certificateVerifyState =
          .ok finishedEmitted := by
        simpa [finishedEmitted] using hfinishedEmission
      have outputEq :
          [serverHelloMessage, eeMessage, requestMessage, certificateMessageValue,
            certificateVerifyMessage, finishedMessage] =
            [serverHello, ee, cr, cert, cv, fin] := by
        rw [← serverOutput]
        exact outputsEq.symm
      cases outputEq
      have eeRead : readMessage .handshake ee = .ok (.encryptedExtensions eeEncoded) :=
        readMessage_emit_of_small heeEmitted
          (serverOutput_small ee (by simp [serverOutput]))
      let request : CertificateRequest :=
        { context := .empty, extensions := requestExtensions }
      have crRead : readMessage .handshake cr = .ok (.certificateRequest request) := by
        simpa [request] using readMessage_emit_of_small hrequestEmitted
          (serverOutput_small cr (by simp [serverOutput]))
      have certRead : readMessage .handshake cert = .ok (certificateMessage serverConfig) :=
        readMessage_emit_of_small hcertificateEmitted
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
      have certNonempty : serverConfig.certificates ≠ [] := by
        intro empty
        have auth' := authenticated
        rw [empty] at auth'
        simp only [authenticate, Libp2p.Tls.authenticatePeer, Libp2p.Tls.authenticate,
          bind, Except.bind, Except.mapError] at auth'
        contradiction
      have crHelloSaved : afterCr.state.hello = some hello := by
        rw [crHello, eeHello, helloSaved]
      obtain ⟨afterCert, certAccepted, certPhase, certTranscript, certHello, certRetry,
        certNegotiated, certPeerChain, certRequest⟩ := clientCertificate_emitted
        crPhase crHelloSaved authenticated certNonempty certRead
      have stepCert :
          clientStep clientConfig expected afterCr.state cert = .ok afterCert := certAccepted
      have serverHelloFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [Message.isRetry, serverConfigNotRetry]) hserverHelloEmitted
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
        (by simp [Message.isRetry]) heeEmitted
      have eeServerTranscript : eeState.transcript.bytes =
          negotiatedState.transcript.bytes ++ ee.data := eeFields.1
      have requestFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [Message.isRetry]) hrequestEmitted
      have requestServerTranscript : requestState.transcript.bytes =
          eeState.transcript.bytes ++ cr.data := requestFields.1
      have certificateFields := emit_transcript_and_negotiated_of_not_retry
        (by simp [certificateMessage, Message.isRetry]) hcertificateEmitted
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
      have emittedCv : sendCertificateVerify serverConfig true offered certificateState =
          .ok (certificateVerifyState, cv) := by
        simpa [certificateVerifyEmitted] using hcertificateVerifyEmission
      obtain ⟨afterCv, cvAccepted, cvPhase, cvTranscript, cvHello, cvRetry,
        cvNegotiated, cvPeerChain, cvRequest⟩ := clientCertificateVerify_step
        (clientValid := clientValidUnit) (serverValid := serverValidUnit)
        certPhase certHelloSaved offeredRead authenticated certPeerChain transcriptEq emittedCv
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
        sendCertificateVerify_negotiated hcertificateVerifyEmitted
      have certificateVerifyNegotiatedEq :
          certificateVerifyState.negotiated = negotiatedState.negotiated :=
        hCertificateVerifyNegotiated.trans
          (hCertificateNegotiated.trans (hRequestNegotiated.trans hEeNegotiated))
      have hfinished := hfinishedEmitted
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
      have hverifyValue' :
          Except.mapError (fun _x => Error.configuration)
              (finishedVerifyData clientNegotiated.secrets.serverHandshake
                certificateVerifyState.transcript.bytes) = .ok verifyValue := by
        simpa [clientSavedHandshake] using hverifyValue
      obtain ⟨finRead, finishedChecked⟩ := clientFinished_emitted
        (client := afterCv.state) (certificateVerifyState := certificateVerifyState)
        (finishedState := finishedState) (input := fin) (savedNegotiated := clientNegotiated)
        (verifyValue := verifyValue) cvPhase afterCvNegotiated afterCvTranscript hverifyValue'
        finishedEmit (serverOutput_small fin (by simp [serverOutput]))
      refine ⟨afterEe, afterCr, afterCert, afterCv, bytesOfVector verifyValue, stepEe,
        stepCr, stepCert, stepCv, cvPhase, cvPeerChain.trans certPeerChain, ?_, finRead,
        finishedChecked⟩
      rw [cvTranscript, certTranscript, crTranscript, eeTranscript, clientHelloTranscript,
        clientTranscript]
    | _ => simp at clientRest
  · simp [serverOutput] at houtput


end EthLib.Networking.Proofs.Quic.Tls.ServerFlight
