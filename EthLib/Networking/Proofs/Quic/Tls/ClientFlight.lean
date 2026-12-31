module

public import EthLib.Networking.Proofs.Quic.Tls.ServerFlight
import EthLib.Networking.Proofs.Quic.Tls

/-!
# Proof: a server accepts the client's TLS flight

A server with an authenticated client chain accepts the client's final flight of three messages.

Each completion reports the other side's peer ID, which for the client is the expected one.

Both hold the same negotiated values, with the key schedule of RFC 9846 §7.1.

An active attacker is out of scope.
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

/-- Accepting EncryptedExtensions enters the CertificateRequest phase and keeps the other fields. -/
private theorem clientEncryptedExtensions_negotiated {state : State} {extensions : List Extension}
    {input : FlightMessage} {step : Step}
    (read : readMessage .handshake input = .ok (.encryptedExtensions extensions))
    (accepted : clientEncryptedExtensions state extensions input = .ok step) :
    step.state.phase = .certificateRequest ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request := by
  simp only [clientEncryptedExtensions, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, received, hreceived, rfl⟩ := accepted
  rw [appendReceived_eq_of_read read rfl hreceived]
  exact ⟨rfl, rfl, rfl⟩

/-- Accepting CertificateRequest enters the Certificate phase and saves the request. -/
private theorem clientCertificateRequest_negotiated {config : Config} {state : State}
    {request : CertificateRequest} {input : FlightMessage} {step : Step}
    (read : readMessage .handshake input = .ok (.certificateRequest request))
    (accepted : clientCertificateRequest config state request input = .ok step) :
    step.state.phase = .serverCertificate ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = some request := by
  simp only [clientCertificateRequest, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at accepted
  obtain ⟨_, _, _, _, _, _, _, _, received, hreceived, rfl⟩ := accepted
  rw [appendReceived_eq_of_read read rfl hreceived]
  exact ⟨rfl, rfl, rfl⟩

/-- Accepting the server's Certificate authenticates its chain and keeps the other fields. -/
private theorem clientCertificate_negotiated {config : Config} {expected : ByteArray}
    {state : State} {certificate : CertificateMessage} {input : FlightMessage} {step : Step}
    -- The client waits for the server's Certificate.
    (phase : state.phase = .serverCertificate)
    -- The input reads as the Certificate `certificate`.
    (read : readMessage .handshake input = .ok (.certificate certificate))
    -- The client accepts the input with `step`.
    (accepted : clientStep config expected state input = .ok step) :
    -- The client waits for CertificateVerify and keeps its negotiated values and request.
    step.state.phase = .serverCertificateVerify ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧
      -- The client's policy authenticates the received chain.
      ∃ peer, authenticate config (some expected) (certificate.entries.map (·.data)) =
        .ok peer := by
  simp only [clientStep, phase, bind_ok_iff] at accepted
  obtain ⟨message, hread, accepted⟩ := accepted
  cases Except.ok.inj (hread.symm.trans read)
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, checked, hchecked, received, hreceived, rfl⟩ := accepted
  have authenticated := hchecked
  simp only [receiveCertificate, bind_ok_iff, pure, Except.pure] at authenticated
  obtain ⟨_, _, _, _, _, _, peer, hpeer, _⟩ := authenticated
  rw [appendReceived_eq_of_read read rfl hreceived, receiveCertificate_eq hchecked]
  exact ⟨rfl, rfl, rfl, peer, hpeer⟩

/-- Accepting the server's CertificateVerify enters the Finished phase and keeps the fields. -/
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
    obtain ⟨_, _, _, _, _, _, received, hreceived, rfl⟩ := hrest
    rw [appendReceived_eq_of_read hread rfl hreceived]
    exact ⟨rfl, rfl, rfl⟩
  | _ => simp [throw] at hrest

/-- A client step on the server's Finished sends its final flight and completes. -/
private theorem clientFinished_flight {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {value : ByteArray} {step : Step}
    -- The client waits for the server's Finished.
    (phase : state.phase = .serverFinished)
    -- The input reads as a Finished with `value`.
    (read : readMessage .handshake input = .ok (.finished value))
    -- The client accepts the input with `step`.
    (accepted : clientStep config expected state input = .ok step) :
    -- The client holds `negotiated` and the CertificateRequest `request`.
    ∃ negotiated secrets request offered certificateState certificateVerifyState finishedState
      certificate certificateVerify finished,
      state.negotiated = some negotiated ∧ state.request = some request ∧
      -- The key schedule through the server's Finished gives `secrets`.
      keySchedule (bytesOfVector negotiated.sharedSecret) negotiated.helloTranscript
        (state.transcript.bytes ++ input.data) = .ok secrets ∧
      -- The request offers the signature schemes `offered`.
      offeredSignatureSchemes request.extensions = .ok offered ∧
      -- The client emits Certificate after it saves that transcript and those secrets.
      emit { state with
          transcript :=
            { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried }
          negotiated := some { negotiated with
            serverTranscript := state.transcript.bytes ++ input.data, secrets := secrets } }
        .handshake (certificateMessage config) = .ok (certificateState, certificate) ∧
      -- The client emits CertificateVerify.
      sendCertificateVerify config false offered certificateState =
        .ok (certificateVerifyState, certificateVerify) ∧
      -- The client emits Finished.
      sendFinished false certificateVerifyState = .ok (finishedState, finished) ∧
      -- The client's output is those three messages.
      step.output = [certificate, certificateVerify, finished] ∧
      -- The client completes with the transcript through server Finished and those secrets.
      ∃ result, step.completion = some result ∧
        result.negotiated = { negotiated with
          serverTranscript := state.transcript.bytes ++ input.data, secrets := secrets } ∧
        -- It reports the peer chain that the client saved.
        result.peerChain = state.peerChain := by
  have final : clientFinished config expected state value input = .ok step := by
    simpa only [clientStep, phase, read, bind, Except.bind] using accepted
  simp only [clientFinished, bind_ok_iff] at final
  obtain ⟨_, _, received, appended, boundary, bounded, request, hrequest, offered, hoffered,
    ⟨certificateState, certificate⟩, certified, ⟨certificateVerifyState, certificateVerify⟩,
    verified, ⟨finishedState, finished⟩, sent, done⟩ := final
  rw [appendReceived_eq_of_read read rfl appended] at bounded
  obtain ⟨negotiated, secrets, hsaved, hsecrets, rfl⟩ := serverBoundary_eq bounded
  -- The three emissions keep the negotiated values that the boundary saved.
  obtain ⟨_, emitted⟩ := emit_eq certified
  have finishedNegotiated : finishedState.negotiated = some { negotiated with
      serverTranscript := state.transcript.bytes ++ input.data, secrets := secrets } := by
    rw [sendFinished_eq sent, sendCertificateVerify_eq verified, emitted]
  have finishedPeerChain : finishedState.peerChain = state.peerChain := by
    rw [sendFinished_eq sent, sendCertificateVerify_eq verified, emitted]
  -- Completion recomputes the key schedule on the same inputs, so it finds the same secrets.
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, savedNegotiated, _, finalSchedule, _, _, rfl⟩ := done
  rw [saved_eq_ok_iff, finishedNegotiated, Option.some.injEq] at savedNegotiated
  subst savedNegotiated
  cases Except.ok.inj ((mapError_ok_iff.mp finalSchedule).symm.trans hsecrets)
  exact ⟨negotiated, secrets, request, offered, certificateState, certificateVerifyState,
    finishedState, certificate, certificateVerify, finished, hsaved,
    (saved_eq_ok_iff _ _).mp hrequest, hsecrets, hoffered, certified, verified, sent, rfl,
    _, rfl, rfl, finishedPeerChain⟩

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
  obtain ⟨nonempty, received⟩ := receiveCertificate_certificateMessage
    (offered := request.extensions) (state := state) authenticated
  have appended := appendReceived_of_read (state := { state with
    peerChain := clientConfig.certificates }) read rfl
  simp only [certificateMessage] at read
  rw [requestSaved, phase] at appended
  let transcript : Transcript :=
    { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried }
  let next : State := { state with
    phase := .clientCertificateVerify, transcript, peerChain := clientConfig.certificates }
  refine ⟨{ state := next, output := [], completion := none }, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  simp [serverStep, phase, read, requestSaved, nonempty, received, next, transcript, ensure,
    saved, bind, Except.bind, pure, Except.pure]
  rw [appended]

/-- A server accepts the CertificateVerify emitted by a client with a matching key. -/
theorem serverCertificateVerify_emitted {clientConfig serverConfig : Config}
    {state clientCertificateState clientCertificateVerifyState : State}
    {request : CertificateRequest} {input : FlightMessage} {offered : List CodePoint}
    {peer : Libp2p.Tls.AuthenticatedPeer}
    -- The client configuration validates.
    (clientValid : validateConfig clientConfig = .ok ())
    -- The server configuration validates.
    (serverValid : validateConfig serverConfig = .ok ())
    -- The server waits for the client's CertificateVerify.
    (phase : state.phase = .clientCertificateVerify)
    -- The server saved the CertificateRequest.
    (requestSaved : state.request = some request)
    -- The server saved the client's authenticated chain.
    (peerChain : state.peerChain = clientConfig.certificates)
    -- The request's signature algorithms decode to `offered`.
    (offeredRead : offeredSignatureSchemes request.extensions = .ok offered)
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
  obtain ⟨signature, algorithmMember, cvEmit, verified⟩ :=
    sendCertificateVerify_verifies clientValid authenticated emitted
  have read := readMessage_emit_of_small cvEmit small
  -- The server checks the signature on its own transcript, which is the client's.
  have checked : checkCertificateVerify serverConfig none false offered state 0x0403 signature =
      .ok () := by
    rw [checkCertificateVerify_eq_ok_iff]
    refine ⟨algorithmMember, mem_signatureSchemes_of_validateConfig serverValid, rfl, peer,
      by rw [peerChain]; exact authenticated, ?_⟩
    rw [Crypto.verifyCertificateVerify_eq_true_iff] at verified
    simpa only [Transcript.hash, transcript] using verified.2
  let next : State := { state with
    phase := .clientFinished,
    transcript := { bytes := state.transcript.bytes ++ input.data,
                    retried := state.transcript.retried } }
  refine ⟨{ state := next, output := [], completion := none }, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  simp [serverStep, phase, read, requestSaved, offeredRead, checked,
    appendReceived_of_read read rfl, next, bind, Except.bind, saved, pure, Except.pure]

/-- A server accepts the Finished of a client with the agreed client handshake traffic secret.

It completes with its saved values and the final secrets. -/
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
    -- The key schedule succeeds on the saved secret and transcripts with `finalSecrets`.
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
        result.peerChain = state.peerChain ∧
        -- It reports the saved values with the final secrets.
        result.negotiated = { serverNegotiated with secrets := finalSecrets } := by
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
  · exact ⟨result, rfl, rfl, rfl, rfl⟩

/-- A server accepts the final flight of a client that accepted the server's flight.

Both sides then complete with the same key schedule over the handshake's transcripts.

The client reports the peer ID that it expected, and the server the client's peer ID. -/
theorem clientFlight_accepted_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientFinal : Step}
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
    -- The client accepts EncryptedExtensions after its step on `serverHello`.
    (eeAccepted : ∀ clientAnswer,
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer →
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
    -- The client accepts Finished after CertificateVerify, and sends its flight in `clientFinal`.
    (finAccepted :
      clientStep clientConfig expected afterCv.state fin = .ok clientFinal)
    -- Every emitted client message fits the receiver's input bound.
    (clientOutput_small : ∀ message ∈ clientFinal.output,
      message.data.size ≤ maxMessageSize)
    -- The server authenticates the client's configured chain as `clientPeer`.
    (serverAuthenticated :
      authenticate serverConfig none clientConfig.certificates = .ok clientPeer) :
    -- The client's flight is three messages, which the server accepts in turn.
    ∃ clientCert clientCv clientFin s1 s2 s3,
      -- The client's output is exactly those three messages.
      clientFinal.output = [clientCert, clientCv, clientFin] ∧
      -- The server accepts the client's first message.
      serverStep serverConfig serverAnswer.state clientCert = .ok s1 ∧
      -- The server accepts the second.
      serverStep serverConfig s1.state clientCv = .ok s2 ∧
      -- The server accepts the third.
      serverStep serverConfig s2.state clientFin = .ok s3 ∧
      -- The final transcript is the bytes of all ten handshake messages in order.
      s3.state.transcript.bytes =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
          fin.data ++ clientCert.data ++ clientCv.data ++ clientFin.data ∧
      -- The final server state is complete.
      s3.state.phase = .complete ∧
      -- The completion reports the authenticated client peer and chain.
      ∃ result, s3.completion = some result ∧ result.peerId = clientPeer.peerId ∧
        result.peerChain = clientConfig.certificates ∧
        -- The client completes with the peer ID that it expected and the server's chain.
        ∃ clientResult, clientFinal.completion = some clientResult ∧
          clientResult.peerId = expected ∧ clientResult.peerChain = serverConfig.certificates ∧
          -- Both hold the same suite, group, ECDHE secret, transcripts and secrets.
          clientResult.negotiated = result.negotiated ∧
          -- Their hello transcript is ClientHello and ServerHello.
          result.negotiated.helloTranscript = clientHello.data ++ serverHello.data ∧
          -- Their transcript through server Finished is the server's seven messages.
          result.negotiated.serverTranscript =
            clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
              fin.data := by
  -- The client validates its configuration and sends `clientHello` from a fresh state.
  have clientStarted' := clientStarted_ok
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted'
  obtain ⟨_, clientValid, hello, _, ⟨clientState, sentHello⟩, hemitted, rfl⟩ := clientStarted'
  have clientValidUnit : validateConfig clientConfig = .ok () := by simpa using clientValid
  have sentEq : sentHello = clientHello := by simpa using clientSent
  subst sentHello
  have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello) rfl hemitted
  -- The server validates its configuration, whose random is not that of a retry.
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted'
  obtain ⟨_, serverValid, _, notRetryRandom, rfl⟩ := serverStarted'
  have serverValidUnit : validateConfig serverConfig = .ok () := by simpa using serverValid
  -- The server answers `clientHello` with its whole flight, not with a retry.
  have serverAccepted' := serverAccepted
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted'
  obtain ⟨message, hread, serverRest⟩ := serverAccepted'
  cases readMessage_emit hemitted hread
  rcases Agreement.serverClientHello_cases rfl serverRest with
    ⟨_, _, _, _, received, _, _, -, hreceived, hflight⟩ | ⟨_, _, _, _, _, _, houtput⟩
  swap
  · simp [serverOutput] at houtput
  obtain ⟨_, _, _, _, eeExtensions, requestExtensions, _, serverHelloState, eeState,
    requestState, certificateState, certificateVerifyState, finishedState, boundaryState,
    _, _, _, _, _, _, negotiatedState, _, _, _, _, hserverHelloEmission, hnegotiatedState, _,
    heeEmission, _, hrequestEmission, hcertificateEmission, _, hcertificateVerifyEmission,
    hfinishedEmission, hboundary, outputEq, stateEq⟩ := Agreement.serverFlight_emissions hflight
  have outputEq' := serverOutput.symm.trans outputEq
  simp only [List.cons.injEq, and_true] at outputEq'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := outputEq'
  -- After its flight, the server waits for the client's Certificate and saves the request.
  obtain ⟨serverNegotiated, serverSecrets, _, serverSchedule, hboundaryEq⟩ :=
    serverBoundary_eq hboundary
  let request : CertificateRequest := { context := .empty, extensions := requestExtensions }
  have serverPhase : serverAnswer.state.phase = .clientCertificate := by rw [stateEq]
  have serverRequest : serverAnswer.state.request = some request := by
    rw [stateEq, hboundaryEq, sendFinished_eq hfinishedEmission,
      sendCertificateVerify_eq hcertificateVerifyEmission,
      emit_eq_of_not_retry rfl hcertificateEmission, emit_eq_of_not_retry rfl hrequestEmission]
  -- Its transcript holds `clientHello` and its own six messages.
  simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hnegotiatedState
  obtain ⟨_, _, rfl⟩ := hnegotiatedState
  have serverTranscript : serverAnswer.state.transcript.bytes =
      clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
        fin.data := by
    rw [stateEq, hboundaryEq, sendFinished_eq hfinishedEmission,
      sendCertificateVerify_eq hcertificateVerifyEmission,
      emit_eq_of_not_retry rfl hcertificateEmission, emit_eq_of_not_retry rfl hrequestEmission,
      emit_eq_of_not_retry rfl heeEmission,
      emit_eq_of_not_retry (by simp [Message.isRetry, notRetryRandom]) hserverHelloEmission,
      appendReceived_eq_of_read hread rfl hreceived]
    simp
  have serverNegotiatedState : serverAnswer.state.negotiated = some { serverNegotiated with
      serverTranscript := finishedState.transcript.bytes, secrets := serverSecrets } := by
    rw [stateEq, hboundaryEq]
  -- The client accepts `serverHello`, and then EncryptedExtensions.
  obtain ⟨clientAnswer, clientAccepted⟩ := serverHello_accepted_of_start (expected := expected)
    clientStarted_ok clientSent serverStarted serverAccepted serverOutput
  have eeAccepted := eeAccepted clientAnswer clientAccepted
  -- The client reads each server message, so each fits the input bound.
  have serverOutput_small : ∀ message ∈ serverAnswer.output,
      message.data.size ≤ maxMessageSize := by
    rw [serverOutput]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro message (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [clientStep_size_le clientAccepted, clientStep_size_le eeAccepted,
      clientStep_size_le crAccepted, clientStep_size_le certAccepted,
      clientStep_size_le cvAccepted, clientStep_size_le finAccepted]
  -- The client's steps on ServerHello through CertificateVerify keep its negotiated values.
  have clientPhase : clientState.phase = .serverHello := by rw [clientStateEq]; rfl
  have clientRetry : clientState.retry = none := by rw [clientStateEq]; rfl
  have clientAccepted' := clientAccepted
  simp only [clientStep, clientPhase, bind_ok_iff] at clientAccepted'
  obtain ⟨clientMessage, hclientRead, clientRest⟩ := clientAccepted'
  cases clientMessage with
  | serverHello server =>
    have serverSent : serverAnswer.output.head? = some serverHello := by simp [serverOutput]
    obtain ⟨_, _, serverRandom, _, _, _⟩ := serverHello_fields hflight serverSent hclientRead
    have clientHelloInputs := clientServerHello_inputs (serverRandom ▸ notRetryRandom)
      clientRetry (by simpa using clientRest)
    have eeRead : readMessage .handshake ee = .ok (.encryptedExtensions eeExtensions) :=
      readMessage_emit_of_small heeEmission (serverOutput_small ee (by simp [serverOutput]))
    have eeFields := clientEncryptedExtensions_negotiated eeRead
      (by simpa [clientStep, clientHelloInputs.1, eeRead, bind, Except.bind] using eeAccepted)
    have crRead : readMessage .handshake cr = .ok (.certificateRequest request) :=
      readMessage_emit_of_small hrequestEmission (serverOutput_small cr (by simp [serverOutput]))
    have crFields := clientCertificateRequest_negotiated crRead
      (by simpa [clientStep, eeFields.1, crRead, bind, Except.bind] using crAccepted)
    have certRead : readMessage .handshake cert = .ok (certificateMessage serverConfig) :=
      readMessage_emit_of_small hcertificateEmission
        (serverOutput_small cert (by simp [serverOutput]))
    obtain ⟨certPhase, certNegotiated, certRequest, serverPeer, clientAuthenticated⟩ :=
      clientCertificate_negotiated crFields.1 certRead certAccepted
    have cvFields := clientCertificateVerify_negotiated certPhase cvAccepted
    -- The server's flight passes the client's checks, so the client's transcript matches.
    obtain ⟨clientAnswer', afterEe', afterCr', afterCert', afterCv', _, clientAccepted',
      eeAccepted', crAccepted', certAccepted', cvAccepted', cvPhase, cvPeerChain,
      clientTranscript, finRead, _⟩ :=
      serverFlight_accepted_of_start clientStarted_ok clientSent serverStarted serverAccepted
        serverOutput serverOutput_small
        (by simpa [certificateMessage, Function.comp_def] using clientAuthenticated)
    cases Except.ok.inj (clientAccepted'.symm.trans clientAccepted)
    cases Except.ok.inj (eeAccepted'.symm.trans eeAccepted)
    cases Except.ok.inj (crAccepted'.symm.trans crAccepted)
    cases Except.ok.inj (certAccepted'.symm.trans certAccepted)
    cases Except.ok.inj (cvAccepted'.symm.trans cvAccepted)
    -- The two sides agree on the ECDHE secret and the hello transcript.
    have noRetry : ¬ (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
        retry.random = retryRandom ∧ clientAnswer.state.negotiated = none ∧
        serverAnswer.state.negotiated = none) := by
      rintro ⟨_, _, _, _, serverNone⟩
      simp [serverNegotiatedState] at serverNone
    obtain ⟨clientInitial, agreedServer, hclientInitial, hagreedServer, suiteAgreed, groupAgreed,
      sharedAgreed,
      clientHelloTranscript, serverHelloTranscript, _⟩ :=
      (Agreement.handshake_agree_of_start clientStarted_ok clientSent serverStarted
        serverAccepted serverSent clientAccepted).resolve_right noRetry
    rw [serverNegotiatedState] at hagreedServer
    cases Option.some.inj hagreedServer
    -- The client's final step sends three messages from the agreed values.
    obtain ⟨clientNegotiated, clientSecrets, clientRequest, offered, clientCertificateState,
      clientCertificateVerifyState, clientFinishedState, clientCert, clientCv, clientFin,
      clientSaved, clientRequestSaved, clientSchedule, offeredRead, clientCertEmission,
      clientCvEmission, clientFinEmission, clientOutput, clientResult, clientCompletion,
      clientResultNegotiated, clientResultPeerChain⟩ :=
      clientFinished_flight cvPhase finRead finAccepted
    have clientNegotiatedEq : clientNegotiated = clientInitial := by
      apply Option.some.inj
      rw [← clientSaved, ← hclientInitial, cvFields.2.1, certNegotiated, crFields.2.1,
        eeFields.2.1]
    subst clientNegotiatedEq
    have clientRequestEq : clientRequest = request := by
      apply Option.some.inj
      rw [← clientRequestSaved, cvFields.2.2, certRequest, crFields.2.2]
    subst clientRequestEq
    -- Both final key schedules share their inputs up to the server transcript.
    rw [sharedAgreed, clientHelloTranscript.trans serverHelloTranscript.symm] at clientSchedule
    have handshakeSecret :=
      (keySchedule_handshake_fields_eq serverSchedule clientSchedule).2.2.1
    -- The server accepts the three messages in turn.
    have clientCertificateStateEq :=
      emit_eq_of_not_retry rfl clientCertEmission
    have clientCertificateVerifyStateEq := sendCertificateVerify_eq clientCvEmission
    obtain ⟨s1, serverCertAccepted, s1Phase, s1Transcript, _, _, s1Negotiated, s1PeerChain,
      s1Request⟩ :=
      serverCertificate_emitted serverPhase serverRequest serverAuthenticated
        (readMessage_emit_of_small clientCertEmission
          (clientOutput_small clientCert (by simp [clientOutput])))
    obtain ⟨s2, serverCvAccepted, s2Phase, s2Transcript, _, _, s2Negotiated, s2PeerChain, _⟩ :=
      serverCertificateVerify_emitted clientValidUnit serverValidUnit s1Phase
        (s1Request.trans serverRequest) s1PeerChain offeredRead serverAuthenticated
        (by rw [s1Transcript, clientCertificateStateEq, serverTranscript, clientTranscript])
        clientCvEmission (clientOutput_small clientCv (by simp [clientOutput]))
    obtain ⟨s3, serverFinAccepted, s3Phase, s3Transcript, result, s3Completion, resultPeerId,
      resultPeerChain, resultNegotiated⟩ :=
      serverFinished_emitted s2Phase (by rw [s2Negotiated, s1Negotiated, serverNegotiatedState])
        (by rw [clientCertificateVerifyStateEq, clientCertificateStateEq]) handshakeSecret
        (by rw [s2Transcript, clientCertificateVerifyStateEq, s1Transcript,
          clientCertificateStateEq, serverTranscript, clientTranscript])
        clientFinEmission (clientOutput_small clientFin (by simp [clientOutput])) serverSchedule
        (by rw [s2PeerChain, s1PeerChain]; exact serverAuthenticated)
    -- Both sides end with the transcript through server Finished, so with the same secrets.
    have boundaryTranscript :
        finishedState.transcript.bytes = serverAnswer.state.transcript.bytes := by
      rw [stateEq, hboundaryEq]
    have finishedTranscript :
        afterCv.state.transcript.bytes ++ fin.data = finishedState.transcript.bytes := by
      rw [boundaryTranscript, serverTranscript, clientTranscript]
    replace boundaryTranscript := boundaryTranscript.trans serverTranscript
    rw [finishedTranscript] at clientSchedule
    cases Except.ok.inj (clientSchedule.symm.trans serverSchedule)
    obtain ⟨_, _, _, peerExpected⟩ :=
      clientStep_peerId clientConfig expected _ _ _ _ finAccepted clientCompletion
    refine ⟨clientCert, clientCv, clientFin, s1, s2, s3, clientOutput, serverCertAccepted,
      serverCvAccepted, serverFinAccepted, ?_, s3Phase, result, s3Completion, resultPeerId,
      resultPeerChain.trans (s2PeerChain.trans s1PeerChain), clientResult, clientCompletion,
      peerExpected, clientResultPeerChain.trans cvPeerChain, ?_, ?_, ?_⟩
    · rw [s3Transcript, s2Transcript, s1Transcript, serverTranscript]
    · rw [clientResultNegotiated, resultNegotiated, finishedTranscript]
      cases clientNegotiated
      cases serverNegotiated
      clear boundaryTranscript
      simp_all
    · rw [resultNegotiated]
      exact serverHelloTranscript
    · rw [resultNegotiated]
      exact boundaryTranscript
  | _ => simp at clientRest

end EthLib.Networking.Proofs.Quic.Tls.ClientFlight
