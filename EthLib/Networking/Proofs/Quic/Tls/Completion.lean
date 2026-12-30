module

public import EthLib.Networking.Proofs.Quic.Tls.ClientFlight
public import EthLib.Networking.Proofs.Quic.Tls.Reachable

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.Completion

open EthLib
open EthLib.Base
open EthLib.Networking
open EthLib.Networking.Quic
open EthLib.Networking.Quic.Tls
open EthLib.Networking.Quic.Tls.Handshake
open EthLib.Networking.Proofs.Quic.Tls.Agreement
open EthLib.Networking.Proofs.Quic.Tls.ServerFlight
open EthLib.Networking.Proofs.Quic.Tls.ClientFlight
open Wire

private theorem clientStep_negotiated_eq
    {config : Config} {expected : ByteArray} {state : State} {input : FlightMessage}
    {step : Step}
    (phase : state.phase = .encryptedExtensions ∨ state.phase = .certificateRequest ∨
      state.phase = .serverCertificate ∨ state.phase = .serverCertificateVerify)
    (accepted : clientStep config expected state input = .ok step) :
    step.state.negotiated = state.negotiated := by
  rcases phase with phase | phase | phase | phase
  · rw [clientStep, phase] at accepted
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [clientEncryptedExtensions, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at accepted
    obtain ⟨_, _, _, _, _, _, _, _, _, _, received, hreceived, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rfl
  · rw [clientStep, phase] at accepted
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [clientCertificateRequest, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at accepted
    obtain ⟨_, _, _, _, _, _, _, _, received, hreceived, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rfl
  · rw [clientStep, phase] at accepted
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, checked, hchecked, received, hreceived, rfl⟩ := accepted
    obtain rfl := receiveCertificate_eq hchecked
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rfl
  · rw [clientStep, phase] at accepted
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, received, hreceived, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rfl

private theorem serverStep_negotiated_eq
    {config : Config} {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .clientCertificate ∨ state.phase = .clientCertificateVerify)
    (accepted : serverStep config state input = .ok step) :
    step.state.negotiated = state.negotiated := by
  rcases phase with phase | phase
  · rw [serverStep, phase] at accepted
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, received, _, appended, rfl⟩ := accepted
    obtain rfl := receiveCertificate_eq received
    obtain ⟨_, rfl⟩ := appendReceived_eq appended
    rfl
  · rw [serverStep, phase] at accepted
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := appendReceived_eq appended
    rfl

private theorem serverAnswer_negotiated_fields
    {clientConfig serverConfig : Config}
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
    -- Its output is the six server-flight messages.
    (serverOutput : serverAnswer.output = [serverHello, ee, cr, cert, cv, fin]) :
    -- The server saves negotiated parameters.
    ∃ negotiated,
      serverAnswer.state.negotiated = some negotiated ∧
      -- Its server transcript contains all seven messages.
      negotiated.serverTranscript =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++
          cv.data ++ fin.data := by
  have clientStarted' := clientStarted_ok
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted'
  obtain ⟨_, _, hello, _, ⟨clientState, sentHello⟩, hemitted, rfl⟩ := clientStarted'
  have sentEq : sentHello = clientHello := by simpa using clientSent
  subst sentHello
  have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello)
    (not_retry := by simp [Message.isRetry]) hemitted
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted'
  obtain ⟨_, _, _, notRetryRandom, rfl⟩ := serverStarted'
  have serverAccepted' := serverAccepted
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted'
  obtain ⟨message, hread, serverRest⟩ := serverAccepted'
  cases readMessage_emit hemitted hread
  rcases Agreement.serverClientHello_cases rfl serverRest with
    ⟨_, _, _, _, received, _, _, hreceived, hflight⟩ | ⟨_, _, _, _, _, _, houtput⟩
  · obtain ⟨_, _, _, _, _, _, _, serverHelloState, eeState, requestState,
      certificateState, certificateVerifyState, finishedState, boundaryState,
      serverHelloMessage, eeMessage, requestMessage, certificateMessageValue,
      certificateVerifyMessage, finishedMessage, negotiatedState,
      _, _, _, _, hserverHelloEmission, hnegotiatedState, _, heeEmission, _,
      hrequestEmission, hcertificateEmission, _, hcertificateVerifyEmission,
      hfinishedEmission, hboundary, outputsEq, stateEq⟩ :=
      Agreement.serverFlight_emissions hflight
    have outputEq := serverOutput.symm.trans outputsEq
    simp only [List.cons.injEq, and_true] at outputEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := outputEq
    obtain ⟨negotiated, secrets, hsaved, hsecrets, hboundaryEq⟩ :=
      serverBoundary_eq hboundary
    simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hnegotiatedState
    obtain ⟨_, _, rfl⟩ := hnegotiatedState
    have serverTranscript : serverAnswer.state.transcript.bytes =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
          fin.data := by
      rw [stateEq, hboundaryEq, sendFinished_eq hfinishedEmission,
        sendCertificateVerify_eq hcertificateVerifyEmission,
        emit_eq_of_not_retry rfl hcertificateEmission,
        emit_eq_of_not_retry rfl hrequestEmission,
        emit_eq_of_not_retry rfl heeEmission,
        emit_eq_of_not_retry (by simp [Message.isRetry, notRetryRandom]) hserverHelloEmission,
        appendReceived_eq_of_read hread rfl hreceived]
      simp
    have finishedTranscript : finishedState.transcript.bytes =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ++
          fin.data := by
      calc
        finishedState.transcript.bytes = boundaryState.transcript.bytes := by rw [hboundaryEq]
        _ = serverAnswer.state.transcript.bytes := by rw [stateEq]
        _ = _ := serverTranscript
    have serverNegotiated : serverAnswer.state.negotiated = some
        { suite := negotiated.suite, group := negotiated.group,
          sharedSecret := negotiated.sharedSecret, helloTranscript := negotiated.helloTranscript,
          serverTranscript := finishedState.transcript.bytes, secrets := secrets } := by
      rw [stateEq]
      exact congrArg (fun value : State => value.negotiated) hboundaryEq
    refine ⟨_, serverNegotiated, ?_⟩
    simp [finishedTranscript]
  · simp [serverOutput] at houtput

private theorem clientStep_completion_fields
    {config : Config} {expected : ByteArray} {state : State} {input : FlightMessage}
    {step : Step} {result : Completion} {value : ByteArray}
    -- The client waits for the peer's Finished.
    (phase : state.phase = .serverFinished)
    -- The input is a Finished message.
    (read : readMessage .handshake input = .ok (.finished value))
    -- The client accepts the input with the result `step`.
    (accepted : clientStep config expected state input = .ok step)
    -- The step reports `result`.
    (completed : step.completion = some result) :
    -- The state saves negotiated parameters.
    ∃ negotiated,
      state.negotiated = some negotiated ∧
      -- The ECDHE secrets agree.
      result.negotiated.sharedSecret = negotiated.sharedSecret ∧
      -- The hello transcripts agree.
      result.negotiated.helloTranscript = negotiated.helloTranscript ∧
      -- The server transcript includes the received Finished.
      result.negotiated.serverTranscript = state.transcript.bytes ++ input.data ∧
      -- The completion keeps the peer chain.
      result.peerChain = state.peerChain := by
  rw [clientStep, phase] at accepted
  obtain ⟨message, hmessage, accepted⟩ := bind_ok_iff.mp accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  cases Except.ok.inj (hmessage.symm.trans read)
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, bounded, boundary, request, _, offered, _,
    ⟨certificateState, certificate⟩, certified,
    ⟨certificateVerifyState, certificateVerify⟩, verified,
    ⟨finishedState, finished⟩, final, done⟩ := accepted
  have receivedEq := appendReceived_eq_of_read read rfl appended
  obtain ⟨negotiated, secrets, hsaved, hsecrets, boundaryEq⟩ := serverBoundary_eq boundary
  have certificateNegotiated : certificateState.negotiated = bounded.negotiated := by
    obtain ⟨_, emitted⟩ := emit_eq certified
    rw [emitted]
  have certificateVerifyNegotiated :
      certificateVerifyState.negotiated = certificateState.negotiated :=
    Agreement.sendCertificateVerify_negotiated verified
  have finishedNegotiated : finishedState.negotiated = certificateVerifyState.negotiated := by
    rw [sendFinished_eq final]
  have finishedBoundary : finishedState.negotiated = bounded.negotiated :=
    finishedNegotiated.trans (certificateVerifyNegotiated.trans certificateNegotiated)
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨saved, savedState, finalSecrets, finalSchedule, peer, authenticated, rfl⟩ := done
  have resultEq :
      result = Handshake.Completion.mk peer.peerId finishedState.peerChain
        (Handshake.Negotiated.mk saved.suite saved.group saved.sharedSecret saved.helloTranscript
          saved.serverTranscript finalSecrets) := by
    exact (Option.some.inj completed).symm
  have boundaryNegotiated : bounded.negotiated = some
      { suite := negotiated.suite, group := negotiated.group,
        sharedSecret := negotiated.sharedSecret, helloTranscript := negotiated.helloTranscript,
        serverTranscript := received.transcript.bytes, secrets := secrets } := by
    exact congrArg (fun value : State => value.negotiated) boundaryEq
  have savedOption : finishedState.negotiated = some saved :=
    (saved_eq_ok_iff _ _).mp savedState
  have savedEq : saved =
      { suite := negotiated.suite, group := negotiated.group,
        sharedSecret := negotiated.sharedSecret, helloTranscript := negotiated.helloTranscript,
        serverTranscript := received.transcript.bytes, secrets := secrets } := by
    apply Option.some.inj
    rw [← savedOption, finishedBoundary, boundaryNegotiated]
  have stateNegotiated : state.negotiated = some negotiated := by
    exact (congrArg (fun value : State => value.negotiated) receivedEq).symm.trans hsaved
  have finishedPeerChain : finishedState.peerChain = state.peerChain := by
    have appended' := appended
    have boundary' := boundary
    have certified' := certified
    have verified' := verified
    have final' := final
    obtain ⟨_, rfl⟩ := appendReceived_eq appended'
    obtain ⟨_, _, _, _, rfl⟩ := serverBoundary_eq boundary'
    obtain ⟨_, rfl⟩ := emit_eq certified'
    obtain rfl := sendCertificateVerify_eq verified'
    obtain rfl := sendFinished_eq final'
    rfl
  refine ⟨negotiated, stateNegotiated, ?_, ?_, ?_, ?_⟩
  · rw [resultEq, savedEq]
  · rw [resultEq, savedEq]
  · rw [resultEq, savedEq, receivedEq]
  · rw [resultEq]
    exact finishedPeerChain

private theorem clientStep_completion_exists
    {config : Config} {expected : ByteArray} {state : State} {input : FlightMessage}
    {step : Step} {value : ByteArray}
    (phase : state.phase = .serverFinished)
    (read : readMessage .handshake input = .ok (.finished value))
    (accepted : clientStep config expected state input = .ok step) :
    ∃ result, step.completion = some result := by
  rw [clientStep, phase] at accepted
  obtain ⟨message, hmessage, accepted⟩ := bind_ok_iff.mp accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  cases Except.ok.inj (hmessage.symm.trans read)
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, done⟩ := accepted
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, _, _, rfl⟩ := done
  exact ⟨_, rfl⟩

private theorem serverStep_completion_fields
    {config : Config} {state : State} {input : FlightMessage}
    {step : Step} {result : Completion} {value : ByteArray}
    -- The server waits for the peer's Finished.
    (phase : state.phase = .clientFinished)
    -- The input is a Finished message.
    (read : readMessage .handshake input = .ok (.finished value))
    -- The server accepts the input with the result `step`.
    (accepted : serverStep config state input = .ok step)
    -- The step reports `result`.
    (completed : step.completion = some result) :
    -- The state saves negotiated parameters.
    ∃ negotiated,
      state.negotiated = some negotiated ∧
      -- The ECDHE secrets agree.
      result.negotiated.sharedSecret = negotiated.sharedSecret ∧
      -- The hello transcripts agree.
      result.negotiated.helloTranscript = negotiated.helloTranscript ∧
      -- The server transcript agrees.
      result.negotiated.serverTranscript = negotiated.serverTranscript := by
  rw [serverStep, phase] at accepted
  obtain ⟨message, hmessage, accepted⟩ := bind_ok_iff.mp accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  cases Except.ok.inj (hmessage.symm.trans read)
  simp only [bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, done⟩ := accepted
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨saved, savedState, finalSecrets, finalSchedule, peer, authenticated, rfl⟩ := done
  have resultEq :
      result = Handshake.Completion.mk peer.peerId received.peerChain
        (Handshake.Negotiated.mk saved.suite saved.group saved.sharedSecret saved.helloTranscript
          saved.serverTranscript finalSecrets) := by
    exact (Option.some.inj completed).symm
  have savedOption : received.negotiated = some saved :=
    (saved_eq_ok_iff _ _).mp savedState
  have stateNegotiated : state.negotiated = some saved := by
    exact (congrArg (fun value : State => value.negotiated) (
      appendReceived_eq_of_read read rfl appended)).symm.trans savedOption
  refine ⟨saved, stateNegotiated, ?_, ?_, ?_⟩
  · rw [resultEq]
  · rw [resultEq]
  · rw [resultEq]

theorem completion_agree_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer clientFinal : Step}
    {serverState : State}
    {clientHello serverHello ee cr cert cv fin : FlightMessage}
    {serverPeer clientPeer : Libp2p.Tls.AuthenticatedPeer}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts with the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- Its output is exactly the six server-flight messages.
    (serverOutput : serverAnswer.output = [serverHello, ee, cr, cert, cv, fin])
    -- The client accepts ServerHello.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer)
    -- Every client output message fits the message bound.
    (clientOutput_small : ∀ message ∈ clientFinal.output,
      message.data.size ≤ maxMessageSize)
    -- Every server output message fits the message bound.
    (serverOutput_small : ∀ message ∈ serverAnswer.output,
      message.data.size ≤ maxMessageSize)
    -- The client authenticates the server chain as `serverPeer`.
    (clientAuthenticated :
      authenticate clientConfig (some expected) serverConfig.certificates = .ok serverPeer)
    -- The server authenticates the client chain as `clientPeer`.
    (serverAuthenticated :
      authenticate serverConfig none clientConfig.certificates = .ok clientPeer) :
    -- The server-flight proof supplies the client's four intermediate accepts.
    ∃ afterEe afterCr afterCert afterCv,
      clientStep clientConfig expected clientAnswer.state ee = .ok afterEe ∧
      clientStep clientConfig expected afterEe.state cr = .ok afterCr ∧
      clientStep clientConfig expected afterCr.state cert = .ok afterCert ∧
      clientStep clientConfig expected afterCert.state cv = .ok afterCv ∧
      -- A successful client Finished step supplies the remaining completion result.
      (clientStep clientConfig expected afterCv.state fin = .ok clientFinal →
        ∃ clientResult clientCert clientCv clientFin s1 s2 s3 serverResult,
          clientFinal.completion = some clientResult ∧
          clientFinal.output = [clientCert, clientCv, clientFin] ∧
          -- The server accepts Certificate.
          serverStep serverConfig serverAnswer.state clientCert = .ok s1 ∧
          -- The server accepts CertificateVerify.
          serverStep serverConfig s1.state clientCv = .ok s2 ∧
          -- The server accepts Finished.
          serverStep serverConfig s2.state clientFin = .ok s3 ∧
          -- The server completes.
          s3.completion = some serverResult ∧
          -- The two completions have equal key schedules.
          clientResult.negotiated.secrets = serverResult.negotiated.secrets ∧
          -- The client reports the authenticated server peer ID.
          clientResult.peerId = serverPeer.peerId ∧
          -- The server reports the authenticated client peer ID.
          serverResult.peerId = clientPeer.peerId) := by
  obtain ⟨afterEe, afterCr, afterCert, afterCv, _, eeAccepted, crAccepted,
    certAccepted, cvAccepted, afterCvPhase, afterCvPeerChain, afterCvTranscript,
    finRead, _⟩ := serverFlight_accepted_of_start clientStarted_ok clientSent serverStarted
      serverAccepted serverOutput serverOutput_small clientAuthenticated clientAccepted
  refine ⟨afterEe, afterCr, afterCert, afterCv, eeAccepted, crAccepted, certAccepted,
    cvAccepted, ?_⟩
  intro finAccepted
  obtain ⟨clientCert, clientCv, clientFin, s1, s2, s3, clientFlightOutput,
    serverCertAccepted, serverCvAccepted, serverFinAccepted, _, _, serverResult,
    serverCompleted, serverPeerId, _⟩ :=
    clientFlight_accepted_of_start clientStarted_ok clientSent serverStarted serverAccepted
      serverOutput clientAccepted eeAccepted crAccepted certAccepted cvAccepted finAccepted
      clientOutput_small serverAuthenticated
  obtain ⟨clientResult, clientCompleted⟩ :=
    clientStep_completion_exists afterCvPhase finRead finAccepted
  obtain ⟨clientNegotiated, clientStateNegotiated, clientShared, clientHelloTranscript,
    clientServerTranscript, clientPeerChain⟩ :=
    clientStep_completion_fields afterCvPhase finRead finAccepted clientCompleted
  obtain ⟨s2Phase, clientFinValue, clientFinRead, _⟩ :=
    serverStep_completion_finished serverFinAccepted serverCompleted
  obtain ⟨serverNegotiated, serverStateNegotiated, serverShared, serverHelloTranscript,
    serverServerTranscript⟩ :=
    serverStep_completion_fields s2Phase clientFinRead serverFinAccepted serverCompleted
  have serverSent : serverAnswer.output.head? = some serverHello := by
    simp [serverOutput]
  obtain ⟨answerNegotiated, answerNegotiatedEq, answerFinishedTranscript⟩ :=
    serverAnswer_negotiated_fields clientStarted_ok clientSent serverStarted serverAccepted
      serverOutput
  rcases Agreement.handshake_agree_of_start clientStarted_ok clientSent serverStarted
      serverAccepted serverSent clientAccepted with agreement | retry
  · obtain ⟨clientInitial, serverInitial, hclientInitial, hserverInitial, _, _, sharedAgreed,
      helloClient, helloServer, _, _, _, _⟩ := agreement
    have afterCertPhase : afterCert.state.phase = .serverCertificateVerify := by
      have g := clientStep_phase_graph cvAccepted
      grind
    have afterCrPhase : afterCr.state.phase = .serverCertificate := by
      have g := clientStep_phase_graph certAccepted
      grind
    have afterEePhase : afterEe.state.phase = .certificateRequest := by
      have g := clientStep_phase_graph crAccepted
      grind
    have clientPhase : clientAnswer.state.phase = .encryptedExtensions := by
      have g := clientStep_phase_graph eeAccepted
      grind
    have hEeNegotiated := clientStep_negotiated_eq (Or.inl clientPhase) eeAccepted
    have hCrNegotiated := clientStep_negotiated_eq
      (Or.inr (Or.inl afterEePhase)) crAccepted
    have hCertNegotiated := clientStep_negotiated_eq
      (Or.inr (Or.inr (Or.inl afterCrPhase))) certAccepted
    have hCvNegotiated := clientStep_negotiated_eq
      (Or.inr (Or.inr (Or.inr afterCertPhase))) cvAccepted
    have clientNegotiatedState : afterCv.state.negotiated = clientAnswer.state.negotiated :=
      hCvNegotiated.trans (hCertNegotiated.trans (hCrNegotiated.trans hEeNegotiated))
    have s1Phase : s1.state.phase = .clientCertificateVerify := by
      have g := serverStep_phase_graph serverCvAccepted
      grind
    have serverAnswerPhase : serverAnswer.state.phase = .clientCertificate := by
      have g := serverStep_phase_graph serverCertAccepted
      grind
    have hServerCertificateNegotiated := serverStep_negotiated_eq
      (Or.inl serverAnswerPhase) serverCertAccepted
    have hServerVerifyNegotiated := serverStep_negotiated_eq
      (Or.inr s1Phase) serverCvAccepted
    have serverNegotiatedState : s2.state.negotiated = serverAnswer.state.negotiated :=
      hServerVerifyNegotiated.trans hServerCertificateNegotiated
    have clientNegotiatedEq : clientNegotiated = clientInitial := by
      apply Option.some.inj
      exact clientStateNegotiated.symm.trans (clientNegotiatedState.trans hclientInitial)
    have serverNegotiatedEq : serverNegotiated = serverInitial := by
      apply Option.some.inj
      exact serverStateNegotiated.symm.trans (serverNegotiatedState.trans hserverInitial)
    have shared : clientResult.negotiated.sharedSecret = serverResult.negotiated.sharedSecret := by
      calc
        clientResult.negotiated.sharedSecret = clientNegotiated.sharedSecret := clientShared
        _ = clientInitial.sharedSecret := by rw [clientNegotiatedEq]
        _ = serverInitial.sharedSecret := sharedAgreed
        _ = serverNegotiated.sharedSecret := by rw [serverNegotiatedEq]
        _ = serverResult.negotiated.sharedSecret := serverShared.symm
    have hello :
        clientResult.negotiated.helloTranscript = serverResult.negotiated.helloTranscript := by
      calc
        clientResult.negotiated.helloTranscript = clientNegotiated.helloTranscript :=
          clientHelloTranscript
        _ = clientInitial.helloTranscript := by rw [clientNegotiatedEq]
        _ = clientHello.data ++ serverHello.data := helloClient
        _ = serverInitial.helloTranscript := helloServer.symm
        _ = serverNegotiated.helloTranscript := by rw [serverNegotiatedEq]
        _ = serverResult.negotiated.helloTranscript := serverHelloTranscript.symm
    have serverAnswerNegotiatedEq : serverInitial = answerNegotiated := by
      apply Option.some.inj
      exact hserverInitial.symm.trans answerNegotiatedEq
    have serverFinished : clientResult.negotiated.serverTranscript =
        serverResult.negotiated.serverTranscript := by
      have clientFinishedTranscript : clientResult.negotiated.serverTranscript =
          clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++
            cv.data ++ fin.data := by
        rw [clientServerTranscript, afterCvTranscript]
      have serverFinishedTranscript : serverResult.negotiated.serverTranscript =
          clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++
            cv.data ++ fin.data := by
        calc
          serverResult.negotiated.serverTranscript = serverNegotiated.serverTranscript :=
            serverServerTranscript
          _ = serverInitial.serverTranscript := by rw [serverNegotiatedEq]
          _ = answerNegotiated.serverTranscript := by rw [serverAnswerNegotiatedEq]
          _ = _ := answerFinishedTranscript
      exact clientFinishedTranscript.trans serverFinishedTranscript.symm
    have secrets := completion_secrets_eq_of_inputs clientConfig serverConfig expected
      afterCv.state s2.state fin clientFin clientFinal s3 clientResult serverResult
      finAccepted serverFinAccepted clientCompleted serverCompleted shared hello serverFinished
    obtain ⟨clientFinalState, clientCompletionOutput, clientBoundary⟩ :=
      clientStep_complete clientConfig expected afterCv.state fin clientFinal clientResult
        finAccepted clientCompleted
    obtain ⟨reportedPeer, clientPeerAuthenticated, clientPeerIdentity⟩ :=
      complete_peerId clientConfig (some expected) clientFinalState
        clientCompletionOutput clientFinal clientResult clientBoundary clientCompleted
    have clientPeerEq : reportedPeer = serverPeer := by
      rw [clientPeerChain, afterCvPeerChain] at clientPeerAuthenticated
      exact Except.ok.inj (clientPeerAuthenticated.symm.trans clientAuthenticated)
    refine ⟨clientResult, clientCert, clientCv, clientFin, s1, s2, s3, serverResult,
      clientCompleted, ?_, serverCertAccepted, serverCvAccepted, serverFinAccepted,
      serverCompleted, secrets, ?_, serverPeerId⟩
    · exact clientFlightOutput
    · exact clientPeerIdentity.trans
        (congrArg (fun peer : Libp2p.Tls.AuthenticatedPeer => peer.peerId) clientPeerEq)
  · rcases retry with ⟨_, _, _, _, serverNone⟩
    exact False.elim (by
      have contradiction : (none : Option Negotiated) = some answerNegotiated :=
        serverNone.symm.trans answerNegotiatedEq
      simp at contradiction)

end EthLib.Networking.Proofs.Quic.Tls.Completion
