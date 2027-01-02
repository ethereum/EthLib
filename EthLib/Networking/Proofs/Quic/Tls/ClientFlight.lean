module

public import EthLib.Networking.Proofs.Quic.Tls.ServerFlight
import EthLib.Networking.Proofs.Quic.Tls

/-!
# Proof: a client sends its TLS flight and the server accepts it

A client answers the server's Finished with three messages when signing finds a nonce (RFC 6979).

A server with an authenticated client chain accepts those messages in turn.

Each completion reports the other side's peer ID, which for the client is the expected one.

Both hold the same negotiated values, with the key schedule of RFC 9846 §7.1.

An active attacker is out of scope.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.ClientFlight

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

/-- A sent Finished takes 36 bytes, a header of 4 and an HMAC of 32, RFC 9846 §§4 and 4.5.3. -/
private theorem size_sendFinished {server : Bool} {state after : State} {output : FlightMessage}
    (sent : sendFinished server state = .ok (after, output)) : output.data.size = 36 := by
  simp only [sendFinished, emit, bind_ok_iff, liftWireError, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at sent
  obtain ⟨_, _, verifyData, _, _, encoded, _, _, _, rfl⟩ := sent
  obtain ⟨_, same, size⟩ := finished_encodes verifyData
  cases Except.ok.inj (encoded.symm.trans same)
  exact size

/-- A client step that completes sends the client's final flight. -/
private theorem clientFinished_flight {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step} {result : Completion}
    -- The client accepts the input with `step`.
    (accepted : clientStep config expected state input = .ok step)
    -- The client completes with `result`.
    (completed : step.completion = some result) :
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
      result.negotiated = { negotiated with
        serverTranscript := state.transcript.bytes ++ input.data, secrets := secrets } := by
  obtain ⟨phase, value, read, -⟩ := clientStep_completion_finished accepted completed
  have final : clientFinished config expected state value input = .ok step := by
    simpa only [clientStep, phase, read, bind, Except.bind] using accepted
  simp only [clientFinished, bind_ok_iff] at final
  obtain ⟨_, _, received, appended, boundary, bounded, request, hrequest, offered, hoffered,
    ⟨certificateState, certificate⟩, certified, ⟨certificateVerifyState, certificateVerify⟩,
    verified, ⟨finishedState, finished⟩, sent, done⟩ := final
  rw [appendReceived_eq_of_read read rfl appended] at bounded
  obtain ⟨negotiated, secrets, hsaved, hsecrets, rfl⟩ := serverBoundary_eq bounded
  -- The three emissions keep the negotiated values that the boundary saved.
  obtain ⟨_, -, emitted⟩ := emit_eq certified
  have finishedNegotiated : finishedState.negotiated = some { negotiated with
      serverTranscript := state.transcript.bytes ++ input.data, secrets := secrets } := by
    rw [sendFinished_eq sent, sendCertificateVerify_eq verified, emitted]
  -- Completion recomputes the key schedule on the same inputs, so it finds the same secrets.
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, savedNegotiated, _, finalSchedule, _, _, rfl⟩ := done
  rw [saved_eq_ok_iff, finishedNegotiated, Option.some.injEq] at savedNegotiated
  subst savedNegotiated
  cases Except.ok.inj ((mapError_ok_iff.mp finalSchedule).symm.trans hsecrets)
  cases Option.some.inj completed
  exact ⟨negotiated, secrets, request, offered, certificateState, certificateVerifyState,
    finishedState, certificate, certificateVerify, finished, hsaved,
    (saved_eq_ok_iff _ _).mp hrequest, hsecrets, hoffered, certified, verified, sent, rfl, rfl⟩

/-- A fresh client accepts the server's Finished with its own flight when signing finds a nonce.

Signing tries at most 16 nonces of RFC 6979 §3.2, a bound that EthLib chooses.

Under these hypotheses, nothing else in the client's step can fail. -/
theorem serverFinished_accepted_of_start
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
      authenticate clientConfig (some expected) serverConfig.certificates = .ok peer)
    -- The body of Certificate (RFC 9846 §§4, 4.5.1), the certificate and 9 bytes, fits a uint24.
    (clientCertificate_fit : ∀ certificate ∈ clientConfig.certificates,
      9 + certificate.size ≤ 2 ^ 24 - 1) :
    -- The client's configuration fixes its Certificate, and so the digest that it signs.
    ∃ (clientAnswer afterEe afterCr afterCert afterCv : Step) (clientCert : ByteArray)
      (key : Secp256r1.Fn) (digest : Vector UInt8 32),
      -- The client accepts ServerHello in the state that its start left.
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer ∧
      -- The client accepts EncryptedExtensions after ServerHello.
      clientStep clientConfig expected clientAnswer.state ee = .ok afterEe ∧
      -- The client accepts CertificateRequest after EncryptedExtensions.
      clientStep clientConfig expected afterEe.state cr = .ok afterCr ∧
      -- The client accepts Certificate after CertificateRequest.
      clientStep clientConfig expected afterCr.state cert = .ok afterCert ∧
      -- The client accepts CertificateVerify after Certificate.
      clientStep clientConfig expected afterCert.state cv = .ok afterCv ∧
      -- The transcript is ClientHello through CertificateVerify, in order.
      afterCv.state.transcript.bytes =
        clientHello.data ++ serverHello.data ++ ee.data ++ cr.data ++ cert.data ++ cv.data ∧
      -- `clientCert` encodes Certificate with the client's chain.
      encode 32 (certificateMessage clientConfig) = .ok clientCert ∧
      -- `key` is the client's signing key, read as a big-endian integer.
      key.val = ByteOrder.ofBE clientConfig.signingKey.toList ∧
      -- `digest` is the SHA-256 hash of the content that the client signs (RFC 9846 §4.5.2).
      digest = Sha256.hash32 (certificateVerifyInput false
        (Sha256.hash32 (afterCv.state.transcript.bytes ++ fin.data ++ clientCert))) ∧
      -- If a nonce of RFC 6979 gives the signature `(r, s)`, the client accepts Finished.
      (∀ r s, Secp256r1.Ecdsa.sign key digest = some (r, s) →
        ∃ (clientFinal : Step) (clientCv clientFin : ByteArray) (result : Completion)
          (verifyData : Vector UInt8 32),
          clientStep clientConfig expected afterCv.state fin = .ok clientFinal ∧
          -- It answers with exactly three messages, from Certificate to Finished.
          clientFinal.output =
            [{ level := .handshake, data := clientCert }, { level := .handshake, data := clientCv },
              { level := .handshake, data := clientFin }] ∧
          -- `clientCv` encodes CertificateVerify with scheme 0x0403 and the DER of `(r, s)`.
          encode 32 (.certificateVerify 0x0403
            (Serialization.Der.encodeEcdsaSignature r.val s.val)) = .ok clientCv ∧
          -- The client completes with the peer ID that it expected and the server's chain.
          clientFinal.completion = some result ∧ result.peerId = expected ∧
            result.peerChain = serverConfig.certificates ∧
          -- Its client handshake traffic secret gives `verifyData` on the transcript so far.
          finishedVerifyData result.negotiated.secrets.clientHandshake
            (afterCv.state.transcript.bytes ++ fin.data ++ clientCert ++ clientCv) =
              .ok verifyData ∧
          -- `clientFin` encodes Finished with it.
          encode 32 (.finished (bytesOfVector verifyData)) = .ok clientFin) ∧
      -- If no nonce gives a signature, the client's step fails with the nonce error.
      (Secp256r1.Ecdsa.sign key digest = none →
        clientStep clientConfig expected afterCv.state fin = .error (.crypto .nonce)) := by
  obtain ⟨clientAnswer, afterEe, afterCr, afterCert, afterCv, value, clientAccepted, eeAccepted,
    crAccepted, certAccepted, cvAccepted, phase, peerChain, transcript, read, checked, request,
    requestSaved, offered⟩ := serverFlight_accepted_of_start clientStarted_ok clientSent
      serverStarted serverAccepted serverOutput serverOutput_small authenticated
  simp only [clientStart, bind_ok_iff] at clientStarted_ok
  obtain ⟨_, clientValid, _⟩ := clientStarted_ok
  simp only [serverStart, bind_ok_iff] at serverStarted
  obtain ⟨_, serverValid, _⟩ := serverStarted
  -- The client's Certificate encodes, and its signing key is in range.
  obtain ⟨certificate, key, chain, nonempty, hkey⟩ := validateConfig_credentials clientValid
  obtain ⟨clientCert, hclientCert, _⟩ := certificateMessage_encodes chain nonempty
    (clientCertificate_fit certificate (by simp [chain]))
  -- The client checked Finished, so it holds negotiated parameters.
  obtain ⟨negotiated, _, saved, _⟩ := (checkFinished_eq_ok_iff ..).mp checked
  obtain ⟨secrets, derived, bounded⟩ := serverBoundary_ok (state := { afterCv.state with
    transcript := { bytes := afterCv.state.transcript.bytes ++ fin.data
                    retried := afterCv.state.transcript.retried } }) saved
  -- So the client reaches its signature in a state `certified`, after its Certificate.
  obtain ⟨certified, certifiedTranscript, certifiedSaved, certifiedChain, answered⟩ :
      ∃ certified : State,
        certified.transcript.bytes = afterCv.state.transcript.bytes ++ fin.data ++ clientCert ∧
        certified.negotiated = some { negotiated with
          serverTranscript := afterCv.state.transcript.bytes ++ fin.data, secrets } ∧
        certified.peerChain = serverConfig.certificates ∧
        clientStep clientConfig expected afterCv.state fin = (do
          let (state, cv) ← sendCertificateVerify clientConfig false
            serverConfig.policy.signatureSchemes certified
          let (state, finished) ← sendFinished false state
          complete clientConfig (some expected) state
            [{ level := .handshake, data := clientCert }, cv, finished]) := by
    refine ⟨{ afterCv.state with
      transcript := { bytes := afterCv.state.transcript.bytes ++ fin.data ++ clientCert
                      retried := afterCv.state.transcript.retried }
      negotiated := some _ }, rfl, rfl, peerChain, ?_⟩
    have answer : clientStep clientConfig expected afterCv.state fin =
        clientFinished clientConfig expected afterCv.state value fin := by
      simp only [clientStep, phase, read, ok_bind]
    rw [answer, clientFinished, checked, ok_bind, appendReceived_of_read read rfl, ok_bind, bounded,
      ok_bind, (saved_eq_ok_iff ..).mpr requestSaved, ok_bind, offered, ok_bind,
      emit_eq_ok_of_encode hclientCert rfl, ok_bind]
  refine ⟨clientAnswer, afterEe, afterCr, afterCert, afterCv, clientCert, key, _, clientAccepted,
    eeAccepted, crAccepted, certAccepted, cvAccepted, transcript, hclientCert,
    ((readScalar_eq_ok_iff ..).mp hkey).1, rfl, fun r s signed => ?_, fun unsigned => ?_⟩
  · obtain ⟨clientCv, hclientCv, cvSent⟩ := sendCertificateVerify_eq_ok_of_sign
      (state := certified) clientValid serverValid hkey
      (by simpa only [Transcript.hash, certifiedTranscript] using signed)
    simp only [certifiedTranscript] at cvSent
    obtain ⟨verifyData, clientFin, hverifyData, hclientFin, finSent⟩ := sendFinished_ok
      (state := { certified with transcript :=
        { bytes := afterCv.state.transcript.bytes ++ fin.data ++ clientCert ++ clientCv
          retried := certified.transcript.retried } }) certifiedSaved false
    -- Completion authenticates the same chain and derives the same secrets again.
    obtain ⟨clientFinal, finAccepted, output, completion⟩ : ∃ clientFinal : Step,
        clientStep clientConfig expected afterCv.state fin = .ok clientFinal ∧
        clientFinal.output = [{ level := .handshake, data := clientCert },
          { level := .handshake, data := clientCv }, { level := .handshake, data := clientFin }] ∧
        clientFinal.completion = some {
          peerId := peer.peerId
          peerChain := serverConfig.certificates
          negotiated := { negotiated with
            serverTranscript := afterCv.state.transcript.bytes ++ fin.data, secrets } } :=
      ⟨_, by
        simp only [answered, cvSent, finSent, ok_bind]
        rw [complete, (saved_eq_ok_iff ..).mpr certifiedSaved, ok_bind, derived, mapError_ok_bind,
          certifiedChain, authenticated, ok_bind]
        rfl, rfl, rfl⟩
    obtain ⟨_, _, _, peerId⟩ := clientStep_peerId _ _ _ _ _ _ finAccepted completion
    exact ⟨clientFinal, clientCv, clientFin, _, verifyData, finAccepted, output, hclientCv,
      completion, peerId, rfl, hverifyData, hclientFin⟩
  · rw [answered, sendCertificateVerify_eq_error_of_sign clientValid serverValid hkey
      (by simpa only [Transcript.hash, certifiedTranscript] using unsigned), error_bind]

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

/-- A client that signs accepts the server's Finished, and the server accepts its final flight.

Both sides then complete with the same key schedule over the handshake's transcripts.

The client reports the peer ID that it expected, and the server the client's peer ID.

Otherwise the client's step on Finished fails with the nonce error. -/
theorem clientFlight_accepted_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer : Step}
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
    -- Certificate (RFC 9846 §§4, 4.5.1), 13 bytes more than the certificate, fits the bound.
    (clientCertificate_small : ∀ certificate ∈ clientConfig.certificates,
      13 + certificate.size ≤ maxMessageSize)
    -- The server authenticates the client's configured chain as `clientPeer`.
    (serverAuthenticated :
      authenticate serverConfig none clientConfig.certificates = .ok clientPeer) :
    -- Either the client's step on Finished fails with the nonce error,
    clientStep clientConfig expected afterCv.state fin = .error (.crypto .nonce) ∨
    -- or the client's flight is three messages, which the server accepts in turn.
    ∃ clientFinal clientCert clientCv clientFin s1 s2 s3,
      -- The client accepts Finished after CertificateVerify.
      clientStep clientConfig expected afterCv.state fin = .ok clientFinal ∧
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
  -- The client reads the first five server messages, and Finished takes 36 bytes, so each fits.
  have serverOutput_small : ∀ message ∈ serverAnswer.output,
      message.data.size ≤ maxMessageSize := by
    rw [serverOutput]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro message (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [clientStep_size_le clientAccepted, clientStep_size_le eeAccepted,
      clientStep_size_le crAccepted, clientStep_size_le certAccepted,
      clientStep_size_le cvAccepted, (size_sendFinished hfinishedEmission).trans_le (by decide)]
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
    -- The client then accepts the server's Finished, unless no nonce gives its signature.
    obtain ⟨clientAnswer', afterEe', afterCr', afterCert', afterCv', clientCertBytes, key, digest,
      clientAccepted', eeAccepted', crAccepted', certAccepted', cvAccepted', clientTranscript,
      clientCertEncoded, _, _, signed, unsigned⟩ := serverFinished_accepted_of_start
        clientStarted_ok clientSent serverStarted serverAccepted serverOutput serverOutput_small
        (by simpa [certificateMessage, Function.comp_def] using clientAuthenticated)
        (fun certificate member => by
          have small := clientCertificate_small certificate member
          simp only [maxMessageSize] at small
          omega)
    cases Except.ok.inj (clientAccepted'.symm.trans clientAccepted)
    cases Except.ok.inj (eeAccepted'.symm.trans eeAccepted)
    cases Except.ok.inj (crAccepted'.symm.trans crAccepted)
    cases Except.ok.inj (certAccepted'.symm.trans certAccepted)
    cases Except.ok.inj (cvAccepted'.symm.trans cvAccepted)
    cases signature : Secp256r1.Ecdsa.sign key digest with
    | none => exact .inl (unsigned signature)
    | some pair =>
    obtain ⟨clientFinal, clientCvBytes, clientFinBytes, clientResult, verifyData, finAccepted,
      finOutput, clientCvEncoded, clientCompletion, peerExpected, clientResultPeerChain, _,
      clientFinEncoded⟩ := signed pair.1 pair.2 signature
    -- The client's certificate bounds its Certificate, and its other two messages are small.
    have clientOutput_small : ∀ message ∈ clientFinal.output,
        message.data.size ≤ maxMessageSize := by
      obtain ⟨certificate, _, chain, nonempty, _⟩ := validateConfig_credentials clientValidUnit
      have small := clientCertificate_small certificate (by simp [chain])
      obtain ⟨_, certEncoded, certSize⟩ := certificateMessage_encodes chain nonempty
        (by simp only [maxMessageSize] at small; omega)
      obtain ⟨_, cvEncoded, cvSize⟩ := certificateVerify_encodes pair.1 pair.2
      obtain ⟨_, finEncoded, finSize⟩ := finished_encodes verifyData
      cases Except.ok.inj (clientCertEncoded.symm.trans certEncoded)
      cases Except.ok.inj (clientCvEncoded.symm.trans cvEncoded)
      cases Except.ok.inj (clientFinEncoded.symm.trans finEncoded)
      rw [finOutput]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro message (rfl | rfl | rfl)
      exacts [certSize ▸ small, cvSize.trans (by decide), finSize.trans_le (by decide)]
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
      clientCvEmission, clientFinEmission, clientOutput, clientResultNegotiated⟩ :=
      clientFinished_flight finAccepted clientCompletion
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
    refine .inr ⟨clientFinal, clientCert, clientCv, clientFin, s1, s2, s3, finAccepted,
      clientOutput, serverCertAccepted, serverCvAccepted, serverFinAccepted, ?_, s3Phase, result,
      s3Completion, resultPeerId, resultPeerChain.trans (s2PeerChain.trans s1PeerChain),
      clientResult, clientCompletion, peerExpected, clientResultPeerChain, ?_, ?_, ?_⟩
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
