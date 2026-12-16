module

public import EthLib.Networking.Quic.Tls.Handshake
public import EthLib.Networking.Proofs.Libp2p.Tls
public import EthLib.Networking.Proofs.Quic.Tls.Crypto
public import EthLib.Networking.Proofs.Quic.Tls.Messages
public import EthLib.Networking.Proofs.Quic.Tls.Transcript
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: the libp2p QUIC certificate handshake

Completion reports the peer ID of certificate authentication and reconstructs the TLS key schedule.

On a state reached from a start, a completion comes after a verified CertificateVerify of the peer.

Every completion comes after a checked Finished of the peer.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open EthLib.Base

/-- Reading a saved value succeeds exactly when that value is present. -/
private theorem saved_eq_ok_iff {α : Type} (value : Option α) (out : α) :
    saved value = .ok out ↔ value = some out := by
  cases value <;> simp [saved]

/-- TLS signing-use checks retain the result of libp2p certificate authentication. -/
private theorem authenticate_source (config : Config) (expected : Option ByteArray)
    (chain : List ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer)
    (accepted : authenticate config expected chain = .ok peer) :
    (match expected with
      | none => Libp2p.Tls.authenticate config.policy.certificates config.now chain
      | some id => Libp2p.Tls.authenticatePeer config.policy.certificates config.now id chain) =
        .ok peer := by
  simp only [authenticate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨remote, original, _, _, same⟩ := accepted
  cases same
  exact mapError_ok_iff.mp original

/-- Completion authenticates the chain that it reports and returns exactly that peer ID. -/
theorem complete_peerId (config : Config) (expected : Option ByteArray) (state : State)
    (output : List FlightMessage) (step : Step) (result : Completion)
    (accepted : complete config expected state output = .ok step)
    (completed : step.completion = some result) :
    ∃ peer, authenticate config expected result.peerChain = .ok peer ∧
      result.peerId = peer.peerId := by
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨negotiated, _, secrets, _, peer, authenticated, rfl⟩ := accepted
  cases Option.some.inj completed
  exact ⟨peer, authenticated, rfl⟩

/-- Completion derives its reported secrets from its reported ECDHE and transcript inputs. -/
theorem complete_keySchedule (config : Config) (expected : Option ByteArray) (state : State)
    (output : List FlightMessage) (step : Step) (result : Completion)
    (accepted : complete config expected state output = .ok step)
    (completed : step.completion = some result) :
    keySchedule (bytesOfVector result.negotiated.sharedSecret) result.negotiated.helloTranscript
      result.negotiated.serverTranscript = .ok result.negotiated.secrets := by
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨negotiated, _, secrets, keySchedule, peer, _, rfl⟩ := accepted
  cases Option.some.inj completed
  exact mapError_ok_iff.mp keySchedule

/-- ALPN rejects a parsed client offer without the libp2p application protocol. -/
theorem serverClientHello_alpn (config : Config) (state : State) (hello : ClientHello)
    (input : FlightMessage) (protocols : List ByteArray)
    (parsed : alpn hello.extensions = .ok protocols) (missing : libp2pAlpn ∉ protocols) :
    serverClientHello config state hello input = .error .noApplicationProtocol := by
  simp [serverClientHello, parsed, ensure, missing, bind, Except.bind]

/-- A listener rejects a ClientHello whose parsed ALPN list omits libp2p. -/
theorem serverStep_alpn (config : Config) (state : State) (hello : ClientHello)
    (input : FlightMessage) (protocols : List ByteArray)
    (phase : state.phase = .clientHello)
    (message : readMessage .initial input = .ok (.clientHello hello))
    (parsed : alpn hello.extensions = .ok protocols) (missing : libp2pAlpn ∉ protocols) :
    serverStep config state input = .error .noApplicationProtocol := by
  simp [serverStep, phase, message, serverClientHello_alpn config state hello input protocols
    parsed missing, bind, Except.bind]

/-- An empty client certificate is rejected before any saved request is read. -/
theorem serverStep_clientCertificate (config : Config) (state : State)
    (certificate : CertificateMessage) (input : FlightMessage)
    (phase : state.phase = .clientCertificate)
    (message : readMessage .handshake input = .ok (.certificate certificate))
    (empty : certificate.entries = []) :
    serverStep config state input = .error .certificateRequired := by
  simp [serverStep, phase, message, empty, ensure, bind, Except.bind]

/-- A successful ServerHello selection uses one of the implemented SHA-256 suites. -/
theorem clientServerHello_supportedSuite (config : Config) (state : State)
    (server : ServerHello) (input : FlightMessage) (step : Step)
    (accepted : clientServerHello config state server input = .ok step) :
    supportedSuite server.cipherSuite = true := by
  simp only [clientServerHello, bind_ok_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, supported, _⟩ := accepted
  exact (ensure_ok_iff.mp supported).2

/-- The SHA-384 cipher suite cannot complete ServerHello processing with a SHA-256 transcript. -/
theorem clientStep_rejects_sha384 (config : Config) (expected : ByteArray) (state : State)
    (server : ServerHello) (input : FlightMessage) (step : Step)
    (phase : state.phase = .serverHello)
    (message : readMessage .initial input = .ok (.serverHello server))
    (sha384 : server.cipherSuite.val = 0x1302) :
    clientStep config expected state input ≠ .ok step := by
  intro accepted
  have selected : clientServerHello config state server input = .ok step := by
    simpa only [clientStep, phase, message, bind, Except.bind] using accepted
  have supported := clientServerHello_supportedSuite config state server input step selected
  simp [supportedSuite, sha384] at supported

/-- Finished succeeds exactly for its derived HMAC under the saved sender's traffic secret. -/
theorem checkFinished_eq_ok_iff (server : Bool) (state : State) (value : ByteArray) :
    checkFinished server state value = .ok () ↔
      ∃ negotiated verifyData, state.negotiated = some negotiated ∧
        finishedVerifyData (if server then negotiated.secrets.serverHandshake
          else negotiated.secrets.clientHandshake) state.transcript.bytes =
            .ok verifyData ∧ value = bytesOfVector verifyData := by
  simp only [checkFinished, bind_ok_iff, ensure_ok_iff, saved_eq_ok_iff, mapError_ok_iff]
  aesop

/-- CertificateVerify requires an offered scheme and a valid signature on this role's transcript.

The certificate and its signing-use check come from peer authentication. -/
theorem checkCertificateVerify_eq_ok_iff (config : Config) (expected : Option ByteArray)
    (server : Bool) (offered : List Wire.CodePoint) (state : State) (algorithm : Wire.CodePoint)
    (signature : ByteArray) :
    checkCertificateVerify config expected server offered state algorithm signature = .ok () ↔
      algorithm ∈ offered ∧ algorithm ∈ config.policy.signatureSchemes ∧
        algorithm.val = 0x0403 ∧ ∃ peer,
          authenticate config expected state.peerChain = .ok peer ∧
          Libp2p.Tls.verifyP256 peer.certificate.spki
            (certificateVerifyInput server state.transcript.hash)
            signature = true := by
  simp only [checkCertificateVerify, ensure_ok_iff, bind_ok_iff,
    Crypto.verifyCertificateVerify_eq_true_iff]
  aesop

/-- Accepting the server's CertificateVerify checks its exact role and pre-message transcript. -/
theorem clientStep_certificateVerify (config : Config) (expected : ByteArray) (state : State)
    (input : FlightMessage) (algorithm : Wire.CodePoint) (signature : ByteArray) (step : Step)
    (phase : state.phase = .serverCertificateVerify)
    (message : readMessage .handshake input = .ok (.certificateVerify algorithm signature))
    (accepted : clientStep config expected state input = .ok step) :
    ∃ hello offered, state.hello = some hello ∧
      offeredSignatureSchemes hello.extensions = .ok offered ∧
      algorithm ∈ offered ∧ algorithm ∈ config.policy.signatureSchemes ∧
        algorithm.val = 0x0403 ∧ ∃ peer,
          authenticate config (some expected) state.peerChain = .ok peer ∧
          Libp2p.Tls.verifyP256 peer.certificate.spki
            (certificateVerifyInput true state.transcript.hash)
            signature = true := by
  simp only [clientStep, phase, bind_ok_iff, message, Except.ok.injEq] at accepted
  obtain ⟨_, rfl, accepted⟩ := accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨hello, helloSaved, offered, schemes, u, checked, _⟩ := accepted
  cases u
  exact ⟨hello, offered, (saved_eq_ok_iff state.hello hello).mp helloSaved, schemes,
    (checkCertificateVerify_eq_ok_iff config (some expected) true offered state algorithm
      signature).mp checked⟩

/-- Accepting the client's CertificateVerify checks its exact role and pre-message transcript. -/
theorem serverStep_certificateVerify (config : Config) (state : State) (input : FlightMessage)
    (algorithm : Wire.CodePoint) (signature : ByteArray) (step : Step)
    (phase : state.phase = .clientCertificateVerify)
    (message : readMessage .handshake input = .ok (.certificateVerify algorithm signature))
    (accepted : serverStep config state input = .ok step) :
    ∃ request offered, state.request = some request ∧
      offeredSignatureSchemes request.extensions = .ok offered ∧
      algorithm ∈ offered ∧ algorithm ∈ config.policy.signatureSchemes ∧
        algorithm.val = 0x0403 ∧ ∃ peer,
          authenticate config none state.peerChain = .ok peer ∧
          Libp2p.Tls.verifyP256 peer.certificate.spki
            (certificateVerifyInput false state.transcript.hash)
            signature = true := by
  simp only [serverStep, phase, bind_ok_iff, message, Except.ok.injEq] at accepted
  obtain ⟨_, rfl, accepted⟩ := accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨request, requestSaved, offered, schemes, u, checked, _⟩ := accepted
  cases u
  exact ⟨request, offered, (saved_eq_ok_iff state.request request).mp requestSaved, schemes,
    (checkCertificateVerify_eq_ok_iff config none false offered state algorithm
      signature).mp checked⟩

/-- Accepting server Finished requires its derived HMAC on the pre-message transcript. -/
theorem clientStep_finished_eq (config : Config) (expected : ByteArray) (state : State)
    (input : FlightMessage) (value : ByteArray) (step : Step)
    (phase : state.phase = .serverFinished)
    (message : readMessage .handshake input = .ok (.finished value))
    (accepted : clientStep config expected state input = .ok step) :
    ∃ negotiated verifyData, state.negotiated = some negotiated ∧
      finishedVerifyData negotiated.secrets.serverHandshake state.transcript.bytes =
        .ok verifyData ∧ value = bytesOfVector verifyData := by
  have final : clientFinished config expected state value input = .ok step := by
    simpa only [clientStep, phase, message, bind, Except.bind] using accepted
  simp only [clientFinished, bind_ok_iff] at final
  obtain ⟨u, checked, _⟩ := final
  cases u
  exact (checkFinished_eq_ok_iff true state value).mp checked

/-- Accepting client Finished requires its derived HMAC on the pre-message transcript. -/
theorem serverStep_finished_eq (config : Config) (state : State) (input : FlightMessage)
    (value : ByteArray) (step : Step) (phase : state.phase = .clientFinished)
    (message : readMessage .handshake input = .ok (.finished value))
    (accepted : serverStep config state input = .ok step) :
    ∃ negotiated verifyData, state.negotiated = some negotiated ∧
      finishedVerifyData negotiated.secrets.clientHandshake state.transcript.bytes =
        .ok verifyData ∧ value = bytesOfVector verifyData := by
  simp only [serverStep, phase, bind_ok_iff, message, Except.ok.injEq] at accepted
  obtain ⟨_, rfl, accepted⟩ := accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨u, checked, _⟩ := accepted
  cases u
  exact (checkFinished_eq_ok_iff false state value).mp checked

/-- A Finished value different from the derived HMAC is rejected, RFC 9846 §4.5.3. -/
theorem checkFinished_rejects (server : Bool) (state : State) (negotiated : Negotiated)
    (value : ByteArray) (verifyData : Vector UInt8 32)
    (stored : state.negotiated = some negotiated)
    (computed : finishedVerifyData (if server then negotiated.secrets.serverHandshake
        else negotiated.secrets.clientHandshake) state.transcript.bytes = .ok verifyData)
    (different : value ≠ bytesOfVector verifyData) :
    checkFinished server state value = .error .decryptError := by
  simp [checkFinished, stored, saved, computed, Except.mapError,
    ensure, different, bind, Except.bind]

/-- A dialer rejects a mismatching server Finished before emitting its final flight. -/
theorem clientStep_finished (config : Config) (expected : ByteArray) (state : State)
    (input : FlightMessage) (value : ByteArray)
    (phase : state.phase = .serverFinished)
    (message : readMessage .handshake input = .ok (.finished value))
    (rejected : checkFinished true state value = .error .decryptError) :
    clientStep config expected state input = .error .decryptError := by
  simp [clientStep, phase, message, clientFinished, rejected, bind, Except.bind]

/-- A listener rejects a mismatching client Finished before reporting completion. -/
theorem serverStep_finished (config : Config) (state : State) (input : FlightMessage)
    (value : ByteArray) (phase : state.phase = .clientFinished)
    (message : readMessage .handshake input = .ok (.finished value))
    (rejected : checkFinished false state value = .error .decryptError) :
    serverStep config state input = .error .decryptError := by
  simp [serverStep, phase, message, rejected, bind, Except.bind]

/-- A message at its level but longer than 64 KiB is refused before any byte of it is read. -/
theorem readMessage_large (expected : Level) (input : FlightMessage)
    (level : input.level = expected) (large : maxMessageSize < input.data.size) :
    readMessage expected input = .error .cryptoBufferExceeded := by
  simp [readMessage, checkInput, checkLevel, level, ensure, Nat.not_le.mpr large, bind,
    Except.bind]

/-- A completed dialer ignores a 1-RTT NewSessionTicket of at most 64 KiB, RFC 9846 §4.7.1.

It keeps its state and sends nothing, so a malformed ticket leaves the connection up. -/
theorem clientStep_ticket (config : Config) (expected : ByteArray) (state : State)
    (input : FlightMessage) (body : ByteArray)
    (phase : state.phase = .complete) (level : input.level = .application)
    (framed : frame 4 body = .ok input.data) (small : input.data.size ≤ maxMessageSize) :
    clientStep config expected state input = .ok ⟨state, [], none⟩ := by
  -- The framed input is the four-byte header of type 4, then the body.
  have bound : body.size < 2 ^ 24 := by
    cases written : frameList 4 body.data.toList with
    | error e => simp [frame, written, Except.map] at framed
    | ok encoded => simpa using bound_of_frameList written
  rw [frame_eq_ok 4 body bound, Except.ok.injEq] at framed
  -- The envelope reads back as type 4 with nothing after it, and the body is never read.
  have read := readFrame_frameList 4 body.data.toList [] (by simpa using bound)
  simp only [frameList_eq_ok 4 body.data.toList (by simpa using bound), List.append_nil,
    bind, Except.bind] at read
  rw [show body.data.toList.length = body.size by simp] at read
  have whole : Wire.exact readFrame input.data.data.toList = .ok (4, body.data.toList) := by
    simp [← framed, Wire.exact, read, bind, Except.bind, pure, Except.pure]
  simp [clientStep, phase, receiveTicket, checkInput, checkLevel, level, small, whole,
    liftWireError, ensure, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Sending a message keeps the phase and the peer's chain. -/
private theorem emit_phase {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    after.phase = state.phase ∧ after.peerChain = state.peerChain := by
  simp only [emit, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
  obtain ⟨_, _, _, _, rfl, _⟩ := emitted
  exact ⟨rfl, rfl⟩

/-- Receiving a message keeps the phase and the peer's chain. -/
private theorem appendReceived_phase {state after : State} {input : FlightMessage}
    (appended : appendReceived state input = .ok after) :
    after.phase = state.phase ∧ after.peerChain = state.peerChain := by
  simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at appended
  obtain ⟨_, _, rfl⟩ := appended
  exact ⟨rfl, rfl⟩

/-- A normal server flight reports no completion and waits for the client Certificate. -/
private theorem serverFlight_completion (config : Config) (state : State) (hello : ClientHello)
    (suite group : Wire.CodePoint) (share : KeyShareEntry) (step : Step)
    (accepted : serverFlight config state hello suite group share = .ok step) :
    step.completion = none ∧ step.state.phase = .clientCertificate := by
  simp only [serverFlight, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact ⟨rfl, rfl⟩

/-- EncryptedExtensions reports no completion and waits for CertificateRequest. -/
private theorem clientEncryptedExtensions_completion (state : State) (extensions : List Extension)
    (input : FlightMessage) (step : Step)
    (accepted : clientEncryptedExtensions state extensions input = .ok step) :
    step.completion = none ∧ step.state.phase = .certificateRequest := by
  simp only [clientEncryptedExtensions, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact ⟨rfl, rfl⟩

/-- A CertificateRequest reports no completion and waits for the server certificate. -/
private theorem clientCertificateRequest_completion (config : Config) (state : State)
    (request : CertificateRequest) (input : FlightMessage) (step : Step)
    (accepted : clientCertificateRequest config state request input = .ok step) :
    step.completion = none ∧ step.state.phase = .serverCertificate := by
  simp only [clientCertificateRequest, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  exact ⟨rfl, rfl⟩

/-- A retry emits another ClientHello, reports no completion and keeps the phase. -/
private theorem clientRetry_completion (config : Config) (state : State) (hello : ClientHello)
    (server : ServerHello) (input : FlightMessage) (step : Step)
    (accepted : clientRetry config state hello server input = .ok step) :
    step.completion = none ∧ step.state.phase = state.phase := by
  simp only [clientRetry, bind_ok_iff] at accepted
  obtain ⟨_, _, _, _, group, _, cookie, _, _, _, accepted⟩ := accepted
  cases group <;>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  all_goals aesop (add safe forward [emit_phase, appendReceived_phase])

/-- ServerHello and retry processing report no completion.

The dialer then keeps its phase or waits for EncryptedExtensions. -/
private theorem clientServerHello_completion (config : Config) (state : State)
    (server : ServerHello) (input : FlightMessage) (step : Step)
    (accepted : clientServerHello config state server input = .ok step) :
    step.completion = none ∧
      (step.state.phase = state.phase ∨ step.state.phase = .encryptedExtensions) := by
  simp only [clientServerHello, bind_ok_iff, pure, Except.pure] at accepted
  aesop (config := { maxRuleApplicationDepth := 100 })
    (add norm simp [bind_ok_iff, pure, Except.pure, Except.ok.injEq])
    (add safe forward clientRetry_completion)

/-- ClientHello reports no completion.

The listener then keeps its phase or waits for the client Certificate. -/
private theorem serverClientHello_completion (config : Config) (state : State) (hello : ClientHello)
    (input : FlightMessage) (step : Step)
    (accepted : serverClientHello config state hello input = .ok step) :
    step.completion = none ∧
      (step.state.phase = state.phase ∨ step.state.phase = .clientCertificate) := by
  simp only [serverClientHello, bind_ok_iff, pure, Except.pure] at accepted
  aesop (config := { maxRuleApplicationDepth := 100 })
    (add norm simp [bind_ok_iff, pure, Except.pure, Except.ok.injEq])
    (add safe forward [serverFlight_completion, emit_phase, appendReceived_phase])

/-- A dialer's final flight reports only the completion boundary's result. -/
private theorem clientFinished_complete (config : Config) (expected : ByteArray) (state : State)
    (value : ByteArray) (input : FlightMessage) (step : Step)
    (accepted : clientFinished config expected state value input = .ok step) :
    ∃ final output, complete config (some expected) final output = .ok step := by
  simp only [clientFinished, bind_ok_iff] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, accepted⟩
  exact ⟨_, _, accepted⟩

/-- A dialer step completes only at server Finished, through the final flight on that Finished. -/
private theorem clientStep_completion_phase {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step} {result : Completion}
    (accepted : clientStep config expected state input = .ok step)
    (completed : step.completion = some result) :
    state.phase = .serverFinished ∧ ∃ value,
      readMessage .handshake input = .ok (.finished value) ∧
        clientFinished config expected state value input = .ok step := by
  simp only [clientStep] at accepted
  cases phase : state.phase <;> simp only [phase] at accepted
  case serverFinished =>
    obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact ⟨rfl, _, read, accepted⟩
  -- Every other phase throws, or returns no completion.
  case serverHello =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp [(clientServerHello_completion _ _ _ _ _ accepted).1] at completed
  case encryptedExtensions =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp [(clientEncryptedExtensions_completion _ _ _ _ accepted).1] at completed
  case certificateRequest =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp [(clientCertificateRequest_completion _ _ _ _ _ accepted).1] at completed
  case serverCertificate =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, rfl⟩ := accepted
    simp at completed
  case serverCertificateVerify =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := accepted
    simp at completed
  case complete =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, rfl⟩ := accepted
    simp at completed
  all_goals simp [throw, throwThe, MonadExceptOf.throw] at accepted

/-- A listener step completes only at client Finished, after its check, through `complete`. -/
private theorem serverStep_completion_phase {config : Config} {state : State}
    {input : FlightMessage} {step : Step} {result : Completion}
    (accepted : serverStep config state input = .ok step)
    (completed : step.completion = some result) :
    state.phase = .clientFinished ∧ ∃ value,
      readMessage .handshake input = .ok (.finished value) ∧
        checkFinished false state value = .ok () ∧ ∃ received,
          appendReceived state input = .ok received ∧
            complete config none received [] = .ok step := by
  simp only [serverStep] at accepted
  cases phase : state.phase <;> simp only [phase] at accepted
  case clientFinished =>
    obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff] at accepted
    obtain ⟨u, checked, done⟩ := accepted
    cases u
    exact ⟨rfl, _, read, checked, done⟩
  -- Every other phase throws, or returns no completion.
  case clientHello =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp [(serverClientHello_completion _ _ _ _ _ accepted).1] at completed
  case clientCertificate =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := accepted
    simp at completed
  case clientCertificateVerify =>
    obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := accepted
    simp at completed
  all_goals simp [throw, throwThe, MonadExceptOf.throw, bind_ok_iff] at accepted

/-- Every completed client step has passed the common authentication and key schedule boundary. -/
theorem clientStep_complete (config : Config) (expected : ByteArray) (state : State)
    (input : FlightMessage) (step : Step) (result : Completion)
    (accepted : clientStep config expected state input = .ok step)
    (completed : step.completion = some result) :
    ∃ final output, complete config (some expected) final output = .ok step := by
  obtain ⟨-, value, -, final⟩ := clientStep_completion_phase accepted completed
  exact clientFinished_complete config expected state value input step final

/-- Every completed listener step has passed the common authentication and key schedule boundary. -/
theorem serverStep_complete (config : Config) (state : State) (input : FlightMessage)
    (step : Step) (result : Completion)
    (accepted : serverStep config state input = .ok step)
    (completed : step.completion = some result) :
    ∃ final output, complete config none final output = .ok step := by
  obtain ⟨-, -, -, -, received, -, done⟩ := serverStep_completion_phase accepted completed
  exact ⟨received, [], done⟩

/-- A completed dialer reports its certificate-derived peer ID, which is the identity it dialled. -/
theorem clientStep_peerId (config : Config) (expected : ByteArray) (state : State)
    (input : FlightMessage) (step : Step) (result : Completion)
    (accepted : clientStep config expected state input = .ok step)
    (completed : step.completion = some result) :
    ∃ peer, Libp2p.Tls.authenticate config.policy.certificates config.now result.peerChain =
        .ok peer ∧ result.peerId = peer.peerId ∧ result.peerId = expected := by
  obtain ⟨final, output, boundary⟩ :=
    clientStep_complete config expected state input step result accepted completed
  obtain ⟨peer, authenticated, identity⟩ :=
    complete_peerId config (some expected) final output step result boundary completed
  have checked : Libp2p.Tls.authenticatePeer config.policy.certificates config.now expected
      result.peerChain = .ok peer :=
    authenticate_source config (some expected) result.peerChain peer authenticated
  have dialled := EthLib.Networking.Proofs.Libp2p.Tls.authenticatePeer_peerId checked
  simp only [Libp2p.Tls.authenticatePeer, bind_ok_iff, ensure_ok_iff,
    pure, Except.pure, Except.ok.injEq] at checked
  obtain ⟨remote, checked, _, _, same⟩ := checked
  cases same
  exact ⟨peer, checked, identity, identity.trans dialled⟩

/-- A completed listener reports the peer ID returned by certificate authentication. -/
theorem serverStep_peerId (config : Config) (state : State) (input : FlightMessage)
    (step : Step) (result : Completion)
    (accepted : serverStep config state input = .ok step)
    (completed : step.completion = some result) :
    ∃ peer, Libp2p.Tls.authenticate config.policy.certificates config.now result.peerChain =
      .ok peer ∧ result.peerId = peer.peerId := by
  obtain ⟨final, output, boundary⟩ :=
    serverStep_complete config state input step result accepted completed
  obtain ⟨peer, authenticated, identity⟩ :=
    complete_peerId config none final output step result boundary completed
  exact ⟨peer, authenticate_source config none result.peerChain peer authenticated, identity⟩

/-- The secrets of two completions are equal when their ECDHE secrets and transcripts are equal.

The key schedule is a function of those three inputs; no protocol agreement is claimed. -/
theorem completion_secrets_eq_of_inputs (clientConfig serverConfig : Config) (expected : ByteArray)
    (clientState serverState : State) (clientInput serverInput : FlightMessage)
    (clientStepResult serverStepResult : Step) (client server : Completion)
    (clientAccepted : clientStep clientConfig expected clientState clientInput =
      .ok clientStepResult)
    (serverAccepted : serverStep serverConfig serverState serverInput = .ok serverStepResult)
    (clientCompleted : clientStepResult.completion = some client)
    (serverCompleted : serverStepResult.completion = some server)
    (shared : client.negotiated.sharedSecret = server.negotiated.sharedSecret)
    (hello : client.negotiated.helloTranscript = server.negotiated.helloTranscript)
    (finished : client.negotiated.serverTranscript = server.negotiated.serverTranscript) :
    client.negotiated.secrets = server.negotiated.secrets := by
  obtain ⟨clientFinal, clientOutput, clientBoundary⟩ := clientStep_complete clientConfig expected
    clientState clientInput clientStepResult client clientAccepted clientCompleted
  obtain ⟨serverFinal, serverOutput, serverBoundary⟩ := serverStep_complete serverConfig
    serverState serverInput serverStepResult server serverAccepted serverCompleted
  have clientKeySchedule := complete_keySchedule clientConfig (some expected) clientFinal
    clientOutput clientStepResult client clientBoundary clientCompleted
  have serverKeySchedule := complete_keySchedule serverConfig none serverFinal
    serverOutput serverStepResult server serverBoundary serverCompleted
  rw [← shared, ← hello, ← finished] at serverKeySchedule
  exact Except.ok.inj (clientKeySchedule.symm.trans serverKeySchedule)

/-! ## States reached from a start -/

/-- The states that a start, then accepted steps of one endpoint, produce.

The index is the peer ID that a dialer expects, and none for a listener. -/
inductive Reachable (config : Config) : Option ByteArray → State → Prop where
  /-- The dialer's state after it sends ClientHello. -/
  | clientStart {expected : ByteArray} {step : Step} (started : clientStart config = .ok step) :
    Reachable config (some expected) step.state
  /-- The listener's state before ClientHello. -/
  | serverStart {state : State} (started : serverStart config = .ok state) :
    Reachable config none state
  /-- The dialer's state after an accepted step. -/
  | clientStep {expected : ByteArray} {state : State} {input : FlightMessage} {step : Step}
    (prior : Reachable config (some expected) state)
    (accepted : clientStep config expected state input = .ok step) :
    Reachable config (some expected) step.state
  /-- The listener's state after an accepted step. -/
  | serverStep {state : State} {input : FlightMessage} {step : Step}
    (prior : Reachable config none state) (accepted : serverStep config state input = .ok step) :
    Reachable config none step.state

/-- Receiving a message other than a retry extends the transcript and keeps the other fields. -/
private theorem appendReceived_eq_of_read {state after : State} {level : Level}
    {input : FlightMessage} {message : Message}
    (read : readMessage level input = .ok message) (not_retry : message.isRetry = false)
    (appended : appendReceived state input = .ok after) :
    after = { state with transcript := ⟨state.transcript.bytes ++ input.data,
      state.transcript.retried⟩ } := by
  simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read
  obtain ⟨_, _, decoded⟩ := read
  simp only [appendReceived, liftWireError,
    append_eq_ok_of_not_retry _ _ _ decoded not_retry,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at appended
  exact appended.symm

/-- Sending a message other than a retry extends the transcript and keeps the other fields. -/
private theorem emit_eq_of_not_retry {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (not_retry : message.isRetry = false)
    (emitted : emit state level message = .ok (after, output)) :
    after = { state with transcript := ⟨state.transcript.bytes ++ output.data,
      state.transcript.retried⟩ } := by
  simp only [emit, bind_ok_iff, liftWireError, mapError_ok_iff, encode] at emitted
  obtain ⟨data, encoded, transcript, appended, same⟩ := emitted
  cases written : encodeList 32 message with
  | error e => simp [written, Except.map] at encoded
  | ok list =>
  simp only [written, Except.map, Except.ok.injEq] at encoded
  subst encoded
  have decoded : Wire.exact (decodeList 32) list.toByteArray.data.toList = .ok message := by
    have whole := decodeList_encodeList written []
    rw [List.append_nil] at whole
    simp [Wire.exact, whole, bind, Except.bind, pure, Except.pure]
  rw [append_eq_ok_of_not_retry _ _ _ decoded not_retry] at appended
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at same appended
  obtain ⟨rfl, rfl⟩ := same
  rw [appended]

/-- Accepting a Certificate saves the data of its entries as the peer's chain, and nothing else. -/
private theorem receiveCertificate_eq {config : Config} {expected : Option ByteArray}
    {offered : List Extension} {state after : State} {certificate : CertificateMessage}
    (received : receiveCertificate config expected offered state certificate = .ok after) :
    after = { state with peerChain := certificate.entries.map (·.data) } := by
  simp only [receiveCertificate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at received
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := received
  rfl

/-- A later state keeps the peer's chain, and its transcript extends the earlier one. -/
private def Extends (before after : State) : Prop :=
  after.peerChain = before.peerChain ∧
    ∃ rest, after.transcript.bytes = before.transcript.bytes ++ rest

private theorem Extends.trans {first second third : State} (one : Extends first second)
    (two : Extends second third) : Extends first third := by
  obtain ⟨chain, rest, bytes⟩ := one
  obtain ⟨chain', rest', bytes'⟩ := two
  exact ⟨chain'.trans chain, rest ++ rest', by rw [bytes', bytes, ByteArray.append_assoc]⟩

/-- Sending a message other than a retry extends the state. -/
private theorem emit_extends {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (not_retry : message.isRetry = false)
    (emitted : emit state level message = .ok (after, output)) : Extends state after := by
  rw [emit_eq_of_not_retry not_retry emitted]
  exact ⟨rfl, output.data, rfl⟩

/-- The dialer's final flight, after server Finished, extends the state and completes it. -/
private theorem clientFinished_extends {config : Config} {expected : ByteArray} {state : State}
    {value : ByteArray} {input : FlightMessage} {step : Step}
    (read : readMessage .handshake input = .ok (.finished value))
    (accepted : clientFinished config expected state value input = .ok step) :
    Extends state step.state ∧ step.state.phase = .complete := by
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, bounded, boundary, request, _, offered, _,
    ⟨sent, certificate⟩, certified, ⟨signed, cv⟩, verified, ⟨finished, last⟩, final, done⟩ :=
    accepted
  have first : Extends state received := by
    rw [appendReceived_eq_of_read read rfl appended]
    exact ⟨rfl, input.data, rfl⟩
  have second : Extends received bounded := by
    simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at boundary
    obtain ⟨_, _, _, _, rfl⟩ := boundary
    exact ⟨rfl, .empty, by simp⟩
  have third := emit_extends rfl certified
  have fourth : Extends sent signed := by
    simp only [sendCertificateVerify, bind_ok_iff] at verified
    obtain ⟨_, _, _, _, emitted⟩ := verified
    exact emit_extends rfl emitted
  have fifth : Extends signed finished := by
    simp only [sendFinished, bind_ok_iff] at final
    obtain ⟨_, _, _, _, emitted⟩ := final
    exact emit_extends rfl emitted
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, _, _, rfl⟩ := done
  exact ⟨first.trans (second.trans (third.trans (fourth.trans fifth))) |>.trans
    ⟨rfl, .empty, by simp⟩, rfl⟩

/-- A reachable state that waits for the peer's CertificateVerify ends with a Certificate message.

The saved chain is the data of the entries of that message.

So the signed content of the next message hashes a transcript through the peer's Certificate. -/
theorem Reachable.certificate_received {config : Config} {expected : Option ByteArray}
    {state : State} (reached : Reachable config expected state)
    -- The state waits for the peer's CertificateVerify.
    (waiting : state.phase =
      (if expected.isSome then .serverCertificateVerify else .clientCertificateVerify)) :
    ∃ (head : ByteArray) (message : FlightMessage) (certificate : CertificateMessage),
      readMessage .handshake message = .ok (.certificate certificate) ∧
      state.transcript.bytes = head ++ message.data ∧
      state.peerChain = certificate.entries.map (·.data) := by
  induction reached with
  | clientStart started =>
    simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
    obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
    cases Except.ok.inj same
    have := (emit_phase emitted).1
    simp_all [initialState]
  | serverStart started =>
    simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq] at started
    obtain ⟨_, _, _, _, rfl⟩ := started
    simp_all [initialState]
  | @clientStep expected state input step prior accepted ih =>
    simp only [Option.isSome_some, ite_true] at waiting
    simp only [Handshake.clientStep] at accepted
    cases phase : state.phase <;> simp only [phase] at accepted
    case serverHello =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      have := (clientServerHello_completion _ _ _ _ _ accepted).2
      rw [phase] at this
      rcases this with same | same <;> simp [same] at waiting
    case encryptedExtensions =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp [(clientEncryptedExtensions_completion _ _ _ _ accepted).2] at waiting
    case certificateRequest =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp [(clientCertificateRequest_completion _ _ _ _ _ accepted).2] at waiting
    case serverCertificate =>
      -- The step that receives the server Certificate.
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      rename_i certificate
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, saved, checked, received, appended, rfl⟩ := accepted
      rw [appendReceived_eq_of_read read rfl appended, receiveCertificate_eq checked]
      exact ⟨state.transcript.bytes, input, certificate, read, rfl, rfl⟩
    case serverCertificateVerify =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := accepted
      simp at waiting
    case serverFinished =>
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp [(clientFinished_extends read accepted).2] at waiting
    case complete =>
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, rfl⟩ := accepted
      simp [phase] at waiting
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at accepted
  | @serverStep state input step prior accepted ih =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at waiting
    simp only [Handshake.serverStep] at accepted
    cases phase : state.phase <;> simp only [phase] at accepted
    case clientHello =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      have := (serverClientHello_completion _ _ _ _ _ accepted).2
      rw [phase] at this
      rcases this with same | same <;> simp [same] at waiting
    case clientCertificate =>
      -- The step that receives the client Certificate.
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      rename_i certificate
      simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, _, _, certified, received, _, appended, rfl⟩ := accepted
      rw [appendReceived_eq_of_read read rfl appended, receiveCertificate_eq received]
      exact ⟨state.transcript.bytes, input, certificate, read, rfl, rfl⟩
    case clientCertificateVerify =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := accepted
      simp at waiting
    case clientFinished =>
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp only [bind_ok_iff] at accepted
      obtain ⟨_, _, received, appended, done⟩ := accepted
      simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
      obtain ⟨_, _, _, _, _, _, rfl⟩ := done
      simp at waiting
    all_goals simp [throw, throwThe, MonadExceptOf.throw, bind_ok_iff] at accepted

/-- On a reachable state past the peer's CertificateVerify, the signature of that message verified.

It verified on the content of the peer's role, under the key of its authenticated certificate.

That content hashes the transcript of a reachable state that waited for the message.

The transcript of the state extends that transcript, then the message. -/
theorem Reachable.certificateVerify_verified {config : Config} {expected : Option ByteArray}
    {state : State} (reached : Reachable config expected state)
    -- The state waits for the peer's Finished, or is complete.
    (past : state.phase = (if expected.isSome then .serverFinished else .clientFinished) ∨
      state.phase = .complete) :
    ∃ (before : State) (message : FlightMessage) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer),
      -- `before` is the reachable state that waited for the peer's CertificateVerify.
      Reachable config expected before ∧
      before.phase =
        (if expected.isSome then .serverCertificateVerify else .clientCertificateVerify) ∧
      before.peerChain = state.peerChain ∧
      -- The message reads as a CertificateVerify, and follows the transcript of `before`.
      readMessage .handshake message = .ok (.certificateVerify algorithm signature) ∧
      algorithm.val = 0x0403 ∧ algorithm ∈ config.policy.signatureSchemes ∧
      (∃ rest, state.transcript.bytes = before.transcript.bytes ++ message.data ++ rest) ∧
      authenticate config expected state.peerChain = .ok peer ∧
      Libp2p.Tls.verifyP256 peer.certificate.spki
        (certificateVerifyInput expected.isSome before.transcript.hash) signature = true := by
  induction reached with
  | clientStart started =>
    simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
    obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
    cases Except.ok.inj same
    have := (emit_phase emitted).1
    simp_all [initialState]
  | serverStart started =>
    simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq] at started
    obtain ⟨_, _, _, _, rfl⟩ := started
    simp_all [initialState]
  | @clientStep expected state input step prior accepted ih =>
    simp only [Option.isSome_some, ite_true] at past ih ⊢
    simp only [Handshake.clientStep] at accepted
    cases phase : state.phase <;> simp only [phase] at accepted
    case serverHello =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      have := (clientServerHello_completion _ _ _ _ _ accepted).2
      rw [phase] at this
      rcases this with same | same <;> simp [same] at past
    case encryptedExtensions =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp [(clientEncryptedExtensions_completion _ _ _ _ accepted).2] at past
    case certificateRequest =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp [(clientCertificateRequest_completion _ _ _ _ _ accepted).2] at past
    case serverCertificate =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, _, _, _, _, rfl⟩ := accepted
      simp at past
    case serverCertificateVerify =>
      -- The step that checks the server CertificateVerify; `before` is the state before it.
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      rename_i algorithm signature
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, offered, _, _, checked, received, appended, rfl⟩ := accepted
      obtain ⟨_, policy, scheme, peer, authenticated, verified⟩ :=
        (checkCertificateVerify_eq_ok_iff _ _ _ _ _ _ _).mp checked
      rw [appendReceived_eq_of_read read rfl appended]
      exact ⟨state, input, algorithm, signature, peer, prior, phase, rfl, read, scheme, policy,
        ⟨.empty, by simp⟩, authenticated, verified⟩
    case serverFinished =>
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      obtain ⟨⟨chain, rest, bytes⟩, -⟩ := clientFinished_extends read accepted
      obtain ⟨before, message, algorithm, signature, peer, earlier, waited, same,
        carried, scheme, policy, ⟨rest', bytes'⟩, authenticated, verified⟩ := ih (.inl phase)
      exact ⟨before, message, algorithm, signature, peer, earlier, waited, same.trans chain.symm,
        carried, scheme, policy, ⟨rest' ++ rest, by rw [bytes, bytes', ByteArray.append_assoc]⟩,
        by rw [chain]; exact authenticated, verified⟩
    case complete =>
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, rfl⟩ := accepted
      exact ih (.inr phase)
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at accepted
  | @serverStep state input step prior accepted ih =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at past ih ⊢
    simp only [Handshake.serverStep] at accepted
    cases phase : state.phase <;> simp only [phase] at accepted
    case clientHello =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      have := (serverClientHello_completion _ _ _ _ _ accepted).2
      rw [phase] at this
      rcases this with same | same <;> simp [same] at past
    case clientCertificate =>
      obtain ⟨message, _, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := accepted
      simp at past
    case clientCertificateVerify =>
      -- The step that checks the client CertificateVerify; `before` is the state before it.
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      rename_i algorithm signature
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
      obtain ⟨_, _, offered, _, _, checked, received, appended, rfl⟩ := accepted
      obtain ⟨_, policy, scheme, peer, authenticated, verified⟩ :=
        (checkCertificateVerify_eq_ok_iff _ _ _ _ _ _ _).mp checked
      rw [appendReceived_eq_of_read read rfl appended]
      exact ⟨state, input, algorithm, signature, peer, prior, phase, rfl, read, scheme, policy,
        ⟨.empty, by simp⟩, authenticated, verified⟩
    case clientFinished =>
      obtain ⟨message, read, accepted⟩ := bind_ok_iff.mp accepted
      cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
      simp only [bind_ok_iff] at accepted
      obtain ⟨_, _, received, appended, done⟩ := accepted
      simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
      obtain ⟨_, _, _, _, _, _, rfl⟩ := done
      rw [appendReceived_eq_of_read read rfl appended] at *
      obtain ⟨before, message, algorithm, signature, peer, earlier, waited, same,
        carried, scheme, policy, ⟨rest, bytes⟩, authenticated, verified⟩ := ih (.inl phase)
      exact ⟨before, message, algorithm, signature, peer, earlier, waited, same,
        carried, scheme, policy,
        ⟨rest ++ input.data, by simp [bytes, ByteArray.append_assoc]⟩, authenticated, verified⟩
    all_goals simp [throw, throwThe, MonadExceptOf.throw, bind_ok_iff] at accepted

/-- On a reachable dialer, CertificateVerify verified under the reported peer's certificate.

The signature verified under the key of the completed chain, on the server's content.

That content hashes the transcript of a reachable state that waited for the message. -/
theorem clientStep_completion_certificateVerify {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step} {result : Completion}
    (reached : Reachable config (some expected) state)
    (accepted : clientStep config expected state input = .ok step)
    (completed : step.completion = some result) :
    ∃ (before : State) (message : FlightMessage) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer),
      Reachable config (some expected) before ∧ before.phase = .serverCertificateVerify ∧
      before.peerChain = result.peerChain ∧
      readMessage .handshake message = .ok (.certificateVerify algorithm signature) ∧
      algorithm.val = 0x0403 ∧ algorithm ∈ config.policy.signatureSchemes ∧
      (∃ rest, step.state.transcript.bytes = before.transcript.bytes ++ message.data ++ rest) ∧
      authenticate config (some expected) result.peerChain = .ok peer ∧
      result.peerId = peer.peerId ∧
      Libp2p.Tls.verifyP256 peer.certificate.spki
        (certificateVerifyInput true before.transcript.hash) signature = true := by
  obtain ⟨final, output, boundary⟩ :=
    clientStep_complete config expected state input step result accepted completed
  obtain ⟨reported, checked, identity⟩ :=
    complete_peerId config (some expected) final output step result boundary completed
  -- The completion reports the chain of the completed state, which is past CertificateVerify.
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at boundary
  obtain ⟨_, _, _, _, _, _, rfl⟩ := boundary
  simp only [Option.some.injEq] at completed
  subst completed
  obtain ⟨before, message, algorithm, signature, peer, earlier, waited, same,
    carried, scheme, policy, bytes, authenticated, verified⟩ :=
    (Reachable.clientStep reached accepted).certificateVerify_verified (.inr rfl)
  -- Authentication is a function, so the peer of the signature is the one reported.
  rw [authenticated, Except.ok.injEq] at checked
  subst checked
  exact ⟨before, message, algorithm, signature, peer, earlier, waited, same,
    carried, scheme, policy, bytes, authenticated, identity, verified⟩

/-- On a reachable listener, CertificateVerify verified under the reported peer's certificate.

The signature verified under the key of the completed chain, on the client's content.

That content hashes the transcript of a reachable state that waited for the message. -/
theorem serverStep_completion_certificateVerify {config : Config} {state : State}
    {input : FlightMessage} {step : Step} {result : Completion}
    (reached : Reachable config none state)
    (accepted : serverStep config state input = .ok step)
    (completed : step.completion = some result) :
    ∃ (before : State) (message : FlightMessage) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer),
      Reachable config none before ∧ before.phase = .clientCertificateVerify ∧
      before.peerChain = result.peerChain ∧
      readMessage .handshake message = .ok (.certificateVerify algorithm signature) ∧
      algorithm.val = 0x0403 ∧ algorithm ∈ config.policy.signatureSchemes ∧
      (∃ rest, step.state.transcript.bytes = before.transcript.bytes ++ message.data ++ rest) ∧
      authenticate config none result.peerChain = .ok peer ∧
      result.peerId = peer.peerId ∧
      Libp2p.Tls.verifyP256 peer.certificate.spki
        (certificateVerifyInput false before.transcript.hash) signature = true := by
  obtain ⟨final, output, boundary⟩ :=
    serverStep_complete config state input step result accepted completed
  obtain ⟨reported, checked, identity⟩ :=
    complete_peerId config none final output step result boundary completed
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at boundary
  obtain ⟨_, _, _, _, _, _, rfl⟩ := boundary
  simp only [Option.some.injEq] at completed
  subst completed
  obtain ⟨before, message, algorithm, signature, peer, earlier, waited, same,
    carried, scheme, policy, bytes, authenticated, verified⟩ :=
    (Reachable.serverStep reached accepted).certificateVerify_verified (.inr rfl)
  rw [authenticated, Except.ok.injEq] at checked
  subst checked
  exact ⟨before, message, algorithm, signature, peer, earlier, waited, same,
    carried, scheme, policy, bytes, authenticated, identity, verified⟩

/-- A dialer completes only at server Finished, on a Finished that passes its check.

This holds for every state, reachable or not. -/
theorem clientStep_completion_finished {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step} {result : Completion}
    (accepted : clientStep config expected state input = .ok step)
    (completed : step.completion = some result) :
    state.phase = .serverFinished ∧ ∃ value,
      readMessage .handshake input = .ok (.finished value) ∧
        checkFinished true state value = .ok () := by
  obtain ⟨phase, value, read, final⟩ := clientStep_completion_phase accepted completed
  -- The final flight checks server Finished first.
  simp only [clientFinished, bind_ok_iff] at final
  obtain ⟨u, checked, _⟩ := final
  cases u
  exact ⟨phase, value, read, checked⟩

/-- A listener completes only at client Finished, on a Finished that passes its check.

This holds for every state, reachable or not. -/
theorem serverStep_completion_finished {config : Config} {state : State} {input : FlightMessage}
    {step : Step} {result : Completion} (accepted : serverStep config state input = .ok step)
    (completed : step.completion = some result) :
    state.phase = .clientFinished ∧ ∃ value,
      readMessage .handshake input = .ok (.finished value) ∧
        checkFinished false state value = .ok () := by
  obtain ⟨phase, value, read, checked, -⟩ := serverStep_completion_phase accepted completed
  exact ⟨phase, value, read, checked⟩

end EthLib.Networking.Quic.Tls.Handshake
