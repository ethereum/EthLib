module

public import EthLib.Networking.Quic.Tls.Handshake
public import EthLib.Networking.Proofs.Libp2p.Tls
public import EthLib.Networking.Proofs.Quic.Tls.Crypto
public import EthLib.Networking.Proofs.Quic.Tls.Extensions
public import EthLib.Networking.Proofs.Quic.Tls.Messages
public import EthLib.Networking.Proofs.Quic.Tls.Transcript
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: the libp2p QUIC certificate handshake

Completion reports the peer ID of certificate authentication and reconstructs the TLS key schedule.

On a state reached from a start, a completion comes after a verified CertificateVerify of the peer.

Every completion comes after a checked Finished of the peer.

A client that accepts a non-retry ServerHello, with no retry before, saves its ECDHE inputs.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open EthLib.Base

/-- Reading a saved value succeeds exactly when that value is present. -/
theorem saved_eq_ok_iff {α : Type} (value : Option α) (out : α) :
    saved value = .ok out ↔ value = some out := by
  cases value <;> simp [saved]

/-- Reading a required value succeeds exactly when that value is present. -/
theorem required_eq_ok_iff {α : Type} (error : Error) (value : Option α) (out : α) :
    required error value = .ok out ↔ value = some out := by
  cases value <;> simp [required]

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

/-- CertificateVerify requires an offered scheme and a valid signature on this role's transcript. -/
theorem checkCertificateVerify_eq_ok_iff
    -- `expected` is the peer ID a dialer expects, none for a listener, and `config` is any.
    (config : Config) (expected : Option ByteArray)
    -- `server` says whether the peer signs as the server.
    (server : Bool)
    -- `offered` lists the signature schemes this endpoint offered, and `state` is the saved state.
    (offered : List Wire.CodePoint) (state : State)
    -- `algorithm` and `signature` are the scheme and signature of the received CertificateVerify.
    (algorithm : Wire.CodePoint) (signature : ByteArray) :
    -- The check passes exactly when the facts below hold.
    checkCertificateVerify config expected server offered state algorithm signature = .ok () ↔
      -- This endpoint offered the scheme.
      algorithm ∈ offered ∧
        -- The local policy lists the scheme.
        algorithm ∈ config.policy.signatureSchemes ∧
        -- The scheme is 0x0403, ECDSA with P-256 and SHA-256.
        algorithm.val = 0x0403 ∧
        -- Some peer satisfies the two facts below.
        ∃ peer,
          -- Peer authentication of the saved chain gives `peer`, with its signing-use check.
          authenticate config expected state.peerChain = .ok peer ∧
          -- The signature verifies under the peer's key, on the role's content of the transcript.
          Libp2p.Tls.verifyP256 peer.certificate.spki
            (certificateVerifyInput server state.transcript.hash)
            signature = true := by
  simp only [checkCertificateVerify, ensure_ok_iff, bind_ok_iff,
    Crypto.verifyCertificateVerify_eq_true_iff]
  aesop

/-- Accepting the server's CertificateVerify checks its exact role and pre-message transcript. -/
theorem clientStep_certificateVerify
    -- `expected` is the peer ID that the dialer expects, `state` its state, and `config` is any.
    (config : Config) (expected : ByteArray) (state : State)
    -- `input` is the received message, and `algorithm`, `signature` and `step` are any.
    (input : FlightMessage) (algorithm : Wire.CodePoint) (signature : ByteArray) (step : Step)
    -- The dialer waits for the server's CertificateVerify.
    (phase : state.phase = .serverCertificateVerify)
    -- The input reads at the Handshake level as a CertificateVerify with that scheme and signature.
    (message : readMessage .handshake input = .ok (.certificateVerify algorithm signature))
    -- The dialer accepts the input with the result `step`.
    (accepted : clientStep config expected state input = .ok step) :
    -- Some saved ClientHello and list of offered schemes satisfy the facts below.
    ∃ hello offered,
      -- The state holds the saved ClientHello `hello`.
      state.hello = some hello ∧
      -- The signature algorithms extension of `hello` reads as `offered`.
      offeredSignatureSchemes hello.extensions = .ok offered ∧
      -- The dialer offered the scheme.
      algorithm ∈ offered ∧
        -- The local policy lists the scheme.
        algorithm ∈ config.policy.signatureSchemes ∧
        -- The scheme is 0x0403, ECDSA with P-256 and SHA-256.
        algorithm.val = 0x0403 ∧
        -- Some peer satisfies the two facts below.
        ∃ peer,
          -- Peer authentication of the saved chain, with the expected peer ID, gives `peer`.
          authenticate config (some expected) state.peerChain = .ok peer ∧
          -- The signature verifies under the peer's key, on the server content of the transcript.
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
theorem serverStep_certificateVerify
    -- The configuration, the listener's state and the received message `input` are any.
    (config : Config) (state : State) (input : FlightMessage)
    -- `algorithm` and `signature` are a scheme and a signature, and `step` is a step.
    (algorithm : Wire.CodePoint) (signature : ByteArray) (step : Step)
    -- The listener waits for the client's CertificateVerify.
    (phase : state.phase = .clientCertificateVerify)
    -- The input reads at the Handshake level as a CertificateVerify with that scheme and signature.
    (message : readMessage .handshake input = .ok (.certificateVerify algorithm signature))
    -- The listener accepts the input with the result `step`.
    (accepted : serverStep config state input = .ok step) :
    -- Some saved CertificateRequest and list of offered schemes satisfy the facts below.
    ∃ request offered,
      -- The state holds the saved CertificateRequest `request`.
      state.request = some request ∧
      -- The signature algorithms extension of `request` reads as `offered`.
      offeredSignatureSchemes request.extensions = .ok offered ∧
      -- The listener offered the scheme.
      algorithm ∈ offered ∧
        -- The local policy lists the scheme.
        algorithm ∈ config.policy.signatureSchemes ∧
        -- The scheme is 0x0403, ECDSA with P-256 and SHA-256.
        algorithm.val = 0x0403 ∧
        -- Some peer satisfies the two facts below.
        ∃ peer,
          -- Peer authentication of the saved chain, with no expected peer ID, gives `peer`.
          authenticate config none state.peerChain = .ok peer ∧
          -- The signature verifies under the peer's key, on the client content of the transcript.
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
theorem clientStep_finished_eq
    -- `expected` is the peer ID that the dialer expects, `state` its state, and `config` is any.
    (config : Config) (expected : ByteArray) (state : State)
    -- `input` is the received message, `value` the value it carries, and `step` a step.
    (input : FlightMessage) (value : ByteArray) (step : Step)
    -- The dialer waits for the server's Finished.
    (phase : state.phase = .serverFinished)
    -- The input reads at the Handshake level as a Finished with that value.
    (message : readMessage .handshake input = .ok (.finished value))
    -- The dialer accepts the input with the result `step`.
    (accepted : clientStep config expected state input = .ok step) :
    -- Some negotiated parameters and verify data satisfy the facts below.
    ∃ negotiated verifyData,
      -- The state holds the negotiated parameters `negotiated`.
      state.negotiated = some negotiated ∧
      -- Finished of the server handshake traffic secret on the transcript gives `verifyData`.
      finishedVerifyData negotiated.secrets.serverHandshake state.transcript.bytes =
        .ok verifyData ∧
      -- The received value is the bytes of `verifyData`.
      value = bytesOfVector verifyData := by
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

/-- A message that reads at any level fits the 64 KiB input bound, EthLib's choice. -/
theorem readMessage_size_le {level : Level} {input : FlightMessage} {message : Message}
    (read : readMessage level input = .ok message) : input.data.size ≤ maxMessageSize := by
  simp only [readMessage, checkInput, bind_ok_iff, ensure_ok_iff] at read
  obtain ⟨_, ⟨_, _, small⟩, _⟩ := read
  exact small

/-- A message that a dialer accepts in any phase fits the 64 KiB bound, EthLib's choice. -/
theorem clientStep_size_le {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step}
    (accepted : clientStep config expected state input = .ok step) :
    input.data.size ≤ maxMessageSize := by
  unfold clientStep at accepted
  split at accepted
  all_goals first
    | (simp only [bind_ok_iff] at accepted
       obtain ⟨_, read, _⟩ := accepted
       exact readMessage_size_le read)
    | (simp only [receiveTicket, checkInput, bind_ok_iff, ensure_ok_iff] at accepted
       obtain ⟨_, ⟨_, ⟨_, _, small⟩, _⟩, _⟩ := accepted
       exact small)
    | simp [throw, throwThe, MonadExceptOf.throw] at accepted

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
private theorem serverStep_completion_phase
    -- The configuration, the listener's state, an input, its step and a completion are any.
    {config : Config} {state : State} {input : FlightMessage} {step : Step} {result : Completion}
    -- The listener accepts the input with the result `step`.
    (accepted : serverStep config state input = .ok step)
    -- The step reports the completion `result`.
    (completed : step.completion = some result) :
    -- The listener waited for the client's Finished.
    state.phase = .clientFinished ∧
    -- Some Finished value satisfies the facts below.
    ∃ value,
      -- The input reads at the Handshake level as a Finished with that value.
      readMessage .handshake input = .ok (.finished value) ∧
        -- The check of the client's Finished value passes on the state.
        checkFinished false state value = .ok () ∧
        -- Some state satisfies the two facts below.
        ∃ received,
          -- Appending the input to the transcript gives `received`.
          appendReceived state input = .ok received ∧
            -- Completion on `received`, with no expected peer ID and no output, gives `step`.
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

/-- The secrets of two completions are equal when their ECDHE secrets and transcripts are equal. -/
theorem completion_secrets_eq_of_inputs
    -- The dialer and the listener have any configurations, and the dialer expects `expected`.
    (clientConfig serverConfig : Config) (expected : ByteArray)
    -- The states and inputs of the two endpoints are any.
    (clientState serverState : State) (clientInput serverInput : FlightMessage)
    -- The steps of the two endpoints and their completions are any.
    (clientStepResult serverStepResult : Step) (client server : Completion)
    -- The dialer accepts its input with the result `clientStepResult`.
    (clientAccepted : clientStep clientConfig expected clientState clientInput =
      .ok clientStepResult)
    -- The listener accepts its input with the result `serverStepResult`.
    (serverAccepted : serverStep serverConfig serverState serverInput = .ok serverStepResult)
    -- The dialer's step reports the completion `client`.
    (clientCompleted : clientStepResult.completion = some client)
    -- The listener's step reports the completion `server`.
    (serverCompleted : serverStepResult.completion = some server)
    -- The two ECDHE shared secrets are equal, an assumption: no protocol agreement is claimed.
    (shared : client.negotiated.sharedSecret = server.negotiated.sharedSecret)
    -- The two transcripts through ServerHello are equal.
    (hello : client.negotiated.helloTranscript = server.negotiated.helloTranscript)
    -- The two transcripts through server Finished are equal.
    (finished : client.negotiated.serverTranscript = server.negotiated.serverTranscript) :
    -- The secrets are equal, since the key schedule is a function of those three inputs.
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
theorem appendReceived_eq_of_read {state after : State} {level : Level}
    {input : FlightMessage} {message : Message}
    (read : readMessage level input = .ok message) (not_retry : message.isRetry = false)
    (appended : appendReceived state input = .ok after) :
    after = { state with transcript :=
      { bytes := state.transcript.bytes ++ input.data, retried := state.transcript.retried } } := by
  simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read
  obtain ⟨_, _, decoded⟩ := read
  simp only [appendReceived, liftWireError,
    append_eq_ok_of_not_retry _ _ _ decoded not_retry,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at appended
  exact appended.symm

/-- Receiving a message runs the transcript update on its bytes and changes nothing else. -/
theorem appendReceived_eq {state after : State} {input : FlightMessage}
    (appended : appendReceived state input = .ok after) :
    ∃ transcript, state.transcript.append input.data = .ok transcript ∧
      after = { state with transcript } := by
  simp only [appendReceived, liftWireError, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at appended
  obtain ⟨transcript, lifted, same⟩ := appended
  exact ⟨transcript, mapError_ok_iff.mp lifted, same.symm⟩

/-- Sending a message runs the transcript update on its bytes and changes nothing else. -/
theorem emit_eq {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    ∃ transcript, state.transcript.append output.data = .ok transcript ∧
      after = { state with transcript } := by
  simp only [emit, liftWireError, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at emitted
  obtain ⟨_, _, transcript, lifted, same, rfl⟩ := emitted
  exact ⟨transcript, mapError_ok_iff.mp lifted, same.symm⟩

/-- Sending a message other than a retry extends the transcript and keeps the other fields. -/
theorem emit_eq_of_not_retry {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (not_retry : message.isRetry = false)
    (emitted : emit state level message = .ok (after, output)) :
    after = { state with transcript :=
      { bytes := state.transcript.bytes ++ output.data,
        retried := state.transcript.retried } } := by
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

/-- Sending a message that encodes and is not a retry succeeds, and gives its bytes. -/
theorem emit_eq_ok_of_encode {state : State} {level : Level} {message : Message} {data : ByteArray}
    (encoded : encode 32 message = .ok data) (not_retry : message.isRetry = false) :
    emit state level message = .ok ({ state with transcript :=
      { bytes := state.transcript.bytes ++ data, retried := state.transcript.retried } },
      { level, data }) := by
  have decoded := (Wire.exact_eq_ok_iff ..).mpr
    ((decode_ok_iff ..).mp (by simpa using decode_encode encoded .empty))
  exact bind_ok_iff.mpr ⟨data, mapError_ok_iff.mpr encoded, bind_ok_iff.mpr
    ⟨_, mapError_ok_iff.mpr (append_eq_ok_of_not_retry _ _ _ decoded not_retry), rfl⟩⟩

/-- Accepting a Certificate saves the data of its entries as the peer's chain, and nothing else. -/
theorem receiveCertificate_eq {config : Config} {expected : Option ByteArray}
    {offered : List Extension} {state after : State} {certificate : CertificateMessage}
    (received : receiveCertificate config expected offered state certificate = .ok after) :
    after = { state with peerChain := certificate.entries.map (·.data) } := by
  simp only [receiveCertificate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at received
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := received
  rfl

/-- Sending CertificateVerify extends the transcript and keeps the other fields. -/
theorem sendCertificateVerify_eq {config : Config} {server : Bool} {offered : List Wire.CodePoint}
    {state after : State} {output : FlightMessage}
    (sent : sendCertificateVerify config server offered state = .ok (after, output)) :
    after = { state with transcript :=
      { bytes := state.transcript.bytes ++ output.data,
        retried := state.transcript.retried } } := by
  simp only [sendCertificateVerify, bind_ok_iff] at sent
  obtain ⟨_, _, _, _, emitted⟩ := sent
  exact emit_eq_of_not_retry rfl emitted

/-- Sending Finished extends the transcript and keeps the other fields. -/
theorem sendFinished_eq {server : Bool} {state after : State} {output : FlightMessage}
    (sent : sendFinished server state = .ok (after, output)) :
    after = { state with transcript :=
      { bytes := state.transcript.bytes ++ output.data,
        retried := state.transcript.retried } } := by
  simp only [sendFinished, bind_ok_iff] at sent
  obtain ⟨_, _, _, _, emitted⟩ := sent
  exact emit_eq_of_not_retry rfl emitted

/-- The boundary after server Finished saves that transcript and the secrets it derives. -/
theorem serverBoundary_eq {state after : State} (bounded : serverBoundary state = .ok after) :
    -- The state holds `negotiated`.
    ∃ negotiated secrets, state.negotiated = some negotiated ∧
      -- The key schedule over the saved inputs and the transcript gives `secrets`.
      keySchedule (bytesOfVector negotiated.sharedSecret) negotiated.helloTranscript
        state.transcript.bytes = .ok secrets ∧
      -- The new state saves that transcript and those secrets, and nothing else changes.
      after = { state with negotiated := some { negotiated with
        serverTranscript := state.transcript.bytes, secrets := secrets } } := by
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at bounded
  obtain ⟨negotiated, hsaved, secrets, hsecrets, rfl⟩ := bounded
  exact ⟨negotiated, secrets, (saved_eq_ok_iff _ _).mp hsaved, mapError_ok_iff.mp hsecrets, rfl⟩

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

/-- A reachable state waiting for the peer's CertificateVerify ends with a Certificate message. -/
theorem Reachable.certificate_received
    -- `expected` is the peer ID a dialer expects, none for a listener, and `config` is any.
    {config : Config} {expected : Option ByteArray}
    -- `state` is a state of that endpoint.
    {state : State}
    -- The state is reachable from a start.
    (reached : Reachable config expected state)
    -- The state waits for the peer's CertificateVerify.
    (waiting : state.phase =
      (if expected.isSome then .serverCertificateVerify else .clientCertificateVerify)) :
    -- Some prefix, message and Certificate satisfy the facts below.
    ∃ (head : ByteArray) (message : FlightMessage) (certificate : CertificateMessage),
      -- The message reads at the Handshake level as the Certificate `certificate`.
      readMessage .handshake message = .ok (.certificate certificate) ∧
      -- The transcript ends with the message, so the next signed content covers the Certificate.
      state.transcript.bytes = head ++ message.data ∧
      -- The saved chain is the data of the entries of that Certificate.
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

/-- On a reachable state past the peer's CertificateVerify, that signature verified. -/
theorem Reachable.certificateVerify_verified
    -- `expected` is the peer ID a dialer expects, none for a listener, and `config` is any.
    {config : Config} {expected : Option ByteArray}
    -- `state` is a state of that endpoint.
    {state : State}
    -- The state is reachable from a start.
    (reached : Reachable config expected state)
    -- The state waits for the peer's Finished, or is complete.
    (past : state.phase = (if expected.isSome then .serverFinished else .clientFinished) ∨
      state.phase = .complete) :
    -- Some earlier state, message, scheme, signature and peer satisfy the facts below.
    ∃ (before : State) (message : FlightMessage) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer),
      -- `before` is a reachable state of the same endpoint.
      Reachable config expected before ∧
      -- `before` waited for the peer's CertificateVerify.
      before.phase =
        (if expected.isSome then .serverCertificateVerify else .clientCertificateVerify) ∧
      -- `before` saved the same peer chain as the state.
      before.peerChain = state.peerChain ∧
      -- The message reads at the Handshake level as a CertificateVerify.
      readMessage .handshake message = .ok (.certificateVerify algorithm signature) ∧
      -- The scheme is 0x0403, ECDSA with P-256 and SHA-256.
      algorithm.val = 0x0403 ∧
      -- The local policy lists the scheme.
      algorithm ∈ config.policy.signatureSchemes ∧
      -- The transcript of the state extends the transcript of `before`, then the message.
      (∃ rest, state.transcript.bytes = before.transcript.bytes ++ message.data ++ rest) ∧
      -- Peer authentication of the saved chain gives `peer`.
      authenticate config expected state.peerChain = .ok peer ∧
      -- The signature verifies under the peer's key, on the content of its role over `before`.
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

/-- On a reachable dialer, CertificateVerify verified under the reported peer's certificate. -/
theorem clientStep_completion_certificateVerify
    -- `config` is the configuration, and `expected` is the peer ID that the dialer expects.
    {config : Config} {expected : ByteArray}
    -- The state, the input, the step and the completion are any.
    {state : State} {input : FlightMessage} {step : Step} {result : Completion}
    -- The state is reachable from a start of the dialer.
    (reached : Reachable config (some expected) state)
    -- The dialer accepts the input with the result `step`.
    (accepted : clientStep config expected state input = .ok step)
    -- The step reports the completion `result`.
    (completed : step.completion = some result) :
    -- Some earlier state, message, scheme, signature and peer satisfy the facts below.
    ∃ (before : State) (message : FlightMessage) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer),
      -- `before` is a reachable state of the dialer.
      Reachable config (some expected) before ∧
      -- `before` waited for the server's CertificateVerify.
      before.phase = .serverCertificateVerify ∧
      -- `before` saved the chain that the completion reports.
      before.peerChain = result.peerChain ∧
      -- The message reads at the Handshake level as a CertificateVerify.
      readMessage .handshake message = .ok (.certificateVerify algorithm signature) ∧
      -- The scheme is 0x0403, ECDSA with P-256 and SHA-256.
      algorithm.val = 0x0403 ∧
      -- The local policy lists the scheme.
      algorithm ∈ config.policy.signatureSchemes ∧
      -- The transcript after the step extends the transcript of `before`, then the message.
      (∃ rest, step.state.transcript.bytes = before.transcript.bytes ++ message.data ++ rest) ∧
      -- Peer authentication of the reported chain, with the expected peer ID, gives `peer`.
      authenticate config (some expected) result.peerChain = .ok peer ∧
      -- The completion reports the peer ID of `peer`.
      result.peerId = peer.peerId ∧
      -- The signature verifies under the peer's certificate key, on the server content of `before`.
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

/-- On a reachable listener, CertificateVerify verified under the reported peer's certificate. -/
theorem serverStep_completion_certificateVerify
    -- The configuration, a state, an input, its step and a completion are any.
    {config : Config} {state : State} {input : FlightMessage} {step : Step} {result : Completion}
    -- The state is reachable from a start of the listener.
    (reached : Reachable config none state)
    -- The listener accepts the input with the result `step`.
    (accepted : serverStep config state input = .ok step)
    -- The step reports the completion `result`.
    (completed : step.completion = some result) :
    -- Some earlier state, message, scheme, signature and peer satisfy the facts below.
    ∃ (before : State) (message : FlightMessage) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (peer : Libp2p.Tls.AuthenticatedPeer),
      -- `before` is a reachable state of the listener.
      Reachable config none before ∧
      -- `before` waited for the client's CertificateVerify.
      before.phase = .clientCertificateVerify ∧
      -- `before` saved the chain that the completion reports.
      before.peerChain = result.peerChain ∧
      -- The message reads at the Handshake level as a CertificateVerify.
      readMessage .handshake message = .ok (.certificateVerify algorithm signature) ∧
      -- The scheme is 0x0403, ECDSA with P-256 and SHA-256.
      algorithm.val = 0x0403 ∧
      -- The local policy lists the scheme.
      algorithm ∈ config.policy.signatureSchemes ∧
      -- The transcript after the step extends the transcript of `before`, then the message.
      (∃ rest, step.state.transcript.bytes = before.transcript.bytes ++ message.data ++ rest) ∧
      -- Peer authentication of the reported chain, with no expected peer ID, gives `peer`.
      authenticate config none result.peerChain = .ok peer ∧
      -- The completion reports the peer ID of `peer`.
      result.peerId = peer.peerId ∧
      -- The signature verifies under the peer's certificate key, on the client content of `before`.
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

/-! ## The ServerHello boundary -/

/-- A message read at its level from the bytes that were sent is the message that was sent. -/
theorem readMessage_emit {state after : State} {level : Level} {message decoded : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output))
    (read : readMessage level output = .ok decoded) : decoded = message := by
  simp only [emit, bind_ok_iff, liftWireError, mapError_ok_iff, encode] at emitted
  obtain ⟨encoded, hencoded, transcript, htrans, same⟩ := emitted
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨sameAfter, sameOutput⟩ := same
  cases sameOutput
  cases written : encodeList 32 message with
  | error error => simp [written, Except.map] at hencoded
  | ok bytes =>
    simp only [written, Except.map, Except.ok.injEq] at hencoded
    simp only [readMessage, bind_ok_iff, liftWireError, mapError_ok_iff] at read
    obtain ⟨_, exactRead⟩ := read
    obtain ⟨_, exactRead⟩ := exactRead
    have readPair := (Wire.exact_eq_ok_iff _ _ _).mp exactRead
    rw [← hencoded] at readPair
    have dataEq : bytes.toByteArray.data.toList = bytes := by simp
    rw [dataEq] at readPair
    have encodedRead := decodeList_encodeList written []
    simp only [List.append_nil] at encodedRead
    simpa using (congrArg Prod.fst (Except.ok.inj (encodedRead.symm.trans readPair))).symm

/-- The bytes emitted for a message decode to that message when they fit the input bound. -/
theorem readMessage_emit_of_small {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output))
    (small : output.data.size ≤ maxMessageSize) :
    readMessage level output = .ok message := by
  simp only [emit, bind_ok_iff, liftWireError, mapError_ok_iff, encode] at emitted
  obtain ⟨encoded, hencoded, transcript, htrans, same⟩ := emitted
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨sameAfter, sameOutput⟩ := same
  cases sameOutput
  cases written : encodeList 32 message with
  | error error => simp [written, Except.map] at hencoded
  | ok bytes =>
    simp only [written, Except.map, Except.ok.injEq] at hencoded
    have decoded := decodeList_encodeList written []
    simp only [List.append_nil] at decoded
    have exactRead : Wire.exact (decodeList 32) encoded.data.toList = .ok message := by
      simp only [Wire.exact]
      have bytesEq : bytes.toByteArray.data.toList = bytes := by simp
      rw [← hencoded, bytesEq, decoded]
      rfl
    simp only [readMessage, checkInput, checkLevel]
    simp [small, exactRead, liftWireError, Except.mapError, bind, Except.bind, ensure]

/-- The extensions that the server flight encodes for ServerHello carry its own key share. -/
private theorem encoded_server_share_payload (ownShare : KeyShareEntry)
    (extensions : List Extension)
    (encoded : List.mapM encodedPayload
      [Payload.selectedVersion 0x0304, .serverKeyShare ownShare] = .ok extensions) :
    payload .serverKeyShare extensions = .ok (.serverKeyShare ownShare) := by
  simp [List.mapM, List.mapM.loop, encodedPayload, bind_ok_iff] at encoded
  obtain ⟨version, hversion, share, hshare, rfl⟩ := encoded
  have hshare' := mapError_ok_iff.mp hshare
  have hversion' := mapError_ok_iff.mp hversion
  have decodedShare := EthLib.Networking.Quic.Tls.decodePayload_encodePayload hshare'
  simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hversion' hshare'
  obtain ⟨versionBytes, hv, versionBound, hvBound, versionEq⟩ := hversion'
  obtain ⟨shareBytes, hs, shareBound, hsBound, shareEq⟩ := hshare'
  cases versionEq
  cases shareEq
  have decodedShare' : decodePayload PayloadForm.serverKeyShare
      { kind := 51, data := shareBytes.toByteArray } = .ok (.serverKeyShare ownShare) := by
    simpa [Payload.form, PayloadForm.type] using decodedShare
  simp [payload, extension, Payload.form, PayloadForm.type, decodedShare', required,
    liftWireError, bind, Except.bind]

/-- An accepted server flight sends first the ServerHello that carries its own key share. -/
private theorem serverFlight_serverHello {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight answers with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The server's own share of `group` is `ownShare`.
    ∃ (ownShare : KeyShareEntry) (extensions : List Extension) (after : State)
      (sent : FlightMessage) (rest : List FlightMessage),
      localShare config group = .ok ownShare ∧
      -- The encoded ServerHello extensions are `extensions`.
      List.mapM encodedPayload [Payload.selectedVersion 0x0304, .serverKeyShare ownShare] =
        .ok extensions ∧
      -- The flight sends the ServerHello with those extensions as `sent`, then `rest`.
      emit state .initial (.serverHello
        { random := config.random, legacySessionIdEcho := hello.legacySessionId,
          cipherSuite := suite, extensions }) = .ok (after, sent) ∧
      step.output = sent :: rest := by
  simp only [serverFlight, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, _, _, ownShare, hownShare, extensions, hextensions, emitted, hemitted,
    _, _, _, _, eeEmitted, _, _, _, requestEmitted, _, certificateEmitted, _, _, _,
    certificateVerifyEmitted, _, finishedEmitted, _, _, _, hfinal⟩ := accepted
  have outputs := congrArg (fun value : Step => value.output) hfinal
  exact ⟨ownShare, extensions, emitted.1, emitted.2,
    [eeEmitted.2, requestEmitted.2, certificateEmitted.2, certificateVerifyEmitted.2,
      finishedEmitted.2], hownShare, hextensions, hemitted, by simpa using outputs.symm⟩

/-- The ServerHello read from an accepted server flight has the flight's fields and own share. -/
theorem serverHello_fields {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step} {server : ServerHello}
    {input : FlightMessage}
    -- The server flight answers with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step)
    -- The first message of its output is `input`.
    (same : step.output.head? = some input)
    -- The peer reads `input` as the ServerHello `server`.
    (read : readMessage .initial input = .ok (.serverHello server)) :
    -- The server's own share of the selected group is `ownShare`.
    ∃ ownShare, localShare config group = .ok ownShare ∧
      -- The random, the echo of the session ID and the suite are those of the flight.
      server.random = config.random ∧ server.legacySessionIdEcho = hello.legacySessionId ∧
      server.cipherSuite = suite ∧
      -- The key share extension holds `ownShare`.
      payload .serverKeyShare server.extensions = .ok (.serverKeyShare ownShare) := by
  obtain ⟨ownShare, extensions, after, sent, rest, hown, hextensions, hemitted, houtput⟩ :=
    serverFlight_serverHello accepted
  have inputEq : sent = input := by simpa [houtput] using same
  subst inputEq
  cases readMessage_emit hemitted read
  exact ⟨ownShare, hown, rfl, rfl, rfl,
    encoded_server_share_payload ownShare extensions hextensions⟩

/-- An accepted negotiation saves its key schedule over the hello transcript and no server one. -/
theorem negotiate_negotiated {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (accepted : negotiate state suite group shared = .ok after) :
    ∃ secrets,
      keySchedule (bytesOfVector shared) state.transcript.bytes ByteArray.empty = .ok secrets ∧
      after.negotiated = some
        { suite, group, sharedSecret := shared, helloTranscript := state.transcript.bytes,
          serverTranscript := ByteArray.empty, secrets } := by
  simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨secrets, hsecrets, rfl⟩ := accepted
  exact ⟨secrets, mapError_ok_iff.mp hsecrets, rfl⟩

/-- A first ServerHello that the client accepts fixes its negotiated ECDHE inputs and secrets.

The client had no HelloRetryRequest before, and the random is not that of a retry. -/
theorem clientServerHello_negotiated {config : Config} {state : State} {server : ServerHello}
    {input : FlightMessage} {step : Step}
    -- The random of `server` is not the random of a HelloRetryRequest.
    (not_retry : server.random ≠ retryRandom)
    -- The client received no HelloRetryRequest before.
    (retry_none : state.retry = none)
    -- The client read `input` as `server`.
    (read : readMessage .initial input = .ok (.serverHello server))
    -- The client accepts `server` with the result `step`.
    (accepted : clientServerHello config state server input = .ok step) :
    -- The key share of `server` is `share`.
    ∃ (share : KeyShareEntry) (secret shared : Vector UInt8 32) (secrets : KeySchedule),
      payload .serverKeyShare server.extensions = .ok (.serverKeyShare share) ∧
      -- The client's configured key of that group is `secret`.
      ephemeral config share.group = .ok secret ∧
      -- ECDHE of `secret` and the server share gives `shared`.
      Crypto.sharedSecret share.group secret share.keyExchange = .ok shared ∧
      -- The key schedule of `shared` over the transcript through ServerHello gives `secrets`.
      keySchedule (bytesOfVector shared) (state.transcript.bytes ++ input.data) .empty =
        .ok secrets ∧
      -- The new state holds those negotiated values.
      step.state.negotiated = some
        { suite := server.cipherSuite, group := share.group, sharedSecret := shared,
          helloTranscript := state.transcript.bytes ++ input.data,
          serverTranscript := ByteArray.empty, secrets } := by
  simp only [clientServerHello, not_retry, retry_none, ↓reduceIte, bind_ok_iff, pure,
    Except.pure] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, payload, hpayload, rest⟩ := accepted
  cases payload with
  | serverKeyShare serverShare =>
    simp only [bind_ok_iff, Except.ok.injEq] at rest
    obtain ⟨selectedShare, sameShare, _, _, _, _, secret, hsecret, shared,
      hshared, received, hreceived, negotiated, hnegotiated, final⟩ := rest
    cases sameShare
    obtain ⟨secrets, hkeys, negotiatedFields⟩ := negotiate_negotiated hnegotiated
    have receivedTranscript :
        received.transcript.bytes = state.transcript.bytes ++ input.data := by
      rw [appendReceived_eq_of_read read (by simp [Message.isRetry, not_retry]) hreceived]
    cases final
    rw [receivedTranscript] at hkeys negotiatedFields
    exact ⟨serverShare, secret, shared, secrets, hpayload, hsecret, mapError_ok_iff.mp hshared,
      hkeys, negotiatedFields⟩
  | _ => simp [bind, Except.bind] at rest

end EthLib.Networking.Quic.Tls.Handshake
