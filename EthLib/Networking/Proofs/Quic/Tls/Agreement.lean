module

public import EthLib.Networking.Proofs.Quic.Tls
public import EthLib.Networking.Proofs.Quic.Tls.Handshake

/-!
# Proofs: ECDHE agreement of the first flights

After fresh starts, the client's step on the first message of the server agrees with the server.

Unless the server asks for a retry, both hold the same cipher suite, group and ECDHE secret.

The proof uses the X25519 and P-256 computations and assumes no agreement of the secrets.

It covers the hello transcripts and handshake traffic secret fields at this boundary.

It does not cover a completed handshake.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.Agreement

open EthLib
open EthLib.Base
open EthLib.Networking
open EthLib.Networking.Quic
open EthLib.Networking.Quic.Tls
open EthLib.Networking.Quic.Tls.Crypto
open EthLib.Networking.Quic.Tls.Handshake
open Wire

/-! ## The client's key shares -/

private theorem encodedPayload_kind {payload : Payload} {extension : Extension}
    (accepted : encodedPayload payload = .ok extension) :
    extension.kind = payload.form.type := by
  have accepted := mapError_ok_iff.mp accepted
  simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨data, hdata, bound, hbound, rfl⟩ := accepted
  rfl

private theorem encodedPayload_decode {payload : Payload} {extension : Extension}
    (accepted : encodedPayload payload = .ok extension) :
    decodePayload payload.form extension = .ok payload :=
  EthLib.Networking.Quic.Tls.decodePayload_encodePayload (mapError_ok_iff.mp accepted)

/-- The key shares of a generated ClientHello are the configured shares of its initial groups. -/
theorem shares_makeClientHello {config : Config} {hello : ClientHello}
    (made : makeClientHello config = .ok hello) :
    shares hello.extensions = config.initialShares.mapM (localShare config) := by
  simp only [makeClientHello, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨localShares, hlocal, extensions, hextensions, rfl⟩ := made
  simp [List.mapM, List.mapM.loop, encodedPayload, bind_ok_iff] at hextensions
  obtain ⟨version, hversion, groups, hgroups, algorithms, halgorithms, keyShares, hkeyShares,
    alpn, halpn, transport, htransport, rfl⟩ := hextensions
  have versionKind := encodedPayload_kind hversion
  have groupsKind := encodedPayload_kind hgroups
  have algorithmsKind := encodedPayload_kind halgorithms
  have keySharesKind := encodedPayload_kind hkeyShares
  have alpnKind := encodedPayload_kind halpn
  have transportKind := encodedPayload_kind htransport
  have decodedKeyShares : decodePayload PayloadForm.clientKeyShare keyShares =
      .ok (.clientKeyShare localShares) := by
    simpa [Payload.form, PayloadForm.type] using encodedPayload_decode hkeyShares
  have decodedPayload :
      payload .clientKeyShare [version, groups, algorithms, keyShares, alpn, transport] =
        .ok (.clientKeyShare localShares) := by
    simp [payload, extension, Payload.form, PayloadForm.type, versionKind, groupsKind,
      algorithmsKind, keySharesKind, required, liftWireError, decodedKeyShares, bind,
      Except.bind]
  rw [hlocal]
  simp [shares, decodedPayload, bind, Except.bind, pure, Except.pure]

private theorem mapM_localShare_source (config : Config) (groups : List Wire.CodePoint)
    (shares : List KeyShareEntry)
    (accepted : List.mapM (localShare config) groups = .ok shares)
    {share : KeyShareEntry} (member : share ∈ shares) :
    ∃ group, group ∈ groups ∧ localShare config group = .ok share := by
  induction groups generalizing shares with
  | nil =>
    simp only [List.mapM] at accepted
    cases accepted
    simp at member
  | cons head tail ih =>
    rw [List.mapM_cons] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨headShare, headAccepted, tailShares, tailAccepted, same⟩ := accepted
    cases same
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨head, by simp, headAccepted⟩
    · obtain ⟨group, groupMember, groupAccepted⟩ := ih tailShares tailAccepted member
      exact ⟨group, by simp [groupMember], groupAccepted⟩

private theorem localShare_group {config : Config} {group : Wire.CodePoint}
    {share : KeyShareEntry} (accepted : localShare config group = .ok share) :
    share.group = group := by
  simp only [localShare, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨secret, hsecret, key, hkey, same⟩ := accepted
  cases same
  rfl

/-! ## ECDHE agreement of two local shares -/

private theorem localShare_keyShare {config : Config} {group : Wire.CodePoint}
    {secret : Vector UInt8 32} {share : KeyShareEntry}
    (ephemeralAccepted : ephemeral config group = .ok secret)
    (localAccepted : localShare config group = .ok share) :
    Crypto.keyShare group secret = .ok share.keyExchange := by
  simp only [localShare, ephemeralAccepted, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at localAccepted
  obtain ⟨bytes, sameSecret, key, keyAccepted, sameShare⟩ := localAccepted
  cases sameSecret
  cases sameShare
  exact mapError_ok_iff.mp keyAccepted

/-- Two local shares of one group give both sides the same accepted ECDHE secret.

It holds for X25519 and P-256, the groups with a backend. -/
theorem sharedSecret_agree_of_localShares
    {clientConfig serverConfig : Config} {group : Wire.CodePoint}
    {clientSecret serverSecret : Vector UInt8 32}
    {clientShare serverShare : KeyShareEntry} {clientShared serverShared : Vector UInt8 32}
    -- The client's configured key of `group` is `clientSecret`.
    (clientEphemeral : ephemeral clientConfig group = .ok clientSecret)
    -- The server's configured key of `group` is `serverSecret`.
    (serverEphemeral : ephemeral serverConfig group = .ok serverSecret)
    -- The client's key share of `group` is `clientShare`.
    (clientLocal : localShare clientConfig group = .ok clientShare)
    -- The server's key share of `group` is `serverShare`.
    (serverLocal : localShare serverConfig group = .ok serverShare)
    -- The client accepts ECDHE of its key and the server share, with the result `clientShared`.
    (clientComputed :
      Crypto.sharedSecret group clientSecret serverShare.keyExchange = .ok clientShared)
    -- The server accepts ECDHE of its key and the client share, with the result `serverShared`.
    (serverComputed :
      Crypto.sharedSecret group serverSecret clientShare.keyExchange = .ok serverShared) :
    -- The two results are equal.
    clientShared = serverShared := by
  have clientKey := localShare_keyShare clientEphemeral clientLocal
  have serverKey := localShare_keyShare serverEphemeral serverLocal
  by_cases x25519 : group.val = 0x001d
  · have groupEq : group = 0x001d := by ext; exact x25519
    subst group
    have agree := Crypto.sharedSecret_x25519_agree clientSecret serverSecret
    have clientKey' : bytesOfVector (EthLib.Cryptography.X25519.publicKey clientSecret) =
        clientShare.keyExchange := by
      simpa only [Crypto.keyShare, show (0x001d : Wire.CodePoint).val = 0x001d from rfl,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] using clientKey
    have serverKey' : bytesOfVector (EthLib.Cryptography.X25519.publicKey serverSecret) =
        serverShare.keyExchange := by
      simpa only [Crypto.keyShare, show (0x001d : Wire.CodePoint).val = 0x001d from rfl,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] using serverKey
    have same :
        Crypto.sharedSecret (0x001d : Wire.CodePoint) clientSecret serverShare.keyExchange =
          Crypto.sharedSecret (0x001d : Wire.CodePoint) serverSecret clientShare.keyExchange := by
      simpa only [clientKey', serverKey'] using agree
    exact Except.ok.inj (clientComputed.symm.trans (same.trans serverComputed))
  · by_cases p256 : group.val = 0x0017
    · have groupEq : group = 0x0017 := by ext; exact p256
      subst group
      obtain ⟨_, _, _, _, _, _, _, clientResult, serverResult⟩ :=
        Crypto.sharedSecret_p256_agree clientKey serverKey
      exact Except.ok.inj
        (clientComputed.symm.trans (clientResult.trans (serverResult.symm.trans serverComputed)))
    · simp [Crypto.keyShare, x25519, p256] at clientKey

/-! ## The negotiated values of the steps -/

private theorem emit_eq {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    ∃ transcript, after = { state with transcript } := by
  simp only [emit, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
  obtain ⟨_, _, transcript, _, same, _⟩ := emitted
  exact ⟨transcript, same.symm⟩

private theorem appendReceived_eq {state after : State} {input : FlightMessage}
    (appended : appendReceived state input = .ok after) :
    ∃ transcript, after = { state with transcript } := by
  simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at appended
  obtain ⟨transcript, _, same⟩ := appended
  exact ⟨transcript, same.symm⟩

private theorem emit_eq_of_not_retry {state after : State} {level : Level} {message : Message}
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

private theorem appendReceived_eq_of_read {state after : State} {level : Level}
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

private theorem sendCertificateVerify_negotiated {config : Config} {server : Bool}
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    (sent : sendCertificateVerify config server offered state = .ok (after, output)) :
    after.negotiated = state.negotiated := by
  simp only [sendCertificateVerify, bind_ok_iff] at sent
  obtain ⟨_, _, _, _, emitted⟩ := sent
  rw [emit_eq_of_not_retry (by simp [Message.isRetry]) emitted]

private theorem sendFinished_negotiated {server : Bool} {state after : State}
    {output : FlightMessage} (sent : sendFinished server state = .ok (after, output)) :
    after.negotiated = state.negotiated := by
  simp only [sendFinished, bind_ok_iff] at sent
  obtain ⟨_, _, _, _, emitted⟩ := sent
  rw [emit_eq_of_not_retry (by simp [Message.isRetry]) emitted]

private theorem serverBoundary_negotiated {state after : State}
    (bounded : serverBoundary state = .ok after) :
    after.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
      state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) := by
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at bounded
  obtain ⟨negotiated, saved, _, _, rfl⟩ := bounded
  cases hstate : state.negotiated with
  | none => simp [hstate, Handshake.saved] at saved
  | some value =>
    simp only [hstate, Handshake.saved, Except.ok.injEq] at saved
    subst saved
    rfl

/-- The handshake secret fields do not depend on the server transcript suffix. -/
private theorem keySchedule_handshake_fields_eq
    {shared hello server server' : ByteArray} {a b : KeySchedule}
    (ha : keySchedule shared hello server = .ok a)
    (hb : keySchedule shared hello server' = .ok b) :
    a.handshake = b.handshake ∧ a.clientHandshake = b.clientHandshake ∧
      a.serverHandshake = b.serverHandshake := by
  obtain ⟨_, haHandshake, _, haClient, haServer, _, _⟩ :=
    (keySchedule_eq_ok_iff shared hello server a).mp ha
  obtain ⟨_, hbHandshake, _, hbClient, hbServer, _, _⟩ :=
    (keySchedule_eq_ok_iff shared hello server' b).mp hb
  have hhand : a.handshake = b.handshake := Except.ok.inj
    (haHandshake.symm.trans hbHandshake)
  have hclient := haClient
  rw [hhand] at hclient
  have hserver := haServer
  rw [hhand] at hserver
  exact ⟨hhand, Except.ok.inj (hclient.symm.trans hbClient),
    Except.ok.inj (hserver.symm.trans hbServer)⟩

private theorem negotiate_fields {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (accepted : negotiate state suite group shared = .ok after) :
    ∃ secrets,
      keySchedule (bytesOfVector shared) state.transcript.bytes ByteArray.empty = .ok secrets ∧
      after.negotiated = some
        { suite, group, sharedSecret := shared, helloTranscript := state.transcript.bytes,
          serverTranscript := ByteArray.empty, secrets } := by
  simp only [negotiate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨secrets, hsecrets, rfl⟩ := accepted
  exact ⟨secrets, mapError_ok_iff.mp hsecrets, rfl⟩

/-- An accepted server flight exposes its saved transcript and handshake key fields.

The saved `secrets` also contain application fields from the server boundary. -/
private theorem serverFlight_handshake_fields
    {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight for the client share `share` answers with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The first output is `input`, and the saved negotiated state is `negotiated`.
    ∃ (input : FlightMessage) (negotiated : Negotiated),
      step.output.head? = some input ∧
      step.state.negotiated = some negotiated ∧
      -- The saved suite is `suite`.
      negotiated.suite = suite ∧
      -- The saved group is `group`.
      negotiated.group = group ∧
      -- An ordinary first output extends the saved hello transcript.
      (config.random ≠ retryRandom →
        negotiated.helloTranscript = state.transcript.bytes ++ input.data) ∧
      -- The server's configured key and initial key schedule are exposed.
      ∃ (shared secret : Vector UInt8 32) (initial : KeySchedule),
        ephemeral config group = .ok secret ∧
        Crypto.sharedSecret group secret share.keyExchange = .ok shared ∧
        negotiated.sharedSecret = shared ∧
        keySchedule (bytesOfVector shared) negotiated.helloTranscript ByteArray.empty =
          .ok initial ∧
        -- The handshake fields agree with the saved key schedule.
        initial.handshake = negotiated.secrets.handshake ∧
        initial.clientHandshake = negotiated.secrets.clientHandshake ∧
        initial.serverHandshake = negotiated.secrets.serverHandshake := by
  simp only [serverFlight, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨secret, hsecret, shared, hshared, _, _, _, _, emitted, hemitted,
    negotiatedState, hnegotiated, _, _, eeEmitted, heeEmitted, _, _, requestEmitted,
    hrequestEmitted, certificateEmitted, hcertificateEmitted, _, _,
    certificateVerifyEmitted, hcertificateVerifyEmitted, finishedEmitted, hfinishedEmitted,
    boundaryState, hboundary, hfinal⟩ := accepted
  have outputs := congrArg (fun value : Step => value.output) hfinal
  have head : step.output.head? = some emitted.2 := by
    have head' : ([emitted.2, eeEmitted.2, requestEmitted.2, certificateEmitted.2,
        certificateVerifyEmitted.2, finishedEmitted.2] : List FlightMessage).head? =
        some emitted.2 := by simp
    have outputs' : step.output =
        [emitted.2, eeEmitted.2, requestEmitted.2, certificateEmitted.2,
          certificateVerifyEmitted.2, finishedEmitted.2] := by
      simpa using outputs.symm
    rw [outputs']
    exact head'
  have emittedTranscript : config.random ≠ retryRandom →
      emitted.1.transcript.bytes = state.transcript.bytes ++ emitted.2.data := by
    intro not_retry
    have emittedState := emit_eq_of_not_retry
      (message := .serverHello
        { random := config.random, legacySessionIdEcho := hello.legacySessionId,
          cipherSuite := suite, extensions := _ })
      (not_retry := by simp [Message.isRetry, not_retry]) hemitted
    simp [emittedState]
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hboundary
  obtain ⟨savedNegotiated, hsaved, finalSecrets, hfinalSecrets, boundaryEq⟩ := hboundary
  obtain ⟨initialSecrets, hinitial, negotiatedFields⟩ :=
    negotiate_fields hnegotiated
  have hEmit : eeEmitted.1.negotiated = negotiatedState.negotiated := by
    rw [emit_eq_of_not_retry (by simp [Message.isRetry]) heeEmitted]
  have hRequest : requestEmitted.1.negotiated = eeEmitted.1.negotiated := by
    rw [emit_eq_of_not_retry (by simp [Message.isRetry]) hrequestEmitted]
  have hCertificate : certificateEmitted.1.negotiated = requestEmitted.1.negotiated := by
    rw [emit_eq_of_not_retry (by simp [certificateMessage, Message.isRetry]) hcertificateEmitted]
  have hCertificateVerify := sendCertificateVerify_negotiated hcertificateVerifyEmitted
  have hFinished := sendFinished_negotiated hfinishedEmitted
  have hFinishedNegotiated :
      finishedEmitted.1.negotiated =
        some (Negotiated.mk suite group shared emitted.1.transcript.bytes ByteArray.empty
          initialSecrets) := by
    rw [hFinished, hCertificateVerify, hCertificate, hRequest, hEmit]
    exact negotiatedFields
  have hsaved' : finishedEmitted.1.negotiated = some savedNegotiated := by
    cases hstate : finishedEmitted.1.negotiated with
    | none => simp [saved, hstate] at hsaved
    | some actual =>
      have hactual : actual = savedNegotiated := by simpa [saved, hstate] using hsaved
      simp [hactual]
  have hSaved : savedNegotiated =
      Negotiated.mk suite group shared emitted.1.transcript.bytes ByteArray.empty
        initialSecrets := by
    exact (Option.some.inj (hFinishedNegotiated.symm.trans hsaved')).symm
  have hFinalSchedule : keySchedule (bytesOfVector shared)
      emitted.1.transcript.bytes finishedEmitted.1.transcript.bytes = .ok finalSecrets := by
    rw [hSaved] at hfinalSecrets
    exact mapError_ok_iff.mp hfinalSecrets
  have hInitialFinal : initialSecrets.handshake = finalSecrets.handshake ∧
      initialSecrets.clientHandshake = finalSecrets.clientHandshake ∧
      initialSecrets.serverHandshake = finalSecrets.serverHandshake := by
    subst savedNegotiated
    exact keySchedule_handshake_fields_eq hinitial hFinalSchedule
  rw [hSaved] at boundaryEq
  have hBoundaryNegotiated : boundaryState.negotiated = some
      (Negotiated.mk suite group shared emitted.1.transcript.bytes
        finishedEmitted.1.transcript.bytes finalSecrets) := by
    have h := congrArg (fun value : State => value.negotiated) boundaryEq
    simpa using h.symm
  have hStepNegotiated : step.state.negotiated = boundaryState.negotiated := by
    have h := congrArg (fun value : Step => value.state.negotiated) hfinal
    simpa using h.symm
  refine ⟨emitted.2, Negotiated.mk suite group shared emitted.1.transcript.bytes
      finishedEmitted.1.transcript.bytes finalSecrets,
    head, hStepNegotiated.trans hBoundaryNegotiated, rfl, rfl, ?_, shared,
    secret, initialSecrets, hsecret, mapError_ok_iff.mp hshared, rfl, ?_, ?_, ?_, ?_⟩
  · intro not_retry
    simpa using emittedTranscript not_retry
  · exact hinitial
  · exact hInitialFinal.1
  · exact hInitialFinal.2.1
  · exact hInitialFinal.2.2

/-- An accepted server flight negotiates its suite, its group, and ECDHE with the client share.

The ECDHE secret takes the server's configured key of that group. -/
theorem serverFlight_negotiated {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- The server flight for the client share `share` answers with `step`.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- The server's configured key of `group` is `secret`.
    ∃ secret shared : Vector UInt8 32, ephemeral config group = .ok secret ∧
      -- ECDHE of `secret` and the client share gives `shared`.
      Crypto.sharedSecret group secret share.keyExchange = .ok shared ∧
      -- The new state holds `suite`, `group` and `shared`.
      step.state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
        some (suite, group, shared) := by
  obtain ⟨_, negotiated, _, hnegotiated, hSuite, hGroup, _, shared, secret, _, hsecret,
    hshared, hShared, _, _, _, _⟩ := serverFlight_handshake_fields accepted
  refine ⟨secret, shared, hsecret, hshared, ?_⟩
  simp [hnegotiated, hSuite, hGroup, hShared]

private theorem clientServerHello_retry_negotiated {config : Config} {state : State}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (retry : server.random = retryRandom)
    (accepted : clientServerHello config state server input = .ok step) :
    step.state.negotiated = state.negotiated := by
  simp only [clientServerHello, retry, ↓reduceIte, bind_ok_iff] at accepted
  obtain ⟨_, _, hello, _, _, _, _, _, accepted⟩ := accepted
  simp only [clientRetry, bind_ok_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rest⟩ := accepted
  split at rest
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, received, hreceived, emitted, hemitted, rfl⟩ := rest
    simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hreceived
    obtain ⟨_, _, hreceived⟩ := hreceived
    have hreceivedNegotiated : received.negotiated = state.negotiated := by
      have h := congrArg (fun value : State => value.negotiated) hreceived
      simpa using h.symm
    rw [emit_eq_of_not_retry (by simp [Message.isRetry]) hemitted, hreceivedNegotiated]
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, received, hreceived, emitted, hemitted, rfl⟩ :=
      rest
    simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hreceived
    obtain ⟨_, _, hreceived⟩ := hreceived
    have hreceivedNegotiated : received.negotiated = state.negotiated := by
      have h := congrArg (fun value : State => value.negotiated) hreceived
      simpa using h.symm
    rw [emit_eq_of_not_retry (by simp [Message.isRetry]) hemitted, hreceivedNegotiated]

/-- A first ClientHello gets the server flight of an offered share, or a HelloRetryRequest. -/
private theorem serverClientHello_cases {config : Config} {state : State} {hello : ClientHello}
    {input : FlightMessage} {step : Step}
    -- The server sent no HelloRetryRequest before.
    (retry_none : state.retry = none)
    -- The server accepts `hello` with the result `step`.
    (accepted : serverClientHello config state hello input = .ok step) :
    -- Either the client offered a share `share` of the selected group `group`,
    (∃ keyShares suite group share received,
      shares hello.extensions = .ok keyShares ∧
      keyShares.find? (fun share => share.group == group) = some share ∧
      -- and the server flight for that share answers.
      appendReceived state input = .ok received ∧
      serverFlight config { received with hello := some hello } hello suite group share =
        .ok step) ∨
    -- Or the server keeps its negotiated values,
    (step.state.negotiated = state.negotiated ∧
      -- and sends only a ServerHello with the random of a retry.
      ∃ (retry : ServerHello) (prior : State) (sent : FlightMessage),
        retry.random = retryRandom ∧
        emit prior .initial (.serverHello retry) = .ok (step.state, sent) ∧
        step.output = [sent]) := by
  simp only [serverClientHello, retry_none, bind_ok_iff, pure, Except.pure]
    at accepted
  obtain ⟨_, _, _, _, _, _, _, _, keyShares, hkeyShares, suite, _, _, _, group, _, _, _,
    received, hreceived, rest⟩ := accepted
  generalize foundValue : keyShares.find? (fun share => share.group == group) = found at rest
  cases found with
  | some share =>
    exact Or.inl ⟨keyShares, suite, group, share, received, hkeyShares, foundValue, hreceived,
      rest⟩
  | none =>
    simp only [bind_ok_iff, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, emitted, hemitted, rfl⟩ := rest
    refine Or.inr ⟨?_, _, _, emitted.2, rfl, hemitted, rfl⟩
    obtain ⟨_, hemittedState⟩ := emit_eq hemitted
    obtain ⟨_, rfl⟩ := appendReceived_eq hreceived
    rw [hemittedState]

/-- After fresh starts, both saved negotiated states agree through handshake traffic secrets.

The suite, group and ECDHE secret agree as in `negotiated_agree_of_start`.

Their hello transcripts and three handshake secret fields agree.

The whole `secrets` values do not, because the server has passed `serverBoundary`. -/
theorem handshake_agree_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer : Step} {serverState : State}
    {clientHello serverHello : FlightMessage}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts in the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- Its flight begins with `serverHello`.
    (serverSent : serverAnswer.output.head? = some serverHello)
    -- The client accepts `serverHello` in the state that its start left.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer) :
    -- Either both saved negotiated states agree on their negotiated values and handshake fields,
    (∃ clientNegotiated serverNegotiated,
      clientAnswer.state.negotiated = some clientNegotiated ∧
      serverAnswer.state.negotiated = some serverNegotiated ∧
      clientNegotiated.suite = serverNegotiated.suite ∧
      clientNegotiated.group = serverNegotiated.group ∧
      clientNegotiated.sharedSecret = serverNegotiated.sharedSecret ∧
      clientNegotiated.helloTranscript = serverNegotiated.helloTranscript ∧
      clientNegotiated.secrets.handshake = serverNegotiated.secrets.handshake ∧
      clientNegotiated.secrets.clientHandshake = serverNegotiated.secrets.clientHandshake ∧
      clientNegotiated.secrets.serverHandshake = serverNegotiated.secrets.serverHandshake) ∨
    -- or the server sent a HelloRetryRequest, and neither side has negotiated.
    (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
      retry.random = retryRandom ∧
      clientAnswer.state.negotiated = none ∧ serverAnswer.state.negotiated = none) := by
  -- The client sent its ClientHello `hello` from a fresh state.
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted_ok
  obtain ⟨_, _, hello, made, emitted, hemitted, rfl⟩ := clientStarted_ok
  have sentEq : emitted.2 = clientHello := by simpa using clientSent
  subst sentEq
  have clientStateEq := emit_eq_of_not_retry (message := .clientHello hello)
    (not_retry := by simp [Message.isRetry]) hemitted
  have clientTranscript : emitted.1.transcript.bytes = emitted.2.data := by
    have emittedState := emit_eq_of_not_retry
      (message := .clientHello hello) (not_retry := by simp [Message.isRetry]) hemitted
    rw [emittedState]
    simp [initialState]
  -- The server starts fresh, with a random other than that of a retry.
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted
  obtain ⟨_, _, _, notRetryRandom, rfl⟩ := serverStarted
  -- The server reads the ClientHello that the client sent.
  simp only [serverStep, initialState, bind_ok_iff] at serverAccepted
  obtain ⟨message, hread, serverRest⟩ := serverAccepted
  cases readMessage_emit hemitted hread
  have clientRead : readMessage .initial emitted.2 = .ok (.clientHello hello) := hread
  -- The client reads the first message of the server.
  have clientPhase : emitted.1.phase = .serverHello := by rw [clientStateEq]; rfl
  have clientRetry : emitted.1.retry = none := by rw [clientStateEq]; rfl
  simp only [clientStep, clientPhase, bind_ok_iff] at clientAccepted
  obtain ⟨clientMessage, hclientRead, clientRest⟩ := clientAccepted
  rcases serverClientHello_cases rfl serverRest with
    ⟨keyShares, suite, group, share, received, hkeyShares, hfound, hreceived, hflight⟩ |
    ⟨serverNegotiated, retry, prior, sent, hrandom, hemitRetry, houtput⟩
  · -- The server sent ServerHello with its own share of the group of the client share `share`.
    cases clientMessage with
    | serverHello server =>
      obtain ⟨ownShare, ownLocal, serverRandom, _, serverSuite, serverPayload⟩ :=
        serverHello_fields hflight serverSent hclientRead
      have notRetry : server.random ≠ retryRandom := serverRandom ▸ notRetryRandom
      have serverConfigNotRetry : serverConfig.random ≠ retryRandom := by
        intro same
        exact notRetry (serverRandom.trans same)
      obtain ⟨receivedShare, clientSecret, clientShared, clientSecrets, clientPayload,
        clientEphemeral, clientComputed, clientKeySchedule, clientNegotiatedEq⟩ :=
        clientServerHello_negotiated notRetry clientRetry hclientRead clientRest
      have receivedEq : receivedShare = ownShare := by
        have same := clientPayload.symm.trans serverPayload
        simp only [Except.ok.injEq, Payload.serverKeyShare.injEq] at same
        exact same
      subst receivedEq
      have ownGroup : receivedShare.group = group := localShare_group ownLocal
      obtain ⟨serverInput, serverNegotiated, hserverInput, serverNegotiatedState, serverSuiteEq,
        serverGroupEq, serverHelloTranscript_of_not_retry, serverShared, serverSecret,
        _, serverEphemeral, serverComputed, serverSharedEq, serverKeySchedule,
        serverHandshakeEq, serverClientHandshakeEq, serverServerHandshakeEq⟩ :=
        serverFlight_handshake_fields hflight
      have serverInputEq : serverInput = serverHello := by
        apply Option.some.inj
        exact hserverInput.symm.trans serverSent
      subst serverInput
      have serverHelloTranscript := serverHelloTranscript_of_not_retry serverConfigNotRetry
      -- The client share `share` is the configured share of its group.
      have sharesEq := (shares_makeClientHello made).symm.trans hkeyShares
      obtain ⟨sourceGroup, _, sourceLocal⟩ := mapM_localShare_source clientConfig
        clientConfig.initialShares keyShares sharesEq (List.mem_of_find?_eq_some hfound)
      have shareGroup : share.group = group := by
        simpa using (List.find?_eq_some_iff_getElem.mp hfound).1
      have sourceEq : sourceGroup = group := (localShare_group sourceLocal).symm.trans shareGroup
      subst sourceEq
      rw [ownGroup] at clientEphemeral clientComputed clientNegotiatedEq
      have sharedEq := sharedSecret_agree_of_localShares clientEphemeral serverEphemeral
        sourceLocal ownLocal clientComputed serverComputed
      have clientNegotiatedValue : clientAnswer.state.negotiated = some
          (Negotiated.mk suite sourceGroup clientShared
            (emitted.1.transcript.bytes ++ serverHello.data)
            ByteArray.empty clientSecrets) := by
        simpa [serverSuite, ownGroup] using clientNegotiatedEq
      have receivedTranscript : received.transcript.bytes = emitted.2.data := by
        have receivedState := appendReceived_eq_of_read clientRead (by simp [Message.isRetry])
          hreceived
        rw [receivedState]
        simp
      have helloTranscriptEq : emitted.1.transcript.bytes ++ serverHello.data =
          serverNegotiated.helloTranscript := by
        rw [serverHelloTranscript]
        simp [clientTranscript, receivedTranscript]
      have clientKeySchedule' := clientKeySchedule
      rw [sharedEq, helloTranscriptEq] at clientKeySchedule'
      have handshakeFields := keySchedule_handshake_fields_eq clientKeySchedule' serverKeySchedule
      refine Or.inl ⟨_, serverNegotiated, clientNegotiatedValue, serverNegotiatedState,
        ?_, ?_, ?_, helloTranscriptEq, ?_, ?_, ?_⟩
      · exact serverSuiteEq.symm
      · exact serverGroupEq.symm
      · exact sharedEq.trans serverSharedEq.symm
      · exact handshakeFields.1.trans serverHandshakeEq
      · exact handshakeFields.2.1.trans serverClientHandshakeEq
      · exact handshakeFields.2.2.trans serverServerHandshakeEq
    | _ => simp at clientRest
  · -- The server sent a HelloRetryRequest, and neither side negotiated.
    have sentEq : sent = serverHello := by simpa [houtput] using serverSent
    subst sentEq
    cases readMessage_emit hemitRetry hclientRead
    refine Or.inr ⟨retry, hclientRead, hrandom, ?_, ?_⟩
    · rw [clientServerHello_retry_negotiated hrandom clientRest, clientStateEq]
      rfl
    · rw [serverNegotiated]

/-- After fresh starts, the client's step on the server's first message agrees with the server.

Both hold the same suite, group and ECDHE secret, unless the server asked for a retry.

After a HelloRetryRequest, neither side has negotiated yet. -/
theorem negotiated_agree_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray}
    {clientStarted serverAnswer clientAnswer : Step} {serverState : State}
    {clientHello serverHello : FlightMessage}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- The server starts in the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The server accepts `clientHello` with the result `serverAnswer`.
    (serverAccepted : serverStep serverConfig serverState clientHello = .ok serverAnswer)
    -- Its flight begins with `serverHello`.
    (serverSent : serverAnswer.output.head? = some serverHello)
    -- The client accepts `serverHello` in the state that its start left.
    (clientAccepted :
      clientStep clientConfig expected clientStarted.state serverHello = .ok clientAnswer) :
    -- Either both hold the same suite, group and ECDHE secret,
    (∃ suite group shared,
      clientAnswer.state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
        some (suite, group, shared) ∧
      serverAnswer.state.negotiated.map (fun n => (n.suite, n.group, n.sharedSecret)) =
        some (suite, group, shared)) ∨
    -- or the server sent a HelloRetryRequest, and neither side has negotiated.
    (∃ retry, readMessage .initial serverHello = .ok (.serverHello retry) ∧
      retry.random = retryRandom ∧
      clientAnswer.state.negotiated = none ∧ serverAnswer.state.negotiated = none) := by
  rcases handshake_agree_of_start clientStarted_ok clientSent serverStarted serverAccepted
      serverSent clientAccepted with
    ⟨clientNegotiated, serverNegotiated, hclient, hserver, hSuite, hGroup, hShared, _, _, _, _⟩ |
      retry
  · refine Or.inl ⟨clientNegotiated.suite, clientNegotiated.group, clientNegotiated.sharedSecret,
      ?_, ?_⟩
    · rw [hclient]
      rfl
    · simp [hserver, hSuite, hGroup, hShared]
  · exact Or.inr retry

end EthLib.Networking.Proofs.Quic.Tls.Agreement
