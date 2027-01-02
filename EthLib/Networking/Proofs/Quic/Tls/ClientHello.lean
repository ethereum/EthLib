module

public import EthLib.Networking.Proofs.Quic.Tls.ServerFlight
import EthLib.Networking.Proofs.Quic.Tls
import EthLib.Networking.Proofs.Quic.Tls.ClientFlight

/-!
# Proof: a server accepts the client's ClientHello, and both endpoints complete

Two fresh endpoints share a cipher suite and a group, and the client sends a share of that group.

The server then answers the ClientHello with its flight of RFC 9846 §2, ServerHello to Finished.

When each message fits the input bound and each side authenticates the other, both complete.

A step then fails only when no nonce of RFC 6979 gives its signature.

A HelloRetryRequest and an active attacker are out of scope.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.ClientHello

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

/-! ## The server's checks of ClientHello -/

/-- The ClientHello that a validated client generates passes the checks of any server. -/
theorem checkClientHello_makeClientHello {clientConfig serverConfig : Config} {hello : ClientHello}
    (valid : validateConfig clientConfig = .ok ())
    (made : makeClientHello clientConfig = .ok hello) :
    checkClientHello serverConfig hello = .ok () := by
  obtain ⟨_, _, sublist, unique⟩ := validateConfig_algorithms valid
  obtain ⟨keyShares, shared, session, _, kinds, versionsRead, groupsRead, schemesRead, sharesRead,
    _, parametersRead⟩ := makeClientHello_read made
  have shareGroups : keyShares.map (·.group) = clientConfig.initialShares := by
    simpa using map_of_mapM_ok (q := id) (fun _ _ => localShare_group) shared
  -- ClientHello may carry each of the six extension types.
  have permitted : (hello.extensions.map (·.kind)).all (allowedExtension .clientHello) = true := by
    rw [kinds]
    decide
  have allowed : checkExtensions .clientHello none hello.extensions = .ok () :=
    forM_ok_iff.mpr fun value member => bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr
      (List.all_eq_true.mp permitted _ (List.mem_map_of_mem member)), rfl⟩
  -- Any other type, such as a pre-shared key, is absent.
  have absent : ∀ kind : CodePoint, kind ∉ hello.extensions.map (·.kind) →
      extension kind hello.extensions = none := fun kind missing =>
    List.find?_eq_none.mpr fun value member same =>
      missing (eq_of_beq same ▸ List.mem_map_of_mem member)
  rw [kinds] at absent
  obtain ⟨_, present, _⟩ := bind_ok_iff.mp versionsRead
  simp [checkClientHello, allowed, session, (required_eq_ok_iff ..).mp present, versionsRead,
    groupsRead, sharesRead, shareGroups, sublist, unique, schemesRead, parametersRead,
    checkPskOffer, absent, ensure, bind, Except.bind]

/-- A fresh server that shares a suite and a group with the client goes on to its flight. -/
private theorem serverStep_eq_serverFlight {clientConfig serverConfig : Config}
    {hello : ClientHello} {input : FlightMessage} {suite group : CodePoint}
    -- The client configuration validates.
    (clientValid : validateConfig clientConfig = .ok ())
    -- The server configuration validates.
    (serverValid : validateConfig serverConfig = .ok ())
    -- The client generates the ClientHello `hello`.
    (made : makeClientHello clientConfig = .ok hello)
    -- The server reads `input` as `hello`.
    (read : readMessage .initial input = .ok (.clientHello hello))
    -- `suite` is the first suite of the server's policy that the client's policy lists.
    (sharedSuite : serverConfig.policy.cipherSuites.find?
      (· ∈ clientConfig.policy.cipherSuites) = some suite)
    -- `group` is the first group of the server's policy that the client's policy lists.
    (sharedGroup : serverConfig.policy.groups.find? (· ∈ clientConfig.policy.groups) = some group)
    -- The client sends a key share of `group`.
    (groupShared : group ∈ clientConfig.initialShares) :
    -- That share is `share`, and the server's step is its flight for it.
    ∃ share, localShare clientConfig group = .ok share ∧
      serverStep serverConfig (initialState .clientHello) input =
        serverFlight serverConfig { initialState .clientHello with
          transcript := { bytes := input.data }, hello := some hello } hello suite group share := by
  obtain ⟨keyShares, shared, _, suites, _, _, groupsRead, _, sharesRead, alpnRead, _⟩ :=
    makeClientHello_read made
  obtain ⟨supportedSuites, supportedGroups, _⟩ := validateConfig_algorithms serverValid
  have suiteSupported := supportedSuites suite (List.mem_of_find?_eq_some sharedSuite)
  have groupSupported := (supportedGroups group (List.mem_of_find?_eq_some sharedGroup)).1
  -- The search of the client's shares finds one of `group`, which is the client's own.
  obtain ⟨own, ownMember, ownMade⟩ := exists_mem_of_mapM_ok shared groupShared
  obtain ⟨share, found⟩ : ∃ share, keyShares.find? (fun share => share.group == group) =
      some share := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨own, ownMember, by simp [localShare_group ownMade]⟩)
  obtain ⟨source, _, sourceMade⟩ := mapM_ok_mem shared share (List.mem_of_find?_eq_some found)
  obtain rfl : source = group :=
    (localShare_group sourceMade).symm.trans (by simpa using List.find?_some found)
  refine ⟨share, sourceMade, ?_⟩
  have appended := appendReceived_of_read (state := initialState .clientHello) read rfl
  simp only [initialState, ByteArray.empty_append] at appended
  simp [serverStep, initialState, read, serverClientHello, alpnRead,
    checkClientHello_makeClientHello clientValid made, groupsRead, sharesRead, select, suites,
    sharedSuite, sharedGroup, required, suiteSupported, groupSupported, found, appended, ensure,
    bind, Except.bind]

/-! ## The messages of the server -/

/-- A secret gives a key share of a supported group, for P-256 when it is in `[1, n - 1]`. -/
private theorem keyShare_of_supportedGroup {group : CodePoint} {secret : Vector UInt8 32}
    (supported : supportedGroup group = true)
    (inRange : group = 0x0017 → 0 < ByteOrder.ofBE secret.toList ∧
      ByteOrder.ofBE secret.toList < Secp256r1.Fn.modulus) :
    ∃ bytes, keyShare group secret = .ok bytes := by
  simp only [supportedGroup, Bool.or_eq_true, beq_iff_eq] at supported
  rcases supported with x25519 | p256
  · obtain rfl : group = 0x001d := Fin.ext x25519
    exact ⟨_, keyShare_x25519_eq_ok secret⟩
  · obtain rfl : group = 0x0017 := Fin.ext p256
    have range := inRange rfl
    obtain ⟨_, _, _, made⟩ := keyShare_p256_eq_ok_of_valid (privateKey := secret)
      (d := ⟨_, range.2⟩) (by simp [readScalar, range])
    exact ⟨_, made⟩

/-- EncryptedExtensions encodes when its block has room for the transport parameters.

Its block is `extensions<0..2^16-1>`, RFC 9846 §4.4.1.

The other 17 bytes are the ALPN extension of RFC 7301 §3.1, 13, and a header of 4.

The message also has its header, 4, and the block length, 2, so 23 other bytes in all. -/
private theorem encryptedExtensions_encodes {parameters : ByteArray}
    (fit : 17 + parameters.size ≤ 65535) :
    ∃ extensions data,
      [Payload.alpn [libp2pAlpn], .quicTransportParameters parameters].mapM encodedPayload =
        .ok extensions ∧ encode 32 (.encryptedExtensions extensions) = .ok data ∧
          data.size = 23 + parameters.size := by
  obtain ⟨extensions, block, made, hblock, length⟩ := encodeExtensions_ok_of_payloads (minimum := 0)
    [(.alpn [libp2pAlpn], 9), (.quicTransportParameters parameters, parameters.size)]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      -- The ALPN list is one name: `00 07`, then `06` and the six letters of libp2p.
      exact ⟨⟨[0, 7, 6, 0x6c, 0x69, 0x62, 0x70, 0x32, 0x70], rfl, rfl⟩, _, rfl, by simp⟩)
    (by simp [Payload.form, PayloadForm.type]) (by simp) (by simp; omega)
  obtain ⟨data, hdata, size⟩ := encode_ok (hashLength := 32)
    (message := .encryptedExtensions extensions) hblock (by simp at length; omega)
  simp at length
  exact ⟨extensions, data, made, hdata, by omega⟩

/-- CertificateRequest encodes when its block has room for the signature schemes.

Its block is `extensions<0..2^16-1>`, RFC 9846 §4.4.2.

The other 6 bytes are the header of the extension, 4, and the length of the list, 2.

The message also has its header, 4, the empty context, 1, and the block length, 2, so 13. -/
private theorem certificateRequest_encodes {schemes : List CodePoint} (nonempty : schemes ≠ [])
    (fit : 6 + 2 * schemes.length ≤ 65535) :
    ∃ extensions data,
      [Payload.signatureAlgorithms schemes].mapM encodedPayload = .ok extensions ∧
        encode 32 (.certificateRequest { context := .empty, extensions }) = .ok data ∧
          data.size = 13 + 2 * schemes.length := by
  have positive := List.length_pos_iff.mpr nonempty
  obtain ⟨extensions, block, made, hblock, length⟩ := encodeExtensions_ok_of_payloads (minimum := 0)
    [(.signatureAlgorithms schemes, 2 + 2 * schemes.length)]
    (by simpa [encodePayloadBody] using encodeCodePoints_ok (by omega) (by omega) (by omega))
    (by simp) (by simp) (by simp; omega)
  obtain ⟨data, hdata, size⟩ := encode_ok (hashLength := 32)
    (message := .certificateRequest { context := .empty, extensions })
    (bind_ok_iff.mpr ⟨[0], rfl, bind_ok_iff.mpr ⟨block, hblock, rfl⟩⟩) (by simp at length ⊢; omega)
  simp at length size
  exact ⟨extensions, data, made, hdata, by omega⟩

/-! ## The server's answer -/

/-- A fresh server answers an honest ClientHello with its whole flight when signing finds a nonce.

Signing tries a bounded number of nonces.

Under these hypotheses, nothing else in the server's step can fail. -/
theorem clientHello_accepted_of_start
    {clientConfig serverConfig : Config} {clientStarted : Step} {serverState : State}
    {clientHello : FlightMessage} {suite group : CodePoint}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- `clientHello` fits the server's input bound.
    (clientHello_small : clientHello.data.size ≤ maxMessageSize)
    -- The server starts with the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- `suite` is the first suite of the server's policy that the client's policy lists.
    (sharedSuite : serverConfig.policy.cipherSuites.find?
      (· ∈ clientConfig.policy.cipherSuites) = some suite)
    -- `group` is the first group of the server's policy that the client's policy lists.
    (sharedGroup : serverConfig.policy.groups.find? (· ∈ clientConfig.policy.groups) = some group)
    -- The client sends a key share of `group`, so the server needs no HelloRetryRequest.
    (groupShared : group ∈ clientConfig.initialShares)
    -- If `group` is P-256, 0x0017, the server's ephemeral key for it is in `[1, n - 1]`.
    (groupKey : group = 0x0017 → ∀ secret, ephemeral serverConfig group = .ok secret →
      0 < ByteOrder.ofBE secret.toList ∧ ByteOrder.ofBE secret.toList < Secp256r1.Fn.modulus)
    -- EncryptedExtensions (RFC 9846 §4.4.1) has room for the transport parameters and 17 bytes.
    (parameters_fit : 17 + serverConfig.transportParameters.size ≤ 65535)
    -- CertificateRequest (RFC 9846 §4.4.2) has room for the signature schemes and 6 bytes.
    (schemes_fit : 6 + 2 * serverConfig.policy.signatureSchemes.length ≤ 65535)
    -- Certificate (RFC 9846 §§4, 4.5.1) has room for the certificate and 9 other bytes.
    (certificate_fit : ∀ certificate ∈ serverConfig.certificates,
      9 + certificate.size ≤ 2 ^ 24 - 1) :
    -- The configurations fix the server's first four messages, and so the digest that it signs.
    ∃ (share : KeyShareEntry) (helloExtensions eeExtensions requestExtensions : List Extension)
      (serverHello ee cr cert : ByteArray) (key : Secp256r1.Fn) (digest : Vector UInt8 32),
      -- The server's key share of `group` is `share`.
      localShare serverConfig group = .ok share ∧
      -- The ServerHello extensions are version 0x0304 (RFC 9846 §4.3.1) and `share`.
      [Payload.selectedVersion 0x0304, .serverKeyShare share].mapM encodedPayload =
        .ok helloExtensions ∧
      -- `serverHello` encodes ServerHello with those extensions, `suite` and an empty session ID.
      encode 32 (.serverHello { random := serverConfig.random, legacySessionIdEcho := .empty,
                                cipherSuite := suite, extensions := helloExtensions }) =
        .ok serverHello ∧
      -- The EncryptedExtensions are the protocol libp2p and the server's transport parameters.
      [Payload.alpn [libp2pAlpn],
        .quicTransportParameters serverConfig.transportParameters].mapM encodedPayload =
        .ok eeExtensions ∧
      -- `ee` encodes them.
      encode 32 (.encryptedExtensions eeExtensions) = .ok ee ∧
      -- The CertificateRequest extension lists the server's signature schemes.
      [Payload.signatureAlgorithms serverConfig.policy.signatureSchemes].mapM encodedPayload =
        .ok requestExtensions ∧
      -- `cr` encodes CertificateRequest with it and an empty context.
      encode 32 (.certificateRequest { context := .empty, extensions := requestExtensions }) =
        .ok cr ∧
      -- `cert` encodes Certificate with the server's chain.
      encode 32 (certificateMessage serverConfig) = .ok cert ∧
      -- `key` is the server's signing key, read as a big-endian integer.
      key.val = ByteOrder.ofBE serverConfig.signingKey.toList ∧
      -- `digest` is the SHA-256 hash of the content that the server signs (RFC 9846 §4.5.2).
      digest = Sha256.hash32 (certificateVerifyInput true
        (Sha256.hash32 (clientHello.data ++ serverHello ++ ee ++ cr ++ cert))) ∧
      -- If a nonce of RFC 6979 gives the signature `(r, s)`, the server accepts `clientHello`.
      (∀ r s, Secp256r1.Ecdsa.sign key digest = some (r, s) →
        ∃ (serverAnswer : Step) (cv fin : ByteArray) (negotiated : Negotiated)
          (verifyData : Vector UInt8 32),
          serverStep serverConfig serverState clientHello = .ok serverAnswer ∧
          -- It answers with exactly six messages, from ServerHello to Finished.
          serverAnswer.output =
            [{ level := .initial, data := serverHello }, { level := .handshake, data := ee },
              { level := .handshake, data := cr }, { level := .handshake, data := cert },
              { level := .handshake, data := cv }, { level := .handshake, data := fin }] ∧
          -- `cv` encodes CertificateVerify with scheme 0x0403 and the DER encoding of `(r, s)`.
          encode 32 (.certificateVerify 0x0403
            (Serialization.Der.encodeEcdsaSignature r.val s.val)) = .ok cv ∧
          -- The server saves the parameters `negotiated`, of `suite` and `group`.
          serverAnswer.state.negotiated = some negotiated ∧ negotiated.suite = suite ∧
            negotiated.group = group ∧
          -- Their server handshake traffic secret gives `verifyData` on the transcript so far.
          finishedVerifyData negotiated.secrets.serverHandshake
            (clientHello.data ++ serverHello ++ ee ++ cr ++ cert ++ cv) = .ok verifyData ∧
          -- `fin` encodes Finished with it.
          encode 32 (.finished (bytesOfVector verifyData)) = .ok fin) ∧
      -- If no nonce gives a signature, the server's step fails with the nonce error.
      (Secp256r1.Ecdsa.sign key digest = none →
        serverStep serverConfig serverState clientHello = .error (.crypto .nonce)) := by
  -- The client validates its configuration and sends `clientHello`, which the server reads.
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted_ok
  obtain ⟨_, clientValid, hello, made, ⟨_, sent⟩, emitted, rfl⟩ := clientStarted_ok
  obtain rfl : sent = clientHello := by simpa using clientSent
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at serverStarted
  obtain ⟨_, serverValid, _, fresh, rfl⟩ := serverStarted
  obtain ⟨clientShare, clientLocal, answered⟩ := serverStep_eq_serverFlight clientValid serverValid
    made (readMessage_emit_of_small emitted clientHello_small) sharedSuite sharedGroup groupShared
  obtain ⟨_, _, session, _, _, _, _, offered, _⟩ := makeClientHello_read made
  -- The two key shares of `group` give an accepted ECDHE secret.
  obtain ⟨_, groups, _⟩ := validateConfig_algorithms serverValid
  obtain ⟨supported, secret, hsecret⟩ := groups group (List.mem_of_find?_eq_some sharedGroup)
  obtain ⟨bytes, hbytes⟩ :=
    keyShare_of_supportedGroup supported fun p256 => groupKey p256 secret hsecret
  have own : localShare serverConfig group = .ok { group, keyExchange := bytes } :=
    bind_ok_iff.mpr ⟨secret, hsecret, bind_ok_iff.mpr ⟨bytes, mapError_ok_iff.mpr hbytes, rfl⟩⟩
  simp only [localShare, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
    at clientLocal
  obtain ⟨_, _, clientBytes, hclientBytes, rfl⟩ := clientLocal
  obtain ⟨shared, _, hshared⟩ := Crypto.sharedSecret_agree hclientBytes hbytes
  -- The first four messages encode, and the key schedule never fails.
  obtain ⟨certificate, key, chain, nonempty, hkey⟩ := validateConfig_credentials serverValid
  obtain ⟨helloExtensions, serverHello, hhelloExtensions, hserverHello, -⟩ :=
    serverHello_encodes serverConfig.random suite (share := { group, keyExchange := bytes })
      (by simp only [size_keyShare hbytes]; split <;> decide)
  obtain ⟨eeExtensions, ee, heeExtensions, hee, _⟩ := encryptedExtensions_encodes parameters_fit
  obtain ⟨requestExtensions, cr, hrequestExtensions, hcr, _⟩ := certificateRequest_encodes
    (validateConfig_signatureSchemes serverValid).1 schemes_fit
  obtain ⟨cert, hcert, _⟩ := certificateMessage_encodes chain nonempty
    (certificate_fit certificate (by simp [chain]))
  obtain ⟨secrets, hsecrets⟩ := keySchedule_ok (bytesOfVector shared) (sent.data ++ serverHello)
    .empty
  -- So the server reaches its signature in a state `certified`, after its Certificate.
  obtain ⟨certified, initial, transcript, saved, initialSuite, initialGroup, schedule, answered⟩ :
      ∃ (certified : State) (initial : Negotiated),
        certified.transcript.bytes = sent.data ++ serverHello ++ ee ++ cr ++ cert ∧
        certified.negotiated = some initial ∧ initial.suite = suite ∧ initial.group = group ∧
        keySchedule (bytesOfVector initial.sharedSecret) initial.helloTranscript .empty =
          .ok initial.secrets ∧
        serverStep serverConfig (initialState .clientHello) sent = (do
          let (state, cv) ← sendCertificateVerify serverConfig true
            clientConfig.policy.signatureSchemes certified
          let (state, fin) ← sendFinished true state
          let state ← serverBoundary state
          return {
            state := { state with phase := .clientCertificate }
            output :=
              [{ level := .initial, data := serverHello }, { level := .handshake, data := ee },
                { level := .handshake, data := cr }, { level := .handshake, data := cert }, cv, fin]
            completion := none }) := by
    refine ⟨{ initialState .clientHello with
        transcript := { bytes := sent.data ++ serverHello ++ ee ++ cr ++ cert }
        hello := some hello
        negotiated := some _
        request := some { context := .empty, extensions := requestExtensions } },
      { suite, group, sharedSecret := shared, helloTranscript := sent.data ++ serverHello,
        serverTranscript := .empty, secrets }, rfl, rfl, rfl, rfl, hsecrets, ?_⟩
    rw [answered, serverFlight, session, hsecret, ok_bind, hshared, mapError_ok_bind, own, ok_bind,
      hhelloExtensions, ok_bind,
      emit_eq_ok_of_encode hserverHello (by simp [Message.isRetry, fresh]), ok_bind]
    simp only [negotiate, hsecrets, mapError_ok_bind, heeExtensions, hrequestExtensions, offered,
      emit_eq_ok_of_encode hee rfl, emit_eq_ok_of_encode hcr rfl, emit_eq_ok_of_encode hcert rfl,
      ok_bind, pure_eq_ok]
  refine ⟨_, helloExtensions, eeExtensions, requestExtensions, serverHello, ee, cr, cert, key, _,
    own, hhelloExtensions, hserverHello, heeExtensions, hee, hrequestExtensions, hcr, hcert,
    ((readScalar_eq_ok_iff ..).mp hkey).1, rfl, fun r s signed => ?_, fun unsigned => ?_⟩
  · -- So only the nonce can fail.
    obtain ⟨cv, hcv, cvSent⟩ := sendCertificateVerify_eq_ok_of_sign (state := certified)
      serverValid clientValid hkey (by simpa only [Transcript.hash, transcript] using signed)
    simp only [transcript] at cvSent
    obtain ⟨verifyData, fin, hverifyData, hfin, finSent⟩ := sendFinished_ok (state := { certified
      with transcript := { bytes := sent.data ++ serverHello ++ ee ++ cr ++ cert ++ cv
                           retried := certified.transcript.retried } }) saved true
    obtain ⟨finalSecrets, hfinal, bounded⟩ := serverBoundary_ok (state := { certified with
      transcript := { bytes := sent.data ++ serverHello ++ ee ++ cr ++ cert ++ cv ++ fin
                      retried := certified.transcript.retried } }) saved
    refine ⟨_, cv, fin, ({ initial with
        serverTranscript := sent.data ++ serverHello ++ ee ++ cr ++ cert ++ cv ++ fin
        secrets := finalSecrets } : Negotiated), verifyData, by
      simp only [answered, cvSent, finSent, bounded, ok_bind]
      rfl, rfl, hcv, rfl, initialSuite, initialGroup, ?_, hfin⟩
    -- The final key schedule keeps the handshake traffic secret that Finished used.
    rw [← (keySchedule_handshake_fields_eq schedule hfinal).2.2.2]
    exact hverifyData
  · rw [answered, sendCertificateVerify_eq_error_of_sign serverValid clientValid hkey
      (by simpa only [Transcript.hash, transcript] using unsigned), error_bind]

/-! ## The whole handshake -/

/-- Two honest endpoints complete the handshake with each other's peer ID and one key schedule.

Each takes the messages of the other's answer in order, without a HelloRetryRequest.

The only other cases are that the server or the client has no usable nonce for its signature. -/
theorem handshake_completes_of_start
    {clientConfig serverConfig : Config} {expected : ByteArray} {clientStarted : Step}
    {serverState : State} {clientHello : FlightMessage} {group : CodePoint}
    {serverPeer clientPeer : Libp2p.Tls.AuthenticatedPeer}
    -- The client starts with the result `clientStarted`.
    (clientStarted_ok : clientStart clientConfig = .ok clientStarted)
    -- Its flight begins with `clientHello`.
    (clientSent : clientStarted.output.head? = some clientHello)
    -- `clientHello` fits the server's input bound.
    (clientHello_small : clientHello.data.size ≤ maxMessageSize)
    -- The server starts with the state `serverState`.
    (serverStarted : serverStart serverConfig = .ok serverState)
    -- The two policies share a cipher suite.
    (sharedSuite : ∃ suite ∈ serverConfig.policy.cipherSuites,
      suite ∈ clientConfig.policy.cipherSuites)
    -- `group` is the first group of the server's policy that the client's policy lists.
    (sharedGroup : serverConfig.policy.groups.find? (· ∈ clientConfig.policy.groups) = some group)
    -- The client sends a key share of `group`, so the server needs no HelloRetryRequest.
    (groupShared : group ∈ clientConfig.initialShares)
    -- If `group` is P-256, 0x0017, the server's ephemeral key for it is in `[1, n - 1]`.
    (groupKey : group = 0x0017 → ∀ secret, ephemeral serverConfig group = .ok secret →
      0 < ByteOrder.ofBE secret.toList ∧ ByteOrder.ofBE secret.toList < Secp256r1.Fn.modulus)
    -- EncryptedExtensions, 23 bytes more than the transport parameters, fits the input bound.
    (parameters_small : 23 + serverConfig.transportParameters.size ≤ maxMessageSize)
    -- CertificateRequest, 13 bytes more than the signature schemes, fits it.
    (schemes_small : 13 + 2 * serverConfig.policy.signatureSchemes.length ≤ maxMessageSize)
    -- The server's Certificate, 13 bytes more than its certificate, fits it.
    (serverCertificate_small : ∀ certificate ∈ serverConfig.certificates,
      13 + certificate.size ≤ maxMessageSize)
    -- The client's Certificate fits it too.
    (clientCertificate_small : ∀ certificate ∈ clientConfig.certificates,
      13 + certificate.size ≤ maxMessageSize)
    -- The client's policy authenticates the server's chain, with the peer ID `expected`.
    (clientAuthenticated :
      authenticate clientConfig (some expected) serverConfig.certificates = .ok serverPeer)
    -- The server's policy authenticates the client's chain as `clientPeer`.
    (serverAuthenticated :
      authenticate serverConfig none clientConfig.certificates = .ok clientPeer) :
    -- Either some digest has no usable nonce of RFC 6979 with the server's key,
    (∃ key digest, key.val = ByteOrder.ofBE serverConfig.signingKey.toList ∧
        Secp256r1.Ecdsa.sign key digest = none) ∧
      -- and the server's step on `clientHello` fails with the nonce error,
      serverStep serverConfig serverState clientHello = .error (.crypto .nonce) ∨
    -- or the server answers with `serverAnswer`.
    ∃ serverAnswer, serverStep serverConfig serverState clientHello = .ok serverAnswer ∧
      -- Then either some digest has no usable nonce with the client's key,
      ((∃ key digest, key.val = ByteOrder.ofBE clientConfig.signingKey.toList ∧
          Secp256r1.Ecdsa.sign key digest = none) ∧
        -- and the client's steps on that answer fail with the nonce error,
        serverAnswer.output.foldlM (fun step => clientStep clientConfig expected step.state)
          clientStarted = .error (.crypto .nonce) ∨
        ∃ clientFinal serverFinal clientResult serverResult,
          -- or the client accepts that answer message by message, with the last step `clientFinal`.
          serverAnswer.output.foldlM (fun step => clientStep clientConfig expected step.state)
            clientStarted = .ok clientFinal ∧
          -- The server accepts the client's answer alike, with the last step `serverFinal`.
          clientFinal.output.foldlM (fun step => serverStep serverConfig step.state)
            serverAnswer = .ok serverFinal ∧
          -- The client completes with the peer ID that it expected and the server's chain.
          clientFinal.completion = some clientResult ∧ clientResult.peerId = expected ∧
            clientResult.peerChain = serverConfig.certificates ∧
          -- The server completes with the client's peer ID and chain.
          serverFinal.completion = some serverResult ∧ serverResult.peerId = clientPeer.peerId ∧
            serverResult.peerChain = clientConfig.certificates ∧
          -- Both hold the same suite, group, ECDHE secret, transcripts and key schedule.
          clientResult.negotiated = serverResult.negotiated) := by
  have bound : maxMessageSize = 65536 := rfl
  obtain ⟨suite, sharedSuite⟩ : ∃ suite, serverConfig.policy.cipherSuites.find?
      (· ∈ clientConfig.policy.cipherSuites) = some suite :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr (by simpa using sharedSuite))
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff] at serverStarted'
  obtain ⟨_, serverValid, _⟩ := serverStarted'
  obtain ⟨certificate, _, chain, nonempty, _⟩ := validateConfig_credentials serverValid
  have certificate_small := serverCertificate_small certificate (by simp [chain])
  -- The server answers, unless no nonce gives its signature.
  obtain ⟨_, _, _, _, _, ee, cr, cert, serverKey, serverDigest, _, _, _, eeMade, eeEncoded, crMade,
    crEncoded, certEncoded, serverKey_eq, _, serverSigned, serverUnsigned⟩ :=
    clientHello_accepted_of_start clientStarted_ok clientSent clientHello_small serverStarted
      sharedSuite sharedGroup groupShared groupKey (by omega) (by omega) (by simp [chain]; omega)
  cases signature : Secp256r1.Ecdsa.sign serverKey serverDigest with
  | none => exact .inl ⟨⟨_, _, serverKey_eq, signature⟩, serverUnsigned signature⟩
  | some pair =>
  obtain ⟨serverAnswer, cv, fin, _, verifyData, serverAccepted, serverOutput, cvEncoded, _, _, _, _,
    finEncoded⟩ := serverSigned pair.1 pair.2 signature
  -- The configured sizes bound each of its messages.
  have serverOutput_small : ∀ message ∈ serverAnswer.output,
      message.data.size ≤ maxMessageSize := by
    obtain ⟨_, helloAccepted⟩ := serverHello_accepted_of_start (expected := expected)
      clientStarted_ok clientSent serverStarted serverAccepted serverOutput
    have eeSize := encryptedExtensions_encodes (parameters := serverConfig.transportParameters)
      (by omega)
    have crSize := certificateRequest_encodes (validateConfig_signatureSchemes serverValid).1
      (by omega)
    have certSize := certificateMessage_encodes chain nonempty (by omega)
    have cvSize := certificateVerify_encodes pair.1 pair.2
    have finSize := finished_encodes verifyData
    simp only [eeMade, eeEncoded, crMade, crEncoded, certEncoded, cvEncoded, finEncoded,
      Except.ok.injEq, exists_and_left, exists_eq_left'] at eeSize crSize certSize cvSize finSize
    simp only [serverOutput, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨clientStep_size_le helloAccepted, by omega, by omega, by omega, by omega, by omega⟩
  -- The client accepts the first five messages, and Finished unless no nonce gives its signature.
  obtain ⟨_, _, _, _, _, _, clientKey, clientDigest, helloAccepted, eeAccepted, crAccepted,
    certAccepted, cvAccepted, _, _, clientKey_eq, _, clientSigned, clientUnsigned⟩ :=
    ClientFlight.serverFinished_accepted_of_start clientStarted_ok clientSent serverStarted
      serverAccepted serverOutput serverOutput_small clientAuthenticated
      (fun certificate member => by have := clientCertificate_small certificate member; omega)
  refine .inr ⟨serverAnswer, serverAccepted, ?_⟩
  simp only [serverOutput, List.foldlM_cons, List.foldlM_nil, helloAccepted, eeAccepted,
    crAccepted, certAccepted, cvAccepted, ok_bind, bind_pure]
  cases signature : Secp256r1.Ecdsa.sign clientKey clientDigest with
  | none => exact .inl ⟨⟨_, _, clientKey_eq, signature⟩, clientUnsigned signature⟩
  | some pair =>
  obtain ⟨_, _, _, _, _, finAccepted, _⟩ := clientSigned pair.1 pair.2 signature
  -- The client signs, so the server accepts its three messages.
  obtain ⟨clientFinal, _, _, _, _, _, serverFinal, finAccepted, clientOutput, accepted1, accepted2,
    accepted3, _, _, serverResult, serverCompleted, serverPeerId, serverPeerChain, clientResult,
    clientCompleted, clientPeerId, clientPeerChain, agreed, _⟩ :=
    (ClientFlight.clientFlight_accepted_of_start clientStarted_ok clientSent serverStarted
      serverAccepted serverOutput (fun _ accepted => by
        cases Except.ok.inj (accepted.symm.trans helloAccepted); exact eeAccepted) crAccepted
      certAccepted cvAccepted clientCertificate_small serverAuthenticated).resolve_left
        (by simp [finAccepted])
  exact .inr ⟨clientFinal, serverFinal, clientResult, serverResult, finAccepted, by
    simp only [clientOutput, List.foldlM_cons, List.foldlM_nil, accepted1, accepted2, accepted3,
      ok_bind, pure_eq_ok], clientCompleted, clientPeerId, clientPeerChain, serverCompleted,
    serverPeerId, serverPeerChain, agreed⟩

end EthLib.Networking.Proofs.Quic.Tls.ClientHello
