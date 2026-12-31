module

public import EthLib.Networking.Proofs.Quic.Tls.ServerFlight
import EthLib.Networking.Proofs.Quic.Tls

/-!
# Proof: a server accepts the client's ClientHello

Two fresh endpoints share a cipher suite and a group, and the client sends a share of that group.

The server then answers the ClientHello with its flight of RFC 9846 §2, ServerHello to Finished.

The server's messages fit their length fields, and its P-256 ephemeral key is in range.

Its step then fails only when no nonce of RFC 6979 gives a signature.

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

/-- Payloads without a repeated type encode as one block when its length is within bounds.

Each payload comes with the length of its body, and its extension adds four bytes. -/
private theorem encodeExtensions_ok_of_payloads {minimum : Nat} (sized : List (Payload × Nat))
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

/-- ServerHello encodes with a key share of 1 to 65 bytes. -/
private theorem serverHello_encodes (random : Vector UInt8 32) (suite : CodePoint)
    {share : KeyShareEntry} (size : 1 ≤ share.keyExchange.size ∧ share.keyExchange.size ≤ 65) :
    ∃ extensions data,
      [Payload.selectedVersion 0x0304, .serverKeyShare share].mapM encodedPayload =
        .ok extensions ∧
      encode 32 (.serverHello { random, legacySessionIdEcho := .empty, cipherSuite := suite,
                                extensions }) = .ok data := by
  obtain ⟨extensions, block, made, hblock, length⟩ := encodeExtensions_ok_of_payloads (minimum := 6)
    [(.selectedVersion 0x0304, 2), (.serverKeyShare share, 4 + share.keyExchange.size)]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨_, rfl, by simp⟩, _, bind_ok_iff.mpr ⟨_, (encodeBlob_eq_ok_iff ..).mpr
        ⟨by simp; omega, by simp; omega, by simp; omega, rfl⟩, rfl⟩, ?_⟩
      simp
      omega)
    (by simp [Payload.form, PayloadForm.type]) (by simp) (by simp; omega)
  obtain ⟨data, hdata, _⟩ := encode_ok (hashLength := 32) (message := .serverHello
    { random, legacySessionIdEcho := .empty, cipherSuite := suite, extensions })
    (bind_ok_iff.mpr ⟨[0], rfl, bind_ok_iff.mpr ⟨block, hblock, rfl⟩⟩) (by simp at length ⊢; omega)
  exact ⟨extensions, data, made, hdata⟩

/-- EncryptedExtensions encodes when its block has room for the transport parameters.

Its block is `extensions<0..2^16-1>`, RFC 9846 §4.4.1.

The other 17 bytes are the ALPN extension of RFC 7301 §3.1, 13, and a header of 4. -/
private theorem encryptedExtensions_encodes {parameters : ByteArray}
    (fit : 17 + parameters.size ≤ 65535) :
    ∃ extensions data,
      [Payload.alpn [libp2pAlpn], .quicTransportParameters parameters].mapM encodedPayload =
        .ok extensions ∧ encode 32 (.encryptedExtensions extensions) = .ok data := by
  obtain ⟨extensions, block, made, hblock, length⟩ := encodeExtensions_ok_of_payloads (minimum := 0)
    [(.alpn [libp2pAlpn], 9), (.quicTransportParameters parameters, parameters.size)]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      -- The ALPN list is one name: `00 07`, then `06` and the six letters of libp2p.
      exact ⟨⟨[0, 7, 6, 0x6c, 0x69, 0x62, 0x70, 0x32, 0x70], rfl, rfl⟩, _, rfl, by simp⟩)
    (by simp [Payload.form, PayloadForm.type]) (by simp) (by simp; omega)
  obtain ⟨data, hdata, _⟩ := encode_ok (hashLength := 32)
    (message := .encryptedExtensions extensions) hblock (by simp at length; omega)
  exact ⟨extensions, data, made, hdata⟩

/-- CertificateRequest encodes when its block has room for the signature schemes.

Its block is `extensions<0..2^16-1>`, RFC 9846 §4.4.2.

The other 6 bytes are the header of the extension, 4, and the length of the list, 2. -/
private theorem certificateRequest_encodes {schemes : List CodePoint} (nonempty : schemes ≠ [])
    (fit : 6 + 2 * schemes.length ≤ 65535) :
    ∃ extensions data,
      [Payload.signatureAlgorithms schemes].mapM encodedPayload = .ok extensions ∧
        encode 32 (.certificateRequest { context := .empty, extensions }) = .ok data := by
  have positive := List.length_pos_iff.mpr nonempty
  obtain ⟨extensions, block, made, hblock, length⟩ := encodeExtensions_ok_of_payloads (minimum := 0)
    [(.signatureAlgorithms schemes, 2 + 2 * schemes.length)]
    (by simpa [encodePayloadBody] using encodeCodePoints_ok (by omega) (by omega) (by omega))
    (by simp) (by simp) (by simp; omega)
  obtain ⟨data, hdata, _⟩ := encode_ok (hashLength := 32)
    (message := .certificateRequest { context := .empty, extensions })
    (bind_ok_iff.mpr ⟨[0], rfl, bind_ok_iff.mpr ⟨block, hblock, rfl⟩⟩) (by simp at length ⊢; omega)
  exact ⟨extensions, data, made, hdata⟩

/-- Certificate encodes when its body has room for its one certificate.

Its body has the uint24 length of a handshake message, RFC 9846 §4, and the fields of §4.5.1.

The other 9 bytes are the empty context, 1, two lengths, 3 each, and the empty extensions, 2. -/
private theorem certificateMessage_encodes {config : Config} {certificate : ByteArray}
    (chain : config.certificates = [certificate]) (nonempty : 1 ≤ certificate.size)
    (fit : 9 + certificate.size ≤ 2 ^ 24 - 1) :
    ∃ data, encode 32 (certificateMessage config) = .ok data := by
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
  obtain ⟨data, hdata, _⟩ := encode_ok (hashLength := 32) (message := certificateMessage config)
    (bind_ok_iff.mpr ⟨[0], rfl, bind_ok_iff.mpr ⟨entries, by simpa [chain] using hentries, rfl⟩⟩)
    (by simp at length ⊢; omega)
  exact ⟨data, hdata⟩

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
  obtain ⟨helloExtensions, serverHello, hhelloExtensions, hserverHello⟩ :=
    serverHello_encodes serverConfig.random suite (share := { group, keyExchange := bytes })
      (by simp only [size_keyShare hbytes]; split <;> decide)
  obtain ⟨eeExtensions, ee, heeExtensions, hee⟩ := encryptedExtensions_encodes parameters_fit
  obtain ⟨requestExtensions, cr, hrequestExtensions, hcr⟩ := certificateRequest_encodes
    (validateConfig_signatureSchemes serverValid).1 schemes_fit
  obtain ⟨cert, hcert⟩ := certificateMessage_encodes chain nonempty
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
  -- Both policies select 0x0403, and the signing key is in range, so only the nonce can fail.
  have selected := select_signatureSchemes_eq_ok_of_validateConfig serverValid clientValid
  have signs := signCertificateVerify_eq_of_readScalar
    (certificateVerifyInput true certified.transcript.hash) hkey
  refine ⟨_, helloExtensions, eeExtensions, requestExtensions, serverHello, ee, cr, cert, key, _,
    own, hhelloExtensions, hserverHello, heeExtensions, hee, hrequestExtensions, hcr, hcert,
    ((readScalar_eq_ok_iff ..).mp hkey).1, rfl, fun r s signed => ?_, fun unsigned => ?_⟩
  · simp only [Transcript.hash, transcript, signed] at signs
    -- CertificateVerify encodes, since a DER signature has at most 72 bytes.
    have small := Serialization.Proofs.Der.size_encodeEcdsaSignature_le
      (Nat.lt_trans r.isLt (by decide)) (Nat.lt_trans s.isLt (by decide))
    obtain ⟨cv, hcv, _⟩ := encode_ok (hashLength := 32) (message := .certificateVerify 0x0403
      (Serialization.Der.encodeEcdsaSignature r.val s.val)) (bind_ok_iff.mpr ⟨_,
        (encodeBlob_eq_ok_iff ..).mpr ⟨Nat.zero_le _, by simp; omega, by simp; omega, rfl⟩, rfl⟩)
      (by simp; omega)
    obtain ⟨afterCv, cvSent⟩ : ∃ after, sendCertificateVerify serverConfig true
        clientConfig.policy.signatureSchemes certified =
          .ok (after, { level := .handshake, data := cv }) :=
      ⟨_, bind_ok_iff.mpr ⟨_, selected, bind_ok_iff.mpr ⟨_, mapError_ok_iff.mpr
        (by simpa only [Transcript.hash, transcript] using signs), emit_eq_ok_of_encode hcv rfl⟩⟩⟩
    have cvState := sendCertificateVerify_eq cvSent
    -- Finished encodes, since its HMAC exists and has 32 bytes.
    obtain ⟨verifyData, hverifyData⟩ := finishedVerifyData_ok initial.secrets.serverHandshake
      (sent.data ++ serverHello ++ ee ++ cr ++ cert ++ cv)
    obtain ⟨fin, hfin, _⟩ := encode_ok (hashLength := 32)
      (message := .finished (bytesOfVector verifyData)) (bind_ok_iff.mpr
        ⟨(), ensure_ok_iff.mpr (size_bytesOfVector verifyData), rfl⟩) (by simp)
    obtain ⟨afterFin, finSent⟩ : ∃ after, sendFinished true afterCv =
        .ok (after, { level := .handshake, data := fin }) :=
      ⟨_, bind_ok_iff.mpr ⟨initial, (saved_eq_ok_iff ..).mpr (by rw [cvState, saved]),
        bind_ok_iff.mpr ⟨verifyData, mapError_ok_iff.mpr
          (by simpa only [cvState, transcript, ↓reduceIte] using hverifyData),
          emit_eq_ok_of_encode hfin rfl⟩⟩⟩
    have finState := sendFinished_eq finSent
    -- The final key schedule keeps the handshake traffic secret that Finished used.
    obtain ⟨finalSecrets, hfinal⟩ := keySchedule_ok (bytesOfVector initial.sharedSecret)
      initial.helloTranscript afterFin.transcript.bytes
    have bounded : serverBoundary afterFin = .ok { afterFin with negotiated := some { initial with
        serverTranscript := afterFin.transcript.bytes, secrets := finalSecrets } } :=
      bind_ok_iff.mpr ⟨initial, (saved_eq_ok_iff ..).mpr (by rw [finState, cvState, saved]),
        bind_ok_iff.mpr ⟨finalSecrets, mapError_ok_iff.mpr hfinal, rfl⟩⟩
    refine ⟨_, cv, fin, ({ initial with
        serverTranscript := afterFin.transcript.bytes, secrets := finalSecrets } : Negotiated),
      verifyData, by
      simp only [answered, cvSent, finSent, bounded, ok_bind]
      rfl, rfl, hcv, rfl, initialSuite, initialGroup, ?_, hfin⟩
    rw [← (keySchedule_handshake_fields_eq schedule hfinal).2.2.2]
    exact hverifyData
  · simp only [Transcript.hash, transcript, unsigned] at signs
    simp [answered, sendCertificateVerify, selected, Transcript.hash, transcript, signs, ok_bind,
      error_bind, Except.mapError]

end EthLib.Networking.Proofs.Quic.Tls.ClientHello
