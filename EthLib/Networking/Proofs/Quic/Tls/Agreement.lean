module

public import EthLib.Networking.Proofs.Quic.Tls.Handshake

/-!
# Proofs: agreement at the ServerHello boundary

These lemmas connect the configured ephemeral keys to the key shares and
shared-secret calculations used by the two handshake steps.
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

private theorem mapM_localShare_mem (config : Config) (group : Wire.CodePoint)
    (groups : List Wire.CodePoint) (shares : List KeyShareEntry)
    (accepted : List.mapM (localShare config) groups = .ok shares)
    (member : group ∈ groups) :
    ∃ share, share ∈ shares ∧ localShare config group = .ok share := by
  induction groups generalizing shares with
  | nil => simp at member
  | cons head tail ih =>
    rw [List.mapM_cons] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨headShare, headAccepted, tailShares, tailAccepted, same⟩ := accepted
    cases same
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨headShare, by simp, headAccepted⟩
    · obtain ⟨share, shareMember, shareAccepted⟩ := ih tailShares tailAccepted member
      exact ⟨share, by simp [shareMember], shareAccepted⟩

private theorem encodedPayload_kind {payload : Payload} {extension : Extension}
    (accepted : encodedPayload payload = .ok extension) :
    extension.kind = payload.form.type := by
  have accepted := mapError_ok_iff.mp accepted
  simp only [encodePayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨data, hdata, bound, hbound, rfl⟩ := accepted
  rfl

private theorem encodedPayload_decode {payload : Payload} {extension : Extension}
    (accepted : encodedPayload payload = .ok extension) :
    decodePayload payload.form extension = .ok payload := by
  exact EthLib.Networking.Quic.Tls.decodePayload_encodePayload (mapError_ok_iff.mp accepted)

private theorem client_hello_shares {config : Config} {hello : ClientHello}
    (accepted : makeClientHello config = .ok hello) :
    ∃ localShares, List.mapM (localShare config) config.initialShares = .ok localShares ∧
      shares hello.extensions = .ok localShares := by
  simp only [makeClientHello, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨localShares, hlocal, extensions, hextensions, rfl⟩ := accepted
  simp [List.mapM, List.mapM.loop, encodedPayload, bind_ok_iff] at hextensions
  obtain ⟨version, hversion, groups, hgroups, algorithms, halgorithms, keyShares, hkeyShares,
    alpn, halpn, transport, htransport, rfl⟩ := hextensions
  have versionKind := encodedPayload_kind hversion
  have groupsKind := encodedPayload_kind hgroups
  have algorithmsKind := encodedPayload_kind halgorithms
  have keySharesKind := encodedPayload_kind hkeyShares
  have alpnKind := encodedPayload_kind halpn
  have transportKind := encodedPayload_kind htransport
  have decodedKeyShares := encodedPayload_decode hkeyShares
  have decodedKeyShares' : decodePayload PayloadForm.clientKeyShare keyShares =
      .ok (.clientKeyShare localShares) := by
    simpa [Payload.form, PayloadForm.type] using decodedKeyShares
  have decodedPayload : payload .clientKeyShare [version, groups, algorithms, keyShares, alpn, transport] =
      .ok (.clientKeyShare localShares) := by
    simp [payload, extension, Payload.form, PayloadForm.type, versionKind, groupsKind,
      algorithmsKind, keySharesKind, alpnKind, transportKind, required, liftWireError,
      decodedKeyShares', bind, Except.bind, pure, Except.pure]
  refine ⟨localShares, hlocal, ?_⟩
  simp [shares, decodedPayload, bind, Except.bind, pure, Except.pure]

theorem clientHello_share
    (config : Config) (hello : ClientHello) (group : Wire.CodePoint)
    (made : makeClientHello config = .ok hello) (member : group ∈ config.initialShares) :
    ∃ localShares share,
      List.mapM (localShare config) config.initialShares = .ok localShares ∧
      shares hello.extensions = .ok localShares ∧
      share ∈ localShares ∧ localShare config group = .ok share := by
  obtain ⟨localShares, hlocal, hshares⟩ := client_hello_shares made
  obtain ⟨share, shareMember, shareAccepted⟩ := mapM_localShare_mem config group
    config.initialShares localShares hlocal member
  exact ⟨localShares, share, hlocal, hshares, shareMember, shareAccepted⟩

private theorem mapM_localShare_source (config : Config) (groups : List Wire.CodePoint)
    (shares : List KeyShareEntry)
    (accepted : List.mapM (localShare config) groups = .ok shares)
    {share : KeyShareEntry} (member : share ∈ shares) :
    ∃ group, group ∈ groups ∧ localShare config group = .ok share := by
  induction groups generalizing shares with
  | nil =>
    simp only [List.mapM, pure, Except.pure, Except.ok.injEq] at accepted
    cases accepted
    exact False.elim (by simpa using member)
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

private theorem selectedServerFlight
    {config : Config} {state : State} {hello : ClientHello}
    (input : FlightMessage) (step : Step) (retry_none : state.retry = none)
    (server : ServerHello) (serverInput : FlightMessage)
    (read : readMessage .initial serverInput = .ok (.serverHello server))
    (head : step.output.head? = some serverInput)
    (not_retry : server.random ≠ retryRandom)
    (accepted : serverClientHello config state hello input = .ok step) :
    ∃ offeredGroups keyShares suite group selectedShare received,
      groups hello.extensions = .ok offeredGroups ∧
      shares hello.extensions = .ok keyShares ∧
      select config.policy.cipherSuites hello.cipherSuites = .ok suite ∧
      select config.policy.groups offeredGroups = .ok group ∧
      keyShares.find? (fun share => share.group == group) = some selectedShare ∧
      appendReceived state input = .ok received ∧
      serverFlight config { received with hello := some hello } hello suite group selectedShare = .ok step := by
  simp only [serverClientHello, retry_none, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨protocols, hprotocols, _, _, checkedHello, hcheckedHello, offeredGroups, hofferedGroups,
    keyShares, hkeyShares, suite, hsuite, _, hsupported, group, hgroup, _, _, received,
    hreceived, rest⟩ := accepted
  have rest' := rest
  clear rest
  generalize foundValue : keyShares.find? (fun share => share.group == group) = found at rest'
  cases found with
  | some selectedShare =>
    simp only [foundValue, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest'
    have hflight := rest'
    exact ⟨offeredGroups, keyShares, suite, group, selectedShare, received,
      hofferedGroups, hkeyShares, hsuite, hgroup, foundValue, hreceived, hflight⟩
  | none =>
    simp only [foundValue, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest'
    obtain ⟨_, _, extensions, hextensions, emitted, hemitted, hfinal⟩ := rest'
    have outputs := congrArg (fun value : Step => value.output) hfinal
    have head' : ([emitted.2] : List FlightMessage).head? = some serverInput := by
      have head'' := head
      rw [← outputs] at head''
      exact head''
    have inputEq : emitted.2 = serverInput := by simpa using head'
    have decoded := emit_read_message hemitted (output := emitted.2) (decoded := .serverHello server)
      (by simpa [inputEq] using read)
    cases decoded
    exfalso
    exact not_retry rfl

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

theorem sharedSecret_agree_of_localShares
    {clientConfig serverConfig : Config} {group : Wire.CodePoint}
    {clientSecret serverSecret : Vector UInt8 32}
    {clientShare serverShare : KeyShareEntry} {clientShared serverShared : Vector UInt8 32}
    (clientEphemeral : ephemeral clientConfig group = .ok clientSecret)
    (serverEphemeral : ephemeral serverConfig group = .ok serverSecret)
    (clientLocal : localShare clientConfig group = .ok clientShare)
    (serverLocal : localShare serverConfig group = .ok serverShare)
    (clientComputed : Crypto.sharedSecret group clientSecret serverShare.keyExchange = .ok clientShared)
    (serverComputed : Crypto.sharedSecret group serverSecret clientShare.keyExchange = .ok serverShared) :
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
        show (0x001d : Nat) ≠ 0x0017 from by decide, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] using clientKey
    have serverKey' : bytesOfVector (EthLib.Cryptography.X25519.publicKey serverSecret) =
        serverShare.keyExchange := by
      simpa only [Crypto.keyShare, show (0x001d : Wire.CodePoint).val = 0x001d from rfl,
        show (0x001d : Nat) ≠ 0x0017 from by decide, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] using serverKey
    have same : Crypto.sharedSecret (0x001d : Wire.CodePoint) clientSecret serverShare.keyExchange =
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

/-- The accepted initial flights use the public shares generated by the configurations. -/
theorem handshake_sharedSecret_agree
    {clientConfig serverConfig : Config} {hello : ClientHello}
    {clientStartStep serverStep clientStep : Step} {serverState clientState : State}
    {clientInput serverInput : FlightMessage} {server : ServerHello}
    (clientStarted : clientStart clientConfig = .ok clientStartStep)
    (serverStarted : serverStart serverConfig = .ok serverState)
    (made : makeClientHello clientConfig = .ok hello)
    (clientOutput : clientStartStep.output.head? = some clientInput)
    (serverClientAccepted :
      serverClientHello serverConfig serverState hello clientInput = .ok serverStep)
    (serverRetryNone : serverState.retry = none)
    (serverRead : readMessage .initial serverInput = .ok (.serverHello server))
    (serverOutput : serverStep.output.head? = some serverInput)
    (serverNotRetry : server.random ≠ retryRandom)
    (clientAccepted :
      clientServerHello clientConfig clientState server serverInput = .ok clientStep)
    (clientRetryNone : clientState.retry = none) :
    ∃ group selectedShare ownShare,
      ∃ clientShared : Vector UInt8 32,
        ∃ serverShared : Vector UInt8 32,
          selectedShare.group = group ∧ ownShare.group = group ∧
            clientShared = serverShared ∧
            localShare clientConfig group = .ok selectedShare ∧
            localShare serverConfig group = .ok ownShare := by
  have clientStarted' := clientStarted
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at clientStarted'
  obtain ⟨_, _, startedHello, startedHelloAccepted, emitted, _, sameStep⟩ := clientStarted'
  have startedHelloEq : startedHello = hello := Except.ok.inj (startedHelloAccepted.symm.trans made)
  cases startedHelloEq
  have startedOutput := congrArg (fun value : Step => value.output) sameStep
  have emittedInput : emitted.2 = clientInput := by
    have head : ([emitted.2] : List FlightMessage).head? = some clientInput := by
      have head' := clientOutput
      rw [← startedOutput] at head'
      simpa using head'
    simpa using head
  have serverStarted' := serverStarted
  simp only [serverStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at serverStarted'
  obtain ⟨_, _, _, _, serverStateEq⟩ := serverStarted'
  have serverClientAccepted' :
      serverClientHello serverConfig serverState hello emitted.2 = .ok serverStep := by
    simpa [emittedInput] using serverClientAccepted
  obtain ⟨localShares, hlocalShares, hshares⟩ := client_hello_shares made
  obtain ⟨offeredGroups, keyShares, suite, selectedGroup, selectedShare, received,
    hgroups, hkeyShares, hsuite, hgroup, hfound, hreceived, hflight⟩ :=
    selectedServerFlight emitted.2 serverStep serverRetryNone server serverInput serverRead
      serverOutput serverNotRetry serverClientAccepted'
  have keySharesEq : keyShares = localShares :=
    Except.ok.inj (hkeyShares.symm.trans hshares)
  have selectedMember : selectedShare ∈ localShares := by
    rw [← keySharesEq]
    exact List.mem_of_find?_eq_some hfound
  obtain ⟨sourceGroup, sourceMember, sourceAccepted⟩ :=
    mapM_localShare_source clientConfig clientConfig.initialShares localShares hlocalShares
      selectedMember
  have selectedGroupEq : selectedShare.group = selectedGroup := by
    have found := (List.find?_eq_some_iff_getElem.mp hfound).1
    simpa using found
  have sourceGroupEq : sourceGroup = selectedGroup := by
    have sourceGroup' := localShare_group sourceAccepted
    exact sourceGroup'.symm.trans selectedGroupEq
  have selectedLocal : localShare clientConfig selectedGroup = .ok selectedShare := by
    cases sourceGroupEq
    exact sourceAccepted
  obtain ⟨serverSecret, serverShared, serverEphemeral, serverComputed⟩ :=
    serverFlight_sharedSecret serverConfig { received with hello := some hello } hello suite
      selectedGroup selectedShare serverStep hflight
  obtain ⟨ownShare, extensions, ownLocal, serverRandom, serverSession, serverSuite,
    serverExtensions, serverPayload⟩ :=
    serverHello_fields serverConfig { received with hello := some hello } hello suite selectedGroup
      selectedShare serverStep hflight server serverInput serverRead serverOutput
  have ownGroup : ownShare.group = selectedGroup := localShare_group ownLocal
  obtain ⟨receivedShare, clientSecret, clientShared, clientSecrets, clientPayload,
    clientEphemeral, clientComputed, clientNegotiated⟩ :=
    clientServerHello_negotiated clientConfig clientState server serverInput clientStep
      serverNotRetry clientRetryNone serverRead clientAccepted
  have serverPayload' : payload PayloadForm.serverKeyShare server.extensions =
      .ok (Payload.serverKeyShare ownShare) := by
    simpa [serverExtensions] using serverPayload
  have receivedPayloadEq : Payload.serverKeyShare receivedShare = Payload.serverKeyShare ownShare :=
    Except.ok.inj (clientPayload.symm.trans serverPayload')
  have receivedShareEq : receivedShare = ownShare := by
    cases receivedPayloadEq
    rfl
  have clientComputed' : Crypto.sharedSecret receivedShare.group clientSecret
      receivedShare.keyExchange = .ok clientShared := mapError_ok_iff.mp clientComputed
  have serverComputed' : Crypto.sharedSecret selectedGroup serverSecret
      selectedShare.keyExchange = .ok serverShared := serverComputed
  have clientEphemeral' := clientEphemeral
  rw [receivedShareEq, ownGroup] at clientEphemeral'
  have sharedEq : clientShared = serverShared := by
    rw [receivedShareEq, ownGroup] at clientComputed'
    exact sharedSecret_agree_of_localShares clientEphemeral' serverEphemeral selectedLocal ownLocal
      clientComputed' serverComputed'
  exact ⟨selectedGroup, selectedShare, ownShare, clientShared, serverShared,
    selectedGroupEq, ownGroup, sharedEq, selectedLocal, ownLocal⟩

end EthLib.Networking.Proofs.Quic.Tls.Agreement
