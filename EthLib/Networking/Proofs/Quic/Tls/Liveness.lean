module

public import EthLib.Networking.Proofs.Quic.Tls.Handshake
import EthLib.Networking.Proofs.Quic.Tls.Extensions

/-!
# Proofs: honest QUIC TLS handshake liveness

Two honest libp2p QUIC TLS endpoints accept each other's flights and complete the handshake.

After zero or one retry round, the dialer accepts the listener's six-message flight.

If the dialer's final step succeeds, the listener accepts its three-message reply and completes.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Quic.Tls.Liveness

open EthLib.Base EthLib.Networking.Quic.Tls EthLib.Networking.Quic.Tls.Handshake

/-- A mapped error leaves a success unchanged. -/
private theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {v : α}
    (mapped : x.mapError f = .ok v) : x = .ok v := by
  cases x with
  | ok a => simpa [Except.mapError] using mapped
  | error e => simp [Except.mapError] at mapped

/-- A success stays the same under a mapped error. -/
private theorem mapError_of_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {v : α}
    (done : x = .ok v) : x.mapError f = .ok v := by
  subst done
  simp [Except.mapError]

/-- A lifted wire result succeeds only when the wire result does, with the same value. -/
private theorem lift_ok {α : Type} {x : Except Wire.Error α} {v : α}
    (lifted : liftWireError x = .ok v) : x = .ok v := by
  delta liftWireError at lifted
  exact mapError_ok lifted

/-- A successful wire result stays the same when lifted. -/
private theorem lift_of_ok {α : Type} {x : Except Wire.Error α} {v : α}
    (done : x = .ok v) : liftWireError x = .ok v := by
  delta liftWireError
  exact mapError_of_ok done

/-- An encoded payload is an extension of the type of its form that decodes to the payload. -/
private theorem encodedPayload_spec {value : Payload} {extension : Extension}
    (made : encodedPayload value = .ok extension) :
    (∃ data, extension = { kind := value.form.type, data := data }) ∧
      decodePayload value.form extension = .ok value := by
  delta encodedPayload at made
  have written : encodePayload value = .ok extension := lift_ok made
  refine ⟨?_, decodePayload_encodePayload written⟩
  delta encodePayload at written
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at written
  obtain ⟨_, _, _, _, rfl⟩ := written
  exact ⟨_, rfl⟩

/-- Two honest key shares of one group yield the same shared secret on both sides. -/
private theorem keys_agree {group : Wire.CodePoint} {a b shared : Vector UInt8 32}
    {shareA shareB : ByteArray}
    (madeA : Crypto.keyShare group a = .ok shareA) (madeB : Crypto.keyShare group b = .ok shareB)
    (other : Crypto.sharedSecret group b shareA = .ok shared) :
    Crypto.sharedSecret group a shareB = .ok shared := by
  by_cases x : group.val = 0x001d
  · have same : group = 0x001d := Fin.ext x
    subst same
    simp only [Crypto.keyShare, show ((0x001d : Wire.CodePoint).val = 0x001d) from rfl,
      ↓reduceIte, pure, Except.pure, Except.ok.injEq] at madeA madeB
    subst madeA madeB
    have got := (Crypto.sharedSecret_x25519_eq_ok_iff b
      (EthLib.Cryptography.X25519.publicKey a) shared).mp other
    exact (Crypto.sharedSecret_x25519_eq_ok_iff a
      (EthLib.Cryptography.X25519.publicKey b) shared).mpr
        ⟨(EthLib.Cryptography.X25519.x25519_agree a b).trans got.1, got.2⟩
  · by_cases p : group.val = 0x0017
    · have same : group = 0x0017 := Fin.ext p
      subst same
      obtain ⟨_, _, _, _, _, _, _, left, right⟩ := Crypto.sharedSecret_p256_agree madeA madeB
      rw [right] at other
      rw [left]
      exact other
    · simp only [Crypto.keyShare, x, p, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq] at madeA

/-- Each result of a successful `mapM` comes from one input. -/
private theorem mem_of_mapM {α β ε : Type} {f : α → Except ε β} :
    -- Step premises and postcondition.
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM f = .ok outputs →
      ∀ y ∈ outputs, ∃ x ∈ inputs, f x = .ok y
  | [], outputs, made, y, member => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at made
    subst made
    cases member
  | head :: rest, outputs, made, y, member => by
    simp only [List.mapM_cons, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
    obtain ⟨first, one, others, more, rfl⟩ := made
    rcases List.mem_cons.mp member with rfl | inside
    · exact ⟨head, List.mem_cons_self, one⟩
    · obtain ⟨x, inRest, fx⟩ := mem_of_mapM more y inside
      exact ⟨x, List.mem_cons_of_mem _ inRest, fx⟩

/-- A share of the dialer's own ClientHello is the public value of its secret for that group. -/
private theorem hello_share {config : Config} {hello : ClientHello} {keyShares : List KeyShareEntry}
    {group : Wire.CodePoint} {share : KeyShareEntry}
    (made : makeClientHello config = .ok hello)
    (read : shares hello.extensions = .ok keyShares)
    (found : keyShares.find? (fun share => share.group == group) = some share) :
    ∃ secret, ephemeral config group = .ok secret ∧
      Crypto.keyShare group secret = .ok share.keyExchange := by
  delta makeClientHello at made
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨own, ownMade, extensions, written, rfl⟩ := made
  dsimp only at read
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at written
  obtain ⟨e1, m1, _, ⟨e2, m2, _, ⟨e3, m3, _, ⟨e4, m4, _, ⟨e5, m5, _, ⟨e6, m6, _, rfl, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := written
  obtain ⟨⟨d1, rfl⟩, -⟩ := encodedPayload_spec m1
  obtain ⟨⟨d2, rfl⟩, -⟩ := encodedPayload_spec m2
  obtain ⟨⟨d3, rfl⟩, -⟩ := encodedPayload_spec m3
  obtain ⟨⟨d4, same⟩, decoded⟩ := encodedPayload_spec m4
  subst same
  have payloadRead : payload .clientKeyShare
      [⟨(Payload.supportedVersions [0x0304]).form.type, d1⟩,
        ⟨(Payload.supportedGroups config.policy.groups).form.type, d2⟩,
        ⟨(Payload.signatureAlgorithms config.policy.signatureSchemes).form.type, d3⟩,
        ⟨(Payload.clientKeyShare own).form.type, d4⟩, e5, e6] =
      .ok (.clientKeyShare own) := by
    delta payload
    exact bind_ok_iff.mpr ⟨_, rfl, lift_of_ok decoded⟩
  delta shares at read
  replace read := bind_ok_iff.mp read
  obtain ⟨value, valueRead, read⟩ := read
  rw [payloadRead] at valueRead
  cases valueRead
  dsimp only at read
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst read
  have member := List.mem_of_find?_eq_some found
  have chosen := List.find?_some found
  obtain ⟨g, -, shareMade⟩ := mem_of_mapM ownMade share member
  delta localShare at shareMade
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at shareMade
  obtain ⟨secret, secretRead, bytes, bytesMade, rfl⟩ := shareMade
  have same : g = group := by simpa using chosen
  subst same
  exact ⟨secret, secretRead, mapError_ok bytesMade⟩

private theorem saved_ok {α : Type} {x : Option α} {v : α} (h : saved x = .ok v) :
    x = some v := by
  cases x with
  | none => cases h
  | some w => cases h; rfl

/-- A written message is read back as itself by the exact reader of the steps. -/
private theorem read_of_encode {message : Message} {data : ByteArray}
    (written : encode 32 message = .ok data) :
    Wire.exact (decodeList 32) data.data.toList = .ok message := by
  cases original : encodeList 32 message with
  | error error => simp [encode, original, Except.map] at written
  | ok bytes =>
    have same : bytes.toByteArray = data := by
      simpa [encode, original, Except.map] using written
    subst same
    have parsed := decodeList_encodeList original []
    rw [List.append_nil] at parsed
    have back : bytes.toByteArray.data.toList = bytes := by simp
    rw [back]
    exact (Wire.exact_eq_ok_iff _ _ _).mpr parsed

/-- The message that a step reads is the one that the exact reader gives. -/
private theorem readMessage_exact {level : Level} {input : FlightMessage} {message : Message}
    (read : readMessage level input = .ok message) :
    Wire.exact (decodeList 32) input.data.data.toList = .ok message := by
  simp only [readMessage, bind_ok_iff] at read
  obtain ⟨_, _, lifted⟩ := read
  exact lift_ok lifted

private theorem emit_spec {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    ∃ t, encode 32 message = .ok output.data ∧ state.transcript.append output.data = .ok t ∧
      after = { state with transcript := t } := by
  simp only [emit, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
  obtain ⟨data, enc, t, app, rfl, rfl⟩ := emitted
  exact ⟨t, lift_ok enc, lift_ok app, rfl⟩

private theorem recv_spec {state after : State} {input : FlightMessage}
    (appended : appendReceived state input = .ok after) :
    ∃ t, state.transcript.append input.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at appended
  obtain ⟨t, app, rfl⟩ := appended
  exact ⟨t, lift_ok app, rfl⟩

private theorem negotiate_spec {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (done : negotiate state suite group shared = .ok after) :
    ∃ secrets, after = { state with negotiated := some (
      { suite := suite, group := group, sharedSecret := shared,
        helloTranscript := state.transcript.bytes, serverTranscript := .empty,
        secrets := secrets } : Negotiated) } := by
  delta negotiate at done
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨s, _, rfl⟩ := done
  exact ⟨s, rfl⟩

private theorem boundary_spec {state after : State} (done : serverBoundary state = .ok after) :
    ∃ n secrets, state.negotiated = some n ∧ after = { state with negotiated := some (
      { n with
        serverTranscript := state.transcript.bytes
        secrets := secrets } : Negotiated) } := by
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨n, sv, s, _, rfl⟩ := done
  exact ⟨n, s, saved_ok sv, rfl⟩

private theorem complete_spec {config : Config} {expected : Option ByteArray} {state : State}
    -- Step premises and postcondition.
    {output : List FlightMessage} {step : Step}
    -- Hypothesis for this handshake step.
    (done : complete config expected state output = .ok step) :
    -- Postcondition of this handshake step.
    ∃ n secrets peerId, state.negotiated = some n ∧
      -- Postcondition of this handshake step.
      (keySchedule (bytesOfVector n.sharedSecret) n.helloTranscript n.serverTranscript).mapError
        (fun _ => Error.configuration) = .ok secrets ∧
      -- Postcondition of this handshake step.
      step = { state := { state with phase := .complete,
                                     negotiated := some { n with secrets := secrets } }
               output := output
               completion := some { peerId := peerId, peerChain := state.peerChain,
                                    negotiated := { n with secrets := secrets } } } := by
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨n, sv, s, ks, peer, _, rfl⟩ := done
  exact ⟨n, s, peer.peerId, saved_ok sv, ks, rfl⟩

private theorem sendCV_spec {config : Config} {server : Bool}
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    (done : sendCertificateVerify config server offered state = .ok (after, output)) :
    ∃ t, state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [sendCertificateVerify, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  obtain ⟨t, _, app, rfl⟩ := emit_spec emitted
  exact ⟨t, app, rfl⟩

private theorem sendFinished_spec {server : Bool} {state after : State} {output : FlightMessage}
    (done : sendFinished server state = .ok (after, output)) :
    ∃ t, state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [sendFinished, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  obtain ⟨t, _, app, rfl⟩ := emit_spec emitted
  exact ⟨t, app, rfl⟩

/-! ## The first steps -/

private theorem required_ok {α : Type} {error : Error} {x : Option α} {v : α}
    (h : required error x = .ok v) : x = some v := by
  cases x with
  | none => cases h
  | some w => cases h; rfl

/-- The whole flight of the listener: what it computes and sends. -/
private theorem flight_spec {config : Config} {state : State} {hello : ClientHello}
    -- Step premises and postcondition.
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- Hypothesis for this handshake step.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- Postcondition of this handshake step.
    ∃ secret shared own extensions m1 m2 m3 m4 m5 m6 t2 t3 t4 t5 t6 n,
      ephemeral config group = .ok secret ∧
      -- Postcondition of this handshake step.
      Crypto.sharedSecret group secret share.keyExchange = .ok shared ∧
      -- Postcondition of this handshake step.
      Crypto.keyShare group secret = .ok own ∧
      -- Postcondition of this handshake step.
      [Payload.selectedVersion 0x0304,
        .serverKeyShare { group := group, keyExchange := own }].mapM encodedPayload =
          .ok extensions ∧
      -- Postcondition of this handshake step.
      encode 32 (.serverHello { random := config.random
                                legacySessionIdEcho := hello.legacySessionId
                                cipherSuite := suite
                                extensions := extensions }) = .ok m1.data ∧
      -- Postcondition of this handshake step.
      step.output = [m1, m2, m3, m4, m5, m6] ∧
      -- Postcondition of this handshake step.
      state.transcript.append m1.data = .ok t2 ∧
      -- Postcondition of this handshake step.
      t2.append m2.data = .ok t3 ∧ t3.append m3.data = .ok t4 ∧ t4.append m4.data = .ok t5 ∧
      -- Postcondition of this handshake step.
      t5.append m5.data = .ok t6 ∧ t6.append m6.data = .ok step.state.transcript ∧
      -- Postcondition of this handshake step.
      step.state.phase = .clientCertificate ∧
      -- Postcondition of this handshake step.
      step.state.negotiated = some n ∧ n.suite = suite ∧ n.group = group ∧
      -- Postcondition of this handshake step.
      n.sharedSecret = shared ∧ n.helloTranscript = t2.bytes ∧
      -- Postcondition of this handshake step.
      n.serverTranscript = step.state.transcript.bytes := by
  rw [serverFlight] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨secret, hsecret, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨shared, hshared, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨ownShare, hown, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨extensions, hext, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st5, sh⟩, e5, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨st6, neg, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st8, ee⟩, e8, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st10, cr⟩, e10, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st11, cert⟩, e11, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st13, cv⟩, e13, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st14, sf⟩, e14, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨st15, bd, accepted⟩ := accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  obtain ⟨t2, enc2, app2, rfl⟩ := emit_spec e5
  obtain ⟨s6, rfl⟩ := negotiate_spec neg
  obtain ⟨t3, _, app3, rfl⟩ := emit_spec e8
  obtain ⟨t4, _, app4, rfl⟩ := emit_spec e10
  obtain ⟨t5, _, app5, rfl⟩ := emit_spec e11
  obtain ⟨t6, app6, rfl⟩ := sendCV_spec e13
  obtain ⟨t7, app7, rfl⟩ := sendFinished_spec e14
  obtain ⟨n, s15, hn, rfl⟩ := boundary_spec bd
  cases hn
  delta localShare at hown
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hown
  obtain ⟨secret', hsecret', bytes, hbytes, rfl⟩ := hown
  have same : secret' = secret := Except.ok.inj (hsecret'.symm.trans hsecret)
  subst same
  exact ⟨secret', shared, bytes, extensions, sh, ee, cr, cert, cv, sf, t2, t3, t4, t5, t6, _,
    hsecret, mapError_ok hshared, mapError_ok hbytes, hext, enc2, rfl, app2, app3, app4, app5,
    app6, app7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The retry -/

/-- The extensions of the listener's retry name its group and carry no cookie. -/
private theorem retry_read {g : Wire.CodePoint} {extensions : List Extension}
    (made : [Payload.selectedVersion 0x0304, .retryKeyShare g].mapM encodedPayload =
      .ok extensions) :
    retryGroup extensions = .ok (some g) ∧ retryCookie extensions = .ok none := by
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at made
  obtain ⟨first, one, _, ⟨second, two, _, rfl, rfl⟩, rfl⟩ := made
  obtain ⟨⟨d1, rfl⟩, -⟩ := encodedPayload_spec one
  obtain ⟨⟨d2, same⟩, decoded⟩ := encodedPayload_spec two
  subst same
  constructor
  · delta retryGroup
    have found : extension 51 [⟨(Payload.selectedVersion 0x0304).form.type, d1⟩,
        ⟨(Payload.retryKeyShare g).form.type, d2⟩] =
        some ⟨(Payload.retryKeyShare g).form.type, d2⟩ := rfl
    rw [found]
    dsimp only
    exact bind_ok_iff.mpr ⟨_, lift_of_ok decoded, rfl⟩
  · delta retryCookie
    have found : extension 44 [⟨(Payload.selectedVersion 0x0304).form.type, d1⟩,
        ⟨(Payload.retryKeyShare g).form.type, d2⟩] = none := rfl
    rw [found]
    rfl

/-- After a retry that names a group, every share the listener can find is the dialer's own. -/
private theorem retry_share {config : Config} {g : Wire.CodePoint} {own : KeyShareEntry}
    -- Step premises and postcondition.
    {replacement : Extension} {extensions : List Extension}
    -- Hypothesis for this handshake step.
    (made : localShare config g = .ok own)
    -- Hypothesis for this handshake step.
    (written : encodedPayload (.clientKeyShare [own]) = .ok replacement)
    -- Hypothesis for this handshake step.
    (only : ∀ e ∈ extensions, e.kind = 51 → e = replacement)
    {ks : List KeyShareEntry} {group : Wire.CodePoint} {sh : KeyShareEntry}
    -- Hypothesis for this handshake step.
    (read : shares extensions = .ok ks)
    -- Hypothesis for this handshake step.
    (found : ks.find? (fun share => share.group == group) = some sh) :
    -- Postcondition of this handshake step.
    ∃ secret, ephemeral config group = .ok secret ∧
      -- Postcondition of this handshake step.
      Crypto.keyShare group secret = .ok sh.keyExchange := by
  delta shares at read
  replace read := bind_ok_iff.mp read
  obtain ⟨value, valueRead, read⟩ := read
  delta payload at valueRead
  replace valueRead := bind_ok_iff.mp valueRead
  obtain ⟨ext, hreq, hdec⟩ := valueRead
  have isSome : List.find? (fun e => e.kind == PayloadForm.clientKeyShare.type) extensions =
      some ext := required_ok hreq
  have member := List.mem_of_find?_eq_some isSome
  have kind := List.find?_some isSome
  have kind51 : ext.kind = 51 := eq_of_beq kind
  have same := only ext member kind51
  subst same
  have decoded := (encodedPayload_spec written).2
  have both := (lift_ok hdec).symm.trans decoded
  cases both
  dsimp only at read
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst read
  have inside := List.mem_of_find?_eq_some found
  have chosen := List.find?_some found
  have same : sh = own := by simpa using inside
  subst same
  delta localShare at made
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨secret, secretRead, bytes, bytesMade, rfl⟩ := made
  have same : g = group := by simpa using chosen
  subst same
  exact ⟨secret, secretRead, mapError_ok bytesMade⟩

/-! ## The start of the two endpoints, with what the later steps read from it -/

/-- A selected value is one that the peer offered. -/
private theorem select_mem {preferences offered : List Wire.CodePoint} {value : Wire.CodePoint}
    (selected : select preferences offered = .ok value) : value ∈ offered := by
  delta select at selected
  have found := List.find?_some (required_ok selected)
  simpa using found

/-- The dialer's own ClientHello: its suites, its groups read back, and its extension types. -/
private theorem hello_facts {config : Config} {hello : ClientHello}
    (made : makeClientHello config = .ok hello) :
    hello.cipherSuites = config.policy.cipherSuites ∧
      groups hello.extensions = .ok config.policy.groups ∧
      (∀ k : Wire.CodePoint, (k = 43 ∨ k = 51 ∨ k = 16 ∨ k = 57) →
        hello.extensions.any (fun request => request.kind == k) = true) := by
  delta makeClientHello at made
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨own, ownMade, extensions, written, rfl⟩ := made
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at written
  obtain ⟨e1, m1, _, ⟨e2, m2, _, ⟨e3, m3, _, ⟨e4, m4, _, ⟨e5, m5, _, ⟨e6, m6, _, rfl, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := written
  obtain ⟨⟨d1, rfl⟩, -⟩ := encodedPayload_spec m1
  obtain ⟨⟨d2, same⟩, decoded⟩ := encodedPayload_spec m2
  subst same
  obtain ⟨⟨d3, rfl⟩, -⟩ := encodedPayload_spec m3
  obtain ⟨⟨d4, rfl⟩, -⟩ := encodedPayload_spec m4
  obtain ⟨⟨d5, rfl⟩, -⟩ := encodedPayload_spec m5
  obtain ⟨⟨d6, rfl⟩, -⟩ := encodedPayload_spec m6
  refine ⟨rfl, ?_, ?_⟩
  · have payloadRead : payload .supportedGroups
        [⟨(Payload.supportedVersions [0x0304]).form.type, d1⟩,
          ⟨(Payload.supportedGroups config.policy.groups).form.type, d2⟩,
          ⟨(Payload.signatureAlgorithms config.policy.signatureSchemes).form.type, d3⟩,
          ⟨(Payload.clientKeyShare own).form.type, d4⟩,
          ⟨(Payload.alpn [libp2pAlpn]).form.type, d5⟩,
          ⟨(Payload.quicTransportParameters config.transportParameters).form.type, d6⟩] =
        .ok (.supportedGroups config.policy.groups) := by
      delta payload
      exact bind_ok_iff.mpr ⟨_, rfl, lift_of_ok decoded⟩
    dsimp only
    delta groups
    exact bind_ok_iff.mpr ⟨_, payloadRead, rfl⟩
  · intro k hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl

/-- The dialer's start, with the state it keeps. -/
private theorem start_spec2 {config : Config} {a : Step} {ch : FlightMessage}
    (started : clientStart config = .ok a) (out : a.output = [ch]) :
    ∃ hello, makeClientHello config = .ok hello ∧
      encode 32 (.clientHello hello) = .ok ch.data ∧
      ({} : Transcript).append ch.data = .ok a.state.transcript ∧
      a.state.phase = .serverHello ∧ a.state.hello = some hello ∧ a.state.retry = none ∧
      validateConfig config = .ok () := by
  simp only [clientStart, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at started
  obtain ⟨_, valid, hello, made, ⟨after, message⟩, emitted, rfl⟩ := started
  obtain ⟨t, enc, app, rfl⟩ := emit_spec emitted
  simp only [List.cons.injEq, and_true] at out
  subst out
  exact ⟨hello, made, enc, app, rfl, rfl, rfl, valid⟩

/-- The listener's start, with its checked configuration. -/
private theorem serverStart_spec2 {config : Config} {t : State}
    (started : serverStart config = .ok t) :
    t = initialState .clientHello ∧ config.random ≠ retryRandom ∧
      validateConfig config = .ok () := by
  simp only [serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
    at started
  obtain ⟨_, valid, _, fresh, rfl⟩ := started
  exact ⟨rfl, fresh, valid⟩

/-- A ClientHello at the listener, with the choices it makes before it answers. -/
private theorem s_hello2 {config : Config} {state : State} {input : FlightMessage} {step : Step}
    -- Step premises and postcondition.
    {hello : ClientHello} (phase : state.phase = .clientHello)
    -- Hypothesis for this handshake step.
    (read : Wire.exact (decodeList 32) input.data.data.toList = .ok (.clientHello hello))
    -- Hypothesis for this handshake step.
    (accepted : serverStep config state input = .ok step) :
    -- Postcondition of this handshake step.
    ∃ suite group keyShares offeredGroups t1, shares hello.extensions = .ok keyShares ∧
      -- Postcondition of this handshake step.
      groups hello.extensions = .ok offeredGroups ∧
      -- Postcondition of this handshake step.
      select config.policy.cipherSuites hello.cipherSuites = .ok suite ∧
      -- Postcondition of this handshake step.
      supportedSuite suite = true ∧
      -- Postcondition of this handshake step.
      select config.policy.groups offeredGroups = .ok group ∧
      -- Postcondition of this handshake step.
      (∀ rt, state.retry = some rt → suite = rt.suite ∧ rt.group = some group) ∧
      -- Postcondition of this handshake step.
      state.transcript.append input.data = .ok t1 ∧
      -- Postcondition of this handshake step.
      ((∃ share, keyShares.find? (fun share => share.group == group) = some share ∧
          serverFlight config { state with transcript := t1, hello := some hello } hello suite
            group share = .ok step) ∨
       (∃ extensions hrr,
          [Payload.selectedVersion 0x0304, .retryKeyShare group].mapM encodedPayload =
            .ok extensions ∧
          encode 32 (.serverHello { random := retryRandom
                                    legacySessionIdEcho := hello.legacySessionId
                                    cipherSuite := suite
                                    extensions := extensions }) = .ok hrr.data ∧
          t1.append hrr.data = .ok step.state.transcript ∧ step.output = [hrr] ∧
          step.state.phase = .clientHello ∧
          step.state.retry = some { suite := suite, group := some group, cookie := none })) := by
  obtain ⟨phase', transcript, saved', retry, negotiated, peerChain, request⟩ := state
  dsimp only at phase
  subst phase
  rw [serverStep] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, hread, accepted⟩ := accepted
  have same := (readMessage_exact hread).symm.trans read
  cases same
  dsimp only at accepted
  rw [serverClientHello] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨offeredGroups, hgroups, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨keyShares, hshares, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨suite, hsuite, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, hsupported, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨group, hgroup, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  have supported := ensure_ok_iff.mp hsupported
  cases retry with
  | none =>
    dsimp only at accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := accepted
    obtain ⟨t1, app1, rfl⟩ := recv_spec appended
    have noRetry : ∀ rt : Retry, (none : Option Retry) = some rt →
        suite = rt.suite ∧ rt.group = some group := fun rt h => by cases h
    generalize hfound : List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      exact ⟨suite, group, keyShares, offeredGroups, t1, hshares, hgroups, hsuite, supported,
        hgroup, noRetry, app1, .inl ⟨share, hfound, accepted⟩⟩
    | none =>
      dsimp only at accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨extensions, hext, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨⟨after, message⟩, emitted, accepted⟩ := accepted
      dsimp only at accepted
      obtain ⟨t2, enc2, app2, rfl⟩ := emit_spec emitted
      simp only [pure, Except.pure, Except.ok.injEq] at accepted
      subst accepted
      exact ⟨suite, group, keyShares, offeredGroups, t1, hshares, hgroups, hsuite, supported,
        hgroup, noRetry, app1, .inr ⟨extensions, message, hext, enc2, app2, rfl, rfl, rfl⟩⟩
  | some retry =>
    dsimp only at accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, hsame, accepted⟩ := accepted
    have sameRetry := ensure_ok_iff.mp hsame
    have withRetry : ∀ rt : Retry, some retry = some rt →
        suite = rt.suite ∧ rt.group = some group := fun rt h => by
      cases h
      exact sameRetry
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := accepted
    obtain ⟨t1, app1, rfl⟩ := recv_spec appended
    generalize hfound : List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      exact ⟨suite, group, keyShares, offeredGroups, t1, hshares, hgroups, hsuite, supported,
        hgroup, withRetry, app1, .inl ⟨share, hfound, accepted⟩⟩
    | none =>
      dsimp only at accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, first, accepted⟩ := accepted
      have empty := ensure_ok_iff.mp first
      simp at empty

/-- The listener's retry at the dialer, with the second ClientHello and what it keeps. -/
private theorem c_retry2 {config : Config} {expected : ByteArray} {state : State}
    -- Step premises and postcondition.
    {input : FlightMessage} {step : Step} {server : ServerHello} {g : Wire.CodePoint}
    -- Hypothesis for this handshake step.
    (phase : state.phase = .serverHello)
    -- Hypothesis for this handshake step.
    (read : Wire.exact (decodeList 32) input.data.data.toList = .ok (.serverHello server))
    -- Hypothesis for this handshake step.
    (isRetry : server.random = retryRandom)
    -- Hypothesis for this handshake step.
    (hext : [Payload.selectedVersion 0x0304, .retryKeyShare g].mapM encodedPayload =
      .ok server.extensions)
    -- Hypothesis for this handshake step.
    (accepted : clientStep config expected state input = .ok step) :
    -- Postcondition of this handshake step.
    ∃ hello2 ch2 t1,
      state.transcript.append input.data = .ok t1 ∧
      -- Postcondition of this handshake step.
      t1.append ch2.data = .ok step.state.transcript ∧
      -- Postcondition of this handshake step.
      step.output = [ch2] ∧ encode 32 (.clientHello hello2) = .ok ch2.data ∧
      -- Postcondition of this handshake step.
      step.state.phase = .serverHello ∧
      -- Postcondition of this handshake step.
      (∀ ks group sh, shares hello2.extensions = .ok ks →
        ks.find? (fun share => share.group == group) = some sh →
        ∃ secret, ephemeral config group = .ok secret ∧
          Crypto.keyShare group secret = .ok sh.keyExchange) ∧
      -- Postcondition of this handshake step.
      step.state.hello = some hello2 ∧
      -- Postcondition of this handshake step.
      step.state.retry = some { suite := server.cipherSuite, group := some g, cookie := none } ∧
      -- Postcondition of this handshake step.
      ∃ h0, state.hello = some h0 ∧ hello2.cipherSuites = h0.cipherSuites ∧
        -- Postcondition of this handshake step.
        (∃ og, groups h0.extensions = .ok og ∧ g ∈ og) ∧
        -- Postcondition of this handshake step.
        ∀ k : Wire.CodePoint, k ≠ 42 → k ≠ 44 →
          h0.extensions.any (fun request => request.kind == k) = true →
          hello2.extensions.any (fun request => request.kind == k) = true := by
  obtain ⟨phase', transcript, saved', retry, negotiated, peerChain, request⟩ := state
  dsimp only at phase
  subst phase
  rw [clientStep] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, hread, accepted⟩ := accepted
  have same := (readMessage_exact hread).symm.trans read
  cases same
  dsimp only at accepted
  rw [clientServerHello] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨hello, hsaved, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  rw [ite_eq_left isRetry] at accepted
  rw [clientRetry] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨group, hgroup, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨cookie, hcookie, accepted⟩ := accepted
  have sameGroup : group = some g := Except.ok.inj (hgroup.symm.trans (retry_read hext).1)
  have sameCookie : cookie = none := Except.ok.inj (hcookie.symm.trans (retry_read hext).2)
  subst sameGroup
  subst sameCookie
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  dsimp only at accepted
  simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨og, hog, _, _, _, ⟨hmem, _⟩, own, hown, replacement, hrep, extensions, rfl, st, appended,
    ⟨after, message⟩, emitted, rfl⟩ := accepted
  obtain ⟨t1, app1, rfl⟩ := recv_spec appended
  obtain ⟨t2, enc2, app2, rfl⟩ := emit_spec emitted
  refine ⟨_, message, t1, app1, app2, rfl, enc2, rfl, ?_, rfl, rfl, hello, saved_ok hsaved, rfl,
    ⟨og, hog, hmem⟩, ?_⟩
  · intro ks group sh readShares found
    refine retry_share hown hrep ?_ readShares found
    intro e member kind
    simp only [Option.toList_none, List.append_nil, List.mem_filter, List.mem_map] at member
    obtain ⟨⟨e0, -, rfl⟩, -⟩ := member
    by_cases k : e0.kind = 51
    · simp only [k, ite_true]
    · simp only [k, ite_false] at kind
  · intro k k42 k44 offered
    rw [List.any_eq_true] at offered ⊢
    obtain ⟨e, inside, hkind⟩ := offered
    have kindEq : e.kind = k := eq_of_beq hkind
    obtain ⟨⟨d, written⟩, -⟩ := encodedPayload_spec hrep
    refine ⟨if e.kind = 51 then replacement else e, ?_, ?_⟩
    · simp only [Option.toList_none, List.append_nil, List.mem_filter, List.mem_map]
      refine ⟨⟨e, inside, rfl⟩, ?_⟩
      by_cases k51 : e.kind = 51
      · simp only [k51, ite_true]
        subst written
        rfl
      · simp only [k51, ite_false]
        rw [kindEq]
        simp [k42, k44]
    · by_cases k51 : e.kind = 51
      · simp only [k51, ite_true]
        subst written
        rw [← kindEq, k51]
        rfl
      · simp only [k51, ite_false]
        exact hkind

/-- From the two starts to the ClientHello that the listener answers with its whole flight. -/
private theorem setup {dialer listener : Config} {expected : ByteArray} {t : State}
    -- Step premises and postcondition.
    {a a' b : Step} {ch : FlightMessage}
    -- Hypothesis for this handshake step.
    (startC : clientStart dialer = .ok a) (outC : a.output = [ch])
    -- Hypothesis for this handshake step.
    (startS : serverStart listener = .ok t)
    -- Hypothesis for this handshake step.
    (start : (a' = a ∧ serverStep listener t ch = .ok b) ∨
       (∃ (r : Step) (hrr ch' : FlightMessage),
          serverStep listener t ch = .ok r ∧ r.output = [hrr] ∧
          clientStep dialer expected a.state hrr = .ok a' ∧ a'.output = [ch'] ∧
          serverStep listener r.state ch' = .ok b))
    -- Hypothesis for this handshake step.
    (outB : ∃ m1 m2 m3 m4 m5 m6, b.output = [m1, m2, m3, m4, m5, m6]) :
    -- Postcondition of this handshake step.
    ∃ (hello : ClientHello) (suite group : Wire.CodePoint) (share : KeyShareEntry) (S : State),
      serverFlight listener S hello suite group share = .ok b ∧
      -- Postcondition of this handshake step.
      S.transcript = a'.state.transcript ∧
      -- Postcondition of this handshake step.
      a'.state.phase = .serverHello ∧ a'.state.hello = some hello ∧
      -- Postcondition of this handshake step.
      (∀ rt, a'.state.retry = some rt → rt.suite = suite ∧ rt.group = some group) ∧
      -- Postcondition of this handshake step.
      hello.cipherSuites = dialer.policy.cipherSuites ∧ suite ∈ hello.cipherSuites ∧
      -- Postcondition of this handshake step.
      supportedSuite suite = true ∧
      -- Postcondition of this handshake step.
      (∀ k : Wire.CodePoint, (k = 43 ∨ k = 51 ∨ k = 16 ∨ k = 57) →
        hello.extensions.any (fun request => request.kind == k) = true) ∧
      -- Postcondition of this handshake step.
      group ∈ dialer.policy.groups ∧
      -- Postcondition of this handshake step.
      (∃ ks, shares hello.extensions = .ok ks ∧
        ks.find? (fun share => share.group == group) = some share) ∧
      -- Postcondition of this handshake step.
      (∃ secret, ephemeral dialer group = .ok secret ∧
        Crypto.keyShare group secret = .ok share.keyExchange) ∧
      -- Postcondition of this handshake step.
      listener.random ≠ retryRandom ∧
      -- Postcondition of this handshake step.
      validateConfig dialer = .ok () ∧ validateConfig listener = .ok () := by
  obtain ⟨m1, m2, m3, m4, m5, m6, outB⟩ := outB
  obtain ⟨hello, made, encCh, app0, phaseA, helloA, retryA, validD⟩ := start_spec2 startC outC
  obtain ⟨rfl, fresh, validL⟩ := serverStart_spec2 startS
  obtain ⟨suites, groupsOwn, kinds⟩ := hello_facts made
  rcases start with ⟨rfl, stepB⟩ | ⟨r, hrr, ch', stepR, outR, stepA, outA, stepB⟩
  · obtain ⟨suite, group, ks, og, t1, hshares, hgroups, hsuite, supported, hgroup, -, app1,
      alt⟩ := s_hello2 rfl (read_of_encode encCh) stepB
    rcases alt with ⟨share, hfound, flight⟩ | ⟨_, hrr, -, -, -, single, -, -⟩
    swap
    · rw [outB] at single
      simp at single
    have sync : t1 = a'.state.transcript := Except.ok.inj (app1.symm.trans app0)
    have sameGroups : og = dialer.policy.groups := Except.ok.inj (hgroups.symm.trans groupsOwn)
    refine ⟨hello, suite, group, share, _, flight, sync, phaseA, helloA, ?_, suites,
      select_mem hsuite, supported, kinds, ?_, ⟨ks, hshares, hfound⟩,
      hello_share made hshares hfound, fresh, validD, validL⟩
    · intro rt h
      rw [retryA] at h
      cases h
    · rw [← sameGroups]
      exact select_mem hgroup
  · obtain ⟨suite1, group1, ks1, og1, t1, -, -, -, -, -, -, app1, alt1⟩ :=
      s_hello2 rfl (read_of_encode encCh) stepR
    rcases alt1 with ⟨share1, -, flight1⟩ | ⟨ext, hrr', hext, encH, appH, outR', phaseR, retryR⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, six, _⟩ :=
        flight_spec flight1
      rw [outR] at six
      simp at six
    have sameH : hrr' = hrr := by
      have both := outR'.symm.trans outR
      simpa using both
    subst sameH
    obtain ⟨hello2, ch2, u1, appA1, appA2, outA', enc2, phaseA', honest, helloA', retryA', h0,
      helloA0, suites2, ⟨og, hog, gIn⟩, keep⟩ :=
      c_retry2 (server := { random := retryRandom
                            legacySessionIdEcho := hello.legacySessionId
                            cipherSuite := suite1
                            extensions := ext }) phaseA (read_of_encode encH) rfl hext stepA
    have sameHello : h0 = hello := Option.some.inj (helloA0.symm.trans helloA)
    subst sameHello
    have sameCh : ch2 = ch' := by
      have both := outA'.symm.trans outA
      simpa using both
    subst sameCh
    obtain ⟨suite, group, ks, og2, v1, hshares, -, hsuite, supported, -, retryFact, appB,
      alt⟩ := s_hello2 phaseR (read_of_encode enc2) stepB
    rcases alt with ⟨share, hfound, flight⟩ | ⟨_, hrr2, -, -, -, single, -, -⟩
    swap
    · rw [outB] at single
      simp at single
    obtain ⟨sameSuite, sameGroup⟩ := retryFact _ retryR
    dsimp only at sameSuite sameGroup
    have e1 : t1 = a.state.transcript := Except.ok.inj (app1.symm.trans app0)
    subst e1
    have e2 : r.state.transcript = u1 := Except.ok.inj (appH.symm.trans appA1)
    rw [e2] at appB
    have sync : v1 = a'.state.transcript := Except.ok.inj (appB.symm.trans appA2)
    have sameGroups : og = dialer.policy.groups := Except.ok.inj (hog.symm.trans groupsOwn)
    have g1 : group1 = group := Option.some.inj sameGroup
    refine ⟨hello2, suite, group, share, _, flight, sync, phaseA', helloA', ?_,
      suites2.trans suites, select_mem hsuite, supported, ?_, ?_, ⟨ks, hshares, hfound⟩,
      honest ks group share hshares hfound, fresh, validD, validL⟩
    · intro rt h
      rw [retryA'] at h
      cases h
      exact ⟨sameSuite.symm, sameGroup⟩
    · intro k hk
      refine keep k ?_ ?_ (kinds k hk)
      · rcases hk with rfl | rfl | rfl | rfl <;> decide
      · rcases hk with rfl | rfl | rfl | rfl <;> decide
    · rw [← sameGroups, ← g1]
      exact gIn

/-! ## What each sending function computes, in full -/

private theorem emit_full {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    ∃ t, encode 32 message = .ok output.data ∧ state.transcript.append output.data = .ok t ∧
      after = { state with transcript := t } ∧ output.level = level := by
  simp only [emit, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
  obtain ⟨data, enc, t, app, rfl, rfl⟩ := emitted
  exact ⟨t, lift_ok enc, lift_ok app, rfl, rfl⟩

private theorem negotiate_full {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (done : negotiate state suite group shared = .ok after) :
    ∃ secrets, keySchedule (bytesOfVector shared) state.transcript.bytes .empty = .ok secrets ∧
      after = { state with negotiated := some (
      { suite := suite, group := group, sharedSecret := shared,
        helloTranscript := state.transcript.bytes, serverTranscript := .empty,
        secrets := secrets } : Negotiated) } := by
  delta negotiate at done
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨s, ks, rfl⟩ := done
  exact ⟨s, mapError_ok ks, rfl⟩

private theorem boundary_full {state after : State}
    -- The server boundary succeeds.
    (done : serverBoundary state = .ok after) :
    -- The state holds negotiated parameters, the key schedule succeeds, and the state updates.
    ∃ n secrets,
      -- The negotiated state is present.
      state.negotiated = some n ∧
      -- The key schedule succeeds over the shared secret and transcripts.
      keySchedule (bytesOfVector n.sharedSecret) n.helloTranscript state.transcript.bytes =
        .ok secrets ∧
      -- The updated state stores the server transcript and secrets.
      after = { state with negotiated := some (
      { n with
        serverTranscript := state.transcript.bytes
        secrets := secrets } : Negotiated) } := by
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨n, sv, s, ks, rfl⟩ := done
  exact ⟨n, s, saved_ok sv, mapError_ok ks, rfl⟩

private theorem sendCV_full {config : Config} {server : Bool}
    -- Step premises and postcondition.
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    -- Hypothesis for this handshake step.
    (done : sendCertificateVerify config server offered state = .ok (after, output)) :
    -- Postcondition of this handshake step.
    ∃ algorithm signature t,
      select config.policy.signatureSchemes offered = .ok algorithm ∧
      -- Postcondition of this handshake step.
      Crypto.signCertificateVerify algorithm config.signingKey
        (certificateVerifyInput server state.transcript.hash) = .ok signature ∧
      -- Postcondition of this handshake step.
      encode 32 (.certificateVerify algorithm signature) = .ok output.data ∧
      -- Postcondition of this handshake step.
      state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } ∧
      -- Postcondition of this handshake step.
      output.level = .handshake := by
  simp only [sendCertificateVerify, bind_ok_iff] at done
  obtain ⟨algorithm, chosen, signature, signed, emitted⟩ := done
  obtain ⟨t, enc, app, rfl, level⟩ := emit_full emitted
  exact ⟨algorithm, signature, t, chosen, mapError_ok signed, enc, app, rfl, level⟩

private theorem sendFinished_full {server : Bool} {state after : State} {output : FlightMessage}
    -- Step premises and postcondition.
    (done : sendFinished server state = .ok (after, output)) :
    -- Postcondition of this handshake step.
    ∃ n value t, state.negotiated = some n ∧
      -- Postcondition of this handshake step.
      finishedVerifyData (if server then n.secrets.serverHandshake
        else n.secrets.clientHandshake) state.transcript.bytes = .ok value ∧
      -- Postcondition of this handshake step.
      encode 32 (.finished (bytesOfVector value)) = .ok output.data ∧
      -- Postcondition of this handshake step.
      state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } ∧
      -- Postcondition of this handshake step.
      output.level = .handshake := by
  simp only [sendFinished, bind_ok_iff] at done
  obtain ⟨n, sv, value, made, emitted⟩ := done
  obtain ⟨t, enc, app, rfl, level⟩ := emit_full emitted
  exact ⟨n, value, t, saved_ok sv, mapError_ok made, enc, app, rfl, level⟩

/-- The whole flight of the listener, with the content of each message. -/
private theorem flight_full {config : Config} {state : State} {hello : ClientHello}
    -- Step premises and postcondition.
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    -- Hypothesis for this handshake step.
    (accepted : serverFlight config state hello suite group share = .ok step) :
    -- Postcondition of this handshake step.
    ∃ (secret shared : Vector UInt8 32) (own : ByteArray) (x1 x2 x3 : List Extension)
      (m1 m2 m3 m4 m5 m6 : FlightMessage) (t2 t3 t4 t5 t6 t7 : Transcript)
      (ks1 ks2 : KeySchedule) (offered : List Wire.CodePoint) (algorithm : Wire.CodePoint)
      (signature : ByteArray) (value : Vector UInt8 32),
      ephemeral config group = .ok secret ∧
      -- Postcondition of this handshake step.
      Crypto.sharedSecret group secret share.keyExchange = .ok shared ∧
      -- Postcondition of this handshake step.
      Crypto.keyShare group secret = .ok own ∧
      -- Postcondition of this handshake step.
      [Payload.selectedVersion 0x0304,
        .serverKeyShare { group := group, keyExchange := own }].mapM encodedPayload = .ok x1 ∧
      -- Postcondition of this handshake step.
      encode 32 (.serverHello { random := config.random
                                legacySessionIdEcho := hello.legacySessionId
                                cipherSuite := suite
                                extensions := x1 }) = .ok m1.data ∧
      -- Postcondition of this handshake step.
      m1.level = .initial ∧ state.transcript.append m1.data = .ok t2 ∧
      -- Postcondition of this handshake step.
      keySchedule (bytesOfVector shared) t2.bytes .empty = .ok ks1 ∧
      -- Postcondition of this handshake step.
      [Payload.alpn [libp2pAlpn],
        .quicTransportParameters config.transportParameters].mapM encodedPayload = .ok x2 ∧
      -- Postcondition of this handshake step.
      encode 32 (.encryptedExtensions x2) = .ok m2.data ∧ m2.level = .handshake ∧
      -- Postcondition of this handshake step.
      t2.append m2.data = .ok t3 ∧
      -- Postcondition of this handshake step.
      [Payload.signatureAlgorithms config.policy.signatureSchemes].mapM encodedPayload =
        .ok x3 ∧
      -- Postcondition of this handshake step.
      encode 32 (.certificateRequest { context := .empty, extensions := x3 }) = .ok m3.data ∧
      -- Postcondition of this handshake step.
      m3.level = .handshake ∧ t3.append m3.data = .ok t4 ∧
      -- Postcondition of this handshake step.
      encode 32 (certificateMessage config) = .ok m4.data ∧ m4.level = .handshake ∧
      -- Postcondition of this handshake step.
      t4.append m4.data = .ok t5 ∧
      -- Postcondition of this handshake step.
      offeredSignatureSchemes hello.extensions = .ok offered ∧
      -- Postcondition of this handshake step.
      select config.policy.signatureSchemes offered = .ok algorithm ∧
      -- Postcondition of this handshake step.
      Crypto.signCertificateVerify algorithm config.signingKey
        (certificateVerifyInput true t5.hash) = .ok signature ∧
      -- Postcondition of this handshake step.
      encode 32 (.certificateVerify algorithm signature) = .ok m5.data ∧ m5.level = .handshake ∧
      -- Postcondition of this handshake step.
      t5.append m5.data = .ok t6 ∧
      -- Postcondition of this handshake step.
      finishedVerifyData ks1.serverHandshake t6.bytes = .ok value ∧
      -- Postcondition of this handshake step.
      encode 32 (.finished (bytesOfVector value)) = .ok m6.data ∧ m6.level = .handshake ∧
      -- Postcondition of this handshake step.
      t6.append m6.data = .ok t7 ∧
      -- Postcondition of this handshake step.
      keySchedule (bytesOfVector shared) t2.bytes t7.bytes = .ok ks2 ∧
      -- Postcondition of this handshake step.
      step.output = [m1, m2, m3, m4, m5, m6] ∧
      -- Postcondition of this handshake step.
      step.state.phase = .clientCertificate ∧ step.state.transcript = t7 ∧
      -- Postcondition of this handshake step.
      step.state.request = some ({ context := .empty, extensions := x3 } : CertificateRequest) ∧
      -- Postcondition of this handshake step.
      step.state.negotiated = some (Negotiated.mk suite group shared t2.bytes t7.bytes ks2) := by
  rw [serverFlight] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨secret, hsecret, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨shared, hshared, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨ownShare, hown, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨x1, hx1, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st5, sh⟩, e5, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨st6, neg, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨x2, hx2, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st8, ee⟩, e8, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨x3, hx3, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st10, cr⟩, e10, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st11, cert⟩, e11, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨offered, hoffered, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st13, cv⟩, e13, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨⟨st14, sf⟩, e14, accepted⟩ := accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨st15, bd, accepted⟩ := accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  obtain ⟨t2, enc2, app2, rfl, lv1⟩ := emit_full e5
  obtain ⟨ks1, hks1, rfl⟩ := negotiate_full neg
  obtain ⟨t3, enc3, app3, rfl, lv2⟩ := emit_full e8
  obtain ⟨t4, enc4, app4, rfl, lv3⟩ := emit_full e10
  obtain ⟨t5, enc5, app5, rfl, lv4⟩ := emit_full e11
  obtain ⟨algorithm, signature, t6, chosen, signed, enc6, app6, rfl, lv5⟩ := sendCV_full e13
  obtain ⟨n0, value, t7, hn0, made, enc7, app7, rfl, lv6⟩ := sendFinished_full e14
  obtain ⟨n, ks2, hn, hks2, rfl⟩ := boundary_full bd
  cases hn0
  cases hn
  delta localShare at hown
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hown
  obtain ⟨secret', hsecret', bytes, hbytes, rfl⟩ := hown
  have same : secret' = secret := Except.ok.inj (hsecret'.symm.trans hsecret)
  subst same
  exact ⟨secret', shared, bytes, x1, x2, x3, sh, ee, cr, cert, cv, sf, t2, t3, t4, t5, t6, t7,
    ks1, ks2, offered, algorithm, signature, value,
    hsecret, mapError_ok hshared, mapError_ok hbytes, hx1, enc2, lv1, app2, hks1, hx2, enc3, lv2,
    app3, hx3, enc4, lv3, app4, enc5, lv4, app5, hoffered, chosen, signed, enc6, lv5, app6, made,
    enc7, lv6, app7, hks2, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Forward helpers: each check passes -/

private theorem read_ok {level : Level} {input : FlightMessage} {message : Message}
    (lv : input.level = level) (size : input.data.size ≤ maxMessageSize)
    (written : encode 32 message = .ok input.data) :
    readMessage level input = .ok message := by
  subst lv
  rw [readMessage]
  refine bind_ok_iff.mpr ⟨(), ?_, lift_of_ok (read_of_encode written)⟩
  rw [checkInput]
  refine bind_ok_iff.mpr ⟨(), ?_, ensure_ok_iff.mpr size⟩
  rw [checkLevel]
  exact bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr (Nat.le_refl _), ensure_ok_iff.mpr rfl⟩

private theorem recv_ok {state : State} {input : FlightMessage} {t : Transcript}
    (app : state.transcript.append input.data = .ok t) :
    appendReceived state input = .ok { state with transcript := t } := by
  rw [appendReceived]
  exact bind_ok_iff.mpr ⟨t, lift_of_ok app, rfl⟩

private theorem negotiate_ok {state : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} {ks : KeySchedule}
    (made : keySchedule (bytesOfVector shared) state.transcript.bytes .empty = .ok ks) :
    negotiate state suite group shared = .ok (State.mk state.phase state.transcript state.hello
      state.retry (some (Negotiated.mk suite group shared state.transcript.bytes .empty ks))
      state.peerChain state.request) := by
  delta negotiate
  exact bind_ok_iff.mpr ⟨ks, mapError_of_ok made, rfl⟩

private theorem two_payloads {p q : Payload} {x : List Extension}
    (made : [p, q].mapM encodedPayload = .ok x) :
    ∃ d1 d2, x = [⟨p.form.type, d1⟩, ⟨q.form.type, d2⟩] ∧
      decodePayload p.form ⟨p.form.type, d1⟩ = .ok p ∧
      decodePayload q.form ⟨q.form.type, d2⟩ = .ok q := by
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at made
  obtain ⟨first, one, _, ⟨second, two, _, rfl, rfl⟩, rfl⟩ := made
  obtain ⟨⟨d1, rfl⟩, dec1⟩ := encodedPayload_spec one
  obtain ⟨⟨d2, rfl⟩, dec2⟩ := encodedPayload_spec two
  exact ⟨d1, d2, rfl, dec1, dec2⟩

private theorem one_payload {p : Payload} {x : List Extension}
    (made : [p].mapM encodedPayload = .ok x) :
    ∃ d1, x = [⟨p.form.type, d1⟩] ∧ decodePayload p.form ⟨p.form.type, d1⟩ = .ok p := by
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at made
  obtain ⟨first, one, _, rfl, rfl⟩ := made
  obtain ⟨⟨d1, rfl⟩, dec1⟩ := encodedPayload_spec one
  exact ⟨d1, rfl, dec1⟩

private theorem payload_ok {form : PayloadForm} {extensions : List Extension} {e : Extension}
    {p : Payload} (found : extension form.type extensions = some e)
    (decoded : decodePayload form e = .ok p) : payload form extensions = .ok p := by
  delta payload
  rw [found]
  exact bind_ok_iff.mpr ⟨e, rfl, lift_of_ok decoded⟩

private theorem forM_cons_ok {α ε : Type} {f : α → Except ε Unit} {a : α} {l : List α}
    (h1 : f a = .ok ()) (h2 : l.forM f = .ok ()) : (a :: l).forM f = .ok () := by
  show (f a >>= fun _ => l.forM f) = .ok ()
  exact bind_ok_iff.mpr ⟨(), h1, h2⟩

private theorem checkExt_ok {context : Context} {offered : Option (List Extension)} :
    -- Step premises and postcondition.
    ∀ {extensions : List Extension},
    (∀ e ∈ extensions, allowedExtension context e.kind = true ∧
       ∀ o, offered = some o → o.any (fun request => request.kind == e.kind) = true) →
    checkExtensions context offered extensions = .ok ()
  | [], _ => rfl
  | e :: rest, h => by
    have more := checkExt_ok (extensions := rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    delta checkExtensions
    refine forM_cons_ok ?_ more
    refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr (h e List.mem_cons_self).1, ?_⟩
    cases offered with
    | none => rfl
    | some o => exact ensure_ok_iff.mpr (.inr ((h e List.mem_cons_self).2 o rfl))

/-- The dialer accepts the listener's ServerHello. -/
private theorem cSH_ok {dialer listener : Config} {expected : ByteArray}
    -- Step premises and postcondition.
    {transcript : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {peerChain : List ByteArray} {request : Option CertificateRequest}
    {hello : ClientHello} {suite group : Wire.CodePoint} {share : KeyShareEntry}
    {m1 : FlightMessage} {x1 : List Extension} {own : ByteArray}
    {secretL shared : Vector UInt8 32} {t2 : Transcript} {ks1 : KeySchedule}
    -- Hypothesis for this handshake step.
    (retryA : ∀ rt, retry = some rt → rt.suite = suite ∧ rt.group = some group)
    -- Hypothesis for this handshake step.
    (suites : hello.cipherSuites = dialer.policy.cipherSuites)
    -- Hypothesis for this handshake step.
    (suiteIn : suite ∈ hello.cipherSuites) (suiteOk : supportedSuite suite = true)
    -- Hypothesis for this handshake step.
    (kinds : ∀ k : Wire.CodePoint, (k = 43 ∨ k = 51 ∨ k = 16 ∨ k = 57) →
        hello.extensions.any (fun request => request.kind == k) = true)
    -- Hypothesis for this handshake step.
    (groupIn : group ∈ dialer.policy.groups)
    -- Hypothesis for this handshake step.
    (found : ∃ ks, shares hello.extensions = .ok ks ∧
        ks.find? (fun share => share.group == group) = some share)
    -- Hypothesis for this handshake step.
    (mine : ∃ secret, ephemeral dialer group = .ok secret ∧
        Crypto.keyShare group secret = .ok share.keyExchange)
    -- Hypothesis for this handshake step.
    (fresh : listener.random ≠ retryRandom)
    -- Hypothesis for this handshake step.
    (hshared : Crypto.sharedSecret group secretL share.keyExchange = .ok shared)
    -- Hypothesis for this handshake step.
    (hown : Crypto.keyShare group secretL = .ok own)
    (hx1 : [Payload.selectedVersion 0x0304,
        .serverKeyShare { group := group, keyExchange := own }].mapM encodedPayload = .ok x1)
    (enc : encode 32 (.serverHello { random := listener.random
                                     legacySessionIdEcho := hello.legacySessionId
                                     cipherSuite := suite
                                     extensions := x1 }) = .ok m1.data)
    -- Hypothesis for this handshake step.
    (lv : m1.level = .initial) (size : m1.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : transcript.append m1.data = .ok t2)
    -- Hypothesis for this handshake step.
    (hks1 : keySchedule (bytesOfVector shared) t2.bytes .empty = .ok ks1) :
    -- Postcondition of this handshake step.
    clientStep dialer expected
        ⟨.serverHello, transcript, some hello, retry, negotiated, peerChain, request⟩ m1 =
      .ok ⟨⟨.encryptedExtensions, t2, some hello, retry,
        some (Negotiated.mk suite group shared t2.bytes .empty ks1), peerChain, request⟩,
        [], none⟩ := by
  obtain ⟨d1, d2, rfl, dec1, dec2⟩ := two_payloads hx1
  obtain ⟨ks, hks, hfind⟩ := found
  obtain ⟨secretD, hsecretD, hkeyD⟩ := mine
  have agree := keys_agree hkeyD hown hshared
  have chosen := List.find?_some hfind
  have sameG : share.group = group := by simpa using chosen
  rw [clientStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  dsimp only
  rw [clientServerHello]
  refine bind_ok_iff.mpr ⟨(), ?_, ?_⟩
  · delta checkSelectedVersion
    refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr rfl, ?_⟩
    refine bind_ok_iff.mpr ⟨_, payload_ok rfl dec1, ?_⟩
    exact ensure_ok_iff.mpr rfl
  refine bind_ok_iff.mpr ⟨hello, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr ⟨rfl, suiteIn⟩, ?_⟩
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr ⟨suites ▸ suiteIn, suiteOk⟩, ?_⟩
  dsimp only
  rw [ite_eq_right fresh]
  refine bind_ok_iff.mpr ⟨(), checkExt_ok ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, fun o ho => by cases ho; exact kinds 43 (.inl rfl)⟩
    · exact ⟨rfl, fun o ho => by cases ho; exact kinds 51 (.inr (.inl rfl))⟩
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨_, payload_ok rfl dec2, ?_⟩
  dsimp only
  refine bind_ok_iff.mpr ⟨_, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨ks, hks, ?_⟩
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr
    ⟨List.mem_map.mpr ⟨share, List.mem_of_find?_eq_some hfind, sameG⟩, groupIn⟩, ?_⟩
  cases retry with
  | none =>
    dsimp only
    refine bind_ok_iff.mpr ⟨secretD, hsecretD, ?_⟩
    refine bind_ok_iff.mpr ⟨shared, mapError_of_ok agree, ?_⟩
    refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
    refine bind_ok_iff.mpr ⟨_, negotiate_ok hks1, ?_⟩
    rfl
  | some rt =>
    dsimp only
    obtain ⟨hs, hg⟩ := retryA rt rfl
    refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr ⟨hs.symm, .inr hg⟩, ?_⟩
    refine bind_ok_iff.mpr ⟨secretD, hsecretD, ?_⟩
    refine bind_ok_iff.mpr ⟨shared, mapError_of_ok agree, ?_⟩
    refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
    refine bind_ok_iff.mpr ⟨_, negotiate_ok hks1, ?_⟩
    rfl

/-! ## What a valid configuration and an accepted certificate give -/

private theorem valid_spec {config : Config} (valid : validateConfig config = .ok ()) :
    config.policy.signatureSchemes ≠ [] ∧
    (∀ s ∈ config.policy.signatureSchemes, s.val = 0x0403) ∧
    ∃ (bytes : ByteArray) (peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer),
      config.certificates = [bytes] ∧
      EthLib.Networking.Libp2p.Tls.readCertificate bytes = .ok peer.certificate ∧
      Crypto.publicKeyMatches config.signingKey peer.certificate.spki = true := by
  delta validateConfig at valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨_, first, valid⟩ := valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨_, second, valid⟩ := valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨_, -, valid⟩ := valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨_, -, valid⟩ := valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨peer, auth, valid⟩ := valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨_, -, valid⟩ := valid
  replace valid := bind_ok_iff.mp valid
  obtain ⟨_, -, valid⟩ := valid
  have keyOk := ensure_ok_iff.mp valid
  obtain ⟨-, -, nonempty⟩ := ensure_ok_iff.mp first
  obtain ⟨-, -, supported⟩ := ensure_ok_iff.mp second
  obtain ⟨bytes, key, signature, single, parsed, -⟩ :=
    EthLib.Networking.Proofs.Libp2p.Tls.authenticate_peerId (mapError_ok auth)
  refine ⟨nonempty, ?_, bytes, peer, single, parsed, keyOk⟩
  intro s hs
  have one := List.all_eq_true.mp supported s hs
  exact eq_of_beq (one : (s.val == 0x0403) = true)

private theorem auth_spec {config : Config} {expected : Option ByteArray} {chain : List ByteArray}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    (accepted : authenticate config expected chain = .ok peer) :
    ∃ bytes, chain = [bytes] ∧
      EthLib.Networking.Libp2p.Tls.readCertificate bytes = .ok peer.certificate := by
  delta authenticate at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨remote, original, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, same⟩ := accepted
  have same' : remote = peer := Except.ok.inj same
  subst same'
  have source := mapError_ok original
  cases expected with
  | none =>
    have source' : EthLib.Networking.Libp2p.Tls.authenticate config.policy.certificates
        config.now chain = .ok remote := source
    obtain ⟨bytes, _, _, single, parsed, -⟩ :=
      EthLib.Networking.Proofs.Libp2p.Tls.authenticate_peerId source'
    exact ⟨bytes, single, parsed⟩
  | some id =>
    replace source : EthLib.Networking.Libp2p.Tls.authenticatePeer config.policy.certificates
        config.now id chain = .ok remote := source
    simp only [EthLib.Networking.Libp2p.Tls.authenticatePeer, bind_ok_iff, ensure_ok_iff, pure,
      Except.pure, Except.ok.injEq] at source
    obtain ⟨remote', checked, _, _, same⟩ := source
    cases same
    obtain ⟨bytes, _, _, single, parsed, -⟩ :=
      EthLib.Networking.Proofs.Libp2p.Tls.authenticate_peerId checked
    exact ⟨bytes, single, parsed⟩

/-- A signature made with the key of a certificate verifies under that certificate. -/
private theorem verify_signed {key : Vector UInt8 32} {spki content signature : ByteArray}
    (ok : Crypto.publicKeyMatches key spki = true)
    (signed : Crypto.signCertificateVerify 0x0403 key content = .ok signature) :
    Crypto.verifyCertificateVerify 0x0403 spki content signature = true := by
  delta Crypto.publicKeyMatches at ok
  cases hs : Crypto.readScalar key .privateKey with
  | error e =>
    rw [hs] at ok
    dsimp only at ok
    cases ok
  | ok secret =>
    cases hp : EthLib.Networking.Libp2p.Tls.readP256 spki with
    | error e =>
      rw [hs, hp] at ok
      dsimp only at ok
      cases ok
    | ok point =>
      rw [hs, hp] at ok
      dsimp only at ok
      have same := eq_of_beq ok
      subst same
      exact Crypto.verifyCertificateVerify_signCertificateVerify key content signature spki
        secret hs hp signed

private theorem select_ok {a b : Config} (validA : validateConfig a = .ok ())
    (validB : validateConfig b = .ok ()) :
    ∃ algorithm, select a.policy.signatureSchemes b.policy.signatureSchemes = .ok algorithm := by
  obtain ⟨neA, allA, -⟩ := valid_spec validA
  obtain ⟨neB, allB, -⟩ := valid_spec validB
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ neA
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ neB
  have same : x = y := Fin.ext ((allA x hx).trans (allB y hy).symm)
  subst same
  cases hfind : List.find? (fun value => decide (value ∈ b.policy.signatureSchemes))
      a.policy.signatureSchemes with
  | some algorithm =>
    exact ⟨algorithm, by delta select; exact congrArg (required Error.handshakeFailure) hfind⟩
  | none => exact absurd (List.find?_eq_none.mp hfind x hx) (by simpa using hy)

private theorem sigs_ok {l : List Wire.CodePoint} {d : ByteArray}
    (dec : decodePayload (Payload.signatureAlgorithms l).form
      ⟨(Payload.signatureAlgorithms l).form.type, d⟩ = .ok (.signatureAlgorithms l)) :
    offeredSignatureSchemes [⟨(Payload.signatureAlgorithms l).form.type, d⟩] = .ok l := by
  delta offeredSignatureSchemes
  exact bind_ok_iff.mpr ⟨_, payload_ok rfl dec, rfl⟩

private theorem receiveCert_ok {config : Config} {expected : Option ByteArray}
    -- Step premises and postcondition.
    {offered : List Extension} {state : State} {chain : List ByteArray} {bytes : ByteArray}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    -- Hypothesis for this handshake step.
    (single : chain = [bytes]) (trusted : authenticate config expected chain = .ok peer) :
    -- Postcondition of this handshake step.
    receiveCertificate config expected offered state
        { context := .empty, entries := chain.map fun data => { data, extensions := [] } } =
      .ok (State.mk state.phase state.transcript state.hello state.retry state.negotiated chain
        state.request) := by
  subst single
  rw [receiveCertificate]
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr (by simp), ?_⟩
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨(), forM_cons_ok rfl rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨peer, trusted, ?_⟩
  rfl

/-! ## The dialer accepts the rest of the flight -/

private theorem cEE_ok {dialer listener : Config} {expected : ByteArray}
    -- Step premises and postcondition.
    {transcript : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {peerChain : List ByteArray} {request : Option CertificateRequest}
    {hello : ClientHello} {m2 : FlightMessage} {x2 : List Extension} {t3 : Transcript}
    -- Hypothesis for this handshake step.
    (kinds : ∀ k : Wire.CodePoint, (k = 43 ∨ k = 51 ∨ k = 16 ∨ k = 57) →
        hello.extensions.any (fun request => request.kind == k) = true)
    -- Hypothesis for this handshake step.
    (hx2 : [Payload.alpn [libp2pAlpn],
        .quicTransportParameters listener.transportParameters].mapM encodedPayload = .ok x2)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (.encryptedExtensions x2) = .ok m2.data)
    -- Hypothesis for this handshake step.
    (lv : m2.level = .handshake) (size : m2.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : transcript.append m2.data = .ok t3) :
    -- Postcondition of this handshake step.
    clientStep dialer expected
        ⟨.encryptedExtensions, transcript, some hello, retry, negotiated, peerChain, request⟩ m2 =
      .ok ⟨⟨.certificateRequest, t3, some hello, retry, negotiated, peerChain, request⟩,
        [], none⟩ := by
  obtain ⟨d1, d2, rfl, dec1, dec2⟩ := two_payloads hx2
  rw [clientStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  dsimp only
  rw [clientEncryptedExtensions]
  refine bind_ok_iff.mpr ⟨hello, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨(), checkExt_ok ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, fun o ho => by cases ho; exact kinds 16 (.inr (.inr (.inl rfl)))⟩
    · exact ⟨rfl, fun o ho => by cases ho; exact kinds 57 (.inr (.inr (.inr rfl)))⟩
  refine bind_ok_iff.mpr ⟨[libp2pAlpn], ?_, ?_⟩
  · delta alpn
    refine bind_ok_iff.mpr ⟨_, rfl, ?_⟩
    refine bind_ok_iff.mpr ⟨_, lift_of_ok dec1, ?_⟩
    rfl
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨_, payload_ok rfl dec2, ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rfl

private theorem cCR_ok {dialer listener : Config} {expected : ByteArray}
    -- Step premises and postcondition.
    {transcript : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {peerChain : List ByteArray} {request : Option CertificateRequest}
    {hello : Option ClientHello} {m3 : FlightMessage} {x3 : List Extension} {t4 : Transcript}
    -- Hypothesis for this handshake step.
    (validD : validateConfig dialer = .ok ()) (validL : validateConfig listener = .ok ())
    -- Hypothesis for this handshake step.
    (hx3 : [Payload.signatureAlgorithms listener.policy.signatureSchemes].mapM encodedPayload =
        .ok x3)
    (enc : encode 32 (.certificateRequest { context := .empty, extensions := x3 }) = .ok m3.data)
    -- Hypothesis for this handshake step.
    (lv : m3.level = .handshake) (size : m3.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : transcript.append m3.data = .ok t4) :
    -- Postcondition of this handshake step.
    clientStep dialer expected
        ⟨.certificateRequest, transcript, hello, retry, negotiated, peerChain, request⟩ m3 =
      .ok ⟨⟨.serverCertificate, t4, hello, retry, negotiated, peerChain,
        some (CertificateRequest.mk .empty x3)⟩, [], none⟩ := by
  obtain ⟨d1, rfl, dec1⟩ := one_payload hx3
  obtain ⟨algorithm, chosen⟩ := select_ok validD validL
  rw [clientStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  dsimp only
  rw [clientCertificateRequest]
  refine bind_ok_iff.mpr ⟨(), checkExt_ok ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨rfl, fun o ho => by cases ho⟩
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨_, sigs_ok dec1, ?_⟩
  refine bind_ok_iff.mpr ⟨algorithm, chosen, ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rfl

private theorem cCert_ok {dialer listener : Config} {expected : ByteArray}
    -- Step premises and postcondition.
    {transcript : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {peerChain : List ByteArray} {request : Option CertificateRequest}
    {hello : ClientHello} {m4 : FlightMessage} {t5 : Transcript}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    -- Hypothesis for this handshake step.
    (trusted : authenticate dialer (some expected) listener.certificates = .ok peer)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (certificateMessage listener) = .ok m4.data)
    -- Hypothesis for this handshake step.
    (lv : m4.level = .handshake) (size : m4.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : transcript.append m4.data = .ok t5) :
    -- Postcondition of this handshake step.
    clientStep dialer expected
        ⟨.serverCertificate, transcript, some hello, retry, negotiated, peerChain, request⟩ m4 =
      .ok ⟨⟨.serverCertificateVerify, t5, some hello, retry, negotiated, listener.certificates,
        request⟩, [], none⟩ := by
  obtain ⟨bytes, single, -⟩ := auth_spec trusted
  rw [clientStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  delta certificateMessage
  dsimp only
  refine bind_ok_iff.mpr ⟨hello, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨_, receiveCert_ok single trusted, ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rfl

private theorem cCV_ok {dialer listener : Config} {expected : ByteArray}
    -- Step premises and postcondition.
    {t5 t6 : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {request : Option CertificateRequest}
    {hello : ClientHello} {m5 : FlightMessage}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    {offered : List Wire.CodePoint} {algorithm : Wire.CodePoint} {signature : ByteArray}
    -- Hypothesis for this handshake step.
    (validD : validateConfig dialer = .ok ()) (validL : validateConfig listener = .ok ())
    -- Hypothesis for this handshake step.
    (trusted : authenticate dialer (some expected) listener.certificates = .ok peer)
    -- Hypothesis for this handshake step.
    (hoffered : offeredSignatureSchemes hello.extensions = .ok offered)
    -- Hypothesis for this handshake step.
    (chosen : select listener.policy.signatureSchemes offered = .ok algorithm)
    -- Hypothesis for this handshake step.
    (signed : Crypto.signCertificateVerify algorithm listener.signingKey
        (certificateVerifyInput true t5.hash) = .ok signature)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (.certificateVerify algorithm signature) = .ok m5.data)
    -- Hypothesis for this handshake step.
    (lv : m5.level = .handshake) (size : m5.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : t5.append m5.data = .ok t6) :
    -- Postcondition of this handshake step.
    clientStep dialer expected
        ⟨.serverCertificateVerify, t5, some hello, retry, negotiated, listener.certificates,
          request⟩ m5 =
      .ok ⟨⟨.serverFinished, t6, some hello, retry, negotiated, listener.certificates,
        request⟩, [], none⟩ := by
  have inOffered := select_mem chosen
  have inL : algorithm ∈ listener.policy.signatureSchemes :=
    List.mem_of_find?_eq_some (required_ok chosen)
  obtain ⟨-, allL, bytesL, peerL, singleL, parsedL, keyL⟩ := valid_spec validL
  obtain ⟨neD, allD, -⟩ := valid_spec validD
  have val := allL algorithm inL
  have is : algorithm = 0x0403 := Fin.ext val
  have inD : algorithm ∈ dialer.policy.signatureSchemes := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ neD
    have same : x = algorithm := Fin.ext ((allD x hx).trans val.symm)
    exact same ▸ hx
  obtain ⟨bytes, single, parsed⟩ := auth_spec trusted
  have sameBytes : bytes = bytesL := (List.cons.inj (single.symm.trans singleL)).1
  subst sameBytes
  have sameCert : peer.certificate = peerL.certificate :=
    Except.ok.inj (parsed.symm.trans parsedL)
  subst is
  have verified := verify_signed (spki := peer.certificate.spki) (by rw [sameCert]; exact keyL)
    signed
  rw [clientStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  dsimp only
  refine bind_ok_iff.mpr ⟨hello, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨offered, hoffered, ?_⟩
  refine bind_ok_iff.mpr ⟨(), (checkCertificateVerify_eq_ok_iff _ _ _ _ _ _ _).mpr
    ⟨inOffered, inD, val, peer, trusted,
      ((Crypto.verifyCertificateVerify_eq_true_iff _ _ _ _).mp verified).2⟩, ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rfl

private theorem fin_ok {server : Bool} {state : State} {m : FlightMessage}
    -- Step premises and postcondition.
    {value : Vector UInt8 32} {n : Negotiated} (neg : state.negotiated = some n)
    -- Hypothesis for this handshake step.
    (made : finishedVerifyData (if server then n.secrets.serverHandshake
      else n.secrets.clientHandshake) state.transcript.bytes = .ok value)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (.finished (bytesOfVector value)) = .ok m.data)
    -- Hypothesis for this handshake step.
    (lv : m.level = .handshake) (size : m.data.size ≤ maxMessageSize) :
    -- Postcondition of this handshake step.
    readMessage .handshake m = .ok (.finished (bytesOfVector value)) ∧
      -- Postcondition of this handshake step.
      checkFinished server state (bytesOfVector value) = .ok () :=
  ⟨read_ok lv size enc, (checkFinished_eq_ok_iff server state _).mpr ⟨n, value, neg, made, rfl⟩⟩

/-! ## The last step of the dialer, and the listener -/

/-- What the dialer sends when its last step returns. -/
private theorem cFin_full {config : Config} {expected : ByteArray} {t6 t7 : Transcript}
    -- Step premises and postcondition.
    {hello : Option ClientHello} {retry : Option Retry} {n : Negotiated}
    {chain : List ByteArray} {x3 : List Extension}
    {input : FlightMessage} {step : Step} {v : ByteArray} {ks2 : KeySchedule}
    -- Hypothesis for this handshake step.
    (read : readMessage .handshake input = .ok (.finished v))
    -- Hypothesis for this handshake step.
    (app : t6.append input.data = .ok t7)
    -- Hypothesis for this handshake step.
    (hks2 : keySchedule (bytesOfVector n.sharedSecret) n.helloTranscript t7.bytes = .ok ks2)
    -- Hypothesis for this handshake step.
    (accepted : clientStep config expected
      ⟨.serverFinished, t6, hello, retry, some n, chain, some (CertificateRequest.mk .empty x3)⟩
      input = .ok step) :
    -- Postcondition of this handshake step.
    ∃ (n1 n2 n3 : FlightMessage) (t8 t9 t10 : Transcript) (offered : List Wire.CodePoint)
      (algorithm : Wire.CodePoint) (signature : ByteArray) (value : Vector UInt8 32)
      (cc : Completion),
      step.output = [n1, n2, n3] ∧ step.completion = some cc ∧
      -- Postcondition of this handshake step.
      encode 32 (certificateMessage config) = .ok n1.data ∧ n1.level = .handshake ∧
      -- Postcondition of this handshake step.
      t7.append n1.data = .ok t8 ∧
      -- Postcondition of this handshake step.
      offeredSignatureSchemes x3 = .ok offered ∧
      -- Postcondition of this handshake step.
      select config.policy.signatureSchemes offered = .ok algorithm ∧
      -- Postcondition of this handshake step.
      Crypto.signCertificateVerify algorithm config.signingKey
        (certificateVerifyInput false t8.hash) = .ok signature ∧
      -- Postcondition of this handshake step.
      encode 32 (.certificateVerify algorithm signature) = .ok n2.data ∧ n2.level = .handshake ∧
      -- Postcondition of this handshake step.
      t8.append n2.data = .ok t9 ∧
      -- Postcondition of this handshake step.
      finishedVerifyData ks2.clientHandshake t9.bytes = .ok value ∧
      -- Postcondition of this handshake step.
      encode 32 (.finished (bytesOfVector value)) = .ok n3.data ∧ n3.level = .handshake ∧
      -- Postcondition of this handshake step.
      t9.append n3.data = .ok t10 := by
  rw [clientStep] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, hread, accepted⟩ := accepted
  have same : message = .finished v := Except.ok.inj (hread.symm.trans read)
  subst same
  dsimp only at accepted
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, bounded, boundary, request, hrequest, offered, hoffered,
    ⟨sent, certificate⟩, certified, ⟨signedState, cv⟩, verified, ⟨finished, last⟩, final,
    done⟩ := accepted
  obtain ⟨t7', app7, rfl⟩ := recv_spec appended
  have e7 : t7' = t7 := Except.ok.inj (app7.symm.trans app)
  subst e7
  obtain ⟨n', ksC, hn', hksC, rfl⟩ := boundary_full boundary
  have e1 : n = n' := Option.some.inj hn'
  subst e1
  have e : ksC = ks2 := Except.ok.inj (hksC.symm.trans hks2)
  subst e
  have e2 : CertificateRequest.mk .empty x3 = request := Option.some.inj (saved_ok hrequest)
  subst e2
  obtain ⟨t8, enc8, app8, rfl, lv8⟩ := emit_full certified
  obtain ⟨algorithm, signature, t9, chosen, signed, enc9, app9, rfl, lv9⟩ := sendCV_full verified
  obtain ⟨nF, value, t10, hnF, made, enc10, app10, rfl, lv10⟩ := sendFinished_full final
  have e3 := Option.some.inj hnF
  subst e3
  obtain ⟨n'', s, peerId, neg'', ks, rfl⟩ := complete_spec done
  exact ⟨certificate, cv, last, t8, t9, t10, offered, algorithm, signature, value, _, rfl, rfl,
    enc8, lv8, app8, hoffered, chosen, signed, enc9, lv9, app9, made, enc10, lv10, app10⟩

private theorem sCert_ok {dialer listener : Config}
    -- Step premises and postcondition.
    {transcript : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {peerChain : List ByteArray} {hello : Option ClientHello} {x3 : List Extension}
    {n1 : FlightMessage} {t8 : Transcript}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    -- Hypothesis for this handshake step.
    (trusted : authenticate listener none dialer.certificates = .ok peer)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (certificateMessage dialer) = .ok n1.data)
    -- Hypothesis for this handshake step.
    (lv : n1.level = .handshake) (size : n1.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : transcript.append n1.data = .ok t8) :
    -- Postcondition of this handshake step.
    serverStep listener
        ⟨.clientCertificate, transcript, hello, retry, negotiated, peerChain,
          some (CertificateRequest.mk .empty x3)⟩ n1 =
      .ok ⟨⟨.clientCertificateVerify, t8, hello, retry, negotiated, dialer.certificates,
        some (CertificateRequest.mk .empty x3)⟩, [], none⟩ := by
  obtain ⟨bytes, single, -⟩ := auth_spec trusted
  rw [serverStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  delta certificateMessage
  dsimp only
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr (by rw [single]; simp), ?_⟩
  refine bind_ok_iff.mpr ⟨_, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨_, receiveCert_ok single trusted, ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rfl

private theorem sCV_ok {dialer listener : Config}
    -- Step premises and postcondition.
    {t8 t9 : Transcript} {retry : Option Retry} {negotiated : Option Negotiated}
    {hello : Option ClientHello} {x3 : List Extension} {n2 : FlightMessage}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    {algorithm : Wire.CodePoint} {signature : ByteArray}
    -- Hypothesis for this handshake step.
    (validD : validateConfig dialer = .ok ())
    -- Hypothesis for this handshake step.
    (trusted : authenticate listener none dialer.certificates = .ok peer)
    -- Hypothesis for this handshake step.
    (hoffered : offeredSignatureSchemes x3 = .ok listener.policy.signatureSchemes)
    -- Hypothesis for this handshake step.
    (chosen : select dialer.policy.signatureSchemes listener.policy.signatureSchemes =
      .ok algorithm)
    -- Hypothesis for this handshake step.
    (signed : Crypto.signCertificateVerify algorithm dialer.signingKey
        (certificateVerifyInput false t8.hash) = .ok signature)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (.certificateVerify algorithm signature) = .ok n2.data)
    -- Hypothesis for this handshake step.
    (lv : n2.level = .handshake) (size : n2.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : t8.append n2.data = .ok t9) :
    -- Postcondition of this handshake step.
    serverStep listener
        ⟨.clientCertificateVerify, t8, hello, retry, negotiated, dialer.certificates,
          some (CertificateRequest.mk .empty x3)⟩ n2 =
      .ok ⟨⟨.clientFinished, t9, hello, retry, negotiated, dialer.certificates,
        some (CertificateRequest.mk .empty x3)⟩, [], none⟩ := by
  have inL := select_mem chosen
  have inD : algorithm ∈ dialer.policy.signatureSchemes :=
    List.mem_of_find?_eq_some (required_ok chosen)
  obtain ⟨-, allD, bytesD, peerD, singleD, parsedD, keyD⟩ := valid_spec validD
  have val := allD algorithm inD
  have is : algorithm = 0x0403 := Fin.ext val
  obtain ⟨bytes, single, parsed⟩ := auth_spec trusted
  have sameBytes : bytes = bytesD := (List.cons.inj (single.symm.trans singleD)).1
  subst sameBytes
  have sameCert : peer.certificate = peerD.certificate :=
    Except.ok.inj (parsed.symm.trans parsedD)
  subst is
  have verified := verify_signed (spki := peer.certificate.spki) (by rw [sameCert]; exact keyD)
    signed
  rw [serverStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  dsimp only
  refine bind_ok_iff.mpr ⟨_, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨_, hoffered, ?_⟩
  refine bind_ok_iff.mpr ⟨(), (checkCertificateVerify_eq_ok_iff _ _ _ _ _ _ _).mpr
    ⟨inL, inL, val, peer, trusted,
      ((Crypto.verifyCertificateVerify_eq_true_iff _ _ _ _).mp verified).2⟩, ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rfl

private theorem sFin_ok {dialer listener : Config}
    -- Step premises and postcondition.
    {t9 t10 : Transcript} {retry : Option Retry} {nL : Negotiated}
    {hello : Option ClientHello} {request : Option CertificateRequest} {n3 : FlightMessage}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    {value : Vector UInt8 32} {ks : KeySchedule}
    -- Hypothesis for this handshake step.
    (trusted : authenticate listener none dialer.certificates = .ok peer)
    -- Hypothesis for this handshake step.
    (made : finishedVerifyData nL.secrets.clientHandshake t9.bytes = .ok value)
    -- Hypothesis for this handshake step.
    (enc : encode 32 (.finished (bytesOfVector value)) = .ok n3.data)
    -- Hypothesis for this handshake step.
    (lv : n3.level = .handshake) (size : n3.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (app : t9.append n3.data = .ok t10)
    -- Hypothesis for this handshake step.
    (hks : keySchedule (bytesOfVector nL.sharedSecret) nL.helloTranscript nL.serverTranscript =
      .ok ks) :
    -- Postcondition of this handshake step.
    serverStep listener
        ⟨.clientFinished, t9, hello, retry, some nL, dialer.certificates, request⟩ n3 =
      .ok ⟨⟨.complete, t10, hello, retry,
          some (Negotiated.mk nL.suite nL.group nL.sharedSecret nL.helloTranscript
            nL.serverTranscript ks), dialer.certificates, request⟩, [],
        some ⟨peer.peerId, dialer.certificates,
          Negotiated.mk nL.suite nL.group nL.sharedSecret nL.helloTranscript
            nL.serverTranscript ks⟩⟩ := by
  rw [serverStep]
  dsimp only
  refine bind_ok_iff.mpr ⟨_, read_ok lv size enc, ?_⟩
  dsimp only
  refine bind_ok_iff.mpr ⟨(), (checkFinished_eq_ok_iff false _ _).mpr ⟨nL, value, rfl, made, rfl⟩,
    ?_⟩
  refine bind_ok_iff.mpr ⟨_, recv_ok app, ?_⟩
  rw [complete]
  refine bind_ok_iff.mpr ⟨nL, rfl, ?_⟩
  refine bind_ok_iff.mpr ⟨ks, mapError_of_ok hks, ?_⟩
  refine bind_ok_iff.mpr ⟨peer, trusted, ?_⟩
  rfl

/-! ## From the listener's flight to both completions -/

private theorem tail_exists {dialer listener : Config} {expected : ByteArray} {A S : State}
    -- Step premises and postcondition.
    {b : Step} {hello : ClientHello} {suite group : Wire.CodePoint} {share : KeyShareEntry}
    {m1 m2 m3 m4 m5 m6 : FlightMessage}
    {peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer}
    -- Hypothesis for this handshake step.
    (flight : serverFlight listener S hello suite group share = .ok b)
    -- Hypothesis for this handshake step.
    (sync : S.transcript = A.transcript)
    -- Hypothesis for this handshake step.
    (phaseA : A.phase = .serverHello) (helloA : A.hello = some hello)
    -- Hypothesis for this handshake step.
    (retryA : ∀ rt, A.retry = some rt → rt.suite = suite ∧ rt.group = some group)
    -- Hypothesis for this handshake step.
    (suites : hello.cipherSuites = dialer.policy.cipherSuites)
    -- Hypothesis for this handshake step.
    (suiteIn : suite ∈ hello.cipherSuites) (suiteOk : supportedSuite suite = true)
    -- Hypothesis for this handshake step.
    (kinds : ∀ k : Wire.CodePoint, (k = 43 ∨ k = 51 ∨ k = 16 ∨ k = 57) →
        hello.extensions.any (fun request => request.kind == k) = true)
    -- Hypothesis for this handshake step.
    (groupIn : group ∈ dialer.policy.groups)
    -- Hypothesis for this handshake step.
    (found : ∃ ks, shares hello.extensions = .ok ks ∧
        ks.find? (fun share => share.group == group) = some share)
    -- Hypothesis for this handshake step.
    (mine : ∃ secret, ephemeral dialer group = .ok secret ∧
        Crypto.keyShare group secret = .ok share.keyExchange)
    -- Hypothesis for this handshake step.
    (fresh : listener.random ≠ retryRandom)
    -- Hypothesis for this handshake step.
    (validD : validateConfig dialer = .ok ()) (validL : validateConfig listener = .ok ())
    -- Hypothesis for this handshake step.
    (outB : b.output = [m1, m2, m3, m4, m5, m6])
    -- Hypothesis for this handshake step.
    (sizes : ∀ m ∈ b.output, m.data.size ≤ maxMessageSize)
    -- Hypothesis for this handshake step.
    (trusted : authenticate dialer (some expected) listener.certificates = .ok peer) :
    -- Postcondition of this handshake step.
    ∃ c1 c2 c3 c4 c5 : Step,
      clientStep dialer expected A m1 = .ok c1 ∧
      -- Postcondition of this handshake step.
      clientStep dialer expected c1.state m2 = .ok c2 ∧
      -- Postcondition of this handshake step.
      clientStep dialer expected c2.state m3 = .ok c3 ∧
      -- Postcondition of this handshake step.
      clientStep dialer expected c3.state m4 = .ok c4 ∧
      -- Postcondition of this handshake step.
      clientStep dialer expected c4.state m5 = .ok c5 ∧
      -- Postcondition of this handshake step.
      c1.output = [] ∧ c2.output = [] ∧ c3.output = [] ∧ c4.output = [] ∧ c5.output = [] ∧
      -- Postcondition of this handshake step.
      (∃ v, readMessage .handshake m6 = .ok (.finished v) ∧
        checkFinished true c5.state v = .ok ()) ∧
      -- Postcondition of this handshake step.
      ∀ (c6 : Step) (peer' : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer),
        clientStep dialer expected c5.state m6 = .ok c6 →
        authenticate listener none dialer.certificates = .ok peer' →
        (∀ n ∈ c6.output, n.data.size ≤ maxMessageSize) →
        ∃ (n1 n2 n3 : FlightMessage) (s1 s2 s3 : Step) (cc sc : Completion),
          c6.output = [n1, n2, n3] ∧ c6.completion = some cc ∧
          -- Postcondition of this handshake step.
          serverStep listener b.state n1 = .ok s1 ∧
          -- Postcondition of this handshake step.
          serverStep listener s1.state n2 = .ok s2 ∧
          -- Postcondition of this handshake step.
          serverStep listener s2.state n3 = .ok s3 ∧
          -- Postcondition of this handshake step.
          s1.output = [] ∧ s2.output = [] ∧ s3.output = [] ∧
          -- Postcondition of this handshake step.
          s3.completion = some sc ∧ cc.peerId = expected ∧ sc.peerId = peer'.peerId := by
  obtain ⟨secretL, shared, own, x1, x2, x3, k1, k2, k3, k4, k5, k6, t2, t3, t4, t5, t6, t7, ks1,
    ks2, offered, algorithm, signature, value, hsecretL, hshared, hown, hx1, enc1, lv1, app1,
    hks1, hx2, enc2, lv2, app2, hx3, enc3, lv3, app3, enc4, lv4, app4, hoffered, chosen, signed,
    enc5, lv5, app5, made, enc6, lv6, app6, hks2, outB', phaseB, transB, requestB, negB⟩ :=
    flight_full flight
  have outs := outB'.symm.trans outB
  simp only [List.cons.injEq, and_true] at outs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := outs
  rw [outB] at sizes
  have z1 := sizes k1 (by simp)
  have z2 := sizes k2 (by simp)
  have z3 := sizes k3 (by simp)
  have z4 := sizes k4 (by simp)
  have z5 := sizes k5 (by simp)
  have z6 := sizes k6 (by simp)
  obtain ⟨phA, tA, hA, rA, nA, pcA, rqA⟩ := A
  dsimp only at sync phaseA helloA retryA
  subst phaseA
  subst helloA
  rw [sync] at app1
  have q1 := cSH_ok (dialer := dialer) (expected := expected) (negotiated := nA)
    (peerChain := pcA) (request := rqA) retryA suites suiteIn suiteOk kinds groupIn found mine
    fresh hshared hown hx1 enc1 lv1 z1 app1 hks1
  have q2 := cEE_ok (dialer := dialer) (expected := expected) (retry := rA)
    (negotiated := some (Negotiated.mk suite group shared t2.bytes .empty ks1))
    (peerChain := pcA) (request := rqA) kinds hx2 enc2 lv2 z2 app2
  have q3 := cCR_ok (expected := expected) (retry := rA)
    (negotiated := some (Negotiated.mk suite group shared t2.bytes .empty ks1))
    (peerChain := pcA) (request := rqA) (hello := some hello) validD validL hx3 enc3 lv3 z3 app3
  have q4 := cCert_ok (retry := rA)
    (negotiated := some (Negotiated.mk suite group shared t2.bytes .empty ks1))
    (peerChain := pcA) (request := some (CertificateRequest.mk .empty x3)) (hello := hello)
    trusted enc4 lv4 z4 app4
  have q5 := cCV_ok (retry := rA)
    (negotiated := some (Negotiated.mk suite group shared t2.bytes .empty ks1))
    (request := some (CertificateRequest.mk .empty x3)) (hello := hello)
    validD validL trusted hoffered chosen signed enc5 lv5 z5 app5
  have fin := fin_ok (server := true)
    (state := ⟨.serverFinished, t6, some hello, rA,
      some (Negotiated.mk suite group shared t2.bytes .empty ks1), listener.certificates,
      some (CertificateRequest.mk .empty x3)⟩)
    (n := Negotiated.mk suite group shared t2.bytes .empty ks1) rfl made enc6 lv6 z6
  refine ⟨_, _, _, _, _, q1, q2, q3, q4, q5, rfl, rfl, rfl, rfl, rfl, ⟨_, fin⟩, ?_⟩
  intro c6 peer' step6 trusted' sizes6
  obtain ⟨n1, n2, n3, t8, t9, t10, offeredC, algC, sigC, valueC, cc, out6, done6, e8, l8, a8,
    hoffC, chosenC, signedC, e9, l9, a9, madeC, e10, l10, a10⟩ :=
    cFin_full (n := Negotiated.mk suite group shared t2.bytes .empty ks1) fin.1 app6 hks2 step6
  rw [out6] at sizes6
  obtain ⟨d3, rfl, dec3⟩ := one_payload hx3
  have offL : offeredC = listener.policy.signatureSchemes :=
    Except.ok.inj (hoffC.symm.trans (sigs_ok dec3))
  subst offL
  obtain ⟨⟨phB, tB, hB, rB, nB, pcB, rqB⟩, oB, cB⟩ := b
  dsimp only at phaseB transB requestB negB
  subst phaseB
  subst transB
  subst requestB
  subst negB
  obtain ⟨_, -, -, idC⟩ := clientStep_peerId dialer expected _ k6 c6 cc step6 done6
  exact ⟨n1, n2, n3, _, _, _, cc, _, out6, done6,
    sCert_ok trusted' e8 l8 (sizes6 n1 (by simp)) a8,
    sCV_ok validD trusted' (sigs_ok dec3) chosenC signedC e9 l9 (sizes6 n2 (by simp)) a9,
    sFin_ok (nL := Negotiated.mk suite group shared t2.bytes tB.bytes ks2) trusted' madeC e10 l10
      (sizes6 n3 (by simp)) a10 hks2,
    rfl, rfl, rfl, rfl, idC, rfl⟩

/-- Honest QUIC TLS endpoints accept each other's flights and complete the handshake. -/
theorem honest_handshake_completes :
    -- Any dialer and listener configs, expected peer ID, states, steps, and flight messages.
    ∀ (dialer listener : Config) (expected : ByteArray) (t : State) (a a' b : Step)
      (ch m1 m2 m3 m4 m5 m6 : FlightMessage)
      (peer : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer),
      -- The dialer starts and emits its ClientHello.
      clientStart dialer = .ok a → a.output = [ch] →
      -- The listener starts.
      serverStart listener = .ok t →
      -- The listener accepts the ClientHello directly or after one HelloRetryRequest round.
      ((a' = a ∧ serverStep listener t ch = .ok b) ∨
       (∃ (r : Step) (hrr ch' : FlightMessage),
          serverStep listener t ch = .ok r ∧ r.output = [hrr] ∧
          clientStep dialer expected a.state hrr = .ok a' ∧ a'.output = [ch'] ∧
          serverStep listener r.state ch' = .ok b)) →
      -- The listener emits its six-message flight within the message size limit.
      b.output = [m1, m2, m3, m4, m5, m6] →
      (∀ m ∈ b.output, m.data.size ≤ maxMessageSize) →
      -- The dialer authenticates the listener's certificate chain against the expected peer ID.
      authenticate dialer (some expected) listener.certificates = .ok peer →
      -- The dialer accepts the first five messages with no output and verifies server Finished.
      ∃ c1 c2 c3 c4 c5 : Step,
        clientStep dialer expected a'.state m1 = .ok c1 ∧
        clientStep dialer expected c1.state m2 = .ok c2 ∧
        clientStep dialer expected c2.state m3 = .ok c3 ∧
        clientStep dialer expected c3.state m4 = .ok c4 ∧
        clientStep dialer expected c4.state m5 = .ok c5 ∧
        c1.output = [] ∧ c2.output = [] ∧ c3.output = [] ∧ c4.output = [] ∧ c5.output = [] ∧
        (∃ v, readMessage .handshake m6 = .ok (.finished v) ∧
          checkFinished true c5.state v = .ok ()) ∧
        -- If the dialer's final step succeeds and the listener authenticates the dialer,
        ∀ (c6 : Step) (peer' : EthLib.Networking.Libp2p.Tls.AuthenticatedPeer),
          clientStep dialer expected c5.state m6 = .ok c6 →
          authenticate listener none dialer.certificates = .ok peer' →
          (∀ n ∈ c6.output, n.data.size ≤ maxMessageSize) →
          -- the dialer completes with three messages that the listener accepts and completes on.
          ∃ (n1 n2 n3 : FlightMessage) (s1 s2 s3 : Step) (cc sc : Completion),
            c6.output = [n1, n2, n3] ∧ c6.completion = some cc ∧
            serverStep listener b.state n1 = .ok s1 ∧
            serverStep listener s1.state n2 = .ok s2 ∧
            serverStep listener s2.state n3 = .ok s3 ∧
            s1.output = [] ∧ s2.output = [] ∧ s3.output = [] ∧
            s3.completion = some sc ∧ cc.peerId = expected ∧ sc.peerId = peer'.peerId := by
  intro dialer listener expected t a a' b ch m1 m2 m3 m4 m5 m6 peer startC outC startS start
    outB sizes trusted
  obtain ⟨hello, suite, group, share, S, flight, sync, phaseA, helloA, retryA, suites, suiteIn,
    suiteOk, kinds, groupIn, found, mine, fresh, validD, validL⟩ :=
    setup startC outC startS start ⟨m1, m2, m3, m4, m5, m6, outB⟩
  exact tail_exists flight sync phaseA helloA retryA suites suiteIn suiteOk kinds groupIn found
    mine fresh validD validL outB sizes trusted

end EthLib.Networking.Proofs.Quic.Tls.Liveness
