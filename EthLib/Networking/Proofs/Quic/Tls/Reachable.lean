module

public import EthLib.Networking.Proofs.Quic.Tls.Handshake
import Mathlib.Tactic

/-!
# Proofs: reachable states and phase graph of the QUIC TLS handshake

Every reachable dialer or listener state keeps its role phases and saved handshake fields.

Each accepted step follows the TLS 1.3 phase graph, and a complete listener rejects every input.

The number of accepted inputs determines the phase of any run, up to one HelloRetryRequest.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open EthLib.Base EthLib.Networking.Quic.Tls


/-- Sending a message changes the transcript only. -/
private theorem emit_eq {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    ∃ t, after = { state with transcript := t } := by
  simp only [emit, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
  obtain ⟨_, _, t, _, rfl, _⟩ := emitted
  exact ⟨t, rfl⟩

/-- Receiving a message changes the transcript only. -/
private theorem appendReceived_eq {state after : State} {input : FlightMessage}
    (appended : appendReceived state input = .ok after) :
    ∃ t, after = { state with transcript := t } := by
  simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at appended
  obtain ⟨t, _, rfl⟩ := appended
  exact ⟨t, rfl⟩

/-- Starting the key schedule sets the negotiated parameters only. -/
private theorem negotiate_eq {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (done : negotiate state suite group shared = .ok after) :
    ∃ n, after = { state with negotiated := some n } := by
  delta negotiate at done
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, rfl⟩ := done
  exact ⟨_, rfl⟩

/-- The server Finished boundary sets the negotiated parameters only. -/
private theorem serverBoundary_eq_fields {state after : State}
    (done : serverBoundary state = .ok after) :
    ∃ n, after = { state with negotiated := some n } := by
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, rfl⟩ := done
  exact ⟨_, rfl⟩

/-- Sending CertificateVerify changes the transcript only. -/
private theorem sendCertificateVerify_eq_fields {config : Config} {server : Bool}
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    (done : sendCertificateVerify config server offered state = .ok (after, output)) :
    ∃ t, after = { state with transcript := t } := by
  simp only [sendCertificateVerify, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  exact emit_eq emitted

/-- Sending Finished changes the transcript only. -/
private theorem sendFinished_eq_fields {server : Bool} {state after : State}
    {output : FlightMessage}
    (done : sendFinished server state = .ok (after, output)) :
    ∃ t, after = { state with transcript := t } := by
  simp only [sendFinished, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  exact emit_eq emitted

/-- Accepting a Certificate changes the saved chain only. -/
private theorem receiveCertificate_eq_fields {config : Config} {expected : Option ByteArray}
    {offered : List Extension} {state after : State} {certificate : CertificateMessage}
    (received : receiveCertificate config expected offered state certificate = .ok after) :
    ∃ c, after = { state with peerChain := c } := by
  simp only [receiveCertificate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at received
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := received
  exact ⟨_, rfl⟩

/-- Completion sets the phase and the negotiated parameters, and reports a result. -/
private theorem complete_eq {config : Config} {expected : Option ByteArray} {state : State}
    {output : List FlightMessage} {step : Step}
    (done : complete config expected state output = .ok step) :
    ∃ n c, step = { state := { state with phase := .complete, negotiated := some n }
                    output := output, completion := some c } := by
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, _, _, rfl⟩ := done
  exact ⟨_, _, rfl⟩

/-- A retry is taken once: it needs no earlier retry, and it saves one and a second hello. -/
private theorem clientRetry_effect {config : Config} {state : State} {hello : ClientHello}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (accepted : clientRetry config state hello server input = .ok step) :
    step.completion = none ∧ state.retry = none ∧ step.state.phase = state.phase ∧
      step.state.hello.isSome = true ∧ step.state.retry.isSome = true ∧
      step.state.negotiated = state.negotiated ∧ step.state.request = state.request ∧
      step.state.peerChain = state.peerChain := by
  rw [clientRetry] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, first, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨group, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨cookie, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  have none : state.retry = none := by simpa using ensure_ok_iff.mp first
  clear first
  cases group <;> dsimp only at accepted <;>
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  all_goals aesop (add safe forward [emit_eq, appendReceived_eq])

/-- ServerHello: one retry that keeps the phase, or the negotiation and the next phase. -/
private theorem clientServerHello_effect {config : Config} {state : State} {server : ServerHello}
    {input : FlightMessage} {step : Step}
    -- The client accepts ServerHello.
    (accepted : clientServerHello config state server input = .ok step) :
    -- No completion is reported, and the state either retries or negotiates.
    step.completion = none ∧
      ((state.retry = none ∧ step.state.phase = state.phase ∧
        step.state.hello.isSome = true ∧ step.state.retry.isSome = true ∧
        step.state.negotiated = state.negotiated ∧ step.state.request = state.request ∧
        step.state.peerChain = state.peerChain) ∨
       (step.state.phase = .encryptedExtensions ∧ step.state.hello = state.hello ∧
        step.state.negotiated.isSome = true ∧ step.state.request = state.request ∧
        step.state.peerChain = state.peerChain ∧ step.state.retry = state.retry)) := by
  obtain ⟨phase, transcript, saved, retry, negotiated, peerChain, request⟩ := state
  rw [clientServerHello] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨hello, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  by_cases random : server.random = retryRandom
  · rw [ite_eq_left random] at accepted
    have effect := clientRetry_effect accepted
    exact ⟨effect.1, .inl effect.2⟩
  · rw [ite_eq_right random] at accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨lifted, -, accepted⟩ := accepted
    cases lifted <;> dsimp only at accepted
    all_goals replace accepted := bind_ok_iff.mp accepted
    all_goals obtain ⟨share, shared, accepted⟩ := accepted
    all_goals try (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at shared)
    clear shared
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    cases retry with
    | none =>
      dsimp only at accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, appended, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, done, accepted⟩ := accepted
      obtain ⟨_, rfl⟩ := appendReceived_eq appended
      obtain ⟨_, rfl⟩ := negotiate_eq done
      simp only [pure, Except.pure, Except.ok.injEq] at accepted
      subst accepted
      simp
    | some retry =>
      dsimp only at accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, appended, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, done, accepted⟩ := accepted
      obtain ⟨_, rfl⟩ := appendReceived_eq appended
      obtain ⟨_, rfl⟩ := negotiate_eq done
      simp only [pure, Except.pure, Except.ok.injEq] at accepted
      subst accepted
      simp

/-- EncryptedExtensions moves to the wait for CertificateRequest and saves nothing. -/
private theorem clientEncryptedExtensions_effect {state : State} {extensions : List Extension}
    {input : FlightMessage} {step : Step}
    (accepted : clientEncryptedExtensions state extensions input = .ok step) :
    step.completion = none ∧ step.state.phase = .certificateRequest ∧
      step.state.hello = state.hello ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧ step.state.peerChain = state.peerChain ∧
      step.state.retry = state.retry := by
  simp only [clientEncryptedExtensions, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  aesop (add safe forward [appendReceived_eq])

/-- CertificateRequest saves the request and moves to the wait for the server Certificate. -/
private theorem clientCertificateRequest_effect {config : Config} {state : State}
    {request : CertificateRequest} {input : FlightMessage} {step : Step}
    (accepted : clientCertificateRequest config state request input = .ok step) :
    step.completion = none ∧ step.state.phase = .serverCertificate ∧
      step.state.request.isSome = true ∧ step.state.hello = state.hello ∧
      step.state.negotiated = state.negotiated ∧ step.state.peerChain = state.peerChain ∧
      step.state.retry = state.retry := by
  simp only [clientCertificateRequest, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  aesop (add safe forward [appendReceived_eq])

/-- The dialer's final flight completes and keeps the saved hello and request. -/
private theorem clientFinished_effect {config : Config} {expected : ByteArray} {state : State}
    {value : ByteArray} {input : FlightMessage} {step : Step}
    (accepted : clientFinished config expected state value input = .ok step) :
    step.completion.isSome = true ∧ step.state.phase = .complete ∧
      step.state.negotiated.isSome = true ∧ step.state.hello = state.hello ∧
      step.state.request = state.request ∧ step.state.peerChain = state.peerChain ∧
      step.state.retry = state.retry := by
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, bounded, boundary, request, _, offered, _,
    ⟨sent, certificate⟩, certified, ⟨signed, cv⟩, verified, ⟨finished, last⟩, final, done⟩ :=
    accepted
  obtain ⟨_, rfl⟩ := appendReceived_eq appended
  obtain ⟨_, rfl⟩ := serverBoundary_eq_fields boundary
  obtain ⟨_, rfl⟩ := emit_eq certified
  obtain ⟨_, rfl⟩ := sendCertificateVerify_eq_fields verified
  obtain ⟨_, rfl⟩ := sendFinished_eq_fields final
  obtain ⟨_, _, rfl⟩ := complete_eq done
  simp

/-- The server flight negotiates, saves its request and waits for the client Certificate. -/
private theorem serverFlight_effect {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    (accepted : serverFlight config state hello suite group share = .ok step) :
    step.completion = none ∧ step.state.phase = .clientCertificate ∧
      step.state.hello = state.hello ∧ step.state.negotiated.isSome = true ∧
      step.state.request.isSome = true ∧ step.state.peerChain = state.peerChain ∧
      step.state.retry = state.retry := by
  simp only [serverFlight, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  aesop (config := { maxRuleApplicationDepth := 200 })
    (add safe forward [emit_eq, negotiate_eq, sendCertificateVerify_eq_fields,
      sendFinished_eq_fields,
      serverBoundary_eq_fields])

/-- ClientHello: one retry request that keeps the phase, or the whole server flight. -/
private theorem serverClientHello_effect {config : Config} {state : State} {hello : ClientHello}
    {input : FlightMessage} {step : Step}
    -- The server accepts ClientHello.
    (accepted : serverClientHello config state hello input = .ok step) :
    -- No completion is reported, and the state either retries or advances to clientCertificate.
    step.completion = none ∧
      ((state.retry = none ∧ step.state.phase = state.phase ∧
        step.state.hello.isSome = true ∧ step.state.retry.isSome = true ∧
        step.state.negotiated = state.negotiated ∧ step.state.request = state.request ∧
        step.state.peerChain = state.peerChain) ∨
       (step.state.phase = .clientCertificate ∧ step.state.hello.isSome = true ∧
        step.state.negotiated.isSome = true ∧ step.state.request.isSome = true ∧
        step.state.peerChain = state.peerChain ∧ step.state.retry = state.retry)) := by
  obtain ⟨phase, transcript, saved, retry, negotiated, peerChain, request⟩ := state
  rw [serverClientHello] at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := accepted
  cases retry with
  | none =>
    dsimp only at accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := accepted
    obtain ⟨_, rfl⟩ := appendReceived_eq appended
    generalize List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      obtain ⟨a, b, c, d, e, f, g⟩ := serverFlight_effect accepted
      exact ⟨a, .inr ⟨b, by rw [c]; rfl, d, e, f, g⟩⟩
    | none =>
      dsimp only at accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, first, accepted⟩ := accepted
      have empty := ensure_ok_iff.mp first
      clear first empty
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨⟨after, message⟩, emitted, accepted⟩ := accepted
      dsimp only at accepted
      obtain ⟨_, rfl⟩ := emit_eq emitted
      simp only [pure, Except.pure, Except.ok.injEq] at accepted
      subst accepted
      simp
  | some retry =>
    dsimp only at accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := accepted
    replace accepted := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := accepted
    obtain ⟨_, rfl⟩ := appendReceived_eq appended
    generalize List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      obtain ⟨a, b, c, d, e, f, g⟩ := serverFlight_effect accepted
      exact ⟨a, .inr ⟨b, by rw [c]; rfl, d, e, f, g⟩⟩
    | none =>
      dsimp only at accepted
      replace accepted := bind_ok_iff.mp accepted
      obtain ⟨_, first, accepted⟩ := accepted
      have empty := ensure_ok_iff.mp first
      simp at empty

/-- A dialer step is accepted only in a phase of the dialer. -/
private theorem clientStep_phase {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The client accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- The starting phase is a dialer phase.
    state.phase = .serverHello ∨
      state.phase = .encryptedExtensions ∨
      state.phase = .certificateRequest ∨
      state.phase = .serverCertificate ∨
      state.phase = .serverCertificateVerify ∨
      state.phase = .serverFinished ∨
      state.phase = .complete := by
  rw [clientStep] at accepted
  cases phase : state.phase <;> rw [phase] at accepted <;> dsimp only at accepted <;> simp
  all_goals simp [throw, throwThe, MonadExceptOf.throw] at accepted

private theorem clientStep_serverHello {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The client is waiting for ServerHello.
    (phase : state.phase = .serverHello)
    -- The client accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- No completion is reported, and the state retries or moves to encryptedExtensions.
    step.completion = none ∧
      ((state.retry = none ∧ step.state.phase = state.phase ∧
        step.state.hello.isSome = true ∧ step.state.retry.isSome = true ∧
        step.state.negotiated = state.negotiated ∧ step.state.request = state.request ∧
        step.state.peerChain = state.peerChain) ∨
       (step.state.phase = .encryptedExtensions ∧ step.state.hello = state.hello ∧
        step.state.negotiated.isSome = true ∧ step.state.request = state.request ∧
        step.state.peerChain = state.peerChain ∧ step.state.retry = state.retry)) := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  exact clientServerHello_effect accepted

private theorem clientStep_encryptedExtensions {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The client is waiting for EncryptedExtensions.
    (phase : state.phase = .encryptedExtensions)
    -- The client accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- The client advances to certificateRequest without completion.
    step.completion = none ∧ step.state.phase = .certificateRequest ∧
      step.state.hello = state.hello ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧ step.state.peerChain = state.peerChain ∧
      step.state.retry = state.retry := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  exact clientEncryptedExtensions_effect accepted

private theorem clientStep_certificateRequest {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The client is waiting for CertificateRequest.
    (phase : state.phase = .certificateRequest)
    -- The client accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- The client saves the request and advances to serverCertificate.
    step.completion = none ∧ step.state.phase = .serverCertificate ∧
      step.state.request.isSome = true ∧ step.state.hello = state.hello ∧
      step.state.negotiated = state.negotiated ∧ step.state.peerChain = state.peerChain ∧
      step.state.retry = state.retry := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  exact clientCertificateRequest_effect accepted

private theorem clientStep_serverCertificate {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .serverCertificate)
    (accepted : clientStep config expected state input = .ok step) :
    step.completion = none ∧ step.state.phase = .serverCertificateVerify ∧
      step.state.hello = state.hello ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧ step.state.retry = state.retry := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, _, received, _, appended, rfl⟩ := accepted
  obtain ⟨_, rfl⟩ := receiveCertificate_eq_fields received
  obtain ⟨_, rfl⟩ := appendReceived_eq appended
  simp

private theorem clientStep_serverCertificateVerify {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .serverCertificateVerify)
    (accepted : clientStep config expected state input = .ok step) :
    step.completion = none ∧ step.state.phase = .serverFinished ∧
      step.state.hello = state.hello ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧ step.state.retry = state.retry := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
  obtain ⟨_, rfl⟩ := appendReceived_eq appended
  simp

private theorem clientStep_serverFinished {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .serverFinished)
    (accepted : clientStep config expected state input = .ok step) :
    step.completion.isSome = true ∧ step.state.phase = .complete ∧
      step.state.negotiated.isSome = true ∧ step.state.hello = state.hello ∧
      step.state.request = state.request ∧ step.state.retry = state.retry := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  have done := clientFinished_effect accepted
  exact ⟨done.1, done.2.1, done.2.2.1, done.2.2.2.1, done.2.2.2.2.1, done.2.2.2.2.2.2⟩

private theorem clientStep_complete' {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .complete)
    (accepted : clientStep config expected state input = .ok step) :
    step.completion = none ∧ step.state = state ∧ step.output = [] := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, rfl⟩ := accepted
  exact ⟨rfl, rfl, rfl⟩

/-- A listener step is accepted only in a receive phase of the listener, never once complete. -/
private theorem serverStep_phase {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    (accepted : serverStep config state input = .ok step) :
    state.phase = .clientHello ∨
      state.phase = .clientCertificate ∨
      state.phase = .clientCertificateVerify ∨
      state.phase = .clientFinished := by
  rw [serverStep] at accepted
  cases phase : state.phase <;> rw [phase] at accepted <;> dsimp only at accepted <;> simp
  all_goals simp [throw, throwThe, MonadExceptOf.throw, bind_ok_iff] at accepted

private theorem serverStep_clientHello {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    -- The server is waiting for ClientHello.
    (phase : state.phase = .clientHello)
    -- The server accepts the input.
    (accepted : serverStep config state input = .ok step) :
    -- No completion is reported, and the server either retries or advances to clientCertificate.
    step.completion = none ∧
      ((state.retry = none ∧ step.state.phase = state.phase ∧
        step.state.hello.isSome = true ∧ step.state.retry.isSome = true ∧
        step.state.negotiated = state.negotiated ∧ step.state.request = state.request ∧
        step.state.peerChain = state.peerChain) ∨
       (step.state.phase = .clientCertificate ∧ step.state.hello.isSome = true ∧
        step.state.negotiated.isSome = true ∧ step.state.request.isSome = true ∧
        step.state.peerChain = state.peerChain ∧ step.state.retry = state.retry)) := by
  rw [serverStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  exact serverClientHello_effect accepted

private theorem serverStep_clientCertificate_fields {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    (phase : state.phase = .clientCertificate)
    (accepted : serverStep config state input = .ok step) :
    step.completion = none ∧ step.state.phase = .clientCertificateVerify ∧
      step.state.hello = state.hello ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧ step.state.retry = state.retry := by
  rw [serverStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, _, _, _, received, _, appended, rfl⟩ := accepted
  obtain ⟨_, rfl⟩ := receiveCertificate_eq_fields received
  obtain ⟨_, rfl⟩ := appendReceived_eq appended
  simp

private theorem serverStep_clientCertificate_fieldsVerify {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    (phase : state.phase = .clientCertificateVerify)
    (accepted : serverStep config state input = .ok step) :
    step.completion = none ∧ step.state.phase = .clientFinished ∧
      step.state.hello = state.hello ∧ step.state.negotiated = state.negotiated ∧
      step.state.request = state.request ∧ step.state.retry = state.retry := by
  rw [serverStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
  obtain ⟨_, rfl⟩ := appendReceived_eq appended
  simp

private theorem serverStep_clientFinished {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    (phase : state.phase = .clientFinished)
    (accepted : serverStep config state input = .ok step) :
    step.completion.isSome = true ∧ step.state.phase = .complete ∧
      step.state.negotiated.isSome = true ∧ step.state.hello = state.hello ∧
      step.state.request = state.request ∧ step.state.retry = state.retry := by
  rw [serverStep, phase] at accepted
  dsimp only at accepted
  replace accepted := bind_ok_iff.mp accepted
  obtain ⟨message, -, accepted⟩ := accepted
  cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨_, _, _, appended, done⟩ := accepted
  obtain ⟨_, rfl⟩ := appendReceived_eq appended
  obtain ⟨_, _, rfl⟩ := complete_eq done
  simp

/-- The invariant of the states that an endpoint reaches from its start. -/
private def Inv (expected : Option ByteArray) (state : State) : Prop :=
    (expected ≠ none →
      state.phase = .serverHello ∨
      state.phase = .encryptedExtensions ∨
      state.phase = .certificateRequest ∨
      state.phase = .serverCertificate ∨
      state.phase = .serverCertificateVerify ∨
      state.phase = .serverFinished ∨
      state.phase = .complete) ∧
    (expected = none →
      state.phase = .clientHello ∨
      state.phase = .clientCertificate ∨
      state.phase = .clientCertificateVerify ∨
      state.phase = .clientFinished ∨
      state.phase = .complete) ∧
    (expected ≠ none → state.hello.isSome = true) ∧
    (state.phase = .serverHello ∨ state.phase = .clientHello →
      state.negotiated = none ∧ state.request = none ∧ state.peerChain = []) ∧
    (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
      state.hello.isSome = true ∧ state.negotiated.isSome = true) ∧
    (state.phase = .encryptedExtensions ∨ state.phase = .certificateRequest →
      state.request = none ∧ state.peerChain = []) ∧
    (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
      state.phase ≠ .encryptedExtensions → state.phase ≠ .certificateRequest →
      state.request.isSome = true) ∧
    (state.phase = .serverCertificate ∨ state.phase = .clientCertificate →
      state.peerChain = []) ∧
    (state.phase = .clientHello → state.hello.isSome = state.retry.isSome)

private theorem inv {config : Config} {expected : Option ByteArray} {state : State}
    (reached : Reachable config expected state) : Inv expected state := by
  induction reached with
  | clientStart started =>
    simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
    obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
    cases Except.ok.inj same
    obtain ⟨_, rfl⟩ := emit_eq emitted
    simp [Inv, initialState]
  | serverStart started =>
    simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq] at started
    obtain ⟨_, _, _, _, rfl⟩ := started
    simp [Inv, initialState]
  | @clientStep expected state input step prior accepted ih =>
    unfold Inv at ih ⊢
    rcases clientStep_phase accepted with p | p | p | p | p | p | p
    · have e := clientStep_serverHello p accepted
      grind
    · have e := clientStep_encryptedExtensions p accepted
      grind
    · have e := clientStep_certificateRequest p accepted
      grind
    · have e := clientStep_serverCertificate p accepted
      grind
    · have e := clientStep_serverCertificateVerify p accepted
      grind
    · have e := clientStep_serverFinished p accepted
      grind
    · have e := clientStep_complete' p accepted
      grind
  | @serverStep state input step prior accepted ih =>
    unfold Inv at ih ⊢
    rcases serverStep_phase accepted with p | p | p | p
    · have e := serverStep_clientHello p accepted
      grind
    · have e := serverStep_clientCertificate_fields p accepted
      grind
    · have e := serverStep_clientCertificate_fieldsVerify p accepted
      grind
    · have e := serverStep_clientFinished p accepted
      grind

/-- One for a state that saved a retry, zero otherwise. -/
private def bit (state : State) : Nat := if state.retry.isSome = true then 1 else 0

private theorem bit_none {state : State} (none : state.retry = none) : bit state = 0 := by
  simp [bit, none]

private theorem bit_some {state : State} (some : state.retry.isSome = true) : bit state = 1 := by
  simp [bit, some]

private theorem bit_congr {a b : State} (same : b.retry = a.retry) : bit b = bit a := by
  simp [bit, same]

/-- The number of accepted inputs that brings a dialer to each phase. -/
private def Jc (k : Nat) (state : State) : Prop :=
  (state.phase = .serverHello → k = bit state) ∧
  (state.phase = .encryptedExtensions → k = 1 + bit state) ∧
  (state.phase = .certificateRequest → k = 2 + bit state) ∧
  (state.phase = .serverCertificate → k = 3 + bit state) ∧
  (state.phase = .serverCertificateVerify → k = 4 + bit state) ∧
  (state.phase = .serverFinished → k = 5 + bit state) ∧
  (state.phase = .complete → 6 + bit state ≤ k)

/-- The number of accepted inputs that brings a listener to each phase. -/
private def Js (k : Nat) (state : State) : Prop :=
  (state.phase = .clientHello → k = bit state) ∧
  (state.phase = .clientCertificate → k = 1 + bit state) ∧
  (state.phase = .clientCertificateVerify → k = 2 + bit state) ∧
  (state.phase = .clientFinished → k = 3 + bit state) ∧
  (state.phase = .complete → k = 4 + bit state)

private theorem Jc.step {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step} {k : Nat} (before : Jc k state)
    (accepted : clientStep config expected state input = .ok step) : Jc (k + 1) step.state := by
  unfold Jc at before ⊢
  rcases clientStep_phase accepted with p | p | p | p | p | p | p
  · obtain ⟨_, ⟨none, same, _, some, _⟩ | ⟨next, _, _, _, _, retry⟩⟩ :=
      clientStep_serverHello p accepted
    · have zero := bit_none none
      have one := bit_some some
      grind
    · have := bit_congr retry
      grind
  · have e := clientStep_encryptedExtensions p accepted
    have := bit_congr e.2.2.2.2.2.2
    grind
  · have e := clientStep_certificateRequest p accepted
    have := bit_congr e.2.2.2.2.2.2
    grind
  · have e := clientStep_serverCertificate p accepted
    have := bit_congr e.2.2.2.2.2
    grind
  · have e := clientStep_serverCertificateVerify p accepted
    have := bit_congr e.2.2.2.2.2
    grind
  · have e := clientStep_serverFinished p accepted
    have := bit_congr e.2.2.2.2.2
    grind
  · have e := clientStep_complete' p accepted
    grind

private theorem Js.step {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    {k : Nat} (before : Js k state) (accepted : serverStep config state input = .ok step) :
    Js (k + 1) step.state := by
  unfold Js at before ⊢
  rcases serverStep_phase accepted with p | p | p | p
  · obtain ⟨_, ⟨none, same, _, some, _⟩ | ⟨next, _, _, _, _, retry⟩⟩ :=
      serverStep_clientHello p accepted
    · have zero := bit_none none
      have one := bit_some some
      grind
    · have := bit_congr retry
      grind
  · have e := serverStep_clientCertificate_fields p accepted
    have := bit_congr e.2.2.2.2.2
    grind
  · have e := serverStep_clientCertificate_fieldsVerify p accepted
    have := bit_congr e.2.2.2.2.2
    grind
  · have e := serverStep_clientFinished p accepted
    have := bit_congr e.2.2.2.2.2
    grind

/-- A run of accepted dialer inputs stays reachable and counts its inputs. -/
private theorem clientRun {config : Config} {expected : ByteArray} (inputs : List FlightMessage) :
    ∀ (state final : State) (k : Nat), Reachable config (some expected) state → Jc k state →
      inputs.foldlM (fun state input => (clientStep config expected state input).map Step.state)
        state = .ok final →
      Reachable config (some expected) final ∧ Jc (k + inputs.length) final := by
  induction inputs with
  | nil =>
    intro state final k reached counted run
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at run
    subst run
    exact ⟨reached, counted⟩
  | cons input rest ih =>
    intro state final k reached counted run
    rw [List.foldlM_cons] at run
    obtain ⟨middle, one, more⟩ := bind_ok_iff.mp run
    cases accepted : clientStep config expected state input with
    | error error => simp [accepted, Except.map] at one
    | ok step =>
      simp only [accepted, Except.map, Except.ok.injEq] at one
      subst one
      have := ih step.state final (k + 1) (Reachable.clientStep reached accepted)
        (counted.step accepted) more
      rw [List.length_cons, show k + (rest.length + 1) = k + 1 + rest.length by omega]
      exact this

/-- A run of accepted listener inputs stays reachable and counts its inputs. -/
private theorem serverRun {config : Config} (inputs : List FlightMessage) :
    ∀ (state final : State) (k : Nat), Reachable config none state → Js k state →
      inputs.foldlM (fun state input => (serverStep config state input).map Step.state)
        state = .ok final →
      Reachable config none final ∧ Js (k + inputs.length) final := by
  induction inputs with
  | nil =>
    intro state final k reached counted run
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at run
    subst run
    exact ⟨reached, counted⟩
  | cons input rest ih =>
    intro state final k reached counted run
    rw [List.foldlM_cons] at run
    obtain ⟨middle, one, more⟩ := bind_ok_iff.mp run
    cases accepted : serverStep config state input with
    | error error => simp [accepted, Except.map] at one
    | ok step =>
      simp only [accepted, Except.map, Except.ok.injEq] at one
      subst one
      have := ih step.state final (k + 1) (Reachable.serverStep reached accepted)
        (counted.step accepted) more
      rw [List.length_cons, show k + (rest.length + 1) = k + 1 + rest.length by omega]
      exact this

/-- The dialer starts in the wait for ServerHello with no retry. -/
private theorem clientStart_state {config : Config} {start : Step}
    (started : Handshake.clientStart config = .ok start) :
    start.state.phase = .serverHello ∧ start.state.retry = none := by
  simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
  obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
  cases Except.ok.inj same
  obtain ⟨_, rfl⟩ := emit_eq emitted
  simp [initialState]

/-- The listener starts in the wait for ClientHello with no retry. -/
private theorem serverStart_state {config : Config} {start : State}
    (started : Handshake.serverStart config = .ok start) :
    start.phase = .clientHello ∧ start.retry = none := by
  simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
    Except.ok.injEq] at started
  obtain ⟨_, _, _, _, rfl⟩ := started
  simp [initialState]

/-- The retry count of a state, read from the two cases of its saved retry. -/
private theorem bit_eq {state : State} {b : Nat} (zero : state.retry = none → b = 0)
    (one : state.retry ≠ none → b = 1) : bit state = b := by
  cases saved : state.retry with
  | none => rw [bit_none saved, zero saved]
  | some retry => rw [bit_some (by simp [saved]), one (by simp [saved])]

/-- Combined state-machine facts for the QUIC TLS handshake. -/

private theorem reachable_facts :
    -- (1) Every state that an endpoint reaches from its start, by any accepted steps.
    --
    -- `expected` is the peer ID that a dialer expects, and none for a listener.
    (∀ (config : Config) (expected : Option ByteArray) (state : State),
      Reachable config expected state →
        -- A dialer is in a phase of the dialer, a listener in a phase of the listener.
        --
        -- The dialer holds its hello throughout.
        --
        -- Before the hello exchange ends nothing is negotiated, requested or received.
        --
        -- After it the hello and the negotiated parameters are saved.
        --
        -- The request is absent before its phase and saved from it on.
        --
        -- No chain is saved before the peer's Certificate.
        --
        -- A waiting listener holds a hello exactly when it asked for a retry.
        (expected ≠ none →
          state.phase = .serverHello ∨
          state.phase = .encryptedExtensions ∨
          state.phase = .certificateRequest ∨
          state.phase = .serverCertificate ∨
          state.phase = .serverCertificateVerify ∨
          state.phase = .serverFinished ∨
          state.phase = .complete) ∧
        (expected = none →
          state.phase = .clientHello ∨
          state.phase = .clientCertificate ∨
          state.phase = .clientCertificateVerify ∨
          state.phase = .clientFinished ∨
          state.phase = .complete) ∧
        (expected ≠ none → state.hello.isSome = true) ∧
        (state.phase = .serverHello ∨ state.phase = .clientHello →
          state.negotiated = none ∧ state.request = none ∧ state.peerChain = []) ∧
        (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
          state.hello.isSome = true ∧ state.negotiated.isSome = true) ∧
        (state.phase = .encryptedExtensions ∨ state.phase = .certificateRequest →
          state.request = none ∧ state.peerChain = []) ∧
        (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
          state.phase ≠ .encryptedExtensions → state.phase ≠ .certificateRequest →
          state.request.isSome = true) ∧
        (state.phase = .serverCertificate ∨ state.phase = .clientCertificate →
          state.peerChain = []) ∧
        (state.phase = .clientHello → state.hello.isSome = state.retry.isSome)) ∧
    -- (2) An accepted dialer step, from any state: the edge of the phase graph that it takes.
    (∀ (config : Config) (expected : ByteArray) (state : State) (input : FlightMessage)
      (step : Step), clientStep config expected state input = .ok step →
        ((state.phase = .serverHello ∧
            (step.state.phase = .serverHello ∨ step.state.phase = .encryptedExtensions)) ∨
          (state.phase = .encryptedExtensions ∧ step.state.phase = .certificateRequest) ∨
          (state.phase = .certificateRequest ∧ step.state.phase = .serverCertificate) ∨
          (state.phase = .serverCertificate ∧ step.state.phase = .serverCertificateVerify) ∨
          (state.phase = .serverCertificateVerify ∧ step.state.phase = .serverFinished) ∨
          (state.phase = .serverFinished ∧ step.state.phase = .complete) ∨
          -- Once complete, an accepted input changes nothing and sends nothing.
          (state.phase = .complete ∧ step.state = state ∧ step.output = [])) ∧
        -- It reports a completion exactly from the wait for the server Finished.
        (step.completion.isSome = true ↔ state.phase = .serverFinished) ∧
        -- It stays in the wait for ServerHello only without an earlier retry, and saves one.
        (state.phase = .serverHello → step.state.phase = .serverHello →
          state.retry = none ∧ step.state.retry.isSome = true)) ∧
    -- (3) An accepted listener step, from any state: the edge that it takes.
    (∀ (config : Config) (state : State) (input : FlightMessage) (step : Step),
      serverStep config state input = .ok step →
        ((state.phase = .clientHello ∧
            (step.state.phase = .clientHello ∨ step.state.phase = .clientCertificate)) ∨
          (state.phase = .clientCertificate ∧ step.state.phase = .clientCertificateVerify) ∨
          (state.phase = .clientCertificateVerify ∧ step.state.phase = .clientFinished) ∨
          (state.phase = .clientFinished ∧ step.state.phase = .complete)) ∧
        -- It reports a completion exactly from the wait for the client Finished.
        (step.completion.isSome = true ↔ state.phase = .clientFinished) ∧
        -- It stays in the wait for ClientHello only without an earlier retry, and saves one.
        (state.phase = .clientHello → step.state.phase = .clientHello →
          state.retry = none ∧ step.state.retry.isSome = true)) ∧
    -- (4) A complete listener refuses every input.
    (∀ (config : Config) (state : State) (input : FlightMessage), state.phase = .complete →
      ∃ error, serverStep config state input = .error error) ∧
    -- (5) The count of a dialer: the phase after a run of accepted inputs from the start.
    --
    -- `b` is 1 when the final state saved a retry, and 0 otherwise.
    (∀ (config : Config) (expected : ByteArray) (start : Step) (inputs : List FlightMessage)
      (final : State) (b : Nat), clientStart config = .ok start →
        inputs.foldlM (fun state input => (clientStep config expected state input).map Step.state)
          start.state = .ok final →
        (final.retry = none → b = 0) → (final.retry ≠ none → b = 1) →
        Reachable config (some expected) final ∧
        (final.phase = .serverHello → inputs.length = b) ∧
        (final.phase = .encryptedExtensions → inputs.length = 1 + b) ∧
        (final.phase = .certificateRequest → inputs.length = 2 + b) ∧
        (final.phase = .serverCertificate → inputs.length = 3 + b) ∧
        (final.phase = .serverCertificateVerify → inputs.length = 4 + b) ∧
        (final.phase = .serverFinished → inputs.length = 5 + b) ∧
        -- The dialer is complete from its sixth accepted input, or its seventh after a retry.
        (final.phase = .complete → 6 + b ≤ inputs.length)) ∧
    -- (6) The count of a listener, which is complete after exactly four or five inputs.
    (∀ (config : Config) (start : State) (inputs : List FlightMessage) (final : State) (b : Nat),
      serverStart config = .ok start →
        inputs.foldlM (fun state input => (serverStep config state input).map Step.state)
          start = .ok final →
        (final.retry = none → b = 0) → (final.retry ≠ none → b = 1) →
        Reachable config none final ∧
        (final.phase = .clientHello → inputs.length = b) ∧
        (final.phase = .clientCertificate → inputs.length = 1 + b) ∧
        (final.phase = .clientCertificateVerify → inputs.length = 2 + b) ∧
        (final.phase = .clientFinished → inputs.length = 3 + b) ∧
        (final.phase = .complete → inputs.length = 4 + b)) := by
  refine ⟨fun config expected state reached => inv reached, ?_, ?_, ?_, ?_, ?_⟩
  · intro config expected state input step accepted
    rcases clientStep_phase accepted with p | p | p | p | p | p | p
    · have e := clientStep_serverHello p accepted
      grind
    · have e := clientStep_encryptedExtensions p accepted
      grind
    · have e := clientStep_certificateRequest p accepted
      grind
    · have e := clientStep_serverCertificate p accepted
      grind
    · have e := clientStep_serverCertificateVerify p accepted
      grind
    · have e := clientStep_serverFinished p accepted
      grind
    · have e := clientStep_complete' p accepted
      grind
  · intro config state input step accepted
    rcases serverStep_phase accepted with p | p | p | p
    · have e := serverStep_clientHello p accepted
      grind
    · have e := serverStep_clientCertificate_fields p accepted
      grind
    · have e := serverStep_clientCertificate_fieldsVerify p accepted
      grind
    · have e := serverStep_clientFinished p accepted
      grind
  · intro config state input p
    cases run : serverStep config state input with
    | error error => exact ⟨error, rfl⟩
    | ok step =>
      have := serverStep_phase run
      grind
  · intro config expected start inputs final b started run zero one
    have first := clientStart_state started
    have counted : Jc 0 start.state := by
      have := bit_none first.2
      unfold Jc
      grind
    obtain ⟨reached, counted⟩ := clientRun inputs start.state final 0
      (Reachable.clientStart started) counted run
    rw [Nat.zero_add] at counted
    rw [← bit_eq zero one]
    exact ⟨reached, counted⟩
  · intro config start inputs final b started run zero one
    have first := serverStart_state started
    have counted : Js 0 start := by
      have := bit_none first.2
      unfold Js
      grind
    obtain ⟨reached, counted⟩ := serverRun inputs start final 0
      (Reachable.serverStart started) counted run
    rw [Nat.zero_add] at counted
    rw [← bit_eq zero one]
    exact ⟨reached, counted⟩

/-! ## Public state-machine theorems -/

/-- Every reachable handshake state satisfies the role-phase and saved-field invariants. -/
theorem Reachable.invariant {config : Config} {expected : Option ByteArray} {state : State}
    -- The state is reached from a valid start by accepted steps.
    (h : Reachable config expected state) :
    -- A dialer stays in dialer phases,
    (expected ≠ none →
      state.phase = .serverHello ∨ state.phase = .encryptedExtensions ∨
      state.phase = .certificateRequest ∨ state.phase = .serverCertificate ∨
      state.phase = .serverCertificateVerify ∨ state.phase = .serverFinished ∨
      state.phase = .complete) ∧
    -- a listener stays in listener phases,
    (expected = none →
      state.phase = .clientHello ∨ state.phase = .clientCertificate ∨
      state.phase = .clientCertificateVerify ∨ state.phase = .clientFinished ∨
      state.phase = .complete) ∧
    -- a dialer always holds its ClientHello,
    (expected ≠ none → state.hello.isSome = true) ∧
    -- before hello finishes, nothing is negotiated, requested, or received,
    (state.phase = .serverHello ∨ state.phase = .clientHello →
      state.negotiated = none ∧ state.request = none ∧ state.peerChain = []) ∧
    -- after hello finishes, hello and negotiated parameters are saved,
    (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
      state.hello.isSome = true ∧ state.negotiated.isSome = true) ∧
    -- before CertificateRequest finishes, request and peer chain are absent,
    (state.phase = .encryptedExtensions ∨ state.phase = .certificateRequest →
      state.request = none ∧ state.peerChain = []) ∧
    -- after CertificateRequest, the request is saved,
    (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
      state.phase ≠ .encryptedExtensions → state.phase ≠ .certificateRequest →
      state.request.isSome = true) ∧
    -- before peer Certificate, no peer chain is saved,
    (state.phase = .serverCertificate ∨ state.phase = .clientCertificate →
      state.peerChain = []) ∧
    -- and a waiting listener holds a hello exactly when it sent a retry.
    (state.phase = .clientHello → state.hello.isSome = state.retry.isSome) :=
  reachable_facts.1 config expected state h

/-- Every accepted dialer step follows the dialer phase graph and completion/retry rules. -/
theorem clientStep_phase_graph {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step}
    -- The dialer accepts the input and moves to `step`.
    (h : clientStep config expected state input = .ok step) :
    -- The transition follows an allowed dialer edge (or is a no-op once complete),
    ((state.phase = .serverHello ∧
        (step.state.phase = .serverHello ∨ step.state.phase = .encryptedExtensions)) ∨
      (state.phase = .encryptedExtensions ∧ step.state.phase = .certificateRequest) ∨
      (state.phase = .certificateRequest ∧ step.state.phase = .serverCertificate) ∨
      (state.phase = .serverCertificate ∧ step.state.phase = .serverCertificateVerify) ∨
      (state.phase = .serverCertificateVerify ∧ step.state.phase = .serverFinished) ∨
      (state.phase = .serverFinished ∧ step.state.phase = .complete) ∨
      (state.phase = .complete ∧ step.state = state ∧ step.output = [])) ∧
    -- completion is reported exactly when leaving `serverFinished`,
    (step.completion.isSome = true ↔ state.phase = .serverFinished) ∧
    -- and staying in `serverHello` requires no prior retry and records one.
    (state.phase = .serverHello → step.state.phase = .serverHello →
      state.retry = none ∧ step.state.retry.isSome = true) :=
  reachable_facts.2.1 config expected state input step h

/-- Every accepted listener step follows the listener phase graph and completion/retry rules. -/
theorem serverStep_phase_graph {config : Config} {state : State} {input : FlightMessage}
    {step : Step}
    -- The listener accepts the input and moves to `step`.
    (h : serverStep config state input = .ok step) :
    -- The transition follows an allowed listener edge,
    ((state.phase = .clientHello ∧
        (step.state.phase = .clientHello ∨ step.state.phase = .clientCertificate)) ∨
      (state.phase = .clientCertificate ∧ step.state.phase = .clientCertificateVerify) ∨
      (state.phase = .clientCertificateVerify ∧ step.state.phase = .clientFinished) ∨
      (state.phase = .clientFinished ∧ step.state.phase = .complete)) ∧
    -- completion is reported exactly when leaving `clientFinished`,
    (step.completion.isSome = true ↔ state.phase = .clientFinished) ∧
    -- and staying in `clientHello` requires no prior retry and records one.
    (state.phase = .clientHello → step.state.phase = .clientHello →
      state.retry = none ∧ step.state.retry.isSome = true) :=
  reachable_facts.2.2.1 config state input step h

/-- A complete listener rejects every further input. -/
theorem serverStep_error_of_complete {config : Config} {state : State} {input : FlightMessage}
    -- The listener has already completed the handshake.
    (h : state.phase = .complete) :
    -- Every further input returns an error.
    ∃ error, serverStep config state input = .error error :=
  reachable_facts.2.2.2.1 config state input h

/-- A dialer run reaches a state whose phase fixes the accepted-input count up to one retry. -/
theorem clientRun_length_of_phase {config : Config} {expected : ByteArray} {start : Step}
    {inputs : List FlightMessage} {final : State} {b : Nat}
    -- The dialer starts from `start`.
    (hStart : clientStart config = .ok start)
    -- The dialer accepts all inputs in order to reach `final`.
    (hRun : inputs.foldlM (fun state input =>
      (clientStep config expected state input).map Step.state)
      start.state = .ok final)
    -- `b` is 0 when no retry was recorded,
    (hZero : final.retry = none → b = 0)
    -- and 1 when a retry was recorded.
    (hOne : final.retry ≠ none → b = 1) :
    -- The final state is reachable, and its phase determines the input count.
    Reachable config (some expected) final ∧
    (final.phase = .serverHello → inputs.length = b) ∧
    (final.phase = .encryptedExtensions → inputs.length = 1 + b) ∧
    (final.phase = .certificateRequest → inputs.length = 2 + b) ∧
    (final.phase = .serverCertificate → inputs.length = 3 + b) ∧
    (final.phase = .serverCertificateVerify → inputs.length = 4 + b) ∧
    (final.phase = .serverFinished → inputs.length = 5 + b) ∧
    (final.phase = .complete → 6 + b ≤ inputs.length) :=
  reachable_facts.2.2.2.2.1 config expected start inputs final b hStart hRun hZero hOne

/-- A listener run reaches a reachable state whose phase fixes the exact accepted-input count. -/
theorem serverRun_length_of_phase {config : Config} {start : State}
    {inputs : List FlightMessage} {final : State} {b : Nat}
    -- The listener starts from `start`.
    (hStart : serverStart config = .ok start)
    -- The listener accepts all inputs in order to reach `final`.
    (hRun : inputs.foldlM (fun state input => (serverStep config state input).map Step.state)
      start = .ok final)
    -- `b` is 0 when no retry was recorded,
    (hZero : final.retry = none → b = 0)
    -- and 1 when a retry was recorded.
    (hOne : final.retry ≠ none → b = 1) :
    -- The final state is reachable, and its phase determines the exact input count.
    Reachable config none final ∧
    (final.phase = .clientHello → inputs.length = b) ∧
    (final.phase = .clientCertificate → inputs.length = 1 + b) ∧
    (final.phase = .clientCertificateVerify → inputs.length = 2 + b) ∧
    (final.phase = .clientFinished → inputs.length = 3 + b) ∧
    (final.phase = .complete → inputs.length = 4 + b) :=
  reachable_facts.2.2.2.2.2 config start inputs final b hStart hRun hZero hOne

end EthLib.Networking.Quic.Tls.Handshake
