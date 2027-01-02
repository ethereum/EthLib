module

public import EthLib.Networking.Proofs.Quic.Tls.Handshake

/-!
# Proofs: reachable states and phase graph of the QUIC TLS handshake

Every reachable dialer or listener state stays in its role's phases.

Its phase fixes which saved handshake fields are present.

Each accepted step follows the phase graph of RFC 9846 Appendix A, cut to EthLib's handshake.

A retry step requires that no HelloRetryRequest is saved, and a saved one stays saved.

So a run takes at most one, as RFC 9846 §4.2.4 requires of the dialer.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open EthLib.Base EthLib.Networking.Quic.Tls

/-- Starting the key schedule sets the negotiated parameters only. -/
theorem negotiate_eq {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (done : negotiate state suite group shared = .ok after) :
    ∃ negotiated, after = { state with negotiated := some negotiated } := by
  delta negotiate at done
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, rfl⟩ := done
  exact ⟨_, rfl⟩

/-- Completion sets the phase and the negotiated parameters, and reports a result. -/
theorem complete_eq {config : Config} {expected : Option ByteArray} {state : State}
    {output : List FlightMessage} {step : Step}
    (done : complete config expected state output = .ok step) :
    ∃ negotiated completion,
      step = { state := { state with phase := .complete, negotiated := some negotiated }
               output := output, completion := some completion } := by
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, _, _, rfl⟩ := done
  exact ⟨_, _, rfl⟩

/-- A retry requires that none is saved, and it saves the retry and a ClientHello. -/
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
    -- The dialer accepts ServerHello.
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
    -- With or without a saved retry, the step appends ServerHello and negotiates.
    cases retry <;> dsimp only at accepted <;>
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted <;>
      aesop (add safe forward [appendReceived_eq, negotiate_eq])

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
  obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
  obtain ⟨_, _, _, _, rfl⟩ := serverBoundary_eq boundary
  obtain ⟨_, -, rfl⟩ := emit_eq certified
  obtain rfl := sendCertificateVerify_eq verified
  obtain rfl := sendFinished_eq final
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
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _⟩, sent, _, done, _, _, ⟨_, _⟩, extended, _, _, ⟨_, _⟩,
    requested, ⟨_, _⟩, certified, _, _, ⟨_, _⟩, verified, ⟨_, _⟩, finished, _, boundary, rfl⟩ :=
    accepted
  obtain ⟨_, -, rfl⟩ := emit_eq sent
  obtain ⟨_, rfl⟩ := negotiate_eq done
  obtain ⟨_, -, rfl⟩ := emit_eq extended
  obtain ⟨_, -, rfl⟩ := emit_eq requested
  obtain ⟨_, -, rfl⟩ := emit_eq certified
  obtain rfl := sendCertificateVerify_eq verified
  obtain rfl := sendFinished_eq finished
  obtain ⟨_, _, _, _, rfl⟩ := serverBoundary_eq boundary
  simp

/-- ClientHello: one retry request that keeps the phase, or the whole server flight. -/
private theorem serverClientHello_effect {config : Config} {state : State} {hello : ClientHello}
    {input : FlightMessage} {step : Step}
    -- The listener accepts ClientHello.
    (accepted : serverClientHello config state hello input = .ok step) :
    -- No completion is reported, and the state retries or waits for the client Certificate.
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
    obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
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
      obtain ⟨_, -, rfl⟩ := emit_eq emitted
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
    obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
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
    -- The dialer accepts the input.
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

/-- A dialer waiting for ServerHello retries once or negotiates. -/
private theorem clientStep_serverHello {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The dialer is waiting for ServerHello.
    (phase : state.phase = .serverHello)
    -- The dialer accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- No completion is reported, and it retries or waits for EncryptedExtensions.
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

/-- A dialer waiting for EncryptedExtensions moves on and saves nothing. -/
private theorem clientStep_encryptedExtensions {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The dialer is waiting for EncryptedExtensions.
    (phase : state.phase = .encryptedExtensions)
    -- The dialer accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- No completion is reported, and it waits for CertificateRequest.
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

/-- A dialer waiting for CertificateRequest saves it and moves on. -/
private theorem clientStep_certificateRequest {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The dialer is waiting for CertificateRequest.
    (phase : state.phase = .certificateRequest)
    -- The dialer accepts the input.
    (accepted : clientStep config expected state input = .ok step) :
    -- It saves the request and waits for the server Certificate.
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

/-- The server Certificate moves a dialer on; its hello, parameters, request and retry stay. -/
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
  obtain rfl := receiveCertificate_eq received
  obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
  simp

/-- The server CertificateVerify moves a dialer on; its hello, parameters, request, retry stay. -/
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
  obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
  simp

/-- A dialer waiting for the server Finished completes. -/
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

/-- A complete dialer changes nothing on an accepted input. -/
private theorem clientStep_of_complete {config : Config} {expected : ByteArray}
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

/-- A listener waiting for ClientHello asks for a retry once or sends its flight. -/
private theorem serverStep_clientHello {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    -- The listener is waiting for ClientHello.
    (phase : state.phase = .clientHello)
    -- The listener accepts the input.
    (accepted : serverStep config state input = .ok step) :
    -- No completion is reported, and it retries or waits for the client Certificate.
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

/-- The client Certificate moves a listener on; its hello, parameters, request and retry stay. -/
private theorem serverStep_clientCertificate_effect {config : Config} {state : State}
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
  obtain rfl := receiveCertificate_eq received
  obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
  simp

/-- The client CertificateVerify moves a listener on; its hello, parameters, request, retry stay. -/
private theorem serverStep_clientCertificateVerify_effect {config : Config} {state : State}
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
  obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
  simp

/-- A listener waiting for the client Finished completes. -/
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
  obtain ⟨_, -, rfl⟩ := appendReceived_eq appended
  obtain ⟨_, _, rfl⟩ := complete_eq done
  simp

/-! ## Public state-machine theorems -/

/-- Every reachable handshake state stays in its role's phases, which fix most saved fields. -/
theorem Reachable.invariant {config : Config} {expected : Option ByteArray} {state : State}
    -- The state is reached from a start by accepted steps.
    (reached : Reachable config expected state) :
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
    -- while it waits for the peer's hello, nothing is negotiated, requested or received,
    (state.phase = .serverHello ∨ state.phase = .clientHello →
      state.negotiated = none ∧ state.request = none ∧ state.peerChain = []) ∧
    -- after that wait, the ClientHello and the negotiated parameters are saved,
    (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
      state.hello.isSome = true ∧ state.negotiated.isSome = true) ∧
    -- until CertificateRequest arrives, no request and no peer chain are saved,
    (state.phase = .encryptedExtensions ∨ state.phase = .certificateRequest →
      state.request = none ∧ state.peerChain = []) ∧
    -- from then on, the request is saved,
    (state.phase ≠ .serverHello → state.phase ≠ .clientHello →
      state.phase ≠ .encryptedExtensions → state.phase ≠ .certificateRequest →
      state.request.isSome = true) ∧
    -- before the peer's Certificate, no peer chain is saved,
    (state.phase = .serverCertificate ∨ state.phase = .clientCertificate →
      state.peerChain = []) ∧
    -- and a waiting listener holds a ClientHello exactly when it sent a HelloRetryRequest.
    (state.phase = .clientHello → state.hello.isSome = state.retry.isSome) := by
  induction reached with
  | clientStart started =>
    simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
    obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
    cases Except.ok.inj same
    obtain ⟨_, -, rfl⟩ := emit_eq emitted
    simp [initialState]
  | serverStart started =>
    simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq] at started
    obtain ⟨_, _, _, _, rfl⟩ := started
    simp [initialState]
  | @clientStep expected state input step prior accepted ih =>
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
    · have e := clientStep_of_complete p accepted
      grind
  | @serverStep state input step prior accepted ih =>
    rcases serverStep_phase accepted with p | p | p | p
    · have e := serverStep_clientHello p accepted
      grind
    · have e := serverStep_clientCertificate_effect p accepted
      grind
    · have e := serverStep_clientCertificateVerify_effect p accepted
      grind
    · have e := serverStep_clientFinished p accepted
      grind

/-- Every accepted dialer step follows a path of the client graph of RFC 9846 Appendix A.1.

The path goes from one receive state to the next.

The one exception is a complete dialer, which accepts a ticket and changes nothing.

This holds for every state, reachable or not. -/
theorem clientStep_phase_graph {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step}
    -- The dialer accepts the input with the result `step`.
    (accepted : clientStep config expected state input = .ok step) :
    -- The step moves along the dialer's phase graph,
    ((state.phase = .serverHello ∧
        (step.state.phase = .serverHello ∨ step.state.phase = .encryptedExtensions)) ∨
      (state.phase = .encryptedExtensions ∧ step.state.phase = .certificateRequest) ∨
      (state.phase = .certificateRequest ∧ step.state.phase = .serverCertificate) ∨
      (state.phase = .serverCertificate ∧ step.state.phase = .serverCertificateVerify) ∨
      (state.phase = .serverCertificateVerify ∧ step.state.phase = .serverFinished) ∨
      (state.phase = .serverFinished ∧ step.state.phase = .complete) ∨
      -- or, once complete, changes nothing and sends nothing,
      (state.phase = .complete ∧ step.state = state ∧ step.output = [])) ∧
    -- it reports a completion when it leaves the wait for the server Finished,
    (state.phase = .serverFinished → step.completion.isSome = true) ∧
    -- it stays in the wait for ServerHello only on a first HelloRetryRequest, and saves it,
    (state.phase = .serverHello → step.state.phase = .serverHello →
      state.retry = none ∧ step.state.retry.isSome = true) ∧
    -- and it keeps a saved HelloRetryRequest.
    (state.retry.isSome = true → step.state.retry = state.retry) := by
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
  · have e := clientStep_of_complete p accepted
    grind

/-- Every accepted listener step follows a path of the server graph of RFC 9846 Appendix A.2.

The path goes from one receive state to the next.

This holds for every state, reachable or not; a complete listener accepts no input. -/
theorem serverStep_phase_graph {config : Config} {state : State} {input : FlightMessage}
    {step : Step}
    -- The listener accepts the input with the result `step`.
    (accepted : serverStep config state input = .ok step) :
    -- The step moves along the listener's phase graph,
    ((state.phase = .clientHello ∧
        (step.state.phase = .clientHello ∨ step.state.phase = .clientCertificate)) ∨
      (state.phase = .clientCertificate ∧ step.state.phase = .clientCertificateVerify) ∨
      (state.phase = .clientCertificateVerify ∧ step.state.phase = .clientFinished) ∨
      (state.phase = .clientFinished ∧ step.state.phase = .complete)) ∧
    -- it reports a completion when it leaves the wait for the client Finished,
    (state.phase = .clientFinished → step.completion.isSome = true) ∧
    -- it stays in the wait for ClientHello only when it sends a first HelloRetryRequest,
    (state.phase = .clientHello → step.state.phase = .clientHello →
      state.retry = none ∧ step.state.retry.isSome = true) ∧
    -- and it keeps a saved HelloRetryRequest.
    (state.retry.isSome = true → step.state.retry = state.retry) := by
  rcases serverStep_phase accepted with p | p | p | p
  · have e := serverStep_clientHello p accepted
    grind
  · have e := serverStep_clientCertificate_effect p accepted
    grind
  · have e := serverStep_clientCertificateVerify_effect p accepted
    grind
  · have e := serverStep_clientFinished p accepted
    grind

end EthLib.Networking.Quic.Tls.Handshake
