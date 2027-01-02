module

public import EthLib.Networking.Quic.Tls.Handshake
import EthLib.Networking.Proofs.Quic.Tls.Reachable

/-!
# Proofs: transcripts of handshake runs

A dialer or listener transcript is the [RFC 9846 §4.1][transcript] transcript of its messages.

These are the messages it received and sent, in order, a HelloRetryRequest included.

A complete dialer reads tickets outside the transcript, so it records nothing more.

[transcript]: https://www.rfc-editor.org/rfc/rfc9846#section-4.1
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open EthLib.Base EthLib.Networking.Quic.Tls

/-! ## The transcript along the steps -/

/-- Appending one message, then the others, appends the whole list. -/
private theorem foldlM_append_cons {start middle after : Transcript} {message : ByteArray}
    {others : List ByteArray} (first : start.append message = .ok middle)
    (rest : others.foldlM Transcript.append middle = .ok after) :
    (message :: others).foldlM Transcript.append start = .ok after := by
  rw [List.foldlM_cons, first]
  exact rest

/-- Sending CertificateVerify appends its bytes to the transcript and changes nothing else. -/
private theorem sendCertificateVerify_transcript {config : Config} {server : Bool}
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    (done : sendCertificateVerify config server offered state = .ok (after, output)) :
    ∃ transcript, state.transcript.append output.data = .ok transcript ∧
      after = { state with transcript } := by
  simp only [sendCertificateVerify, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  exact emit_eq emitted

/-- Sending Finished appends its bytes to the transcript and changes nothing else. -/
private theorem sendFinished_transcript {server : Bool} {state after : State}
    {output : FlightMessage}
    (done : sendFinished server state = .ok (after, output)) :
    ∃ transcript, state.transcript.append output.data = .ok transcript ∧
      after = { state with transcript } := by
  simp only [sendFinished, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  exact emit_eq emitted

/-- A retry: the HelloRetryRequest, then the second ClientHello. -/
private theorem clientRetry_transcript {config : Config} {state : State} {hello : ClientHello}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (accepted : clientRetry config state hello server input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rw [clientRetry] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨group, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  cases group with
  | none =>
    dsimp only at accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨⟨after, message⟩, emitted, accepted⟩ := bind_ok_iff.mp accepted
    dsimp only at accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    obtain ⟨t2, h2, rfl⟩ := emit_eq emitted
    cases Except.ok.inj accepted
    exact foldlM_append_cons h1 (foldlM_append_cons h2 rfl)
  | some group =>
    dsimp only at accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨⟨after, message⟩, emitted, accepted⟩ := bind_ok_iff.mp accepted
    dsimp only at accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    obtain ⟨t2, h2, rfl⟩ := emit_eq emitted
    cases Except.ok.inj accepted
    exact foldlM_append_cons h1 (foldlM_append_cons h2 rfl)

/-- ServerHello: a retry and the second ClientHello, or ServerHello alone. -/
private theorem clientServerHello_transcript {config : Config} {state : State}
    {server : ServerHello} {input : FlightMessage} {step : Step}
    (accepted : clientServerHello config state server input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  obtain ⟨phase, transcript, saved, retry, negotiated, peerChain, request⟩ := state
  rw [clientServerHello] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  by_cases random : server.random = retryRandom
  · rw [ite_eq_left random] at accepted
    exact clientRetry_transcript accepted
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
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, appended, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, done, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
      obtain ⟨_, rfl⟩ := negotiate_eq done
      cases Except.ok.inj accepted
      exact foldlM_append_cons h1 rfl
    | some retry =>
      dsimp only at accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, appended, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, done, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
      obtain ⟨_, rfl⟩ := negotiate_eq done
      cases Except.ok.inj accepted
      exact foldlM_append_cons h1 rfl

/-- EncryptedExtensions appends its input only. -/
private theorem clientEncryptedExtensions_transcript {state : State} {extensions : List Extension}
    {input : FlightMessage} {step : Step}
    (accepted : clientEncryptedExtensions state extensions input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rw [clientEncryptedExtensions] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, appended, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
  cases Except.ok.inj accepted
  exact foldlM_append_cons h1 rfl

/-- CertificateRequest appends its input only. -/
private theorem clientCertificateRequest_transcript {config : Config} {state : State}
    {request : CertificateRequest} {input : FlightMessage} {step : Step}
    (accepted : clientCertificateRequest config state request input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rw [clientCertificateRequest] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, appended, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
  cases Except.ok.inj accepted
  exact foldlM_append_cons h1 rfl

/-- Server Finished, then the client Certificate, CertificateVerify and Finished. -/
private theorem clientFinished_transcript {config : Config} {expected : ByteArray} {state : State}
    {value : ByteArray} {input : FlightMessage} {step : Step}
    (accepted : clientFinished config expected state value input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, bounded, boundary, request, _, offered, _,
    ⟨sent, certificate⟩, certified, ⟨signed, cv⟩, verified, ⟨finished, last⟩, final, done⟩ :=
    accepted
  obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
  obtain ⟨_, _, _, _, rfl⟩ := serverBoundary_eq boundary
  obtain ⟨t2, h2, rfl⟩ := emit_eq certified
  obtain ⟨t3, h3, rfl⟩ := sendCertificateVerify_transcript verified
  obtain ⟨t4, h4, rfl⟩ := sendFinished_transcript final
  obtain ⟨_, _, rfl⟩ := complete_eq done
  exact foldlM_append_cons h1 (foldlM_append_cons h2
    (foldlM_append_cons h3 (foldlM_append_cons h4 rfl)))

/-- The server flight: its six messages, in the order sent. -/
private theorem serverFlight_transcript {config : Config} {state : State} {hello : ClientHello}
    {suite group : Wire.CodePoint} {share : KeyShareEntry} {step : Step}
    (accepted : serverFlight config state hello suite group share = .ok step) :
    (step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rw [serverFlight] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨⟨s1, sh⟩, e1, accepted⟩ := bind_ok_iff.mp accepted
  dsimp only at accepted
  obtain ⟨s2, negotiated, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨⟨s3, ee⟩, e2, accepted⟩ := bind_ok_iff.mp accepted
  dsimp only at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨⟨s4, cr⟩, e3, accepted⟩ := bind_ok_iff.mp accepted
  dsimp only at accepted
  obtain ⟨⟨s5, certificate⟩, e4, accepted⟩ := bind_ok_iff.mp accepted
  dsimp only at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨⟨s6, cv⟩, e5, accepted⟩ := bind_ok_iff.mp accepted
  dsimp only at accepted
  obtain ⟨⟨s7, sf⟩, e6, accepted⟩ := bind_ok_iff.mp accepted
  dsimp only at accepted
  obtain ⟨s8, boundary, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨t1, h1, rfl⟩ := emit_eq e1
  obtain ⟨_, rfl⟩ := negotiate_eq negotiated
  obtain ⟨t2, h2, rfl⟩ := emit_eq e2
  obtain ⟨t3, h3, rfl⟩ := emit_eq e3
  obtain ⟨t4, h4, rfl⟩ := emit_eq e4
  obtain ⟨t5, h5, rfl⟩ := sendCertificateVerify_transcript e5
  obtain ⟨t6, h6, rfl⟩ := sendFinished_transcript e6
  obtain ⟨_, _, _, _, rfl⟩ := serverBoundary_eq boundary
  cases Except.ok.inj accepted
  exact foldlM_append_cons h1 (foldlM_append_cons h2 (foldlM_append_cons h3
    (foldlM_append_cons h4 (foldlM_append_cons h5 (foldlM_append_cons h6 rfl)))))

/-- ClientHello, then the server flight or a HelloRetryRequest. -/
private theorem serverClientHello_transcript {config : Config} {state : State} {hello : ClientHello}
    {input : FlightMessage} {step : Step}
    (accepted : serverClientHello config state hello input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  obtain ⟨phase, transcript, saved, retry, negotiated, peerChain, request⟩ := state
  rw [serverClientHello] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  cases retry with
  | none =>
    dsimp only at accepted
    obtain ⟨middle, appended, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    generalize List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      exact foldlM_append_cons h1 (serverFlight_transcript accepted)
    | none =>
      dsimp only at accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨⟨after, message⟩, emitted, accepted⟩ := bind_ok_iff.mp accepted
      dsimp only at accepted
      obtain ⟨t2, h2, rfl⟩ := emit_eq emitted
      cases Except.ok.inj accepted
      exact foldlM_append_cons h1 (foldlM_append_cons h2 rfl)
  | some retry =>
    dsimp only at accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    generalize List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      exact foldlM_append_cons h1 (serverFlight_transcript accepted)
    | none =>
      dsimp only at accepted
      obtain ⟨_, first, accepted⟩ := bind_ok_iff.mp accepted
      have empty := ensure_ok_iff.mp first
      simp at empty

/-- An accepted step of a dialer that is not complete appends its input, then its outputs. -/
private theorem clientStep_transcript {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step}
    (accepted : clientStep config expected state input = .ok step)
    (live : state.phase ≠ .complete) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rcases (clientStep_phase_graph accepted).1 with ⟨phase, -⟩ | ⟨phase, -⟩ | ⟨phase, -⟩ |
    ⟨phase, -⟩ | ⟨phase, -⟩ | ⟨phase, -⟩ | ⟨phase, -⟩
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientServerHello_transcript accepted
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientEncryptedExtensions_transcript accepted
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientCertificateRequest_transcript accepted
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, received, _, appended, rfl⟩ := accepted
    rw [receiveCertificate_eq received] at appended
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    exact foldlM_append_cons h1 rfl
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    exact foldlM_append_cons h1 rfl
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientFinished_transcript accepted
  · exact absurd phase live

/-- An accepted step of a listener appends its input, then its outputs. -/
private theorem serverStep_transcript {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    (accepted : serverStep config state input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rcases (serverStep_phase_graph accepted).1 with ⟨phase, -⟩ | ⟨phase, -⟩ | ⟨phase, -⟩ | ⟨phase, -⟩
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact serverClientHello_transcript accepted
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, received, _, appended, rfl⟩ := accepted
    rw [receiveCertificate_eq received] at appended
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    exact foldlM_append_cons h1 rfl
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    exact foldlM_append_cons h1 rfl
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff] at accepted
    obtain ⟨_, _, _, appended, done⟩ := accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_eq appended
    obtain ⟨_, _, rfl⟩ := complete_eq done
    exact foldlM_append_cons h1 rfl

/-- The dialer starts with its ClientHello as the whole transcript. -/
private theorem clientStart_transcript {config : Config} {start : Step}
    (started : Handshake.clientStart config = .ok start) :
    transcript (start.output.map (·.data)) = .ok start.state.transcript := by
  simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
  obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
  cases Except.ok.inj same
  obtain ⟨t1, h1, rfl⟩ := emit_eq emitted
  exact foldlM_append_cons h1 rfl

/-- The listener starts with the empty transcript. -/
private theorem serverStart_transcript {config : Config} {start : State}
    (started : Handshake.serverStart config = .ok start) :
    start.transcript = {} := by
  simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
    Except.ok.injEq] at started
  obtain ⟨_, _, _, _, rfl⟩ := started
  rfl

/-! ## Runs of an endpoint -/

/-- More messages extend a transcript from where it stands. -/
private theorem transcript_append {messages more : List ByteArray} {middle after : Transcript}
    (built : transcript messages = .ok middle)
    (extended : more.foldlM Transcript.append middle = .ok after) :
    transcript (messages ++ more) = .ok after := by
  show (messages ++ more).foldlM Transcript.append {} = .ok after
  rw [List.foldlM_append]
  exact bind_ok_iff.mpr ⟨middle, built, extended⟩

/-- Along a run of accepted dialer steps the transcript is that of the messages so far. -/
private theorem clientRun {config : Config} {expected : ByteArray} (inputs : List FlightMessage) :
    -- For any starting state and history, an accepted run preserves the transcript invariant.
    ∀ (state final : State) (history done : List ByteArray),
      -- The starting state holds the transcript of `history`.
      transcript history = .ok state.transcript →
      -- Each step succeeds and appends its messages to the history.
      inputs.foldlM (fun (acc : State × List ByteArray) input =>
        (clientStep config expected acc.1 input).map fun step =>
          (step.state, if acc.1.phase = .complete then acc.2
            else acc.2 ++ input.data :: step.output.map (·.data))) (state, history) =
        .ok (final, done) →
      -- The recorded messages produce the final transcript.
      transcript done = .ok final.transcript := by
  induction inputs with
  | nil =>
    intro state final history done inv run
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact inv
  | cons input rest ih =>
    intro state final history done inv run
    rw [List.foldlM_cons] at run
    obtain ⟨middle, one, more⟩ := bind_ok_iff.mp run
    cases accepted : clientStep config expected state input with
    | error error => simp [accepted, Except.map] at one
    | ok step =>
      simp only [accepted, Except.map, Except.ok.injEq] at one
      subst one
      refine ih _ final _ done ?_ more
      split
      · next phase =>
        -- A complete dialer reads a ticket and keeps its state.
        have graph := (clientStep_phase_graph accepted).1
        simp only [phase, reduceCtorEq, false_and, false_or, true_and] at graph
        rw [graph.1]
        exact inv
      · next phase => exact transcript_append inv (clientStep_transcript accepted phase)

/-- Along a run of accepted listener steps the transcript is that of the messages so far. -/
private theorem serverRun {config : Config} (inputs : List FlightMessage) :
    -- For any starting state and history, an accepted run preserves the transcript invariant.
    ∀ (state final : State) (history done : List ByteArray),
      -- The starting state holds the transcript of `history`.
      transcript history = .ok state.transcript →
      -- Each step succeeds and appends its messages to the history.
      inputs.foldlM (fun (acc : State × List ByteArray) input =>
        (serverStep config acc.1 input).map fun step =>
          (step.state, acc.2 ++ input.data :: step.output.map (·.data))) (state, history) =
        .ok (final, done) →
      -- The recorded messages produce the final transcript.
      transcript done = .ok final.transcript := by
  induction inputs with
  | nil =>
    intro state final history done inv run
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact inv
  | cons input rest ih =>
    intro state final history done inv run
    rw [List.foldlM_cons] at run
    obtain ⟨middle, one, more⟩ := bind_ok_iff.mp run
    cases accepted : serverStep config state input with
    | error error => simp [accepted, Except.map] at one
    | ok step =>
      simp only [accepted, Except.map, Except.ok.injEq] at one
      subst one
      exact ih _ final _ done (transcript_append inv (serverStep_transcript accepted)) more

/-- A dialer's transcript equals the transcript of its ordered sent and received messages. -/
theorem transcript_eq_of_clientRun (config : Config) (expected : ByteArray) (start : Step)
    (inputs : List FlightMessage) (final : State) (history : List ByteArray)
    -- The dialer starts successfully.
    (started : Handshake.clientStart config = .ok start)
    -- The dialer accepts each input in order, recording messages until completion.
    (run : inputs.foldlM (fun (acc : State × List ByteArray) input =>
      (clientStep config expected acc.1 input).map fun step =>
        (step.state, if acc.1.phase = .complete then acc.2
          else acc.2 ++ input.data :: step.output.map (·.data)))
      (start.state, start.output.map (·.data)) = .ok (final, history)) :
    -- The recorded message history produces the dialer's final transcript.
    transcript history = .ok final.transcript :=
  clientRun inputs start.state final _ history (clientStart_transcript started) run

/-- A listener's transcript equals the transcript of its ordered sent and received messages. -/
theorem transcript_eq_of_serverRun (config : Config) (start : State)
    (inputs : List FlightMessage) (final : State) (history : List ByteArray)
    -- The listener starts successfully.
    (started : Handshake.serverStart config = .ok start)
    -- The listener accepts each input in order, recording each received and sent message.
    (run : inputs.foldlM (fun (acc : State × List ByteArray) input =>
      (serverStep config acc.1 input).map fun step =>
        (step.state, acc.2 ++ input.data :: step.output.map (·.data)))
      (start, []) = .ok (final, history)) :
    -- The recorded message history produces the listener's final transcript.
    transcript history = .ok final.transcript := by
  refine serverRun inputs start final [] history ?_ run
  rw [serverStart_transcript started]
  rfl

end EthLib.Networking.Quic.Tls.Handshake
