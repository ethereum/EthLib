module

public import EthLib.Networking.Quic.Tls.Handshake
public import EthLib.Networking.Quic.Tls.Transcript
import EthLib.Networking.Proofs.Quic.Tls.Handshake
import EthLib.Networking.Proofs.Quic.Tls.Messages
import EthLib.Networking.Proofs.Quic.Tls.Transcript
import EthLib.Networking.Proofs.Quic.Tls.Wire
import Mathlib.Tactic

/-!
# QUIC TLS 1.3 transcript binding

A dialer or listener transcript equals that of its ordered handshake messages, retry included.

Equal transcript hashes bind message lists byte for byte or name a SHA-256 collision.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open EthLib.Base EthLib.Networking.Quic.Tls EthLib.Networking.Quic.Tls.Handshake

/-! ## One message at a time: the framing is uniquely readable -/

/-- A complete handshake message: bytes that the transcript accepts as one message. -/
private def Good (m : ByteArray) : Prop :=
  ∃ msg : Message, Wire.exact (decodeList 32) m.data.toList = .ok msg

/-- Byte arrays with the same bytes are equal. -/
private theorem ba_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  exact congrArg ByteArray.mk (Array.toList_inj.mp h)

/-- Bytes that read as exactly one message are the encoding of that message. -/
private theorem enc_of_exact {l : List UInt8} {msg : Message}
    (h : Wire.exact (decodeList 32) l = .ok msg) : encodeList 32 msg = .ok l := by
  obtain ⟨enc, henc, hl⟩ := decodeList_eq_ok_iff.mp ((Wire.exact_eq_ok_iff _ _ _).mp h)
  rw [List.append_nil] at hl
  rw [hl]
  exact henc

/-- Two complete messages at the start of one byte string are the same message. -/
private theorem split_unique {a a' r r' : List UInt8} {m m' : Message}
    (h : Wire.exact (decodeList 32) a = .ok m) (h' : Wire.exact (decodeList 32) a' = .ok m')
    (e : a ++ r = a' ++ r') : a = a' ∧ r = r' := by
  have d := decodeList_encodeList (enc_of_exact h) r
  have d' := decodeList_encodeList (enc_of_exact h') r'
  rw [e, d'] at d
  obtain ⟨hm, hr⟩ := Prod.mk.inj (Except.ok.inj d)
  subst hm
  exact ⟨(Except.ok.inj ((enc_of_exact h').symm.trans (enc_of_exact h))).symm, hr.symm⟩

/-- No handshake message has the type 254 of the synthetic `message_hash`. -/
private theorem type_ne (msg : Message) : msg.type ≠ 254 := by
  cases msg <;> first
    | exact (by decide : (1 : UInt8) ≠ 254)
    | exact (by decide : (2 : UInt8) ≠ 254)
    | exact (by decide : (8 : UInt8) ≠ 254)
    | exact (by decide : (13 : UInt8) ≠ 254)
    | exact (by decide : (11 : UInt8) ≠ 254)
    | exact (by decide : (15 : UInt8) ≠ 254)
    | exact (by decide : (20 : UInt8) ≠ 254)

/-- A complete message starts with its type byte. -/
private theorem head_of_exact {l : List UInt8} {msg : Message}
    (h : Wire.exact (decodeList 32) l = .ok msg) : ∃ tl, l = msg.type :: tl := by
  have henc := enc_of_exact h
  simp only [encodeList, bind_ok_iff] at henc
  obtain ⟨body, _, hf⟩ := henc
  rw [frameList_eq_ok _ _ (bound_of_frameList hf)] at hf
  exact ⟨_, (Except.ok.inj hf).symm⟩

/-- A complete message is not empty. -/
private theorem L_ne_nil {m : ByteArray} (g : Good m) : m.data.toList ≠ [] := by
  obtain ⟨msg, h⟩ := g
  obtain ⟨tl, e⟩ := head_of_exact h
  rw [e]
  exact List.cons_ne_nil _ _

/-- The bytes after appending messages one after the other. -/
private def flat (b : ByteArray) (ms : List ByteArray) : ByteArray := ms.foldl (· ++ ·) b

private theorem flat_toList (ms : List ByteArray) : ∀ b : ByteArray,
    (flat b ms).data.toList = b.data.toList ++ (ms.map (·.data.toList)).flatten := by
  induction ms with
  | nil => intro b; simp [flat]
  | cons m rest ih =>
    intro b
    have step : flat b (m :: rest) = flat (b ++ m) rest := rfl
    rw [step, ih, ByteArray.data_append, Array.toList_append]
    simp [List.append_assoc]

/-- Lists of complete messages with the same concatenation are the same list. -/
private theorem uniq : ∀ xs ys : List ByteArray, (∀ m ∈ xs, Good m) → (∀ m ∈ ys, Good m) →
    (xs.map (·.data.toList)).flatten = (ys.map (·.data.toList)).flatten → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ gy e
    cases ys with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hy := L_ne_nil (gy y List.mem_cons_self)
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at e
      exact hy (List.append_eq_nil_iff.mp e.symm).1
  | cons x xs ih =>
    intro ys gx gy e
    cases ys with
    | nil =>
      exfalso
      have hx := L_ne_nil (gx x List.mem_cons_self)
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at e
      exact hx (List.append_eq_nil_iff.mp e).1
    | cons y ys =>
      simp only [List.map_cons, List.flatten_cons] at e
      obtain ⟨mx, hx⟩ := gx x List.mem_cons_self
      obtain ⟨my, hy⟩ := gy y List.mem_cons_self
      obtain ⟨hxy, hrest⟩ := split_unique hx hy e
      have same : x = y := ba_ext hxy
      subst same
      rw [ih ys (fun m hm => gx m (List.mem_cons_of_mem _ hm))
        (fun m hm => gy m (List.mem_cons_of_mem _ hm)) hrest]

/-! ## What the transcript of a list of messages is -/

/-- The two ways a message enters the transcript. -/
private theorem append_cases {saved t : Transcript} {encoded : ByteArray}
    (h : saved.append encoded = .ok t) :
    ∃ msg : Message, Wire.exact (decodeList 32) encoded.data.toList = .ok msg ∧
      ((t = { bytes := saved.bytes ++ encoded, retried := saved.retried }) ∨
       (saved.retried = false ∧ singleClientHello saved.bytes = true ∧
        t = { bytes := messageHash saved.bytes ++ encoded, retried := true })) := by
  cases d : Wire.exact (decodeList 32) encoded.data.toList with
  | error e =>
    rw [append_error_of_decode_error saved encoded e d] at h
    cases h
  | ok msg =>
    refine ⟨msg, rfl, ?_⟩
    cases r : msg.isRetry with
    | false =>
      rw [append_eq_ok_of_not_retry saved encoded msg d r] at h
      exact Or.inl (Except.ok.inj h).symm
    | true =>
      cases a : saved.retried with
      | true =>
        rw [append_error_of_retried saved encoded msg d r a] at h
        cases h
      | false =>
        cases s : singleClientHello saved.bytes with
        | false =>
          rw [append_error_of_not_clientHello saved encoded msg d r s] at h
          cases h
        | true =>
          rw [append_eq_ok_of_retry saved encoded msg d r a s] at h
          refine Or.inr ⟨rfl, rfl, ?_⟩
          rw [← Except.ok.inj h]

/-- Bytes that are one ClientHello are one complete message. -/
private theorem good_of_single {b : ByteArray} (h : singleClientHello b = true) : Good b := by
  cases d : Wire.exact (decodeList 32) b.data.toList with
  | error e =>
    exfalso
    delta singleClientHello at h
    rw [d] at h
    exact Bool.noConfusion h
  | ok msg => exact ⟨msg, d⟩

private theorem fold_spec : ∀ (ms : List ByteArray) (t0 t : Transcript),
    ms.foldlM Transcript.append t0 = .ok t →
    (∀ m ∈ ms, Good m) ∧
    ((t.retried = t0.retried ∧ t.bytes = flat t0.bytes ms) ∨
     (t0.retried = false ∧ t.retried = true ∧ ∃ pre h post, ms = pre ++ h :: post ∧
        singleClientHello (flat t0.bytes pre) = true ∧
        t.bytes = flat (messageHash (flat t0.bytes pre) ++ h) post)) := by
  intro ms
  induction ms with
  | nil =>
    intro t0 t h
    have same : t0 = t := Except.ok.inj h
    subst same
    exact ⟨fun m hm => absurd hm List.not_mem_nil, Or.inl ⟨rfl, rfl⟩⟩
  | cons m rest ih =>
    intro t0 t h
    rw [List.foldlM_cons] at h
    obtain ⟨t1, h1, h2⟩ := bind_ok_iff.mp h
    obtain ⟨msg, hd, hc⟩ := append_cases h1
    obtain ⟨gr, hr⟩ := ih t1 t h2
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨msg, hd⟩
      · exact gr x hx
    · rcases hc with rfl | ⟨a, s, rfl⟩
      · rcases hr with ⟨e1, e2⟩ | ⟨e0, e1, pre, hh, post, e, s, eb⟩
        · exact Or.inl ⟨e1, e2⟩
        · exact Or.inr ⟨e0, e1, m :: pre, hh, post, by rw [e]; rfl, s, eb⟩
      · rcases hr with ⟨e1, e2⟩ | ⟨e0, _⟩
        · exact Or.inr ⟨a, e1, [], m, rest, rfl, s, e2⟩
        · exact Bool.noConfusion e0

/-- A transcript concatenates its messages, replacing the first ClientHello by its hash on retry. -/
private theorem transcript_spec {ms : List ByteArray} {t : Transcript}
    (h : transcript ms = .ok t) :
    (∀ m ∈ ms, Good m) ∧
    ((t.retried = false ∧ t.bytes = flat ByteArray.empty ms) ∨
     (t.retried = true ∧ ∃ c x post, ms = c :: x :: post ∧
        t.bytes = flat (messageHash c ++ x) post)) := by
  obtain ⟨g, hr⟩ := fold_spec ms {} t h
  refine ⟨g, ?_⟩
  rcases hr with ⟨e1, e2⟩ | ⟨_, e1, pre, hh, post, e, s, eb⟩
  · exact Or.inl ⟨e1, e2⟩
  · right
    refine ⟨e1, ?_⟩
    have gp : ∀ m ∈ pre, Good m := fun m hm => g m (by rw [e]; exact List.mem_append_left _ hm)
    have gs := good_of_single s
    cases pre with
    | nil => exact absurd rfl (L_ne_nil gs)
    | cons c ps =>
      have hl := flat_toList (c :: ps) ByteArray.empty
      obtain ⟨m1, h1⟩ := gs
      obtain ⟨mc, hc⟩ := gp c List.mem_cons_self
      have e2 : (flat ByteArray.empty (c :: ps)).data.toList ++ [] =
          c.data.toList ++ (ps.map (·.data.toList)).flatten := by
        rw [hl]
        simp
      obtain ⟨hfc, hnil⟩ := split_unique h1 hc e2
      have hps : ps = [] := by
        cases ps with
        | nil => rfl
        | cons p ps' =>
          exfalso
          have ne := L_ne_nil (gp p (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.map_cons, List.flatten_cons] at hnil
          exact ne (List.append_eq_nil_iff.mp hnil.symm).1
      subst hps
      have hfc' : flat ByteArray.empty [c] = c := ba_ext hfc
      refine ⟨c, hh, post, e, ?_⟩
      rw [eb, hfc']

/-- The synthetic message: its four header bytes, then the hash of the first ClientHello. -/
private theorem mh_toList (c : ByteArray) :
    (messageHash c).data.toList =
      [254, 0, 0, 32] ++ (EthLib.Cryptography.Hash.Sha256.hash32 c).toList := by
  show (([254, 0, 0, 32] : List UInt8).toByteArray ++
    bytesOfVector (EthLib.Cryptography.Hash.Sha256.hash32 c)).data.toList = _
  rw [ByteArray.data_append, Array.toList_append]
  rfl

/-- The transcript hash binds the list of messages, or a collision of SHA-256 is named. -/
private theorem binding {ms ms' : List ByteArray} {t t' : Transcript}
    -- Both message lists succeed in building transcripts with equal SHA-256 hashes.
    (h : transcript ms = .ok t) (h' : transcript ms' = .ok t') (hh : t.hash = t'.hash) :
    -- Either the two lists are equal, or a concrete SHA-256 collision is named.
    ms = ms' ∨
    (t.bytes ≠ t'.bytes ∧
      EthLib.Cryptography.Hash.Sha256.hash32 t.bytes =
        EthLib.Cryptography.Hash.Sha256.hash32 t'.bytes) ∨
    (∃ c c' rest, ms = c :: rest ∧ ms' = c' :: rest ∧ c ≠ c' ∧
      EthLib.Cryptography.Hash.Sha256.hash32 c = EthLib.Cryptography.Hash.Sha256.hash32 c') := by
  by_cases hb : t.bytes = t'.bytes
  swap
  · exact Or.inr (Or.inl ⟨hb, hh⟩)
  obtain ⟨g, s⟩ := transcript_spec h
  obtain ⟨g', s'⟩ := transcript_spec h'
  have hl : t.bytes.data.toList = t'.bytes.data.toList := by rw [hb]
  rcases s with ⟨_, e⟩ | ⟨_, c, x, post, em, e⟩ <;>
    rcases s' with ⟨_, e'⟩ | ⟨_, c', x', post', em', e'⟩
  · rw [e, e', flat_toList, flat_toList] at hl
    exact Or.inl (uniq ms ms' g g' (List.append_cancel_left hl))
  · exfalso
    rw [e, e', flat_toList, flat_toList, ByteArray.data_append, Array.toList_append,
      mh_toList] at hl
    cases ms with
    | nil => simp at hl
    | cons m rest =>
      obtain ⟨msg, hm⟩ := g m List.mem_cons_self
      obtain ⟨tl, htl⟩ := head_of_exact hm
      have h0 := congrArg List.head? hl
      simp [htl] at h0
      exact type_ne msg h0
  · exfalso
    rw [e, e', flat_toList, flat_toList, ByteArray.data_append, Array.toList_append,
      mh_toList] at hl
    cases ms' with
    | nil => simp at hl
    | cons m rest =>
      obtain ⟨msg, hm⟩ := g' m List.mem_cons_self
      obtain ⟨tl, htl⟩ := head_of_exact hm
      have h0 := congrArg List.head? hl
      simp [htl] at h0
      exact type_ne msg h0.symm
  · rw [e, e', flat_toList, flat_toList, ByteArray.data_append, ByteArray.data_append,
      Array.toList_append, Array.toList_append, mh_toList, mh_toList] at hl
    simp only [List.append_assoc] at hl
    have h1 := List.append_cancel_left hl
    obtain ⟨hH, hrest⟩ := List.append_inj h1 (by simp)
    have hv : EthLib.Cryptography.Hash.Sha256.hash32 c =
        EthLib.Cryptography.Hash.Sha256.hash32 c' := Vector.toList_inj.mp hH
    have hu : x :: post = x' :: post' :=
      uniq (x :: post) (x' :: post')
        (fun m hm => g m (by rw [em]; exact List.mem_cons_of_mem _ hm))
        (fun m hm => g' m (by rw [em']; exact List.mem_cons_of_mem _ hm))
        (by simpa using hrest)
    by_cases hc : c = c'
    · left
      rw [em, em', hc, hu]
    · right
      right
      exact ⟨c, c', x :: post, em, by rw [em', hu], hc, hv⟩
/-! ## The transcript along the steps -/

private theorem tr_nil (t : Transcript) :
    ([] : List ByteArray).foldlM Transcript.append t = .ok t := rfl

private theorem tr_cons {t t1 t' : Transcript} {a : ByteArray} {l : List ByteArray}
    (first : Transcript.append t a = .ok t1) (rest : l.foldlM Transcript.append t1 = .ok t') :
    (a :: l).foldlM Transcript.append t = .ok t' := by
  rw [List.foldlM_cons, first]
  exact rest

/-- Sending a message appends its bytes to the transcript and changes nothing else. -/
private theorem emit_tr {state after : State} {level : Level} {message : Message}
    {output : FlightMessage} (emitted : emit state level message = .ok (after, output)) :
    ∃ t, state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [emit, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at emitted
  obtain ⟨data, _, t, appended, rfl, rfl⟩ := emitted
  delta liftWireError at appended
  exact ⟨t, mapError_ok_iff.mp appended, rfl⟩

/-- Receiving a message appends its bytes to the transcript and changes nothing else. -/
private theorem appendReceived_tr {state after : State} {input : FlightMessage}
    (appended : appendReceived state input = .ok after) :
    ∃ t, state.transcript.append input.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [appendReceived, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at appended
  obtain ⟨t, lifted, rfl⟩ := appended
  delta liftWireError at lifted
  exact ⟨t, mapError_ok_iff.mp lifted, rfl⟩

private theorem negotiate_eq {state after : State} {suite group : Wire.CodePoint}
    {shared : Vector UInt8 32} (done : negotiate state suite group shared = .ok after) :
    ∃ n, after = { state with negotiated := some n } := by
  delta negotiate at done
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, rfl⟩ := done
  exact ⟨_, rfl⟩

private theorem serverBoundary_transcript_eq {state after : State}
    (done : serverBoundary state = .ok after) :
    ∃ n, after = { state with negotiated := some n } := by
  simp only [serverBoundary, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, rfl⟩ := done
  exact ⟨_, rfl⟩

private theorem sendCertificateVerify_tr {config : Config} {server : Bool}
    {offered : List Wire.CodePoint} {state after : State} {output : FlightMessage}
    (done : sendCertificateVerify config server offered state = .ok (after, output)) :
    ∃ t, state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [sendCertificateVerify, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  exact emit_tr emitted

private theorem sendFinished_tr {server : Bool} {state after : State} {output : FlightMessage}
    (done : sendFinished server state = .ok (after, output)) :
    ∃ t, state.transcript.append output.data = .ok t ∧ after = { state with transcript := t } := by
  simp only [sendFinished, bind_ok_iff] at done
  obtain ⟨_, _, _, _, emitted⟩ := done
  exact emit_tr emitted

private theorem receiveCertificate_transcript_eq {config : Config} {expected : Option ByteArray}
    {offered : List Extension} {state after : State} {certificate : CertificateMessage}
    (received : receiveCertificate config expected offered state certificate = .ok after) :
    ∃ c, after = { state with peerChain := c } := by
  simp only [receiveCertificate, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at received
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := received
  exact ⟨_, rfl⟩

private theorem complete_eq {config : Config} {expected : Option ByteArray} {state : State}
    {output : List FlightMessage} {step : Step}
    (done : complete config expected state output = .ok step) :
    ∃ n c, step = { state := { state with phase := .complete, negotiated := some n }
                    output := output, completion := some c } := by
  simp only [complete, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at done
  obtain ⟨_, _, _, _, _, _, rfl⟩ := done
  exact ⟨_, _, rfl⟩

/-- A retry: the HelloRetryRequest, then the second ClientHello. -/
private theorem clientRetry_tr {config : Config} {state : State} {hello : ClientHello}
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
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    obtain ⟨t2, h2, rfl⟩ := emit_tr emitted
    cases Except.ok.inj accepted
    exact tr_cons h1 (tr_cons h2 (tr_nil _))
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
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    obtain ⟨t2, h2, rfl⟩ := emit_tr emitted
    cases Except.ok.inj accepted
    exact tr_cons h1 (tr_cons h2 (tr_nil _))

private theorem clientServerHello_tr {config : Config} {state : State} {server : ServerHello}
    {input : FlightMessage} {step : Step}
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
    exact clientRetry_tr accepted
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
      obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
      obtain ⟨_, rfl⟩ := negotiate_eq done
      cases Except.ok.inj accepted
      exact tr_cons h1 (tr_nil _)
    | some retry =>
      dsimp only at accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, appended, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, done, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
      obtain ⟨_, rfl⟩ := negotiate_eq done
      cases Except.ok.inj accepted
      exact tr_cons h1 (tr_nil _)

private theorem clientEncryptedExtensions_tr {state : State} {extensions : List Extension}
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
  obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
  cases Except.ok.inj accepted
  exact tr_cons h1 (tr_nil _)

private theorem clientCertificateRequest_tr {config : Config} {state : State}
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
  obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
  cases Except.ok.inj accepted
  exact tr_cons h1 (tr_nil _)

private theorem clientFinished_tr {config : Config} {expected : ByteArray} {state : State}
    {value : ByteArray} {input : FlightMessage} {step : Step}
    (accepted : clientFinished config expected state value input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  simp only [clientFinished, bind_ok_iff] at accepted
  obtain ⟨_, _, received, appended, bounded, boundary, request, _, offered, _,
    ⟨sent, certificate⟩, certified, ⟨signed, cv⟩, verified, ⟨finished, last⟩, final, done⟩ :=
    accepted
  obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
  obtain ⟨_, rfl⟩ := serverBoundary_transcript_eq boundary
  obtain ⟨t2, h2, rfl⟩ := emit_tr certified
  obtain ⟨t3, h3, rfl⟩ := sendCertificateVerify_tr verified
  obtain ⟨t4, h4, rfl⟩ := sendFinished_tr final
  obtain ⟨_, _, rfl⟩ := complete_eq done
  exact tr_cons h1 (tr_cons h2 (tr_cons h3 (tr_cons h4 (tr_nil _))))

/-- The server flight: its six messages, in the order sent. -/
private theorem serverFlight_tr {config : Config} {state : State} {hello : ClientHello}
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
  obtain ⟨t1, h1, rfl⟩ := emit_tr e1
  obtain ⟨_, rfl⟩ := negotiate_eq negotiated
  obtain ⟨t2, h2, rfl⟩ := emit_tr e2
  obtain ⟨t3, h3, rfl⟩ := emit_tr e3
  obtain ⟨t4, h4, rfl⟩ := emit_tr e4
  obtain ⟨t5, h5, rfl⟩ := sendCertificateVerify_tr e5
  obtain ⟨t6, h6, rfl⟩ := sendFinished_tr e6
  obtain ⟨_, rfl⟩ := serverBoundary_transcript_eq boundary
  cases Except.ok.inj accepted
  exact tr_cons h1 (tr_cons h2 (tr_cons h3 (tr_cons h4 (tr_cons h5 (tr_cons h6 (tr_nil _))))))

private theorem serverClientHello_tr {config : Config} {state : State} {hello : ClientHello}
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
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    generalize List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      exact tr_cons h1 (serverFlight_tr accepted)
    | none =>
      dsimp only at accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨⟨after, message⟩, emitted, accepted⟩ := bind_ok_iff.mp accepted
      dsimp only at accepted
      obtain ⟨t2, h2, rfl⟩ := emit_tr emitted
      cases Except.ok.inj accepted
      exact tr_cons h1 (tr_cons h2 (tr_nil _))
  | some retry =>
    dsimp only at accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨middle, appended, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    generalize List.find? _ _ = found at accepted
    cases found with
    | some share =>
      dsimp only at accepted
      exact tr_cons h1 (serverFlight_tr accepted)
    | none =>
      dsimp only at accepted
      obtain ⟨_, first, accepted⟩ := bind_ok_iff.mp accepted
      have empty := ensure_ok_iff.mp first
      simp at empty

private theorem clientStep_phase {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    -- The dialer accepts the incoming flight message.
    (accepted : clientStep config expected state input = .ok step) :
    -- The pre-step phase is one of the seven dialer phases.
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

/-- An accepted step of a dialer that is not complete appends its input, then its outputs. -/
private theorem clientStep_tr {config : Config} {expected : ByteArray} {state : State}
    {input : FlightMessage} {step : Step}
    (accepted : clientStep config expected state input = .ok step)
    (live : state.phase ≠ .complete) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rcases clientStep_phase accepted with phase | phase | phase | phase | phase | phase | phase
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientServerHello_tr accepted
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientEncryptedExtensions_tr accepted
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientCertificateRequest_tr accepted
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, received, _, appended, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := receiveCertificate_transcript_eq received
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    exact tr_cons h1 (tr_nil _)
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    exact tr_cons h1 (tr_nil _)
  · rw [clientStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact clientFinished_tr accepted
  · exact absurd phase live

/-- An accepted step of a listener appends its input, then its outputs. -/
private theorem serverStep_tr {config : Config} {state : State}
    {input : FlightMessage} {step : Step}
    (accepted : serverStep config state input = .ok step) :
    (input.data :: step.output.map (·.data)).foldlM Transcript.append state.transcript =
      .ok step.state.transcript := by
  rcases serverStep_phase accepted with phase | phase | phase | phase
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    exact serverClientHello_tr accepted
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, received, _, appended, rfl⟩ := accepted
    obtain ⟨_, rfl⟩ := receiveCertificate_transcript_eq received
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    exact tr_cons h1 (tr_nil _)
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, _, appended, rfl⟩ := accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    exact tr_cons h1 (tr_nil _)
  · rw [serverStep, phase] at accepted
    dsimp only at accepted
    obtain ⟨message, -, accepted⟩ := bind_ok_iff.mp accepted
    cases message <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at accepted
    simp only [bind_ok_iff] at accepted
    obtain ⟨_, _, _, appended, done⟩ := accepted
    obtain ⟨t1, h1, rfl⟩ := appendReceived_tr appended
    obtain ⟨_, _, rfl⟩ := complete_eq done
    exact tr_cons h1 (tr_nil _)

/-- The dialer starts with its ClientHello as the whole transcript. -/
private theorem clientStart_tr {config : Config} {start : Step}
    (started : Handshake.clientStart config = .ok start) :
    transcript (start.output.map (·.data)) = .ok start.state.transcript := by
  simp only [Handshake.clientStart, bind_ok_iff, pure, Except.pure] at started
  obtain ⟨_, _, _, _, ⟨sent, _⟩, emitted, same⟩ := started
  cases Except.ok.inj same
  obtain ⟨t1, h1, rfl⟩ := emit_tr emitted
  exact tr_cons h1 (tr_nil _)

/-- The listener starts with the empty transcript. -/
private theorem serverStart_tr {config : Config} {start : State}
    (started : Handshake.serverStart config = .ok start) :
    start.transcript = {} := by
  simp only [Handshake.serverStart, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
    Except.ok.injEq] at started
  obtain ⟨_, _, _, _, rfl⟩ := started
  rfl

/-! ## Runs of an endpoint -/

/-- More messages extend a transcript from where it stands. -/
private theorem tr_append {ms l : List ByteArray} {t t' : Transcript}
    (h : transcript ms = .ok t) (h' : l.foldlM Transcript.append t = .ok t') :
    transcript (ms ++ l) = .ok t' := by
  show (ms ++ l).foldlM Transcript.append {} = .ok t'
  rw [List.foldlM_append]
  exact bind_ok_iff.mpr ⟨t, h, h'⟩

/-- A complete dialer keeps its state: it only reads tickets. -/
private theorem clientStep_done {config : Config} {expected : ByteArray}
    {state : State} {input : FlightMessage} {step : Step}
    (phase : state.phase = .complete)
    (accepted : clientStep config expected state input = .ok step) : step.state = state := by
  rw [clientStep, phase] at accepted
  dsimp only at accepted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨_, _, rfl⟩ := accepted
  rfl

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
        rw [clientStep_done phase accepted]
        exact inv
      · next phase => exact tr_append inv (clientStep_tr accepted phase)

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
      exact ih _ final _ done (tr_append inv (serverStep_tr accepted)) more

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
  clientRun inputs start.state final _ history (clientStart_tr started) run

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
  rw [serverStart_tr started]
  rfl

/-- Equal transcript hashes bind message lists byte for byte or name a SHA-256 collision. -/
theorem transcript_hash_binding {first second : List ByteArray} {t t' : Transcript}
    -- The first message list yields transcript `t`.
    (hfirst : transcript first = .ok t)
    -- The second message list yields transcript `t'`.
    (hsecond : transcript second = .ok t')
    -- Both transcripts have the same SHA-256 hash.
    (sameHash : t.hash = t'.hash) :
    -- Either the two message lists are identical,
    first = second ∨
      -- or the two transcripts differ and collide under SHA-256,
      (t.bytes ≠ t'.bytes ∧
        EthLib.Cryptography.Hash.Sha256.hash32 t.bytes =
          EthLib.Cryptography.Hash.Sha256.hash32 t'.bytes) ∨
      -- or after HelloRetryRequest the two initial ClientHellos differ and collide under SHA-256.
      (∃ hello hello' rest, first = hello :: rest ∧ second = hello' :: rest ∧ hello ≠ hello' ∧
        EthLib.Cryptography.Hash.Sha256.hash32 hello =
          EthLib.Cryptography.Hash.Sha256.hash32 hello') :=
  binding hfirst hsecond sameHash

/-- Matching dialer and listener transcript hashes bind message histories or name a collision. -/
theorem client_server_transcript_hash_binding
    -- The dialer configuration, expected peer bytes, start step, inputs, final state, and history.
    (config : Config) (expected : ByteArray) (start : Step) (inputs : List FlightMessage)
    (final : State) (history : List ByteArray)
    -- The listener configuration, start state, inputs, final state, and history.
    (config' : Config) (start' : State) (inputs' : List FlightMessage)
    (final' : State) (history' : List ByteArray)
    -- The dialer starts successfully.
    (started : Handshake.clientStart config = .ok start)
    -- The dialer accepts its input sequence, recording messages until completion.
    (run : inputs.foldlM (fun (acc : State × List ByteArray) input =>
      (clientStep config expected acc.1 input).map fun step =>
        (step.state, if acc.1.phase = .complete then acc.2
          else acc.2 ++ input.data :: step.output.map (·.data)))
      (start.state, start.output.map (·.data)) = .ok (final, history))
    -- The listener starts successfully.
    (started' : Handshake.serverStart config' = .ok start')
    -- The listener accepts its input sequence, recording received and sent messages.
    (run' : inputs'.foldlM (fun (acc : State × List ByteArray) input =>
      (serverStep config' acc.1 input).map fun step =>
        (step.state, acc.2 ++ input.data :: step.output.map (·.data)))
      (start', []) = .ok (final', history'))
    -- The two endpoints reach the same transcript hash.
    (sameHash : final.transcript.hash = final'.transcript.hash) :
    -- Either both endpoints observed the exact same message sequence,
    history = history' ∨
      -- or their transcript bytes differ and collide under SHA-256,
      (final.transcript.bytes ≠ final'.transcript.bytes ∧
        EthLib.Cryptography.Hash.Sha256.hash32 final.transcript.bytes =
          EthLib.Cryptography.Hash.Sha256.hash32 final'.transcript.bytes) ∨
      -- or after HelloRetryRequest their initial ClientHellos differ and collide under SHA-256.
      (∃ hello hello' rest, history = hello :: rest ∧ history' = hello' :: rest ∧
        hello ≠ hello' ∧
        EthLib.Cryptography.Hash.Sha256.hash32 hello =
          EthLib.Cryptography.Hash.Sha256.hash32 hello') :=
  transcript_hash_binding
    (transcript_eq_of_clientRun config expected start inputs final history started run)
    (transcript_eq_of_serverRun config' start' inputs' final' history' started' run')
    sameHash

end EthLib.Networking.Quic.Tls.Handshake
