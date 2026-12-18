module

public import EthLib.Networking.Devp2p.Session
public import EthLib.Networking.Proofs.Devp2p.P2p
public import EthLib.Networking.Proofs.Rlpx.Handshake
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the session of an RLPx connection

The peer's Hello opens the session.

Each ID that a shared capability holds then routes to that capability, at its relative ID.
-/

@[expose] public section

namespace EthLib.Networking.Devp2p

open EthLib.Serialization.Rlp

/-- Each reason reads back from its number. -/
theorem DisconnectReason.ofNat?_toNat (reason : DisconnectReason) :
    DisconnectReason.ofNat? reason.toNat = some reason := by
  cases reason <;> rfl

/-- A number that the table names reads back as a reason with that number. -/
theorem DisconnectReason.toNat_of_ofNat? {n : Nat} {reason : DisconnectReason}
    (h : DisconnectReason.ofNat? n = some reason) : reason.toNat = n := by
  unfold DisconnectReason.ofNat? at h
  split at h <;> cases h <;> rfl

/-- Before the peer's Hello, a frame whose ID is neither Hello nor Disconnect is rejected. -/
theorem receiveFrame_beforeHello {length : Capability → Nat} {ours : Hello}
    {remote : Cryptography.Secp256k1.Point} {frameData rest : ByteArray} {id : Nat}
    (split : splitFrame frameData = .ok (id, rest)) (notHello : id ≠ 0x00)
    (notDisconnect : id ≠ 0x01) :
    receiveFrame length ours (.awaitHello remote) frameData = .error (.beforeHello id) := by
  have hc : (id != 0x00 && id != 0x01) = true := by simpa using ⟨notHello, notDisconnect⟩
  simp only [receiveFrame, split, Except.mapError, bind, Except.bind, hc, ↓reduceIte]
  rfl

/-- Before the peer's Hello, a Hello with the key of the handshake opens the session. -/
theorem receiveFrame_hello_active {length : Capability → Nat} {ours theirs : Hello}
    -- The key that the handshake authenticated, and the encoded message data and frame data.
    {remote : Cryptography.Secp256k1.Point} {data frame : ByteArray}
    -- The peer's Hello encodes in RLP to `data`.
    (encoded : encode (Message.hello theirs).toItem = .ok data)
    -- The frame data of the peer's Hello, without Snappy, is `frame`.
    (framed : encodeMessage false (.hello theirs) = .ok frame)
    -- The peer's Hello names the key `remote` that the handshake authenticated.
    (named : theirs.nodeId = Rlpx.encodePublicKey remote) :
    -- The session becomes active with both Hellos, reports the Hello and sends nothing.
    receiveFrame length ours (.awaitHello remote) frame =
      .ok
        -- The session uses Snappy when both versions allow it.
        { phase := .active ours theirs (snappyEnabled ours.protocolVersion theirs.protocolVersion)
            -- The session holds the shared capabilities with their first IDs.
            (sharedMessageOffsets length ours.capabilities theirs.capabilities)
          event := some (.p2p (.hello theirs))
          actions := [] } := by
  obtain ⟨rest, hs, hb⟩ := decodeBody_encodeMessage_false encoded framed
  simp only [Message.id] at hs hb
  simp only [receiveFrame, hs, hb, Except.mapError, bind, Except.bind, named]
  rfl

/-- Before the peer's Hello, a Hello that names another key than the handshake's closes the session.

The session sends a Disconnect for an unexpected identity, `0x09`, and reports no message. -/
theorem receiveFrame_hello_unexpectedIdentity {length : Capability → Nat} {ours theirs : Hello}
    -- The key that the handshake authenticated, and the encoded message data and frame data.
    {remote : Cryptography.Secp256k1.Point} {data frame : ByteArray}
    -- The peer's Hello encodes in RLP to `data`.
    (encoded : encode (Message.hello theirs).toItem = .ok data)
    -- The frame data of the peer's Hello, without Snappy, is `frame`.
    (framed : encodeMessage false (.hello theirs) = .ok frame)
    -- The peer's Hello names another key than `remote`.
    (other : theirs.nodeId ≠ Rlpx.encodePublicKey remote) :
    -- The session closes with reason `0x09`, reports nothing and sends that Disconnect.
    receiveFrame length ours (.awaitHello remote) frame =
      .ok { phase := .closed (some 0x09), event := none,
            actions := [.sendDisconnect .unexpectedIdentity] } := by
  obtain ⟨rest, hs, hb⟩ := decodeBody_encodeMessage_false encoded framed
  simp only [Message.id] at hs hb
  simp only [receiveFrame, hs, hb, Except.mapError, bind, Except.bind, other]
  rfl

/-- After the recipient's handshake, a Hello with another key than `auth` closes the session. -/
theorem receiveFrame_hello_of_respond {length : Capability → Nat} {ours theirs : Hello}
    -- The recipient's keys, the sealing of `ack`, the two packets, and the data of the Hello.
    {keys : Rlpx.Keys} {sealing : Rlpx.Sealing} {auth ack data frame : ByteArray}
    -- The initiator's key that the recipient keeps, and the secrets of the session.
    {remote : Cryptography.Secp256k1.Point} {secrets : Rlpx.Secrets}
    -- The recipient answers `auth` with `ack`, the key `remote` and the secrets.
    (responded : Rlpx.respond keys sealing auth =
      .ok { ack, initiatorStaticKey := remote, secrets })
    -- The peer's Hello encodes in RLP to `data`.
    (encoded : encode (Message.hello theirs).toItem = .ok data)
    -- The frame data of the peer's Hello, without Snappy, is `frame`.
    (framed : encodeMessage false (.hello theirs) = .ok frame) :
    -- Some message `msg` and ephemeral key satisfy the two facts below.
    ∃ msg remoteEphemeral,
      -- The recipient reads `auth` as `msg`, the static key `remote` and the ephemeral key.
      Rlpx.readAuth keys.staticKey auth =
        .ok {
          message := msg
          initiatorStaticKey := remote
          initiatorEphemeralKey := remoteEphemeral } ∧
      -- Another key than `initiator-pubk` of `msg` closes the session with a Disconnect `0x09`.
      (theirs.nodeId ≠ msg.initiatorPubkey →
        receiveFrame length ours (.awaitHello remote) frame =
          .ok { phase := .closed (some 0x09), event := none,
                actions := [.sendDisconnect .unexpectedIdentity] }) := by
  obtain ⟨msg, remoteEphemeral, read, named, -⟩ := Rlpx.exists_readAuth_of_respond responded
  exact ⟨msg, remoteEphemeral, read, fun other =>
    receiveFrame_hello_unexpectedIdentity encoded framed (named ▸ other)⟩

/-- Among ID blocks that do not overlap, the search for an ID finds the block that holds it. -/
private theorem find?_of_pairwise {length : Capability → Nat} :
    ∀ {offsets : List (Capability × Nat)},
      offsets.Pairwise (fun p q => p.2 + length p.1 ≤ q.2) →
      ∀ {entry : Capability × Nat}, entry ∈ offsets → ∀ {id : Nat},
        entry.2 ≤ id → id < entry.2 + length entry.1 →
        offsets.find? (fun e => e.2 ≤ id && id < e.2 + length e.1) = some entry
  | [], _, _, member, _, _, _ => by simp at member
  | a :: offsets, disjoint, entry, member, id, low, high => by
    rw [List.pairwise_cons] at disjoint
    rcases List.mem_cons.mp member with rfl | member
    · simp [low, high]
    · have := disjoint.1 entry member
      rw [List.find?_cons_of_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      exact find?_of_pairwise disjoint.2 member low high

/-- An ID that a shared capability holds routes to that capability, at its relative ID. -/
theorem route_sharedMessageOffsets {length : Capability → Nat} {ours theirs : List Capability}
    {capability : Capability} {base i : Nat}
    (member : (capability, base) ∈ sharedMessageOffsets length ours theirs)
    (within : i < length capability) :
    route length (sharedMessageOffsets length ours theirs) (base + i) = some (capability, i) := by
  rw [route, find?_of_pairwise (pairwise_sharedMessageOffsets length ours theirs) member (by simp)
    (by simpa using within)]
  simp

/-- Two IDs that route to one capability and relative ID are equal. -/
theorem route_injective {length : Capability → Nat} {ours theirs : List Capability}
    {first second : Nat} {target : Capability × Nat}
    (routedFirst : route length (sharedMessageOffsets length ours theirs) first = some target)
    (routedSecond : route length (sharedMessageOffsets length ours theirs) second = some target) :
    first = second := by
  simp only [route, Option.map_eq_some_iff] at routedFirst routedSecond
  obtain ⟨e₁, h₁, rfl⟩ := routedFirst
  obtain ⟨e₂, h₂, he⟩ := routedSecond
  have m₁ := List.mem_of_find?_eq_some h₁
  have m₂ := List.mem_of_find?_eq_some h₂
  have p₁ := List.find?_some h₁
  have p₂ := List.find?_some h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at p₁ p₂
  simp only [Prod.mk.injEq] at he
  -- The negotiated capabilities are distinct, so one capability names one entry.
  have nodup : ((sharedMessageOffsets length ours theirs).map Prod.fst).Nodup := by
    rw [map_fst_sharedMessageOffsets]
    exact (pairwise_sharedCapabilities ours theirs).imp fun {a b} hab (e : a = b) =>
      List.lt_irrefl _ (e ▸ hab)
  have := List.inj_on_of_nodup_map nodup m₂ m₁ he.1
  subst this
  omega

/-- Both peers route every ID the same way, since both negotiate the same IDs. -/
theorem route_comm (length : Capability → Nat) (ours theirs : List Capability) :
    route length (sharedMessageOffsets length ours theirs) =
      route length (sharedMessageOffsets length theirs ours) := by
  rw [sharedMessageOffsets_comm]

/-- No ID below `0x10` routes to a shared capability. -/
theorem route_sharedMessageOffsets_of_lt {length : Capability → Nat}
    {ours theirs : List Capability} {id : Nat}
    (below : id < BASE_PROTOCOL_LENGTH) :
    route length (sharedMessageOffsets length ours theirs) id = none := by
  simp only [route, Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true,
    decide_eq_true_eq, not_and, Nat.not_lt]
  intro p hp hle
  have := base_le_of_mem_sharedMessageOffsets hp
  omega

/-- In an active session, a Ping yields exactly one Pong and leaves the session as it was. -/
theorem receiveFrame_ping {length : Capability → Nat} {ours mine theirs : Hello} {snappy : Bool}
    {offsets : List (Capability × Nat)} {frame : ByteArray}
    (framed : encodeMessage snappy .ping = .ok frame) :
    receiveFrame length ours (.active mine theirs snappy offsets) frame =
      .ok { phase := .active mine theirs snappy offsets, event := some (.p2p .ping),
            actions := [.sendPong] } := by
  obtain ⟨rest, hs, hb⟩ := decodeBody_encodeMessage (data := ⟨#[0xc0]⟩) rfl (by decide) framed
  simp only [Message.id] at hs hb
  simp only [receiveFrame, hs, hb, Except.mapError, bind, Except.bind]
  rfl

/-- After a Disconnect, every frame is rejected. -/
theorem receiveFrame_closed (length : Capability → Nat) (ours : Hello) (reason : Option Nat)
    (frameData : ByteArray) :
    receiveFrame length ours (.closed reason) frameData = .error .closed := by
  rfl

/-- Two errors with one code come from one constructor. -/
theorem SessionError.code_injective (e₁ e₂ : SessionError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- A decoding error has a code from 11 to 14, and every other error a code from 1 to 5.
  rcases e₁ with _ | _ | _ | _ | _ | (_ | _ | _ | _) <;>
    rcases e₂ with _ | _ | _ | _ | _ | (_ | _ | _ | _) <;>
    first | rfl | (simp only [SessionError.code, P2pError.code] at h; exact absurd h (by decide))

/-- Two decoding errors with one code come from one constructor of the decoding error. -/
theorem SessionError.code_message {e₁ e₂ : P2pError}
    (h : (SessionError.message e₁).code = (SessionError.message e₂).code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective SessionError.code, P2pError.code

end EthLib.Networking.Devp2p
