module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Networking.Discv5.Session
public import EthLib.Networking.Proofs.Discv5.Packet
import EthLib.Base.Proofs.CodeInjective

/-!
# `Networking.Proofs.Discv5.Session`

The WHOAREYOU challenge and the ordinary message packet read back.

The theorems say nothing about the freshness of a nonce, an ID nonce or an `enr-seq`.

They give no bound on forging an AES-GCM tag.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Discv5.Session

open EthLib.Networking.Discv5
open EthLib.Networking.Proofs.Discv5.Packet
open EthLib.Cryptography

/-! ## The WHOAREYOU challenge -/

/-- Node A reads node B's WHOAREYOU packet back, with the challenge data that node B keeps.

A WHOAREYOU packet has exactly 63 bytes, the smallest size that the limits of a packet allow. -/
theorem readWhoareyou_makeWhoareyou {nodeIdA : NodeId} {maskingIv : Vector UInt8 16}
    {nonce : Vector UInt8 12} {idNonce : Vector UInt8 16} {enrSeq : UInt64}
    {bytes challengeData : ByteArray}
    (h : makeWhoareyou nodeIdA maskingIv nonce idNonce enrSeq = .ok (bytes, challengeData)) :
    bytes.size = 63 ∧
      readWhoareyou nodeIdA bytes = .ok { nonce, idNonce, enrSeq, challengeData } := by
  unfold makeWhoareyou at h
  generalize hp : (⟨maskingIv, ⟨nonce, .whoareyou idNonce enrSeq⟩, .empty⟩ : Packet) = p at h
  cases ha : p.messageAd with
  | error err => simp [ha, Except.mapError, bind, Except.bind] at h
  | ok ad =>
    cases hb : p.encode nodeIdA with
    | error err => simp [ha, hb, Except.mapError, bind, Except.bind] at h
    | ok packetBytes =>
      simp only [ha, hb, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      -- The additional data is 16 + 23 + 24 bytes, and the message is empty.
      cases hh : p.header.encode with
      | error err => simp [Packet.encode, hh, bind, Except.bind] at hb
      | ok header =>
        have hlen := Header.length_encode hh
        have hsize := Packet.size_messageAd_add hb ha
        subst hp
        simp only [Authdata.encode, List.length_append, Vector.length_toList] at hlen
        have hadSize := ha
        simp only [Packet.messageAd, hh, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at hadSize
        have h63 : packetBytes.size = 63 := by
          rw [← hsize, ← hadSize]
          simp only [ByteArray.size, List.size_toArray, List.length_append, Vector.length_toList,
            hlen]
          rfl
        refine ⟨h63, ?_⟩
        have hdec := Packet.decode_encode hb (fun _ => rfl)
        simp only [readWhoareyou, hdec, ha, Except.mapError, bind, Except.bind, pure,
          Except.pure]

/-! ## Ordinary message packets -/

/-- Node B reads node A's ordinary message packet back, under the session key of node A.

Node B must hold the same key for the ID of node A. -/
theorem openMessage_sealMessage {key : Aes.Key .aes128} {nodeIdA nodeIdB : NodeId}
    {maskingIv : Vector UInt8 16} {nonce : Vector UInt8 12} {plaintext bytes : ByteArray}
    {keyOf : NodeId → Option (Aes.Key .aes128)}
    (h : sealMessage key nodeIdA nodeIdB maskingIv nonce plaintext = .ok bytes)
    (hkey : keyOf nodeIdA = some key) :
    openMessage keyOf nodeIdB bytes = .ok (nodeIdA, plaintext) := by
  unfold sealMessage at h
  obtain ⟨message, hdec, hopen⟩ :=
    openPacket_sealPacket (decryptionError := SessionError.decryption) h (by simp [Authdata.flag])
  simp only [openMessage, hdec, hkey, hopen, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- An ordinary message packet that opens under a key is the sealing of its plaintext.

The sealing uses the key that node B holds for the sender.

It also uses the masking IV and the header nonce of the decoded packet. -/
theorem sealMessage_of_openMessage {keyOf : NodeId → Option (Aes.Key .aes128)}
    {key : Aes.Key .aes128} {nodeIdA nodeIdB : NodeId} {bytes plaintext : ByteArray}
    (ho : openMessage keyOf nodeIdB bytes = .ok (nodeIdA, plaintext))
    (hk : keyOf nodeIdA = some key) :
    ∃ packet, Packet.decode nodeIdB bytes = .ok packet ∧
      sealMessage key nodeIdA nodeIdB packet.maskingIv packet.header.nonce plaintext
        = .ok bytes := by
  unfold openMessage at ho
  cases hd : Packet.decode nodeIdB bytes with
  | error err => simp [hd, Except.mapError, bind, Except.bind] at ho
  | ok packet =>
    simp only [hd, Except.mapError, bind, Except.bind] at ho
    cases ha : packet.header.authdata with
    | whoareyou idNonce enrSeq => simp [ha, throw] at ho
    | handshake srcId idSignature ephemeralPubkey record => simp [ha, throw] at ho
    | message srcId =>
      simp only [ha] at ho
      cases hkey : keyOf srcId with
      | none => simp [hkey, throw] at ho
      | some senderKey =>
        simp only [hkey] at ho
        cases hp : openPacket SessionError.packet SessionError.decryption senderKey packet with
        | error err => simp [hp] at ho
        | ok plain =>
          simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ho
          obtain ⟨rfl, rfl⟩ := ho
          rw [hk] at hkey
          cases hkey
          refine ⟨packet, rfl, ?_⟩
          have hseal := sealPacket_of_openPacket
            (packetError' := SessionError.packet) (encryptionError := SessionError.encryption) hd hp
          obtain ⟨iv, ⟨nonce, authdata⟩, message⟩ := packet
          simp only at ha
          subst ha
          exact hseal

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Discv5.SessionError.code_injective
    (e₁ e₂ : SessionError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective SessionError.code


/-- Bytes read as a WHOAREYOU challenge iff `makeWhoareyou` writes them for some masking IV.

No accepted challenge packet has a second spelling, and `challengeData` round-trips. -/
theorem readWhoareyou_eq_ok_iff {nodeIdA : NodeId} {bytes : ByteArray}
    {c : Challenge} :
    readWhoareyou nodeIdA bytes = .ok c ↔
      ∃ maskingIv, makeWhoareyou nodeIdA maskingIv c.nonce c.idNonce c.enrSeq
        = .ok (bytes, c.challengeData) := by
  obtain ⟨nonce, idNonce, enrSeq, challengeData⟩ := c
  constructor
  · intro h
    unfold readWhoareyou at h
    cases hd : Packet.decode nodeIdA bytes with
    | error err => simp [hd, Except.mapError, bind, Except.bind] at h
    | ok packet =>
      simp only [hd, Except.mapError, bind, Except.bind] at h
      cases ha : packet.header.authdata with
      | message srcId => simp [ha, throw] at h
      | handshake srcId idSignature ephemeralPubkey record => simp [ha, throw] at h
      | whoareyou idNonce' enrSeq' =>
        simp only [ha] at h
        cases hm : packet.messageAd with
        | error err => simp [hm] at h
        | ok ad =>
          simp only [hm, pure, Except.pure, Except.ok.injEq, Challenge.mk.injEq] at h
          obtain ⟨hnonce, hidNonce, henrSeq, had⟩ := h
          subst hnonce; subst hidNonce; subst henrSeq; subst had
          have hflag : packet.header.authdata.flag = 1 := by rw [ha]; rfl
          have hsize : packet.message.size = 0 :=
            ((EthLib.Networking.Proofs.Discv5.Packet.Packet.decode_eq_ok_iff
              nodeIdA bytes packet).mp hd).2 hflag
          have hmessage : packet.message = .empty := by
            have hdata : packet.message.data = #[] :=
              Array.eq_empty_of_size_eq_zero hsize
            have heta : packet.message = ⟨packet.message.data⟩ := rfl
            rw [heta, hdata]
            rfl
          have hpacket : (⟨packet.maskingIv,
                ⟨packet.header.nonce, .whoareyou idNonce' enrSeq'⟩, .empty⟩ : Packet)
              = packet := by
            obtain ⟨iv, ⟨n, a⟩, m⟩ := packet
            simp only [] at ha hmessage ⊢
            subst ha; subst hmessage
            rfl
          refine ⟨packet.maskingIv, ?_⟩
          unfold makeWhoareyou
          rw [hpacket]
          simp only [hm, Except.mapError, bind, Except.bind,
            EthLib.Networking.Proofs.Discv5.Packet.Packet.encode_of_decode hd,
            pure, Except.pure]
  · rintro ⟨maskingIv, hmake⟩
    exact (EthLib.Networking.Proofs.Discv5.Session.readWhoareyou_makeWhoareyou
      hmake).2

end EthLib.Networking.Proofs.Discv5.Session
