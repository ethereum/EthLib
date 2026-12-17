module

public import EthLib.Networking.Libp2p.Multiaddr
public import EthLib.Networking.Proofs.Encoding.ByteReader
public import EthLib.Networking.Proofs.Encoding.IpAddress
public import EthLib.Networking.Proofs.Libp2p.PeerId
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.Decimal
import EthLib.Base.Proofs.List

/-!
# Proofs: libp2p multiaddrs

The binary reader accepts exactly the binary form of a non-empty multiaddr with valid peer IDs.

The text reader reads back the text of such a multiaddr, and accepts only such multiaddrs.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.Multiaddr

open EthLib.Base
open EthLib.Networking.Encoding
open EthLib.Networking.Encoding.IpAddress
open EthLib.Networking.Libp2p
open EthLib.Networking.Libp2p.Multiaddr
open EthLib.Networking.Proofs.Encoding.IpAddress
open EthLib.Networking.Proofs.Libp2p.PeerId

/-! ## Protocols -/

/-- The code of a protocol names it. -/
theorem ofCode?_code (protocol : Protocol) : Protocol.ofCode? protocol.code = some protocol := by
  cases protocol <;> rfl

/-- A code names a protocol only when it is the code of that protocol. -/
theorem code_of_ofCode? {code : Nat} {protocol : Protocol}
    (h : Protocol.ofCode? code = some protocol) : protocol.code = code := by
  simpa using List.find?_some h

/-- The name of a protocol names it. -/
theorem ofName?_name (protocol : Protocol) :
    Protocol.ofName? protocol.name.toList = some protocol := by
  cases protocol <;> decide

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Libp2p.Multiaddr.MultiaddrError.code_injective
    (e₁ e₂ : MultiaddrError) (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  code_injective MultiaddrError.code

/-! ## Valid peer IDs -/

/-- A multiaddr has valid peer IDs exactly when its first component and the rest have them. -/
theorem peerIdsValid_cons {component : Component} {multiaddr : Multiaddr} :
    PeerIdsValid (component :: multiaddr) ↔
      PeerIdsValid [component] ∧ PeerIdsValid multiaddr := by
  simp only [PeerIdsValid, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h => ⟨fun id hid => h id (.inl hid), fun id hid => h id (.inr hid)⟩,
    fun h id hid => hid.elim (h.1 id) (h.2 id)⟩

/-- A component other than a peer ID has valid peer IDs. -/
theorem peerIdsValid_singleton {component : Component} (h : ∀ id, component ≠ .p2p id) :
    PeerIdsValid [component] := by
  intro id hid
  simp only [List.mem_singleton] at hid
  exact absurd hid.symm (h id)

/-! ## Binary form -/

/-- An unsigned varint below `2^63` reads back, with the bytes after it. -/
theorem readUvarint_encode {n : Nat} (h : n < Uvarint.bound) (rest : List UInt8) :
    readUvarint (Uvarint.encode n ++ rest) = .ok (n, rest) := by
  simp [readUvarint, Proofs.Encoding.Uvarint.decode_encode h, Except.mapError]

/-- The binary value of a component reads back, with the bytes after it. -/
theorem readValue_valueBytes (component : Component) (hid : PeerIdsValid [component])
    (rest : List UInt8) :
    readValue component.protocol (component.valueBytes ++ rest) = .ok (component, rest) := by
  cases component with
  | ip4 address =>
    simp [readValue, Component.protocol, Component.valueBytes, Functor.map, StateT.map,
      bind, Except.bind, pure, Except.pure]
  | ip6 address =>
    simp [readValue, Component.protocol, Component.valueBytes, Functor.map, StateT.map,
      bind, Except.bind, pure, Except.pure]
  | tcp port =>
    simp [readValue, Component.protocol, Component.valueBytes, Functor.map, StateT.map,
      bind, Except.bind, pure, Except.pure]
  | udp port =>
    simp [readValue, Component.protocol, Component.valueBytes, Functor.map, StateT.map,
      bind, Except.bind, pure, Except.pure]
  | p2p id =>
    have hpeer := hid id (by simp)
    have hsize : id.size < Uvarint.bound := by
      have := (of_peerIdOfMultihash hpeer).2
      simp only [Array.length_toList, ByteArray.size_data, Uvarint.bound] at this ⊢
      omega
    have hlen : id.data.toList.length = id.size := by simp
    simp only [readValue, Component.protocol, Component.valueBytes, List.append_assoc, bind,
      StateT.bind, readUvarint_encode hsize, Except.bind]
    rw [← hlen, ByteReader.bytes_append]
    simp [hpeer, StateT.lift, Except.mapError, bind, Except.bind, pure, StateT.pure, Except.pure]
  | quicV1 => rfl

/-- The code of a protocol is below `2^63`. -/
theorem code_lt_bound (protocol : Protocol) : protocol.code < Uvarint.bound := by
  cases protocol <;> decide

/-- A component in binary reads back, with the bytes after it. -/
theorem readComponent_encode (component : Component) (hid : PeerIdsValid [component])
    (rest : List UInt8) :
    readComponent (component.encode ++ rest) = .ok (component, rest) := by
  simp only [readComponent, Component.encode, List.append_assoc, bind, StateT.bind,
    readUvarint_encode (code_lt_bound _), Except.bind, ofCode?_code]
  exact readValue_valueBytes component hid rest

/-- A varint read in binary is below `2^63` and written back. -/
theorem readUvarint_eq_ok {input rest : List UInt8} {n : Nat}
    (h : readUvarint input = .ok (n, rest)) :
    n < Uvarint.bound ∧ input = Uvarint.encode n ++ rest := by
  unfold readUvarint at h
  cases hd : Uvarint.decode input with
  | error e => simp [hd, Except.mapError] at h
  | ok p =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    obtain ⟨hn, he⟩ := Proofs.Encoding.Uvarint.decode_eq_ok_iff.mp hd
    exact ⟨hn, he.symm⟩

/-- A value read in binary is the value of a component of that protocol, with valid peer IDs. -/
theorem readValue_eq_ok {protocol : Protocol} {input rest : List UInt8} {component : Component}
    (h : readValue protocol input = .ok (component, rest)) :
    component.protocol = protocol ∧ input = component.valueBytes ++ rest ∧
      PeerIdsValid [component] := by
  cases protocol with
  | ip4 =>
    simp only [readValue, Functor.map, StateT.map, bind, Except.bind] at h
    cases hv : ByteReader.vector MultiaddrError.truncated 4 input with
    | error e => simp [hv] at h
    | ok p =>
      obtain ⟨v, r⟩ := p
      simp only [hv, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, (ByteReader.vector_ok_iff _ _ _ _).mp hv, peerIdsValid_singleton (by simp)⟩
  | ip6 =>
    simp only [readValue, Functor.map, StateT.map, bind, Except.bind] at h
    cases hv : ByteReader.vector MultiaddrError.truncated 16 input with
    | error e => simp [hv] at h
    | ok p =>
      obtain ⟨v, r⟩ := p
      simp only [hv, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, (ByteReader.vector_ok_iff _ _ _ _).mp hv, peerIdsValid_singleton (by simp)⟩
  | tcp =>
    simp only [readValue, Functor.map, StateT.map, bind, Except.bind] at h
    cases hv : ByteReader.uint MultiaddrError.truncated 2 input with
    | error e => simp [hv] at h
    | ok p =>
      obtain ⟨value, r⟩ := p
      simp only [hv, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt, hin⟩ := (ByteReader.uint_ok_iff _ _ _ _ _).mp hv
      have hval : value.toUInt16.toNat = value := by
        simp only [Nat.toUInt16_eq, UInt16.toNat_ofNat']
        omega
      exact ⟨rfl, by simp [Component.valueBytes, hval, hin], peerIdsValid_singleton (by simp)⟩
  | udp =>
    simp only [readValue, Functor.map, StateT.map, bind, Except.bind] at h
    cases hv : ByteReader.uint MultiaddrError.truncated 2 input with
    | error e => simp [hv] at h
    | ok p =>
      obtain ⟨value, r⟩ := p
      simp only [hv, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt, hin⟩ := (ByteReader.uint_ok_iff _ _ _ _ _).mp hv
      have hval : value.toUInt16.toNat = value := by
        simp only [Nat.toUInt16_eq, UInt16.toNat_ofNat']
        omega
      exact ⟨rfl, by simp [Component.valueBytes, hval, hin], peerIdsValid_singleton (by simp)⟩
  | p2p =>
    simp only [readValue, bind, StateT.bind, Except.bind] at h
    cases hu : readUvarint input with
    | error e => simp [hu] at h
    | ok p =>
      obtain ⟨size, r1⟩ := p
      simp only [hu] at h
      cases hb : ByteReader.bytes MultiaddrError.truncated size r1 with
      | error e => simp [hb] at h
      | ok q =>
        obtain ⟨bytes, r2⟩ := q
        simp only [hb] at h
        cases hp : peerIdOfMultihash bytes with
        | error e => simp [hp, StateT.lift, Except.mapError, bind, Except.bind] at h
        | ok id =>
          simp [hp, StateT.lift, Except.mapError, bind, Except.bind, pure, StateT.pure,
            Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hlen, rfl⟩ := (ByteReader.bytes_ok_iff _ _ _ _ _).mp hb
          obtain ⟨-, hin⟩ := readUvarint_eq_ok hu
          have hself := peerIdOfMultihash_self hp
          obtain ⟨rfl, -⟩ := of_peerIdOfMultihash hp
          refine ⟨rfl, ?_, ?_⟩
          · simp [Component.valueBytes, hin, hlen, ByteArray.size]
          · intro id' h'
            simp only [List.mem_singleton, Component.p2p.injEq] at h'
            subst h'
            exact hself
  | quicV1 =>
    simp only [readValue, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, peerIdsValid_singleton (by simp)⟩

/-- A component read in binary is written back, and its peer ID is valid. -/
theorem readComponent_eq_ok {input rest : List UInt8} {component : Component}
    (h : readComponent input = .ok (component, rest)) :
    input = component.encode ++ rest ∧ PeerIdsValid [component] := by
  simp only [readComponent, bind, StateT.bind, Except.bind] at h
  cases hu : readUvarint input with
  | error e => simp [hu] at h
  | ok p =>
    obtain ⟨code, r⟩ := p
    simp only [hu] at h
    cases hc : Protocol.ofCode? code with
    | none => simp [hc, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
    | some protocol =>
      simp only [hc] at h
      obtain ⟨hp, hr, hid⟩ := readValue_eq_ok h
      obtain ⟨-, hin⟩ := readUvarint_eq_ok hu
      refine ⟨?_, hid⟩
      rw [hin, hr, Component.encode, hp, code_of_ofCode? hc, List.append_assoc]

/-- A multiaddr in binary is a component and the rest. -/
theorem encode_cons (component : Component) (multiaddr : Multiaddr) :
    encode (component :: multiaddr) = component.encode ++ encode multiaddr := by
  simp [encode]

/-- A component in binary is at least one byte. -/
theorem encode_component_ne_nil (component : Component) : component.encode ≠ [] := by
  simp [Component.encode, Proofs.Encoding.Uvarint.encode_ne_nil]

/-- With enough fuel, the components of a multiaddr in binary read back. -/
theorem decode_go_encode : ∀ (multiaddr : Multiaddr) (fuel : Nat),
    (encode multiaddr).length ≤ fuel → PeerIdsValid multiaddr →
      decode.go fuel (encode multiaddr) = .ok multiaddr :=
  fun
  | [], fuel, _, _ => by cases fuel <;> rfl
  | component :: multiaddr, fuel, hlen, hid => by
    have hne := encode_component_ne_nil component
    have hpos : 0 < component.encode.length := List.length_pos_iff.mpr hne
    rw [encode_cons] at hlen ⊢
    obtain ⟨b, bs, hbs⟩ : ∃ b bs, component.encode ++ encode multiaddr = b :: bs := by
      obtain ⟨b, bs, h⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨b, bs ++ encode multiaddr, by simp [h]⟩
    cases fuel with
    | zero =>
      simp only [List.length_append, Nat.le_zero, Nat.add_eq_zero_iff] at hlen
      omega
    | succ fuel =>
      have hrest : (encode multiaddr).length ≤ fuel := by
        simp only [List.length_append] at hlen
        omega
      obtain ⟨hidc, hidm⟩ := peerIdsValid_cons.mp hid
      rw [hbs]
      simp only [decode.go]
      rw [← hbs, readComponent_encode component hidc]
      simp [decode_go_encode multiaddr fuel hrest hidm, bind, Except.bind, pure, Except.pure]

/-- Components read in binary are written back, and their peer IDs are valid. -/
theorem decode_go_eq_ok : ∀ (fuel : Nat) (bytes : List UInt8) (multiaddr : Multiaddr),
    decode.go fuel bytes = .ok multiaddr → encode multiaddr = bytes ∧ PeerIdsValid multiaddr :=
  fun
  | fuel, [], multiaddr, h => by
    cases fuel <;> simp [decode.go] at h <;> subst h <;>
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | 0, _ :: _, multiaddr, h => by simp [decode.go] at h
  | fuel + 1, b :: bs, multiaddr, h => by
    simp only [decode.go, bind, Except.bind] at h
    cases hr : readComponent (b :: bs) with
    | error e => simp [hr] at h
    | ok p =>
      obtain ⟨component, rest⟩ := p
      simp only [hr] at h
      cases hg : decode.go fuel rest with
      | error e => simp [hg] at h
      | ok more =>
        simp only [hg, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hin, hidc⟩ := readComponent_eq_ok hr
        obtain ⟨he, hidm⟩ := decode_go_eq_ok fuel rest more hg
        exact ⟨by rw [encode_cons, he, hin], peerIdsValid_cons.mpr ⟨hidc, hidm⟩⟩

/-- The binary reader accepts exactly the binary form of a multiaddr with valid peer IDs. -/
theorem decode_eq_ok_iff {bytes : List UInt8} {multiaddr : Multiaddr} :
    decode bytes = .ok multiaddr ↔
      multiaddr ≠ [] ∧ PeerIdsValid multiaddr ∧ encode multiaddr = bytes := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · cases h
    · rename_i hne
      obtain ⟨he, hid⟩ := decode_go_eq_ok _ _ _ h
      refine ⟨?_, hid, he⟩
      rintro rfl
      exact hne (by simp [← he, Multiaddr.encode])
  · rintro ⟨hne, hid, rfl⟩
    obtain ⟨component, more, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hbytes : encode (component :: more) ≠ [] := by
      rw [encode_cons]
      simp [encode_component_ne_nil]
    unfold decode
    rw [ite_eq_right_iff.mpr (fun h => absurd h hbytes)]
    exact decode_go_encode _ _ (Nat.le_refl _) hid

/-- A non-empty multiaddr with valid peer IDs reads back from its binary form. -/
theorem decode_encode {multiaddr : Multiaddr} (hne : multiaddr ≠ [])
    (hid : PeerIdsValid multiaddr) :
    decode (encode multiaddr) = .ok multiaddr :=
  decode_eq_ok_iff.mpr ⟨hne, hid, rfl⟩

/-! ## Text form -/

/-- A port reads back from its decimal form. -/
theorem parsePort_toDigits (port : UInt16) :
    parsePort (Nat.toDigits 10 port.toNat) = some port := by
  have hlt := port.toNat_lt
  have hlen : (Nat.toDigits 10 port.toNat).length ≤ 5 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (by omega)
  simp [parsePort, Nat.not_lt.mpr hlen, parseCanonicalDecimal_toDigits hlt]

/-- No name of a protocol holds a slash. -/
theorem slash_not_mem_name (protocol : Protocol) : '/' ∉ protocol.name.toList := by
  cases protocol <;> decide

/-- No text of a value holds a slash. -/
theorem slash_not_mem_valueText {component : Component} {value : List Char}
    (h : component.valueText = some value) : '/' ∉ value := by
  cases component with
  | ip4 address =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    intro hmem
    rcases mem_ipv4Text hmem with h | h
    · revert h
      decide
    · cases h
  | ip6 address =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    intro hmem
    rcases mem_compressIpv6 hmem with ⟨g, hg⟩ | h | h | h
    · obtain ⟨⟨d, hd⟩, -⟩ := mem_hexGroup hg
      rw [show Base.hexValue? '/' = none by decide] at hd
      cases hd
    · cases h
    · revert h
      decide
    · cases h
  | tcp port | udp port =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    intro hmem
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem
    revert this
    decide
  | p2p id =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    intro hmem
    simp only [peerIdText, Base58.encode, String.toList_ofList] at hmem
    obtain ⟨v, hv, he⟩ := BaseX.exists_of_mem_encodeList hmem
    have hdigits : ∀ v < 58, Base58.encodeDigit v ≠ '/' := by decide
    exact hdigits v hv he
  | quicV1 => simp [Component.valueText] at h

/-- The text of a multiaddr splits at its slashes into an empty field, then its fields. -/
theorem splitOn_toText (multiaddr : Multiaddr) :
    (toText multiaddr).toList.splitOn '/' = [] :: multiaddr.flatMap Component.fields := by
  have hjoin : (multiaddr.flatMap Component.fields).flatMap ('/' :: ·) =
      ['/'].intercalate ([] :: multiaddr.flatMap Component.fields) := by
    rw [intercalate_singleton_cons]
    simp
  simp only [toText, String.toList_ofList, hjoin]
  refine List.splitOn_intercalate '/' ?_ (by simp)
  intro field hfield
  rcases List.mem_cons.mp hfield with rfl | hfield
  · simp
  · obtain ⟨component, -, hc⟩ := List.mem_flatMap.mp hfield
    simp only [Component.fields, List.mem_cons, Option.mem_toList] at hc
    rcases hc with rfl | hc
    · exact slash_not_mem_name _
    · exact slash_not_mem_valueText (Option.mem_def.mp hc)

/-- The text of the value of a component reads back as that component. -/
theorem readValueText_valueText {component : Component} {value : List Char}
    (h : component.valueText = some value) (hid : PeerIdsValid [component]) :
    readValueText component.protocol value = .ok component := by
  cases component with
  | ip4 address =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    simp [readValueText, Component.protocol, parseIpv4_ipv4Text]
  | ip6 address =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    simp [readValueText, Component.protocol, parseIpv6Bytes_ipv6Text]
  | tcp port =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    simp [readValueText, Component.protocol, parsePort_toDigits]
  | udp port =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    simp [readValueText, Component.protocol, parsePort_toDigits]
  | p2p id =>
    simp only [Component.valueText, Option.some.injEq] at h
    subst h
    simp [readValueText, Component.protocol,
      multihashOfText_peerIdText_of_peerIdOfMultihash (hid id (by simp)), Except.mapError,
      Functor.map, Except.map]
  | quicV1 => simp [Component.valueText] at h

/-- The fields of the components of a multiaddr read back as those components. -/
theorem readFields_fields : ∀ (multiaddr : Multiaddr), PeerIdsValid multiaddr →
    readFields (multiaddr.flatMap Component.fields) = .ok multiaddr :=
  fun
  | [], _ => rfl
  | component :: multiaddr, hid => by
    obtain ⟨hidc, hidm⟩ := peerIdsValid_cons.mp hid
    have ih := readFields_fields multiaddr hidm
    simp only [List.flatMap_cons, Component.fields, List.cons_append]
    cases hv : component.valueText with
    | none =>
      cases component <;> simp [Component.valueText] at hv
      simp [readFields, Component.protocol, ofName?_name, ih, bind, Except.bind, pure,
        Except.pure]
    | some value =>
      have hp : component.protocol ≠ .quicV1 := by
        cases component <;> simp [Component.valueText, Component.protocol] at hv ⊢
      have hread := readValueText_valueText hv hidc
      simp only [Option.toList_some, List.cons_append, List.nil_append]
      rw [readFields, ofName?_name]
      cases hpc : component.protocol with
      | quicV1 => exact absurd hpc hp
      | _ =>
        rw [hpc] at hread
        simp [hread, ih, bind, Except.bind, pure, Except.pure]

/-- A non-empty multiaddr with valid peer IDs reads back from its text. -/
theorem fromText_toText {multiaddr : Multiaddr} (hne : multiaddr ≠ [])
    (hid : PeerIdsValid multiaddr) : fromText (toText multiaddr) = .ok multiaddr := by
  -- The fields start with the name of the first protocol, which is not empty.
  have hfields : ¬(multiaddr.flatMap Component.fields = [] ∨
      multiaddr.flatMap Component.fields = [[]]) := by
    obtain ⟨component, more, rfl⟩ := List.exists_cons_of_ne_nil hne
    cases component <;> simp [Component.fields, Component.protocol, Protocol.name]
  unfold fromText
  rw [splitOn_toText]
  simp only [hfields, ite_false]
  exact readFields_fields multiaddr hid

/-- A component read from text has valid peer IDs. -/
theorem peerIdsValid_of_readValueText {protocol : Protocol} {value : List Char}
    {component : Component} (h : readValueText protocol value = .ok component) :
    PeerIdsValid [component] := by
  intro id hc
  simp only [List.mem_singleton] at hc
  subst hc
  cases protocol with
  | p2p =>
    cases hm : multihashOfText (String.ofList value) with
    | error e => simp [readValueText, hm, Except.mapError, Functor.map, Except.map] at h
    | ok id' =>
      simp [readValueText, hm, Except.mapError, Functor.map, Except.map] at h
      subst h
      exact peerIdOfMultihash_of_multihashOfText hm
  | ip4 => simp [readValueText] at h; split at h <;> simp at h
  | ip6 => simp [readValueText] at h; split at h <;> simp at h
  | tcp => simp [readValueText] at h; split at h <;> simp at h
  | udp => simp [readValueText] at h; split at h <;> simp at h
  | quicV1 => simp [readValueText] at h

/-- A multiaddr read from a list of fields has valid peer IDs, and is non-empty if the list is. -/
theorem readFields_eq_ok : ∀ (fields : List (List Char)) (multiaddr : Multiaddr),
    readFields fields = .ok multiaddr →
      (fields ≠ [] → multiaddr ≠ []) ∧ PeerIdsValid multiaddr :=
  fun
  | [], multiaddr, h => by
    simp only [readFields, Except.ok.injEq] at h
    subst h
    exact ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
  | name :: rest, multiaddr, h => by
    unfold readFields at h
    cases hn : Protocol.ofName? name with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
    | some protocol =>
      simp only [hn, bind, Except.bind] at h
      split at h
      · cases hr : readFields rest with
        | error e => simp [hr] at h
        | ok more =>
          simp only [hr, pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨-, hidm⟩ := readFields_eq_ok rest more hr
          exact ⟨by simp, peerIdsValid_cons.mpr ⟨peerIdsValid_singleton (by simp), hidm⟩⟩
      · rename_i _ _ value rest' _
        cases hv : readValueText protocol value with
        | error e => simp [hv] at h
        | ok component =>
          cases hr : readFields rest' with
          | error e => simp [hv, hr] at h
          | ok more =>
            simp only [hv, hr, pure, Except.pure, Except.ok.injEq] at h
            subst h
            obtain ⟨-, hidm⟩ := readFields_eq_ok rest' more hr
            exact ⟨by simp, peerIdsValid_cons.mpr ⟨peerIdsValid_of_readValueText hv, hidm⟩⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A multiaddr read from text is non-empty. -/
theorem ne_nil_of_fromText_eq_ok {text : String} {multiaddr : Multiaddr}
    (h : fromText text = .ok multiaddr) : multiaddr ≠ [] := by
  unfold fromText at h
  split at h
  · rename_i fields _
    split at h
    · cases h
    · rename_i hne
      exact (readFields_eq_ok fields multiaddr h).1 fun h => hne (.inl h)
  · cases h

/-- A multiaddr read from text has valid peer IDs. -/
theorem peerIdsValid_of_fromText_eq_ok {text : String} {multiaddr : Multiaddr}
    (h : fromText text = .ok multiaddr) : PeerIdsValid multiaddr := by
  unfold fromText at h
  split at h
  · rename_i fields _
    split at h
    · cases h
    · exact (readFields_eq_ok fields multiaddr h).2
  · cases h

end EthLib.Networking.Proofs.Libp2p.Multiaddr
