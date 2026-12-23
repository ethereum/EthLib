module

public import EthLib.Execution.Network.Snap
public import EthLib.Execution.Proofs.Network.Protocol
public import EthLib.Execution.Proofs.Network.Status
public import EthLib.Execution.Proofs.Trie.HexPrefix
public import EthLib.Serialization.Proofs.Rlp.Encodings
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the snap capability

Each message reads back from its ID and its RLP item on the versions that use its ID.

The decoder reads no other ID or item, so it takes no field more or less than the writer writes.

The codes and the access lists of a checked answer are the requested ones.

A node without the state of a GetStorageRanges request may only send the empty reply.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

/-- An entry reads back from its item, for an account body and for slot data alike. -/
instance {α : Type} [Codec α] [LawfulCodec α] : LawfulCodec (RangeEntry α) where
  ofItem_toItem e := by
    show RangeEntry.ofItem (RangeEntry.toItem e) = _
    simp_fixed_list_roundtrip RangeEntry.ofItem RangeEntry.toItem
  toItem_of_ofItem {item e} h := by
    change RangeEntry.ofItem item = .ok e at h
    unfold RangeEntry.ofItem at h
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    obtain ⟨x, rfl, h1⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨y, rfl, h2⟩ := Item.field_bind_eq_ok.mp h1
    cases h2
    rfl

/-- The item of a 32-byte hash is never the empty string. -/
theorem toItem_hash_ne_empty (h : Hash32) : (Codec.toItem h : Item) ≠ .bytes .empty := by
  intro he
  have := congrArg (fun i => match i with | Item.bytes b => b.size | _ => 0) he
  simp [Codec.toItem, ByteArray.size] at this

/-- An account and its storage root read back from the slim form. -/
theorem ofSlimAccount_slimAccount (account : State.Account) (root : Hash32) :
    ofSlimAccount (slimAccount account root) = .ok (account, root) := by
  obtain ⟨nonce, balance, code⟩ := account
  by_cases hr : root = Trie.emptyTrieRoot Cryptography.Hash.Keccak.keccak256 <;>
    by_cases hc : code = State.EMPTY_CODE_HASH <;>
    simp [ofSlimAccount, slimAccount, hr, hc, toItem_hash_ne_empty, Item.fields, Item.toItems,
      Item.field_toItem, bind, Except.bind, pure, Except.pure]

/-- The slim form converts to the full encoding of its account. -/
theorem fullAccount_slimAccount {account : State.Account} {root : Hash32} {full : ByteArray}
    (hfull : State.encodeAccount account root = .ok full) :
    fullAccount (slimAccount account root) = some full := by
  simp [fullAccount, ofSlimAccount_slimAccount, hfull, Except.toOption]

/-- A byte string is never the body of an account, whatever bytes it holds. -/
theorem fullAccount_bytes (bytes : ByteArray) : fullAccount (.bytes bytes) = none := by
  simp [fullAccount, ofSlimAccount, Item.fields, Item.toItems, bind, Except.bind]

namespace SnapVersion

/-- The number of a version reads back to that version. -/
theorem ofNumber?_number (v : SnapVersion) : ofNumber? v.number = some v := by
  cases v <;> rfl

/-- A number reads to a version exactly when it is the number of that version. -/
theorem ofNumber?_eq_some_iff {n : Nat} {v : SnapVersion} :
    ofNumber? n = some v ↔ v.number = n := by
  constructor
  · intro h
    unfold ofNumber? at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    exact ofNumber?_number v

/-- Two versions with one number are one version. -/
theorem number_injective : Function.Injective number := fun a b h => by
  have := ofNumber?_number a
  rwa [h, ofNumber?_number, Option.some.injEq, eq_comm] at this

/-- Every snap version has at least one message ID. -/
theorem messageCount_ne_zero (v : SnapVersion) : v.messageCount ≠ 0 := by
  cases v <;> decide

end SnapVersion

/-- The multiplexing of RLPx gives a snap capability the message count of its version. -/
theorem capabilityLength_snap (v : SnapVersion) :
    capabilityLength v.capability = v.messageCount := by
  cases v <;> rfl

/-- The multiplexing of RLPx gives an eth capability the message count of its version. -/
theorem capabilityLength_eth (v : EthVersion) :
    capabilityLength v.capability = v.messageCount := by
  cases v <;> rfl

/-- The names of the two capabilities differ. -/
private theorem SNAP_NAME_ne_ETH_NAME : SNAP_NAME ≠ ETH_NAME := by
  decide

/-- The snap and eth count of message IDs is nonzero exactly on a snap or an eth capability. -/
theorem capabilityLength_ne_zero_iff {c : Networking.Devp2p.Capability} :
    capabilityLength c ≠ 0 ↔
      (∃ v : SnapVersion, v.capability = c) ∨ ∃ v : EthVersion, v.capability = c := by
  unfold capabilityLength
  split
  next hname =>
    -- An eth capability has another name.
    have heth : ¬∃ v : EthVersion, v.capability = c := by
      rintro ⟨v, rfl⟩
      exact SNAP_NAME_ne_ETH_NAME hname.symm
    simp only [heth, or_false]
    constructor
    · intro h
      cases hv : SnapVersion.ofNumber? c.version with
      | none => simp [hv] at h
      | some v =>
        refine ⟨v, ?_⟩
        cases c
        simp only [SnapVersion.capability, Networking.Devp2p.Capability.mk.injEq]
        exact ⟨hname.symm, SnapVersion.ofNumber?_eq_some_iff.mp hv⟩
    · rintro ⟨v, rfl⟩
      simp only [SnapVersion.capability, SnapVersion.ofNumber?_number, Option.map_some,
        Option.getD_some]
      exact SnapVersion.messageCount_ne_zero v
  next hname =>
    -- A snap capability has another name.
    have hsnap : ¬∃ v : SnapVersion, v.capability = c := by
      rintro ⟨v, rfl⟩
      exact hname rfl
    simp only [hsnap, false_or]
    exact ethLength_ne_zero_iff

namespace SnapMessage

/-- Each access list of a message keeps the bytes of its own encoding. -/
def EncodedItemsAgree (m : SnapMessage) : Prop :=
  ∀ e ∈ m.encodedItems, Serialization.Rlp.encode e.item = .ok e.bytes

/-- A message whose ID the version uses reads back from its ID and its item.

Its access lists must keep their own encodings, and `data` must encode its item. -/
theorem ofItem_toItem {version : SnapVersion} {m : SnapMessage} {data : ByteArray}
    (hm : usesId version m.id) (hk : m.EncodedItemsAgree)
    (hd : Serialization.Rlp.encode m.toItem = .ok data) :
    ofItem version m.id m.toItem data = .ok m := by
  cases m
  case blockAccessLists i ls =>
    -- The encodings cut from the payload are those that the access lists keep.
    obtain ⟨payload, hp, hpe⟩ := payloadEncodings_of_encode hd
    obtain ⟨encodings, hl, hz⟩ :=
      bind_ok_iff.mp ((zip_listEncodings_eq_ok_iff hp).mpr ⟨rfl, hk⟩)
    simp_all [ofItem, SnapMessage.id, toItem, Item.toItems, Item.field_toItem, bind,
      Except.bind, pure, Except.pure, Except.mapError]
  all_goals
    simp_all [ofItem, SnapMessage.id, toItem, Item.toItems, Item.field_toItem, bind,
      Except.bind, pure, Except.pure, Except.mapError]

/-- A message reads exactly from its own ID and its item, on a version that uses its ID.

So the decoder takes no item other than the one the writer writes, and no ID of another version.

When `data` encodes the item, each access list keeps its own encoding. -/
theorem ofItem_eq_ok_iff {version : SnapVersion} {id : Nat} {item : Item} {data : ByteArray}
    {m : SnapMessage} (hd : Serialization.Rlp.encode item = .ok data) :
    ofItem version id item data = .ok m ↔
      id = m.id ∧ usesId version m.id ∧ item = m.toItem ∧ m.EncodedItemsAgree := by
  constructor
  · intro h
    unfold ofItem at h
    by_cases hu : usesId version id = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [mapError_ok_iff, bind_ok_iff] at h
      obtain ⟨items, hitems, h⟩ := h
      obtain rfl := Item.toItems_eq_ok.mp hitems
      split at h
      case h_10 i ls =>
        -- Each access list is paired with its own encoding, cut from the payload.
        obtain ⟨_, rfl, h₁⟩ := Item.field_bind_eq_ok.mp h
        obtain ⟨lists, hls, h₂⟩ := bind_ok_iff.mp h₁
        obtain rfl := Item.toItems_eq_ok.mp (mapError_ok_iff.mp hls)
        obtain ⟨encodings, hl, h₃⟩ := bind_ok_iff.mp h₂
        obtain ⟨kept, hz, h₄⟩ := bind_ok_iff.mp h₃
        cases h₄
        obtain ⟨payload, hp, hpe⟩ := payloadEncodings_of_encode hd
        obtain ⟨rfl, hk⟩ :=
          (zip_listEncodings_eq_ok_iff (kept := kept) hp).mp
            (by simp [← hpe, hl, bind, Except.bind, hz])
        exact ⟨rfl, hu, rfl, hk⟩
      all_goals
        repeat
          rw [Item.field_bind_eq_ok] at h
          obtain ⟨_, rfl, h⟩ := h
        cases h
        all_goals exact ⟨rfl, hu, rfl, by simp [EncodedItemsAgree, encodedItems]⟩
    · simp [hu, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rintro ⟨rfl, hm, rfl, hk⟩
    exact ofItem_toItem hm hk hd

/-- A message that the decoder reads from `data` encodes back to exactly `data`.

The RLP decoder takes only canonical input, and the message keeps its whole item. -/
theorem encode_of_decode {version : SnapVersion} {id : Nat} {data : ByteArray} {m : SnapMessage}
    (h : decode version id data = .ok m) : m.encode = .ok data := by
  unfold decode at h
  cases hd : Serialization.Rlp.decode data with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok item =>
    simp only [hd, Except.mapError, bind, Except.bind] at h
    obtain ⟨-, -, rfl, -⟩ := (ofItem_eq_ok_iff (encode_decode data _ hd)).mp h
    simp [encode, encode_decode data _ hd, Except.mapError]

/-- Each access list that the decoder reads from `data` keeps the bytes of its encoding.

So its hash reads those bytes, and no caller has to encode it again. -/
theorem encodedItemsAgree_of_decode {version : SnapVersion} {id : Nat} {data : ByteArray}
    {m : SnapMessage}
    (h : decode version id data = .ok m) : m.EncodedItemsAgree := by
  unfold decode at h
  cases hd : Serialization.Rlp.decode data with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok item =>
    simp only [hd, Except.mapError, bind, Except.bind] at h
    -- The data is the encoding of the item, so the reader pairs each list with its encoding.
    exact ((ofItem_eq_ok_iff (encode_decode data _ hd)).mp h).2.2.2

/-- A message whose ID a version uses reads back from its ID and the bytes of its encoding.

Its access lists must keep the bytes of their own encodings. -/
theorem decode_encode {version : SnapVersion} {m : SnapMessage} {data : ByteArray}
    (hm : usesId version m.id) (hk : m.EncodedItemsAgree) (h : m.encode = .ok data) :
    decode version m.id data = .ok m := by
  -- The encoder writes the RLP item of the message, so the RLP decoder reads that item back.
  have hd : Serialization.Rlp.encode m.toItem = .ok data := by
    unfold encode at h
    cases he : Serialization.Rlp.encode m.toItem <;> simp_all [Except.mapError]
  simp [decode, Serialization.Rlp.decode_encode _ _ hd, ofItem_toItem hm hk hd, Except.mapError,
    bind, Except.bind]

/-- Two messages whose ID a version uses, with one ID and one encoding, are the same message.

The access lists of each must keep the bytes of their own encodings. -/
theorem eq_of_encode_eq {version : SnapVersion} {m₁ m₂ : SnapMessage} {data : ByteArray}
    (hm₁ : usesId version m₁.id) (hk₁ : m₁.EncodedItemsAgree) (h₁ : m₁.encode = .ok data)
    (hk₂ : m₂.EncodedItemsAgree) (h₂ : m₂.encode = .ok data) (hid : m₁.id = m₂.id) : m₁ = m₂ := by
  -- Both decode from the same ID and the same bytes, and decoding is a function.
  have e₂ := decode_encode (hid ▸ hm₁) hk₂ h₂
  rw [← hid, decode_encode hm₁ hk₁ h₁] at e₂
  exact Except.ok.inj e₂

/-- snap/2 rejects GetTrieNodes and TrieNodes, which it removes. -/
theorem ofItem_snap2_trieNodes (item : Item) (data : ByteArray) :
    ofItem .snap2 0x06 item data = .error (.unknownId 0x06) ∧
      ofItem .snap2 0x07 item data = .error (.unknownId 0x07) := by
  simp [ofItem, usesId, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- snap/1 rejects GetBlockAccessLists and BlockAccessLists, which snap/2 adds. -/
theorem ofItem_snap1_accessLists (item : Item) (data : ByteArray) :
    ofItem .snap1 0x08 item data = .error (.unknownId 0x08) ∧
      ofItem .snap1 0x09 item data = .error (.unknownId 0x09) := by
  simp [ofItem, usesId, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A version rejects every ID from `n` on as unknown exactly when its count of IDs is at most `n`.

So the count of IDs of a version is the first ID from which every ID is unknown to it. -/
theorem messageCount_le_iff_unknownId {version : SnapVersion} {n : Nat} :
    version.messageCount ≤ n ↔
      ∀ id, n ≤ id → ∀ item data, ofItem version id item data = .error (.unknownId id) := by
  constructor
  · intro h id hid item data
    have hu : usesId version id = false := by
      cases version <;> simp [usesId, SnapVersion.messageCount] at h ⊢ <;> omega
    simp [ofItem, hu, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    have last (m : SnapMessage) (hm : usesId version m.id) (hk : m.EncodedItemsAgree)
        (hm' : ∃ data, Serialization.Rlp.encode m.toItem = .ok data)
        (hid : m.id = version.messageCount - 1) : False := by
      obtain ⟨data, hd⟩ : ∃ data, Serialization.Rlp.encode m.toItem = .ok data := hm'
      have := h m.id (by omega) m.toItem data
      rw [ofItem_toItem hm hk hd] at this
      cases this
    cases version
    · exact last (.trieNodes 0 []) (by decide) (by simp [EncodedItemsAgree, encodedItems])
        ⟨_, rfl⟩ rfl
    · exact last (.blockAccessLists 0 []) (by decide)
        (by simp [EncodedItemsAgree, encodedItems]) ⟨_, rfl⟩ rfl

/-- A response that answers a request repeats its request ID. -/
theorem requestId_of_answers {request response : SnapMessage}
    (h : answers request response = true) : request.requestId = response.requestId := by
  cases request <;> cases response <;> simp_all [answers, requestId]

end SnapMessage

/-- Two errors with one code come from one constructor. -/
theorem SnapError.code_injective (e₁ e₂ : SnapError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective SnapError.code

/-- The codes of a checked answer hash to requested hashes, in the order of the request. -/
theorem sublist_of_codesAnswer {requested : List Hash32} {codes : List ByteArray}
    (h : codesAnswer requested codes) :
    (codes.map Cryptography.Hash.Keccak.keccak256).Sublist requested :=
  List.isSublist_iff_sublist.mp h

/-- An answer of access lists passes the check exactly when two conditions hold.

It holds no more entries than there are expected hashes.

Each entry is the empty string, or the bytes it was read from hash to the expected hash there.

A decoded answer keeps the encoding of each entry as those bytes. -/
theorem accessListsAnswer_eq_true_iff {expected : List Hash32} {lists : List Encoded} :
    accessListsAnswer expected lists = true ↔
      lists.length ≤ expected.length ∧
        ∀ (i : Nat) (hi : i < lists.length) (he : i < expected.length),
          lists[i].item = .bytes .empty ∨
            Cryptography.Hash.Keccak.keccak256 lists[i].bytes = expected[i] := by
  simp only [accessListsAnswer, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun hlen => ?_
  rw [List.forall_mem_iff_forall_getElem]
  simp only [List.length_zip, List.getElem_zip, Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun H i hi he => ?_, fun H i hi => ?_⟩
  · rcases H i (by omega) with h | h
    · exact .inl h
    · exact .inr (eq_of_beq h)
  · rcases H i (by omega) (by omega) with h | h
    · exact .inl h
    · right
      rw [h]
      exact beq_self_eq_true _

/-- Each access list of a checked answer is absent, or hashes to the access list hash of its block.

That block is the one at its position. -/
theorem of_accessListsAnswer {expected : List Hash32} {lists : List Encoded}
    (h : accessListsAnswer expected lists) :
    lists.length ≤ expected.length ∧
      ∀ (i : Nat) (hi : i < lists.length) (he : i < expected.length),
        lists[i].item = .bytes .empty ∨
          Cryptography.Hash.Keccak.keccak256 lists[i].bytes = expected[i] :=
  accessListsAnswer_eq_true_iff.mp h

/-! ## Trie node paths -/

/-- An account hash of 32 bytes reads as its 64 nibbles. -/
theorem readAccountHash_of_size {bytes : ByteArray} (h : bytes.size = 32) :
    readAccountHash bytes = .ok (Trie.bytesToNibbleList bytes) := by
  simp [readAccountHash, h]

/-- An account hash of any other length is rejected, with its length. -/
theorem readAccountHash_of_size_ne {bytes : ByteArray} (h : bytes.size ≠ 32) :
    readAccountHash bytes = .error (.accountHashLength bytes.size) := by
  simp [readAccountHash, h]

/-- A compact path of at most 63 nibbles reads as the nibbles it encodes, whatever its flag.

Its encoding has 32 bytes at 62 and 63 nibbles, and it still reads as a compact path. -/
theorem readPath_compact (path : TriePath) (isLeaf : Bool)
    -- The path has at most 63 nibbles, so its encoding has at most 32 bytes.
    (h : path.length ≤ 63) :
    readPath (Trie.nibbleListToCompact path isLeaf) = .ok path := by
  have hsize := Trie.size_nibbleListToCompact path isLeaf
  simp [readPath, show (Trie.nibbleListToCompact path isLeaf).size ≤ 32 by omega,
    Trie.compactToNibbleList_nibbleListToCompact]

/-- A compact path of 64 or more nibbles exceeds 32 bytes and is rejected. -/
theorem readPath_compact_eq_error (path : TriePath) (isLeaf : Bool)
    -- The path has at least 64 nibbles, so its encoding has at least 33 bytes.
    (h : 64 ≤ path.length) :
    readPath (Trie.nibbleListToCompact path isLeaf) =
      .error (.pathLength (path.length / 2 + 1)) := by
  have hsize := Trie.size_nibbleListToCompact path isLeaf
  unfold readPath
  rw [ite_eq_right (by omega), hsize]

/-- With either flag, a compact path reads back as itself exactly when it has at most 63 nibbles. -/
theorem readPath_compact_eq_ok_iff (path : TriePath) (isLeaf : Bool) :
    readPath (Trie.nibbleListToCompact path isLeaf) = .ok path ↔ path.length ≤ 63 := by
  refine ⟨fun hread => Nat.le_of_not_gt fun hgt => ?_, readPath_compact path isLeaf⟩
  -- From 64 nibbles the read fails.
  rw [readPath_compact_eq_error path isLeaf (by omega)] at hread
  cases hread

/-- Bytes read as a path exactly when they encode it compactly and it has at most 63 nibbles.

So no bytes read as a path of more than 63 nibbles. -/
theorem readPath_eq_ok_iff (bytes : ByteArray) (path : TriePath) :
    readPath bytes = .ok path ↔
      -- The bytes are the compact encoding of the path, with the leaf flag or without it.
      (Trie.nibbleListToCompact path true = bytes ∨ Trie.nibbleListToCompact path false = bytes) ∧
        -- The path has at most 63 nibbles, so its encoding has at most 32 bytes.
        path.length ≤ 63 := by
  constructor
  · intro h
    unfold readPath at h
    split at h
    · split at h
      · rename_i decoded hdec
        obtain ⟨decodedPath, isLeaf⟩ := decoded
        simp only [Except.ok.injEq] at h
        subst h
        -- The decoder accepts only encodings, and an encoding of 32 bytes has at most 63 nibbles.
        have henc := Trie.nibbleListToCompact_of_compactToNibbleList hdec
        have hsize := Trie.size_nibbleListToCompact decodedPath isLeaf
        rw [henc] at hsize
        refine ⟨?_, by omega⟩
        cases isLeaf
        · exact .inr henc
        · exact .inl henc
      · cases h
    · cases h
  · rintro ⟨hbytes | hbytes, hlen⟩ <;> subst hbytes <;> exact readPath_compact path _ hlen

/-- A group read from a list of paths asks for one node per path after the first.

A list of one path asks for one node. -/
theorem nodeCount_readGroup {paths : List ByteArray} {group : PathGroup}
    (h : readGroup paths = .ok group) : nodeCount [group] = max 1 (paths.length - 1) := by
  rcases paths with _ | ⟨account, _ | ⟨slot, more⟩⟩
  · cases h
  · simp only [readGroup] at h
    cases hr : readPath account <;>
      simp [hr, bind, Except.bind, pure, Except.pure] at h
    subst h
    simp [nodeCount]
  · simp only [readGroup] at h
    cases ha : readAccountHash account <;> cases hs : readPath slot <;>
      cases hm : more.mapM readPath <;>
      simp [ha, hs, hm, bind, Except.bind, pure, Except.pure] at h
    subst h
    simp [nodeCount, mapM_ok_length hm]

/-- The account of a storage group read from a list of paths is a full path of 64 nibbles. -/
theorem length_account_of_readGroup {paths : List ByteArray} {account : TriePath}
    {slots : List TriePath} {nonempty : slots ≠ []}
    -- The list reads as a storage group with this account.
    (h : readGroup paths = .ok (.storage account slots nonempty)) :
    account.length = 64 := by
  rcases paths with _ | ⟨first, _ | ⟨slot, more⟩⟩
  · cases h
  · simp only [readGroup] at h
    cases hr : readPath first <;> simp [hr, bind, Except.bind, pure, Except.pure] at h
  · simp only [readGroup] at h
    cases ha : readAccountHash first <;> cases hs : readPath slot <;>
      cases hm : more.mapM readPath <;>
      simp [ha, hs, hm, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rfl, -⟩ := h
    -- Only 32 bytes read as an account hash, and they hold 64 nibbles.
    by_cases hsize : first.size = 32
    · rw [readAccountHash_of_size hsize, Except.ok.injEq] at ha
      rw [← ha, Trie.length_bytesToNibbleList, hsize]
    · rw [readAccountHash_of_size_ne hsize] at ha
      cases ha

/-- The lists of paths read as one group each, in order. -/
theorem length_readGroups {paths : List (List ByteArray)} {groups : List PathGroup}
    (h : readGroups paths = .ok groups) : groups.length = paths.length :=
  mapM_ok_length h

/-- Every prefix of an accepted TrieNodes answer is accepted. -/
theorem trieNodesAnswer_take {groups : List PathGroup} {nodes : List ByteArray}
    (h : trieNodesAnswer groups nodes = true) (n : Nat) :
    trieNodesAnswer groups (nodes.take n) = true := by
  simp only [trieNodesAnswer, decide_eq_true_eq, List.length_take] at h ⊢
  omega

/-! ## The storage ranges that a node sends -/

/-- Ranges follow wanted ones exactly when they are empty, or a prefix of them.

Only the last range may be cut short. -/
theorem rangesPrefix_iff {α : Type} [DecidableEq α] {wanted ranges : List (List α)} :
    rangesPrefix wanted ranges = true ↔
      ranges = [] ∨ ∃ (before : List (List α)) (last rest : List α),
        ranges = before ++ [last] ∧ before ++ [last ++ rest] <+: wanted := by
  induction ranges generalizing wanted with
  | nil => simp [rangesPrefix]
  | cons range ranges ih =>
    cases wanted with
    | nil =>
      cases ranges <;> simp [rangesPrefix]
    | cons w ws =>
      cases ranges with
      | nil =>
        simp only [rangesPrefix, List.isPrefixOf_iff_prefix, reduceCtorEq, false_or]
        constructor
        · rintro ⟨rest, hrest⟩
          exact ⟨[], range, rest, rfl, by simp [hrest]⟩
        · rintro ⟨before, last, rest, hl, hp⟩
          obtain ⟨rfl, rfl⟩ : before = [] ∧ range = last := by
            cases before with
            | nil => simpa using hl
            | cons b bs => simp at hl
          exact ⟨rest, by simpa [List.cons_prefix_cons] using hp⟩
      | cons next ranges =>
        simp only [rangesPrefix, Bool.and_eq_true, decide_eq_true_eq, ih, reduceCtorEq,
          false_or]
        constructor
        · rintro ⟨rfl, before, last, rest, hl, hp⟩
          exact ⟨range :: before, last, rest, by simp [hl], by
            simpa [List.cons_prefix_cons] using hp⟩
        · rintro ⟨before, last, rest, hl, hp⟩
          cases before with
          | nil => simp at hl
          | cons b before =>
            simp only [List.cons_append, List.cons.injEq] at hl
            obtain ⟨rfl, hl⟩ := hl
            simp only [List.cons_append, List.cons_prefix_cons] at hp
            exact ⟨hp.1, before, last, rest, hl, hp.2⟩

/-- Ranges follow themselves. -/
theorem rangesPrefix_self {α : Type} [DecidableEq α] :
    ∀ ranges : List (List α), rangesPrefix ranges ranges = true
  | [] => rfl
  | [range] => by simp [rangesPrefix]
  | range :: next :: ranges => by simp [rangesPrefix, rangesPrefix_self (next :: ranges)]

/-- The accounts read through `mapM` fail exactly when one of them is missing. -/
private theorem mapM_eq_none_iff {slotsOf : Hash32 → Option (List (RangeEntry ByteArray))}
    {accounts : List Hash32} :
    accounts.mapM slotsOf = none ↔ ∃ account ∈ accounts, slotsOf account = none := by
  induction accounts with
  | nil => simp
  | cons a l ih =>
    cases ha : slotsOf a with
    | none => simp [List.mapM_cons, ha]
    | some full => cases hl : l.mapM slotsOf <;> simp_all [List.mapM_cons]

/-- The accounts read through `mapM` keep their number. -/
private theorem length_of_mapM_eq_some {slotsOf : Hash32 → Option (List (RangeEntry ByteArray))}
    {accounts : List Hash32} {stored : List (List (RangeEntry ByteArray))}
    (h : accounts.mapM slotsOf = some stored) : stored.length = accounts.length := by
  induction accounts generalizing stored with
  | nil => simp_all
  | cons a l ih =>
    cases ha : slotsOf a <;> cases hl : l.mapM slotsOf <;> simp [List.mapM_cons, ha, hl] at h
    subst h
    simp [ih hl]

/-- The request finds no state exactly when the node lacks the root or a requested account. -/
theorem storageRangesWanted_eq_none_iff
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32} :
    storageRangesWanted storage root accounts start = none ↔
      storage root = none ∨
        ∃ slotsOf, storage root = some slotsOf ∧ ∃ account ∈ accounts, slotsOf account = none := by
  unfold storageRangesWanted
  cases hr : storage root with
  | none => simp
  | some slotsOf =>
    simp only [Option.bind_eq_bind, Option.bind_some, reduceCtorEq, Option.some.injEq,
      exists_eq_left', false_or, ← mapM_eq_none_iff]
    cases accounts.mapM slotsOf with
    | none => simp
    | some stored => simp; split <;> simp

/-- Without the state, the only answer that follows the rule is the empty reply. -/
theorem servesStorageRanges_of_none
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32}
    (h : storageRangesWanted storage root accounts start = none)
    {slots : List (List (RangeEntry ByteArray))} {proof : List ByteArray} :
    servesStorageRanges storage root accounts start slots proof = true ↔
      slots = [] ∧ proof = [] := by
  simp [servesStorageRanges, h]

/-- With the state, an answer follows the rule exactly when its ranges follow the wanted ones. -/
theorem servesStorageRanges_of_some
    -- Take the slots that the node holds under each state root, the request and the wanted ranges.
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32} {wanted : List (List (RangeEntry ByteArray))}
    -- The node has the state and every requested account, and the request wants `wanted`.
    (h : storageRangesWanted storage root accounts start = some wanted)
    -- Take the ranges and the proof of the answer.
    {slots : List (List (RangeEntry ByteArray))} {proof : List ByteArray} :
    -- The answer follows the rule.
    servesStorageRanges storage root accounts start slots proof = true ↔
      -- The answer holds no range.
      (slots = [] ∨
        -- Or its ranges are some ranges `before` followed by a last range `last`.
        ∃ (before : List (List (RangeEntry ByteArray)))
          (last rest : List (RangeEntry ByteArray)),
          slots = before ++ [last] ∧
          -- And `before`, then `last` followed by some `rest`, start the wanted ranges.
          before ++ [last ++ rest] <+: wanted) ∧
        -- It holds a slot when one is wanted.
        (wanted.flatten ≠ [] → slots.flatten ≠ []) ∧
        -- It holds a range when an account is requested.
        (accounts ≠ [] → slots ≠ []) := by
  simp only [servesStorageRanges, h, Bool.and_eq_true, rangesPrefix_iff, Bool.or_eq_true,
    List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨hp, hw⟩, ha⟩
    exact ⟨hp, fun hne => hw.resolve_left hne, fun hne => ha.resolve_left hne⟩
  · rintro ⟨hp, hw, ha⟩
    exact ⟨⟨hp, (Classical.em (wanted.flatten = [])).imp id hw⟩,
      (Classical.em (accounts = [])).imp id ha⟩

/-- The wanted ranges hold one range for each requested account. -/
theorem length_storageRangesWanted
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32} {wanted : List (List (RangeEntry ByteArray))}
    (h : storageRangesWanted storage root accounts start = some wanted) :
    wanted.length = accounts.length := by
  unfold storageRangesWanted at h
  cases hr : storage root with
  | none => simp [hr] at h
  | some slotsOf =>
    cases hm : accounts.mapM slotsOf with
    | none => simp [hr, hm] at h
    | some stored =>
      simp only [hr, hm, Option.bind_eq_bind, Option.bind_some] at h
      split at h <;> simp at h <;> subst h <;> simp [length_of_mapM_eq_some hm]

/-- An answer that follows the rule holds at most one range for each requested account. -/
theorem length_le_of_servesStorageRanges
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32} {slots : List (List (RangeEntry ByteArray))}
    {proof : List ByteArray}
    (h : servesStorageRanges storage root accounts start slots proof = true) :
    slots.length ≤ accounts.length := by
  cases hw : storageRangesWanted storage root accounts start with
  | none => simp [(servesStorageRanges_of_none hw).mp h]
  | some wanted =>
    rw [← length_storageRangesWanted hw]
    obtain ⟨hp | ⟨before, last, rest, rfl, hp⟩, -⟩ := (servesStorageRanges_of_some hw).mp h
    · simp [hp]
    · have := hp.length_le
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega

/-- With the state, the wanted ranges themselves follow the rule, with any proof. -/
theorem servesStorageRanges_wanted
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32} {wanted : List (List (RangeEntry ByteArray))}
    (h : storageRangesWanted storage root accounts start = some wanted) (proof : List ByteArray) :
    servesStorageRanges storage root accounts start wanted proof = true := by
  refine (servesStorageRanges_of_some h).mpr ⟨(rangesPrefix_iff.mp (rangesPrefix_self _)),
    fun hne => hne, fun hne hw => hne ?_⟩
  subst hw
  have := length_storageRangesWanted h
  exact List.length_eq_zero_iff.mp (by simpa using this.symm)

/-- With the state of a requested account, the empty reply does not follow the rule.

So the requester never reads the answer of a node with the state as that reply. -/
theorem servesStorageRanges_nil_of_some
    {storage : StorageByRoot} {root : Hash32}
    {accounts : List Hash32} {start : Hash32} {wanted : List (List (RangeEntry ByteArray))}
    (h : storageRangesWanted storage root accounts start = some wanted) (hne : accounts ≠ [])
    (proof : List ByteArray) :
    servesStorageRanges storage root accounts start [] proof = false := by
  cases hs : servesStorageRanges storage root accounts start [] proof
  · rfl
  · exact absurd rfl (((servesStorageRanges_of_some h).mp hs).2.2 hne)

/-- For a single account, every slot of an answer that follows the rule is from the start on.

The prefix rule also keeps it from skipping a slot after the start. -/
theorem le_of_servesStorageRanges_single
    {storage : StorageByRoot} {root : Hash32}
    {account start : Hash32} {slots : List (List (RangeEntry ByteArray))}
    {proof : List ByteArray}
    (h : servesStorageRanges storage root [account] start slots proof = true) :
    ∀ range ∈ slots, ∀ entry ∈ range, ¬entry.hash.toList < start.toList := by
  intro range hrange entry hentry
  cases hw : storageRangesWanted storage root [account] start with
  | none => simp [(servesStorageRanges_of_none hw).mp h] at hrange
  | some wanted =>
    -- Each wanted range of a single account holds only the slots from the start on.
    have hfrom : ∀ r ∈ wanted, ∀ e ∈ r, ¬e.hash.toList < start.toList := by
      unfold storageRangesWanted at hw
      cases hr : storage root with
      | none => simp [hr] at hw
      | some slotsOf =>
        cases ha : slotsOf account with
        | none => simp [hr, ha] at hw
        | some stored =>
          simp [hr, ha] at hw
          subst hw
          intro r hr' e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          subst hr'
          simpa using (List.mem_filter.mp he).2
    -- Each range sent sits inside a wanted range.
    obtain ⟨hp | ⟨before, last, rest, rfl, hp⟩, -⟩ := (servesStorageRanges_of_some hw).mp h
    · simp [hp] at hrange
    · obtain ⟨tail, htail⟩ := hp
      rcases List.mem_append.mp hrange with hb | hl
      · exact hfrom range (by rw [← htail]; simp [hb]) entry hentry
      · obtain rfl : range = last := by simpa using hl
        exact hfrom (range ++ rest) (by rw [← htail]; simp) entry (by simp [hentry])

/-- A node with the root but without one of two requested accounts may not send a range. -/
theorem servesStorageRanges_missing
    -- Take the slots that the node holds under each state root, and the root.
    {storage : StorageByRoot} {root : Hash32}
    -- Take the slots of each account under the root.
    {slotsOf : Hash32 → Option (List (RangeEntry ByteArray))}
    -- The node has the state of the root.
    (hroot : storage root = some slotsOf)
    -- Take two requested accounts, `present` and `missing`, and a range.
    {present missing : Hash32} {range : List (RangeEntry ByteArray)}
    -- The node does not have the account `missing`.
    (hmissing : slotsOf missing = none)
    -- Take the starting hash and the proof of the answer.
    {start : Hash32} {proof : List ByteArray} :
    -- One range for the other account, `present`, does not follow the rule.
    servesStorageRanges storage root [present, missing] start [range] proof = false ∧
      -- That range followed by an empty range fails too, since the node must send the empty reply.
      servesStorageRanges storage root [present, missing] start [range, []] proof = false := by
  have hw : storageRangesWanted storage root [present, missing] start = none :=
    storageRangesWanted_eq_none_iff.mpr (.inr ⟨slotsOf, hroot, missing, by simp, hmissing⟩)
  have h := fun slots => servesStorageRanges_of_none hw (slots := slots) (proof := proof)
  constructor
  · cases hs : servesStorageRanges storage root [present, missing] start [range] proof
    · rfl
    · simpa using (h _).mp hs
  · cases hs : servesStorageRanges storage root [present, missing] start [range, []] proof
    · rfl
    · simpa using (h _).mp hs

/-! ## The account range that a node sends -/

/-- The request finds no state exactly when the node lacks the root. -/
theorem accountRangeWanted_eq_none_iff {accountsAt : AccountsByRoot} {root start limit : Hash32} :
    accountRangeWanted accountsAt root start limit = none ↔ accountsAt root = none := by
  unfold accountRangeWanted
  cases accountsAt root <;> simp

/-- Without the state, the only answer that follows the rule is the empty reply. -/
theorem servesAccountRange_of_none {accountsAt : AccountsByRoot} {root start limit : Hash32}
    (h : accountRangeWanted accountsAt root start limit = none)
    {accounts : List (RangeEntry Item)} {proof : List ByteArray} :
    servesAccountRange accountsAt root start limit accounts proof = true ↔
      accounts = [] ∧ proof = [] := by
  simp [servesAccountRange, h]

/-- With the state, an answer follows the rule exactly when it starts the wanted accounts.

It must hold an account when one is wanted. -/
theorem servesAccountRange_of_some {accountsAt : AccountsByRoot} {root start limit : Hash32}
    {wanted : List (RangeEntry Item)}
    (h : accountRangeWanted accountsAt root start limit = some wanted)
    {accounts : List (RangeEntry Item)} {proof : List ByteArray} :
    servesAccountRange accountsAt root start limit accounts proof = true ↔
      accounts <+: wanted ∧ (wanted ≠ [] → accounts ≠ []) := by
  simp only [servesAccountRange, h, Bool.and_eq_true, List.isPrefixOf_iff_prefix, Bool.or_eq_true,
    List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨hp, hw⟩
    exact ⟨hp, fun hne => hw.resolve_left hne⟩
  · rintro ⟨hp, hw⟩
    exact ⟨hp, (Classical.em (wanted = [])).imp id hw⟩

/-- With the state, the wanted accounts themselves follow the rule, with any proof. -/
theorem servesAccountRange_wanted {accountsAt : AccountsByRoot} {root start limit : Hash32}
    {wanted : List (RangeEntry Item)}
    (h : accountRangeWanted accountsAt root start limit = some wanted)
    (proof : List ByteArray) :
    servesAccountRange accountsAt root start limit wanted proof = true :=
  (servesAccountRange_of_some h).mpr ⟨List.prefix_refl _, id⟩

/-- The wanted accounts, with the state: those up to the limit hash, else the first one after it. -/
private theorem accountRangeWanted_of_some {accountsAt : AccountsByRoot}
    -- Take the root, the two hashes and the accounts that the node holds under the root.
    {root start limit : Hash32} {stored : List (RangeEntry Item)}
    -- The node holds those accounts under the root.
    (hroot : accountsAt root = some stored) :
    -- The request wants the accounts below.
    accountRangeWanted accountsAt root start limit =
      -- With no account from the starting hash up to the limit hash.
      some (if (stored.filter fun entry => !decide (entry.hash.toList < start.toList)).filter
          (fun entry => !decide (limit.toList < entry.hash.toList)) = [] then
        -- The first account from the starting hash on, if any.
        (stored.filter fun entry => !decide (entry.hash.toList < start.toList)).take 1
      -- Else the accounts from the starting hash up to the limit hash.
      else (stored.filter fun entry => !decide (entry.hash.toList < start.toList)).filter
          fun entry => !decide (limit.toList < entry.hash.toList)) := by
  simp [accountRangeWanted, hroot, List.isEmpty_iff]

/-- With the state of an account from the starting hash on, the empty reply breaks the rule.

So the requester never reads the answer of a node with such an account as that reply. -/
theorem servesAccountRange_nil_of_some {accountsAt : AccountsByRoot} {root start limit : Hash32}
    -- Take the accounts that the node holds under the root.
    {stored : List (RangeEntry Item)} (hroot : accountsAt root = some stored)
    -- One of them is at the starting hash or after it.
    {entry : RangeEntry Item} (hentry : entry ∈ stored) (hstart : ¬entry.hash.toList < start.toList)
    (proof : List ByteArray) :
    servesAccountRange accountsAt root start limit [] proof = false := by
  -- The account is among those from the starting hash on, so some account is wanted.
  have hfrom : entry ∈ stored.filter fun entry => !decide (entry.hash.toList < start.toList) :=
    List.mem_filter.mpr ⟨hentry, by simpa using hstart⟩
  have hne : (stored.filter fun entry => !decide (entry.hash.toList < start.toList)) ≠ [] :=
    List.ne_nil_of_mem hfrom
  cases hs : servesAccountRange accountsAt root start limit [] proof
  · rfl
  · have hw := ((servesAccountRange_of_some (accountRangeWanted_of_some hroot)).mp hs).2
    split at hw
    · exact absurd rfl (hw (by simpa [List.take_eq_nil_iff] using hne))
    · exact absurd rfl (hw (by assumption))

/-- Every account of an answer that follows the rule is stored, at the starting hash or after. -/
theorem mem_of_servesAccountRange {accountsAt : AccountsByRoot} {root start limit : Hash32}
    -- Take the accounts that the node holds under the root.
    {stored : List (RangeEntry Item)} (hroot : accountsAt root = some stored)
    -- Take an answer and its proof.
    {accounts : List (RangeEntry Item)} {proof : List ByteArray}
    -- The answer follows the rule.
    (h : servesAccountRange accountsAt root start limit accounts proof = true)
    -- Take an account of the answer.
    {entry : RangeEntry Item} (hentry : entry ∈ accounts) :
    -- The node holds it, and it is not before the starting hash.
    entry ∈ stored ∧ ¬entry.hash.toList < start.toList := by
  have hp := ((servesAccountRange_of_some (accountRangeWanted_of_some hroot)).mp h).1
  have hwanted := hp.subset hentry
  -- Both forms of the wanted accounts are taken from those from the starting hash on.
  have hfrom : entry ∈ stored.filter fun entry => !decide (entry.hash.toList < start.toList) := by
    split at hwanted
    · exact List.mem_of_mem_take hwanted
    · exact (List.mem_filter.mp hwanted).1
  simpa using List.mem_filter.mp hfrom

/-- An answer that follows the rule passes the limit hash only with one account.

The node then holds no account from the starting hash up to the limit hash. -/
theorem eq_singleton_of_servesAccountRange {accountsAt : AccountsByRoot} {root start limit : Hash32}
    -- Take the accounts that the node holds under the root.
    {stored : List (RangeEntry Item)} (hroot : accountsAt root = some stored)
    -- Take an answer and its proof.
    {accounts : List (RangeEntry Item)} {proof : List ByteArray}
    -- The answer follows the rule.
    (h : servesAccountRange accountsAt root start limit accounts proof = true)
    -- Take an account of the answer.
    {entry : RangeEntry Item} (hentry : entry ∈ accounts)
    -- That account is after the limit hash.
    (hpast : limit.toList < entry.hash.toList) :
    -- The answer holds that account alone.
    accounts = [entry] ∧
      -- Every stored account at the starting hash or after it is after the limit hash.
      ∀ other ∈ stored, ¬other.hash.toList < start.toList → limit.toList < other.hash.toList := by
  have hp := ((servesAccountRange_of_some (accountRangeWanted_of_some hroot)).mp h).1
  have hwanted := hp.subset hentry
  split at hp
  · rename_i hinside
    refine ⟨?_, fun other hother hstart => ?_⟩
    · -- The answer starts a list of at most one account, and holds `entry`.
      have hlength := hp.length_le
      simp only [List.length_take] at hlength
      match accounts, hentry with
      | [single], hentry => simp_all
      | _ :: _ :: _, _ => simp at hlength; omega
    · -- No account from the starting hash on is up to the limit hash.
      have hnot := List.filter_eq_nil_iff.mp hinside other
        (List.mem_filter.mpr ⟨hother, by simpa using hstart⟩)
      simpa using hnot
  · -- Every wanted account is up to the limit hash, so `entry` is not one.
    split at hwanted
    · contradiction
    · have := (List.mem_filter.mp hwanted).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact absurd hpast this

end EthLib.Execution.Network
