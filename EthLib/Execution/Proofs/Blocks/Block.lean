module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Blocks.Block
public import EthLib.Execution.Proofs.Blocks.Header
public import EthLib.Execution.Proofs.Blocks.Withdrawal
public import EthLib.Serialization.Proofs.Rlp.Canonical
public import EthLib.Serialization.Proofs.Rlp.RoundTrip

/-!
# Proofs: blocks

At every fork, a block reads back from its RLP item and from its bytes.

That holds under two conditions:

- each ommer has the fork of its number;
- the codec of its transactions is lawful.

So decoding accepts exactly the encodings of the blocks whose ommers have the fork of their numbers.

Each ommer that the decoder returns has the fork of its own number.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

variable {fork : Fork} {Tx : Type} [Codec Tx] [LawfulCodec Tx]

omit [LawfulCodec Tx] in
/-- The items of a block: the header, the transactions and the ommers, then the withdrawals. -/
theorem Block.toItem_eq (b : Block fork Tx) :
    b.toItem = .list ([Codec.toItem b.header, Codec.toItem b.transactions,
      ommersItem b.ommers] ++ Item.ofSince b.withdrawals) := rfl

/-- A block reads back from its item when each ommer has the fork of its own number. -/
theorem Block.ofItem_toItem (forkOf : Nat → Fork) (b : Block fork Tx)
    (hOmmers : ∀ ommer ∈ b.ommers, ommer.1 = forkOf ommer.2.number) :
    Block.ofItem forkOf b.toItem = .ok b := by
  -- The ommers are the item of a list of items.
  have hItems : ommersItem b.ommers =
      Codec.toItem (b.ommers.map fun ommer => Codec.toItem ommer.2 : List Item) := by
    simp [ommersItem, Codec.toItem]
  unfold Block.ofItem Block.toItem
  dsimp only
  rw [hItems]
  -- Each ommer reads back from its own item.
  have hMap : (b.ommers.map fun ommer => Codec.toItem ommer.2).mapM
      (Header.ofItemAtNumber forkOf) = .ok b.ommers := by
    rw [List.mapM_map]
    simpa using mapM_eq_ok_map (g := id) (f := Header.ofItemAtNumber forkOf ∘ _)
      fun ommer hm => Header.ofItemAtNumber_toItem forkOf ommer (hOmmers ommer hm)
  -- The count of items matches, and each part reads back from its own items.
  rw [Item.fields_list ?count]
  · rw [← List.append_nil (Item.ofSince b.withdrawals)]
    simp only [List.cons_append, List.nil_append, Item.readField_cons, Item.readSince_append,
      hMap, Except.mapError, bind, Except.bind]
    rfl
  · simp only [List.length_append, List.length_cons, List.length_nil, Item.length_ofSince]

/-- An item that decodes as a block is the item of that block. -/
theorem Block.toItem_of_ofItem {forkOf : Nat → Fork} {item : Item} {b : Block fork Tx}
    (hDecode : Block.ofItem forkOf item = .ok b) : b.toItem = item := by
  unfold Block.ofItem at hDecode
  dsimp only at hDecode
  -- The item is a list, and each part takes its items from the front of the rest, in order.
  obtain ⟨items, hFields, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨⟨_, afterHeader⟩, hHeader, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨⟨_, afterTransactions⟩, hTransactions, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨⟨_, afterOmmers⟩, hOmmerItems, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨ommers, hOmmers, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨⟨_, rest⟩, hWithdrawals, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain rfl := Except.ok.inj hDecode
  obtain ⟨rfl, hLen⟩ := Item.fields_eq_ok.mp hFields
  obtain rfl := Item.eq_of_readField hHeader
  obtain rfl := Item.eq_of_readField hTransactions
  obtain rfl := Item.eq_of_readField hOmmerItems
  obtain rfl := Item.eq_of_readSince hWithdrawals
  -- The parts fill the whole count, so no item is left after the withdrawals.
  simp only [List.length_append, List.length_cons, Item.length_ofSince] at hLen
  obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  -- Each ommer is the header of its own item.
  have hMap := map_of_mapM_ok (p := fun ommer => Codec.toItem ommer.2) (q := id)
    (fun _ _ h => (Header.ofItemAtNumber_eq_ok h).1) (mapError_ok_iff.mp hOmmers)
  have hList (l : List Item) : (Codec.toItem l : Item) = .list l := by simp [Codec.toItem]
  simp [Block.toItem_eq, ommersItem, hMap, hList]

omit [LawfulCodec Tx] in
/-- Each ommer of a decoded block has the fork of its own number. -/
theorem Block.ommer_fork_of_ofItem {forkOf : Nat → Fork} {item : Item} {b : Block fork Tx}
    (hDecode : Block.ofItem forkOf item = .ok b) :
    ∀ ommer ∈ b.ommers, ommer.1 = forkOf ommer.2.number := by
  unfold Block.ofItem at hDecode
  dsimp only at hDecode
  obtain ⟨_, -, hDecode⟩ := bind_ok_iff.mp hDecode
  iterate 3
    obtain ⟨⟨_, _⟩, -, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨ommers, hOmmers, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨⟨_, _⟩, -, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain rfl := Except.ok.inj hDecode
  intro ommer hm
  obtain ⟨_, -, h⟩ := mapM_ok_mem (mapError_ok_iff.mp hOmmers) ommer hm
  exact (Header.ofItemAtNumber_eq_ok h).2

/-! ## The bytes of a block -/

/-- The bytes of a block decode back to it when each ommer has the fork of its own number. -/
theorem Block.decode_encode (forkOf : Nat → Fork) {b : Block fork Tx} {bytes : ByteArray}
    (hOmmers : ∀ ommer ∈ b.ommers, ommer.1 = forkOf ommer.2.number)
    (h : b.encode = .ok bytes) : Block.decode forkOf bytes = .ok b := by
  unfold Block.encode at h
  simp only [Block.decode, Serialization.Rlp.decode_encode _ _ h, bind, Except.bind,
    Block.ofItem_toItem forkOf b hOmmers]

/-- Bytes that decode as a block are the encoding of that block. -/
theorem Block.encode_of_decode {forkOf : Nat → Fork} {bytes : ByteArray} {b : Block fork Tx}
    (h : Block.decode forkOf bytes = .ok b) : b.encode = .ok bytes := by
  unfold Block.decode at h
  cases hItem : Serialization.Rlp.decode bytes with
  | error e => simp [hItem, bind, Except.bind] at h
  | ok item =>
    simp only [hItem, bind, Except.bind] at h
    rw [Block.encode, Block.toItem_of_ofItem h]
    exact Serialization.Rlp.encode_decode bytes item hItem

/-- Decoding accepts exactly the encodings of the blocks whose ommers have the right forks.

The right fork of an ommer is the fork of its own number. -/
theorem Block.decode_eq_ok_iff (forkOf : Nat → Fork) (bytes : ByteArray) (b : Block fork Tx) :
    Block.decode forkOf bytes = .ok b ↔
      b.encode = .ok bytes ∧ ∀ ommer ∈ b.ommers, ommer.1 = forkOf ommer.2.number := by
  constructor
  · intro h
    refine ⟨Block.encode_of_decode h, ?_⟩
    unfold Block.decode at h
    cases hItem : Serialization.Rlp.decode bytes with
    | error e => simp [hItem, bind, Except.bind] at h
    | ok item =>
      simp only [hItem, bind, Except.bind] at h
      exact Block.ommer_fork_of_ofItem h
  · rintro ⟨h, hOmmers⟩
    exact Block.decode_encode forkOf hOmmers h

end EthLib.Execution.Blocks
