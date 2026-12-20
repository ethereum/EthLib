module

public import EthLib.Execution.Blocks.Withdrawal
public import EthLib.Serialization.Proofs.Rlp.Fields

/-!
# Proofs: the codec of a withdrawal

The RLP codec of a withdrawal is lawful.

So a withdrawal decodes from exactly one byte string, its encoding.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

instance : LawfulCodec Withdrawal where
  ofItem_toItem w := by
    -- The item is a list of four items, one per field.
    rw [show Codec.ofItem (Codec.toItem w) = Withdrawal.ofItem (Withdrawal.toItem w) from rfl,
      Withdrawal.ofItem, Withdrawal.toItem, Item.decodeFields_list,
      FieldsDecoder.decodeItems_of_length_eq _ _ rfl]
    -- Each field reads back its value from its own item.
    simp
    -- The success of the decoded fields is the success of the withdrawal.
    rfl
  toItem_of_ofItem {item w} hDecode := by
    -- The item is a list of four items that the fields read completely.
    obtain ⟨items, rfl, -, hRun⟩ := Item.decodeFields_eq_ok_iff.mp hDecode
    -- Each field took the item of its value, in order, so no item is left after the fourth.
    simp only [FieldsDecoder.run_seq_eq_ok_iff, FieldsDecoder.run_map_eq_ok_iff,
      FieldsDecoder.run_field_eq_ok_iff] at hRun
    obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, ⟨_, hItems⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩,
      ⟨_, rfl⟩, rfl⟩ := hRun
    -- So the list is the list of the items of the four fields.
    rw [FieldsDecoder.eq_map_fst_of_zipIdx_eq hItems]
    rfl

end EthLib.Execution.Blocks
