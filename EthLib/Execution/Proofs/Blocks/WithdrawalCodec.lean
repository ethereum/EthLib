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

/-- The fields of a withdrawal read back each value they write. -/
instance : Withdrawal.fields.ReadsBack := by
  -- The fields, one per field of the structure.
  unfold Withdrawal.fields
  -- Each field has a lawful codec, so the fields read back.
  infer_instance

instance : LawfulCodec Withdrawal where
  -- The fields rebuild the withdrawal from its projections.
  ofItem_toItem := Withdrawal.fields.ofItem_toItem
  toItem_of_ofItem {item w} hDecode := by
    -- The item is a list of four items that the fields read completely.
    obtain ⟨items, rfl, -, hRun⟩ := Fields.ofItem_eq_ok_iff.mp hDecode
    -- Each field took the item of its value, in order, so no item is left after the fourth.
    simp only [Withdrawal.fields, Fields.decoder_seq, Fields.decoder_map, Fields.decoder_field,
      FieldsDecoder.run_seq_eq_ok_iff, FieldsDecoder.run_map_eq_ok_iff,
      FieldsDecoder.run_field_eq_ok_iff] at hRun
    obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, ⟨_, hItems⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩, ⟨_, rfl⟩, rfl⟩,
      ⟨_, rfl⟩, rfl⟩ := hRun
    -- So the list is the list of the items of the four fields.
    rw [FieldsDecoder.eq_map_fst_of_zipIdx_eq hItems]
    rfl

end EthLib.Execution.Blocks
