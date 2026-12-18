module

public import EthLib.Execution.Transactions.Types
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the transaction types and the codes of the transaction errors

The byte of a type reads back as that type, and no other byte does.

The byte of every type is below `0x80`, so it never starts an RLP list.

Two errors with one code come from one constructor, so a code names its constructor.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

namespace TxType

/-- A byte reads as a type exactly when it is the byte of that type. -/
theorem ofByte?_eq_some_iff {byte : UInt8} {type : TxType} :
    ofByte? byte = some type ↔ type.toByte = byte := by
  cases type <;> by_cases h0 : byte = 0 <;> by_cases h1 : byte = 1 <;> by_cases h2 : byte = 2 <;>
    by_cases h3 : byte = 3 <;> by_cases h4 : byte = 4 <;> by_cases h6 : byte = 6 <;> subst_vars <;>
    simp_all [ofByte?, toByte, eq_comm, FrameTransactions.FRAME_TX_TYPE]

/-- The byte of a type reads back as that type. -/
theorem ofByte?_toByte (type : TxType) : ofByte? type.toByte = some type :=
  ofByte?_eq_some_iff.mpr rfl

/-- Two types with one byte are equal. -/
theorem toByte_injective : Function.Injective toByte := fun a b h =>
  Option.some.inj ((ofByte?_toByte a).symm.trans (h ▸ ofByte?_toByte b))

/-- The byte of a type is below `0x80`, the bound of EIP-2718. -/
theorem toByte_lt_0x80 (type : TxType) : type.toByte < 0x80 := by
  cases type <;> decide

/-- A byte of at least `0x80` is the byte of no type. -/
theorem ofByte?_eq_none_of_le {byte : UInt8} (h : 0x80 ≤ byte) : ofByte? byte = none := by
  cases hb : ofByte? byte with
  | none => rfl
  | some type =>
    rw [← ofByte?_eq_some_iff.mp hb] at h
    exact absurd (toByte_lt_0x80 type) (UInt8.not_lt.mpr h)

end TxType

/-- Two errors with one code come from one constructor. -/
theorem TransactionError.code_injective (e₁ e₂ : TransactionError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective TransactionError.code

end EthLib.Execution.Transactions
