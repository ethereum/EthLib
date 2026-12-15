module

public import EthLib.Execution.Blocks.Errors
public import EthLib.Execution.Blocks.Receipt
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the codes of the block errors

Two block errors with one code come from one constructor.

No block error has the code of an RLP, proof-of-work, ommer or receipt error.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-- Two errors with one code come from one constructor. -/
theorem BlockError.code_injective (e₁ e₂ : BlockError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective BlockError.code

/-- A block error never has the code of an RLP error. -/
theorem BlockError.code_ne_rlp (e : BlockError) (r : Serialization.Rlp.RlpError) :
    e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [BlockError.code, Serialization.Rlp.RlpError.code] <;> decide

/-- A block error never has the code of a proof-of-work error, which shares its Python class. -/
theorem BlockError.code_ne_pow (e : BlockError) (p : PowError) : e.code ≠ p.code := by
  cases e <;> cases p <;> simp only [BlockError.code, PowError.code] <;> decide

/-- A block error never has the code of an ommer error, which shares its Python class. -/
theorem BlockError.code_ne_ommer (e : BlockError) (o : OmmerError) : e.code ≠ o.code := by
  cases e <;> cases o <;> simp only [BlockError.code, OmmerError.code] <;> decide

/-- A block error never has the code of a receipt error. -/
theorem BlockError.code_ne_receipt (e : BlockError) (r : ReceiptError) : e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [BlockError.code, ReceiptError.code] <;> decide

end EthLib.Execution.Blocks
