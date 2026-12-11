module

public import EthLib.Base.ChainConfig.Activation

/-!
# Proofs: activations

A block that has reached an activation stays past it as the number and the time grow.
-/

@[expose] public section

namespace EthLib.Base

namespace Activation

/-- A block that has reached an activation stays past it as the number and the time grow. -/
theorem reached_mono {a : Activation} {n n' t t' : Nat} (hn : n ≤ n') (ht : t ≤ t')
    (h : a.reached n t) : a.reached n' t' := by
  cases a <;> simp_all [reached] <;> omega

end Activation

end EthLib.Base
