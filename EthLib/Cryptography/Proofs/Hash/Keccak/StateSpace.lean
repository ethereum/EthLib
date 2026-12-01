module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
public import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.BigOperators

/-!
# Proofs: the states of Keccak-f[1600]

The states of Keccak-f[1600] are finitely many: `2^1600`, listed through their 25 lanes.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- A state is its 25 lanes. -/
def laneEquiv : State ≃ (Fin 5 → Fin 5 → UInt64) where
  toFun := State.lane
  invFun := State.ofLanes
  left_inv := ofLanes_lane
  right_inv f := funext fun x => funext fun y => lane_ofLanes f x y

/-- The states are finitely many, listed through their lanes. -/
-- Noncomputable: compiled, it would list all `2^1600` states when a program starts.
noncomputable instance : FinEnum State := FinEnum.ofEquiv _ laneEquiv

/-- A state exists, so a uniform state can be drawn. -/
instance : Nonempty State := ⟨State.zero⟩

/-- There are `2^1600` states. -/
theorem card_state : FinEnum.card State = 2 ^ 1600 := by
  rw [FinEnum.card_eq_fintypeCard, Fintype.card_congr laneEquiv, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64,
    ← pow_mul, ← pow_mul]

end EthLib.Cryptography.Hash.Keccak
