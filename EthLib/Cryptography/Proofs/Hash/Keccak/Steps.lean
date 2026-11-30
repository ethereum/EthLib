module

public import EthLib.Cryptography.Hash.Keccak.Steps
public import EthLib.Cryptography.Hash.Keccak.Rounds
public import EthLib.Cryptography.Proofs.Hash.Keccak.State
public import Mathlib.Logic.Equiv.Defs

/-!
# Proofs: the step mappings by lane index

Each step mapping of FIPS 202 §3.2, stated lane by lane.

λ is the linear part of a round, the Keccak reference §2.4.1.

π moves whole lanes along a permutation of the 25 lane indices.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-! ## The lane map of π -/

/-- The target of the source of lane `i` is lane `i`. -/
@[simp] theorem piTarget_piSource (i : Fin 25) : piTarget (piSource i) = i := by
  revert i
  decide

/-- The source of the target of lane `i` is lane `i`. -/
@[simp] theorem piSource_piTarget (i : Fin 25) : piSource (piTarget i) = i := by
  revert i
  decide

/-- π as a permutation of the 25 lane indices: lane `(x, y)` goes to lane `(y, (2x + 3y) mod 5)`. -/
def piLanes : Equiv.Perm (Fin 25) where
  toFun := piTarget
  invFun := piSource
  left_inv := piSource_piTarget
  right_inv := piTarget_piSource

/-- The permutation of the lanes sends each lane to its target. -/
@[simp] theorem piLanes_apply (i : Fin 25) : piLanes i = piTarget i :=
  rfl

/-- The inverse permutation of the lanes sends each lane to its source. -/
@[simp] theorem piLanes_symm_apply (i : Fin 25) : piLanes.symm i = piSource i :=
  rfl

/-! ## The step mappings by lane index -/

/-- θ on lane `(x, y)`: `A'[x, y] = A[x, y] ^ C[x - 1] ^ rot(C[x + 1], 1)`, FIPS 202 §3.2.1. -/
theorem get_theta (A : State) (i : Fin 25) :
    (theta A).get i = A.get i ^^^
      (A.column (⟨i.val % 5, by omega⟩ - 1) ^^^ rotl (A.column (⟨i.val % 5, by omega⟩ + 1)) 1) := by
  rw [theta_eq, State.get_ofLanes, ← State.get_eq_lane]

/-- ρ rotates lane `i` by its offset, FIPS 202 §3.2.2. -/
theorem get_rho (A : State) (i : Fin 25) :
    (rho A).get i = rotl (A.get i) (RHO[i.val]'(by simp only [LANES]; omega)) := by
  rw [rho_eq, State.get_ofLanes, ← State.get_eq_lane]
  -- The offset of lane `(i mod 5, i / 5)` is the offset of index `i`.
  congr 2
  simp only
  omega

/-- π fills lane `i` with the lane it moves there, FIPS 202 §3.2.3. -/
theorem get_pi (A : State) (i : Fin 25) : (pi A).get i = A.get (piSource i) := by
  rw [pi_eq, State.get_ofLanes, piSource, ← State.lane_eq_get]
  -- The sum `x + 3y` in `Fin 5` is `(x + 3y) mod 5`.
  congr 1
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_mul]
  omega

/-- π moves lane `i` to its target lane. -/
theorem get_pi_piTarget (A : State) (i : Fin 25) : (pi A).get (piTarget i) = A.get i := by
  rw [get_pi, piSource_piTarget]

/-- π after ρ moves lane `i`, rotated by its offset, to its target lane. -/
theorem get_pi_rho_piTarget (A : State) (i : Fin 25) :
    (pi (rho A)).get (piTarget i) = rotl (A.get i) (RHO[i.val]'(by simp only [LANES]; omega)) := by
  rw [get_pi_piTarget, get_rho]

/-- Lane `i` of λ is the lane of θ that π moves to `i`, rotated by the offset of that lane. -/
theorem get_lambda (A : State) (i : Fin 25) :
    (lambda A).get i =
      rotl ((theta A).get (piSource i))
        (RHO[(piSource i).val]'(by simp only [LANES]; omega)) := by
  rw [lambda, get_pi, get_rho]

/-- λ moves lane `i` of θ, rotated by its offset, to its target lane. -/
theorem get_lambda_piTarget (A : State) (i : Fin 25) :
    (lambda A).get (piTarget i) =
      rotl ((theta A).get i) (RHO[i.val]'(by simp only [LANES]; omega)) :=
  get_pi_rho_piTarget (theta A) i

/-- χ on lane `(x, y)`: `A'[x, y] = A[x, y] ^ ((A[x + 1, y] ^ 1) & A[x + 2, y])`, §3.2.4. -/
theorem get_chi (A : State) (i : Fin 25) :
    (chi A).get i = A.get i ^^^
      (~~~A.lane (⟨i.val % 5, by omega⟩ + 1) ⟨i.val / 5, by omega⟩ &&&
        A.lane (⟨i.val % 5, by omega⟩ + 2) ⟨i.val / 5, by omega⟩) := by
  rw [chi_eq, State.get_ofLanes, ← State.get_eq_lane]

/-- ι of a round is ι with the round constant of that round. -/
theorem iota_eq_iotaWith (ir : Fin ROUNDS) : iota ir = iotaWith RC[ir] :=
  rfl

/-- A round is ι with its round constant, after χ, after λ. -/
theorem round_eq_iotaWith (ir : Fin ROUNDS) (A : State) :
    round ir A = iotaWith RC[ir] (chi (lambda A)) :=
  rfl

/-- ι with the constant `rc` XORs it into lane 0 and leaves the others, FIPS 202 §3.2.5. -/
theorem get_iotaWith (rc : UInt64) (A : State) (i : Fin 25) :
    (iotaWith rc A).get i = if i.val = 0 then A.get i ^^^ rc else A.get i :=
  A.get_xorLane 0 rc i

end EthLib.Cryptography.Hash.Keccak
