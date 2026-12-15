module

public import EthLib.Cryptography.Proofs.Hash.Keccak.LeanVM
public import Scheme.Keccak

/-!
# Proofs: the Keccak-f[1600] of lean-sphincs

The scheme of lean-sphincs verifies over its own Keccak-f[1600].

That permutation is leanVM's, and so EthLib's, on the same lanes.

lean-sphincs defines it in [`formal/Scheme/Keccak.lean`][keccak].

[keccak]: https://github.com/ethereum/lean-sphincs/blob/e03316dff00781c6e11a9ddaba15d3f6b63a87d5/formal/Scheme/Keccak.lean
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The Keccak-f[1600] of lean-sphincs is leanVM's, state for state. -/
theorem leanSphincs_keccakF1600_eq (a : LeanVM.Semantics.KeccakState) :
    leanSphincs.Keccak.keccakF1600 a = LeanVM.Semantics.keccakF1600 a :=
  rfl

/-- The Keccak-f[1600] of lean-sphincs is EthLib's, read and written back on the same lanes. -/
theorem leanSphincs_keccakF1600_eq_keccakF (a : LeanVM.Semantics.KeccakState) :
    leanSphincs.Keccak.keccakF1600 a = (keccakF (State.ofLeanVM a)).toLeanVM := by
  rw [leanSphincs_keccakF1600_eq, keccakF1600_eq_toLeanVM]

/-- The Keccak-f[1600] of lean-sphincs is a permutation of its states. -/
theorem leanSphincs_keccakF1600_bijective : Function.Bijective leanSphincs.Keccak.keccakF1600 :=
  (funext leanSphincs_keccakF1600_eq : leanSphincs.Keccak.keccakF1600 = _) ▸ keccakF1600_bijective

end EthLib.Cryptography.Hash.Keccak
