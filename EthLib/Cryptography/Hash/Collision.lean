module

/-!
# Hash collisions

A collision of a hash is a pair of different inputs with one output.

A hash with more inputs than outputs always has collisions, by the pigeonhole principle.

So a binding theorem names the collision that it finds, instead of assuming that none exists.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash

/-- Two different inputs that the hash maps to one output. -/
def IsCollision {α β : Type} (hash : α → β) (pair : α × α) : Prop :=
  pair.1 ≠ pair.2 ∧ hash pair.1 = hash pair.2

end EthLib.Cryptography.Hash
