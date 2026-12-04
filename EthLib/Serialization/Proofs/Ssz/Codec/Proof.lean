module

public import EthLib.Serialization.Ssz.Codec.Proof
public import EthLib.Serialization.Proofs.Ssz.Merkle.Verify

/-! Laws of the node reader and the branch builder that sit directly on their definitions. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Reading a list of nodes that all answer gives the list of what they answered. -/
theorem mapM_of_ok {alpha : Type} (node : alpha → Bytes) :
    ∀ items : List alpha,
      items.mapM (fun item => (.ok (node item) : Except Err Bytes)) = .ok (items.map node)
  | [] => rfl
  | item :: rest => by
    -- Reading the head answers, so the whole reading is the head with the rest behind it.
    simp [List.mapM_cons, mapM_of_ok node rest, Bind.bind, Except.bind, pure, Except.pure]

/-- The index naming the root reads back the value's own root, as it must. -/
theorem nodeRoot_root (shape : Desc) (value : Value) :
    nodeRoot shape value 1 = hashTreeRoot shape value := by
  -- The walk answers the root outright, before it reads anything of the shape.
  rw [nodeRoot, nodeRootAt]
  cases hashTreeRoot shape value <;> rfl

/-- Reading several nodes against one layout reads each node as the walk alone would. -/
theorem nodeRoots_eq_mapM (shape : Desc) (value : Value) (indices : List Nat) :
    nodeRoots shape value indices = indices.mapM (nodeRoot shape value) := by
  simp only [nodeRoots]
  congr 1
  funext index
  split
  · rfl
  · -- A node below the root spends one unit of its budget, then reads the layout.
    rename_i below
    have budget : shape.nesting + index = shape.nesting + index - 1 + 1 := by omega
    rw [nodeRoot, budget, nodeRootAt]
    simp only [show ¬index < 1 by omega, show (index == 1) = false by simp; omega, ↓reduceIte]
    rfl

end EthLib.Serialization.Ssz
