/-!
# `NamedFieldsTest`

Anonymous constructors that the named-field check must report, and those it must skip.

`scripts/test_named_fields.sh` checks it; each line that the check reports ends with `-- reported`.
-/

namespace NamedFieldsTest

/-- A point with two named fields. -/
structure Point where
  /-- The first coordinate. -/
  x : Nat
  /-- The second coordinate. -/
  y : Nat

/-- A wrapper of one field. -/
structure Wrap where
  /-- The wrapped value. -/
  value : Nat

/-- A value with its proof. -/
structure Bounded where
  /-- The value. -/
  value : Nat
  /-- Its bound. -/
  lt : value < 10

/-- Fields that only number positions. -/
structure Lanes where
  /-- Lane 0. -/
  a0 : Nat
  /-- Lane 1. -/
  a1 : Nat
  /-- Lane 2. -/
  a2 : Nat
  /-- Lane 3. -/
  a3 : Nat

/-- A dependent pair: the type of the second field depends on the first. -/
structure Tagged where
  /-- The tag. -/
  tag : Nat
  /-- A value below the tag plus one. -/
  value : Fin (tag + 1)

/-- A class with two fields. -/
class Sized (α : Type) where
  /-- The size. -/
  size : Nat
  /-- Another number. -/
  other : Nat

def origin : Point := ⟨0, 0⟩ -- reported

def originNamed : Point := { x := 0, y := 0 }

def pair : Point × Point := (⟨1, 2⟩, { x := 3, y := 4 }) -- reported

theorem origin_x : (⟨1, 2⟩ : Point).x = 1 := by -- reported
  show (⟨1, 2⟩ : Point).x = 1
  rfl

theorem exists_point : ∃ p : Point, p.x = 1 := ⟨⟨1, 0⟩, rfl⟩

def swap : Point → Point
  | ⟨a, b⟩ => { x := b, y := a }

-- A comment that writes ⟨0, 0⟩ holds no code.
def label : String := "⟨0, 0⟩"

def wrapped : Wrap := ⟨3⟩

def bounded : Bounded := ⟨3, by decide⟩

def lanes : Lanes := ⟨0, 1, 2, 3⟩

def tagged : Tagged := ⟨0, 0⟩

def same (p : Point) : Point := ⟨p.x, p.y⟩

def built : Point := by exact ⟨0, 0⟩

instance : Sized Nat := ⟨1, 2⟩

def both : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩

/-- A proposition about a point, for a proof term inside a definition. -/
theorem x_le (p : Point) : p.x ≤ p.x + p.y := Nat.le_add_right p.x p.y

def proofInside : Bounded := { value := 1, lt := Nat.lt_of_le_of_lt (x_le ⟨1, 0⟩) (by decide) }

def core : Nat × Nat := ⟨1, 2⟩

instance : Inhabited Point := ⟨⟨0, 0⟩⟩ -- reported

abbrev unit : Point := ⟨1, 1⟩ -- reported

set_option linter.unusedVariables false in
theorem at_origin (p : Point) (h : p = ⟨0, 0⟩) : p.x = 0 := by -- reported
  subst h
  exact (rfl : (⟨0, 0⟩ : Point).x = 0)

mutual
  def evenPoint : Nat → Point
    | 0 => ⟨0, 0⟩ -- reported
    | n + 1 => oddPoint n
  def oddPoint : Nat → Point
    | n => evenPoint n
end

end NamedFieldsTest
