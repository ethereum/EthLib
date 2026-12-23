module

/-!
# Rules that the rule history must list, and declarations that it must skip

A fork type of three forks stands in for the forks of Ethereum, so each rule gives three lines.

Each definition says, in its doc comment, the lines that the tool writes for it.

`scripts/test_rule_history.sh` builds this library and compares the lines.
-/

@[expose] public section

namespace RuleHistoryTest.Base

/-- Three forks, in order. -/
inductive Fork where
  | early
  | middle
  | late
  deriving DecidableEq

/-- The position of a fork. -/
def Fork.toNat : Fork → Nat
  | .early => 0
  | .middle => 1
  | .late => 2

instance : LE Fork := ⟨fun a b => a.toNat ≤ b.toNat⟩

instance (a b : Fork) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

/-- A value that exists from the fork `f` on. -/
def Since (f fork : Fork) (α : Type) : Type := f ≤ fork → α

end RuleHistoryTest.Base

namespace RuleHistoryTest.Rules

open RuleHistoryTest.Base

/-- A constant: one line, with `-` for the fork. -/
def limit : Nat := 24576

/-- A constant of type `UInt64`: one line, with its value as a number. -/
def maxCount : UInt64 := 18446744073709551615

/-- One line per fork: 50, 200 and 200. -/
def cost : Fork → Nat
  | .early => 50
  | _ => 200

/-- Two lines per fork, one for each `Bool`: 100 when true, and 800, 2100 and 2100 when false. -/
def access (fork : Fork) (warm : Bool) : Nat :=
  if warm then 100 else if fork = .early then 800 else 2100

/-- An enumeration with three constructors, in an order that is not alphabetical. -/
inductive Size where
  | small
  | large
  | medium

/-- Three lines per fork, one per constructor in the order of the type: 1, 3 and 2. -/
def weight (_ : Fork) : Size → Nat
  | .small => 1
  | .large => 3
  | .medium => 2

/-- An inductive whose constructor has a field, so it is not an enumeration. -/
inductive Tagged where
  | tag (n : Nat)

/-- No line: the argument is not an enumeration. -/
def tagged (_ : Fork) : Tagged → Nat
  | .tag n => n

/-- No line: a second fork is not an enumeration argument. -/
def between (a b : Fork) : Nat := a.toNat + b.toNat

/-- One line per fork, `none` where the rule has no value: none, none and `some 6`. -/
def target : Fork → Option Nat
  | .late => some 6
  | _ => none

/-- Two fields of type `Nat`, one of type `UInt64`, and one of another type, which is skipped. -/
structure GasSchedule where
  base : Nat
  refund : Nat
  cap : UInt64
  enabled : Bool

/-- One line per fork for each field of type `Nat` or `UInt64`.

Base is 21000, refund is 15000, 4800 and 4800, and cap is 6, 9 and 9. -/
def gasSchedule : Fork → GasSchedule
  | .early => ⟨21000, 15000, 6, false⟩
  | _ => ⟨21000, 4800, 9, true⟩

/-- From `middle` on: base none, 6 and 9, refund none, 0 and 1, and cap none, 8 and 12. -/
def blobs : (fork : Fork) → Since .middle fork GasSchedule
  | .late, _ => ⟨9, 1, 12, true⟩
  | _, _ => ⟨6, 0, 8, true⟩

/-- Another argument than the fork: skipped. -/
def preset (scale : Nat) (fork : Fork) : Nat := scale * cost fork

/-- A value of another type than `Nat`: skipped. -/
def label : Fork → String
  | .early => "early"
  | _ => "later"

/-- An instance: skipped. -/
instance : Inhabited GasSchedule := ⟨gasSchedule .early⟩

/-- A theorem: skipped. -/
theorem cost_late : cost .late = 200 := rfl

end RuleHistoryTest.Rules

namespace RuleHistoryTest.Other

/-- A constant outside the scope that the test passes: skipped. -/
def stray : Nat := 1

end RuleHistoryTest.Other
