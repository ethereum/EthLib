module

public import EthLib.Base.Fork
public import EthLib.Serialization.Ssz.Typed.Collections
public import EthLib.Serialization.Ssz.Typed.Container

/-!
# Typed SSZ values: kinds that a fork changes

A fork can change the SSZ kind of a type and keep its contents.

One Lean type then holds the value at every fork, and the fork chooses its kind.

The rules are stated in EthLib's own terms, one step per comment.

[EIP-7688][eip7688] makes these changes; at the pinned commit its status is Last Call.

A progressive list has no limit in its tree, and [EIP-7916][eip7916] asks for bounds set by context.

So a fork-chosen list may declare a limit from the switch on, and decoding enforces it.

That limit may differ from the limit before the switch, or be absent.

[eip7688]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7688.md#specification
[eip7916]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7916.md#security-considerations
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open Base SszType

/-- The limit on the count of a fork-chosen list at a fork, if it has one.

Before the switch, it is the limit of the list.

From the switch on, it is the limit that the progressive list declares, if any. -/
def forkLimit (switch fork : Fork) (limit : Nat) (progressive : Option Nat) : Option Nat :=
  if switch ≤ fork then progressive else some limit

/-- The empty count is within every limit. -/
theorem withinBound_zero (bound : Option Nat) : withinBound bound 0 := by
  cases bound <;> simp [withinBound]

/-- A count below one within a limit is within it too. -/
theorem withinBound_of_le {bound : Option Nat} {count larger : Nat} (le : count ≤ larger)
    (within : withinBound bound larger) : withinBound bound count := by
  cases bound <;> simp_all [withinBound]
  omega

/-- Before the switch, a count within the fork's limit is within the limit of the list. -/
theorem le_of_forkLimit {switch fork : Fork} {limit count : Nat} {progressive : Option Nat}
    (within : withinBound (forkLimit switch fork limit progressive) count)
    (before : fork < switch) : count ≤ limit := by
  have reached : ¬switch ≤ fork := Nat.not_le.mpr before
  simpa [forkLimit, reached, withinBound] using within

/-- From the switch on, a count within the fork's limit is within the progressive limit. -/
theorem le_of_forkLimit_progressive {switch fork : Fork} {limit count bound : Nat}
    {progressive : Option Nat}
    (within : withinBound (forkLimit switch fork limit progressive) count)
    (after : switch ≤ fork) (declared : progressive = some bound) : count ≤ bound := by
  simpa [forkLimit, after, declared, withinBound] using within

/-- A count within the limit before the switch is within the fork's limit, with no later limit. -/
theorem withinBound_forkLimit_none {switch fork : Fork} {limit count : Nat}
    (within : fork < switch → count ≤ limit) :
    withinBound (forkLimit switch fork limit none) count := by
  unfold forkLimit
  split
  · rfl
  · simpa [withinBound] using within (Nat.lt_of_not_le ‹_›)

/-- A count within the limit is within the fork's limit when the progressive list keeps it. -/
theorem withinBound_forkLimit_same {switch fork : Fork} {limit count : Nat}
    (within : count ≤ limit) :
    withinBound (forkLimit switch fork limit (some limit)) count := by
  unfold forkLimit
  split <;> simpa [withinBound] using within

/-- A list with a limit before the switch fork, and a progressive list from it on.

The progressive list may declare a limit of its own, which may differ from the first. -/
structure ForkList (switch fork : Fork) (α : Type) (limit : Nat) (progressive : Option Nat) where
  /-- The elements, in order. -/
  data : Array α
  /-- The count stays within the limit at the fork, if there is one. -/
  bound : withinBound (forkLimit switch fork limit progressive) data.size

/-- A list at a fork past the switch, as the same list at another fork past the switch. -/
def ForkList.castPastSwitch {switch fork fork' : Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} (list : ForkList switch fork α limit progressive)
    (after : switch ≤ fork) (after' : switch ≤ fork') : ForkList switch fork' α limit progressive :=
  -- Both forks take the limit of the progressive list.
  ⟨list.data, by simpa [forkLimit, after, after'] using list.bound⟩

/-- A bitlist with a limit before the switch fork, and a progressive bitlist from it on.

The progressive bitlist may declare a limit of its own. -/
structure ForkBitlist (switch fork : Fork) (limit : Nat) (progressive : Option Nat) where
  /-- The bits, in order. -/
  bits : Array Bool
  /-- The count stays within the limit at the fork, if there is one. -/
  bound : withinBound (forkLimit switch fork limit progressive) bits.size

/-- Before the switch, a fork-chosen list stays within its limit. -/
theorem ForkList.size_le {switch fork : Fork} {α : Type} {limit : Nat} {progressive : Option Nat}
    (l : ForkList switch fork α limit progressive) (before : fork < switch) :
    l.data.size ≤ limit :=
  le_of_forkLimit l.bound before

/-- A fork-chosen list whose progressive list keeps the limit stays within it at every fork. -/
theorem ForkList.size_le_limit {switch fork : Fork} {α : Type} {limit : Nat}
    (l : ForkList switch fork α limit (some limit)) : l.data.size ≤ limit := by
  by_cases after : switch ≤ fork
  · exact le_of_forkLimit_progressive l.bound after rfl
  · exact l.size_le (Nat.lt_of_not_le after)

/-- Before the switch, a fork-chosen bitlist stays within its limit. -/
theorem ForkBitlist.size_le {switch fork : Fork} {limit : Nat} {progressive : Option Nat}
    (b : ForkBitlist switch fork limit progressive) (before : fork < switch) :
    b.bits.size ≤ limit :=
  le_of_forkLimit b.bound before

/-- A fork-chosen bitlist whose progressive side keeps the limit stays within it at every fork. -/
theorem ForkBitlist.size_le_limit {switch fork : Fork} {limit : Nat}
    (b : ForkBitlist switch fork limit (some limit)) : b.bits.size ≤ limit := by
  by_cases after : switch ≤ fork
  · exact le_of_forkLimit_progressive b.bound after rfl
  · exact b.size_le (Nat.lt_of_not_le after)

/-- The fork-chosen list with the elements of a list with the same limit, kept from the switch. -/
def ForkList.ofSszList {switch fork : Fork} {α : Type} {limit : Nat} (l : SszList α limit) :
    ForkList switch fork α limit (some limit) :=
  ⟨l.data, withinBound_forkLimit_same l.bound⟩

/-- The fork-chosen bitlist with the bits of a bitlist with the same limit, kept from the switch. -/
def ForkBitlist.ofBitlist {switch fork : Fork} {limit : Nat} (b : Bitlist limit) :
    ForkBitlist switch fork limit (some limit) :=
  ⟨b.bits, withinBound_forkLimit_same b.bound⟩

/-- The fork-chosen list of a list has its elements. -/
@[simp] theorem ForkList.data_ofSszList {switch fork : Fork} {α : Type} {limit : Nat}
    (l : SszList α limit) :
    (ForkList.ofSszList (switch := switch) (fork := fork) l).data = l.data :=
  rfl

/-- The fork-chosen bitlist of a bitlist has its bits. -/
@[simp] theorem ForkBitlist.bits_ofBitlist {switch fork : Fork} {limit : Nat} (b : Bitlist limit) :
    (ForkBitlist.ofBitlist (switch := switch) (fork := fork) b).bits = b.bits :=
  rfl

instance {switch fork : Fork} {α : Type} [DecidableEq α] {limit : Nat} {progressive : Option Nat} :
    DecidableEq (ForkList switch fork α limit progressive) := fun a b =>
  if same : a.data = b.data then .isTrue (by cases a; cases b; simp_all)
  else .isFalse (fun eq => same (by rw [eq]))

instance {switch fork : Fork} {limit : Nat} {progressive : Option Nat} :
    DecidableEq (ForkBitlist switch fork limit progressive) := fun a b =>
  if same : a.bits = b.bits then .isTrue (by cases a; cases b; simp_all)
  else .isFalse (fun eq => same (by rw [eq]))

/-- A count within the limit at a fork, or the error that names the limit it exceeds. -/
def checkForkLimit (switch fork : Fork) (limit : Nat) (progressive : Option Nat) (count : Nat) :
    Except Err (PLift (withinBound (forkLimit switch fork limit progressive) count)) :=
  if within : withinBound (forkLimit switch fork limit progressive) count then .ok ⟨within⟩
  -- Past a limit, the limit is there to name.
  else .error (.overLimit ((forkLimit switch fork limit progressive).getD 0) count)

instance {switch fork : Fork} {α : Type} [SszType α] {limit : Nat} {progressive : Option Nat} :
    SszType (ForkList switch fork α limit progressive) where
  -- EIP-7688: from the switch, List[type, N] becomes ProgressiveList[type]; before, it is kept.
  --
  -- The tree of a progressive list grows with it.
  --
  -- The progressive list may declare a limit, which bounds its count but not its tree.
  --
  -- Before the switch, the list encodes and roots as a List[type, N].
  desc := if switch ≤ fork then .progressiveList (desc α) progressive else .list (desc α) limit
  toValue l := .seq (l.data.toList.map toValue)
  ofValue
    | .seq elements => do
      let items ← ofElements elements
      -- Before the switch, at most `N` elements.
      --
      -- From it, at most the declared limit of the progressive list, if it declares one.
      let ⟨within⟩ ← checkForkLimit switch fork limit progressive items.size
      return ⟨items, within⟩
    | _ => .error .typeMismatch
  -- Fixed-size elements need no offset table, so their bytes follow one another.
  --
  -- Otherwise the untyped encoder writes the list of the fork, offsets then bodies.
  --
  -- EIP-7916 serializes a ProgressiveList[type] as a List[type, N], so the bytes do not change.
  encode l :=
    if (desc α).isFixed then encodeFixedElements l.data
    else
      let shape :=
        if switch ≤ fork then .progressiveList (desc α) progressive else .list (desc α) limit
      Ssz.serialize shape (.seq (l.data.toList.map toValue))

/-- Bytes: a byte list before the switch, and a progressive list of bytes from it on.

It takes precedence over a list of `uint8` elements. -/
instance (priority := high) {switch fork : Fork} {limit : Nat} {progressive : Option Nat} :
    SszType (ForkList switch fork UInt8 limit progressive) where
  -- Before the switch, ByteList[N]; from it, ProgressiveByteList, which is ProgressiveList[byte].
  desc :=
    if switch ≤ fork then .progressiveList (desc UInt8) progressive else .byteList limit
  toValue l := if switch ≤ fork then .seq (l.data.toList.map toValue) else .bytes ⟨l.data⟩
  ofValue value :=
    if switch ≤ fork then
      match value with
      | .seq elements => do
        let items ← ofElements elements
        -- From the switch, at most the declared limit of the progressive list, if any.
        let ⟨within⟩ ← checkForkLimit switch fork limit progressive items.size
        return ⟨items, within⟩
      | _ => .error .typeMismatch
    else
      match value with
      -- Before the switch, ByteList[N]: at most `N` bytes.
      | .bytes data => do
        let ⟨within⟩ ← checkForkLimit switch fork limit progressive data.size
        return ⟨data.data, within⟩
      | _ => .error .typeMismatch

instance {switch fork : Fork} {limit : Nat} {progressive : Option Nat} :
    SszType (ForkBitlist switch fork limit progressive) where
  -- EIP-7688: from the switch, Bitlist[N] becomes ProgressiveBitlist; before, it is kept.
  desc := if switch ≤ fork then .progressiveBitList progressive else .bitList limit
  toValue b := .bits b.bits
  ofValue
    -- Before the switch, at most `N` bits; from it, at most the declared limit, if any.
    | .bits data => do
      let ⟨within⟩ ← checkForkLimit switch fork limit progressive data.size
      return ⟨data, within⟩
    | _ => .error .typeMismatch

/--
A container before the switch fork, and a progressive container from it on.

The layout holds one bit per position, and it applies only from the switch on.
-/
@[instance_reducible]
def SszType.forkContainer {σ β : Type} [SszFields β] (switch fork : Fork) (active : List Bool)
    (names : List String) (fields : σ → β) (build : β → σ) : SszType σ :=
  -- EIP-7688: from the switch, a Container becomes a ProgressiveContainer with the given layout.
  --
  -- EIP-7688 sets one bit per field at the conversion, then appends a 1 for each added field.
  --
  -- A removed field has its bit cleared to 0.
  --
  -- The caller gives that layout.
  if switch ≤ fork then .progressiveContainer active names fields build
  else .container names fields build

end EthLib.Serialization.Ssz
