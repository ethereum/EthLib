module

public import EthLib.Base.U256
public import EthLib.Consensus.Config
public import EthLib.Consensus.Preset
public import EthLib.Cryptography.Hash.Sha256

/-!
# `Consensus.DataAvailability.Custody`

From Fulu, each node stores the columns of a few custody groups, chosen by its node ID.

[EIP-7594](https://eips.ethereum.org/EIPS/eip-7594), "Specification", sets that rule.

The node hashes its ID, then the next IDs, until it has hit enough distinct groups.

A group holds the columns that are congruent to it modulo the number of groups.

It holds only those below the largest multiple of the group count that fits in the column count.
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

open Base

/-- The ID of a node on the network, a 256-bit integer. -/
abbrev NodeID := U256

/-- The index of a custody group. -/
abbrev CustodyIndex := UInt64

/-- The index of a column of the extended blob matrix. -/
abbrev ColumnIndex := UInt64

/-- Why a custody selection fails. -/
inductive CustodyError where
  /-- The node asks for more groups than exist. -/
  | tooManyGroups (count : UInt64)
  /-- The group index is not below the number of groups. -/
  | groupOutOfRange (group : CustodyIndex)
  /-- The search for distinct groups ran out of steps.

  The error gives the number of groups found, then the number asked for. -/
  | outOfFuel (found count : Nat)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def CustodyError.code : CustodyError → UInt32
  | .tooManyGroups _ => 1
  | .groupOutOfRange _ => 2
  | .outOfFuel .. => 3

/-- The integer of the first eight bytes, least significant first. -/
def firstUInt64 (bytes : Bytes32) : UInt64 :=
  -- The sum of `b_i * 2^(8 * i)` over the bytes `b_i` with `i < 8`.
  (List.finRange 8).foldr (fun i acc => acc <<< 8 ||| (bytes[i.val]'(by omega)).toUInt64) 0

/-- The group that one ID hashes to. -/
def groupOfId (config : Config) (id : NodeID) : CustodyIndex :=
  -- Let `h` be the SHA-256 hash of the 32 bytes of the ID, least significant first.
  --
  -- Let `x` be the integer of the first eight bytes of `h`, least significant first.
  --
  -- The group is `x mod NUMBER_OF_CUSTODY_GROUPS`.
  firstUInt64 (Cryptography.Hash.Sha256.hash32 ⟨(U256.toBeBytes id).toArray.reverse⟩) %
    config.NUMBER_OF_CUSTODY_GROUPS

/-- The groups of `groups`, then those of the IDs from `id` upward, until `count` are found.

Each new ID takes one step of `fuel`, and the ID after `2^256 - 1` is `0`. -/
def collectGroups (config : Config) (count : Nat) :
    Nat → NodeID → List CustodyIndex → Except CustodyError (List CustodyIndex)
  | fuel, id, groups =>
    -- The search stops once `count` groups are found.
    if count ≤ groups.length then .ok groups
    else match fuel with
      -- With no step left, the search fails.
      | 0 => .error (.outOfFuel groups.length count)
      | fuel + 1 =>
        -- The group of the ID joins the list at its end, unless it is there already.
        --
        -- The search goes on with the next ID, `(id + 1) mod 2^256`.
        let group := groupOfId config id
        collectGroups config count fuel (id + 1)
          (if group ∈ groups then groups else groups ++ [group])

/-- The `count` custody groups of a node, sorted.

No bound on the search is proved: it ends only if the hashes hit `count` distinct groups.

So it takes at most `fuel` steps, and fails when they run out. -/
def getCustodyGroups (config : Config) (nodeId : NodeID) (count : UInt64) (fuel : Nat) :
    Except CustodyError (List CustodyIndex) :=
  -- A count above `NUMBER_OF_CUSTODY_GROUPS` is an error.
  if config.NUMBER_OF_CUSTODY_GROUPS < count then .error (.tooManyGroups count)
  -- A count of `NUMBER_OF_CUSTODY_GROUPS` gives every group, with no hash.
  else if count = config.NUMBER_OF_CUSTODY_GROUPS then
    .ok ((List.range config.NUMBER_OF_CUSTODY_GROUPS.toNat).map UInt64.ofNat)
  -- Else the groups that the search from the node ID finds, in increasing order.
  else (collectGroups config count.toNat fuel nodeId []).map List.mergeSort

/-- The columns of one custody group: those congruent to it modulo the number of groups.

It keeps those below the largest multiple of the group count that fits in the column count.

So when the group count does not divide the column count, the last columns are in no group. -/
def computeColumnsForCustodyGroup (config : Config) (preset : Preset) (group : CustodyIndex) :
    Except CustodyError (List ColumnIndex) :=
  -- Let `G` be `NUMBER_OF_CUSTODY_GROUPS`, and `g` the group.
  let groups := config.NUMBER_OF_CUSTODY_GROUPS
  -- The group is below `G`.
  if group < groups then
    -- The columns `G * i + g`, for `i < floor(NUMBER_OF_COLUMNS / G)`, in increasing order.
    .ok ((List.range (preset.NUMBER_OF_COLUMNS / groups).toNat).map
      fun i => groups * UInt64.ofNat i + group)
  -- A group of `G` or more is an error.
  else .error (.groupOutOfRange group)

end EthLib.Consensus.DataAvailability
