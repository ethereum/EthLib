module

public import EthLib.Execution.Blocks.ApplyAccessList
public import EthLib.Execution.Network.Snap

/-!
# `Execution.Network.SnapCatchUp`

How a node on snap/2 moves its state over the blocks that it missed, with the lists of a peer.

[EIP-8189][eip8189] calls this "BAL-based catch-up", where a BAL is a block access list.

Its §Validation, §Synchronization Algorithm and §Application Order state the rule.

The EIP does not say what to do with the other lists of an answer when one is wrong or absent.

EthLib chooses to refuse an answer with a wrong list, and to stop before the first absent one.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.Blocks (BlockAccessList applyAccessList)
open EthLib.Execution.State (State)
open EthLib.Serialization.Rlp

/-- Why a node refuses an answer with block access lists, or why a list does not decode. -/
inductive CatchUpError where
  /-- The answer fails the check against the hashes in the headers. -/
  | wrongAnswer
  /-- The bytes of a list encode no block access list.

  In an answer, they passed the check against the hash in the header. -/
  | decoding (error : RlpError)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The codes 1 to 8 and 201 to 207 belong to the errors of a message and of a range answer.

So these take 9 and 10.

A new constructor takes a new code, so that each code keeps its meaning. -/
def CatchUpError.code : CatchUpError → UInt32
  | .wrongAnswer => 9
  | .decoding _ => 10

/-- The entries of an answer before the first list that the peer does not have.

EthLib chooses to leave out every entry after it, since the lists apply in strict block order. -/
def listsBeforeGap (lists : List Encoded) : List Encoded :=
  -- EIP-8189, §GetBlockAccessLists: the RLP empty string stands for a list that the peer lacks.
  lists.takeWhile fun entry => entry.item != .bytes .empty

/-- The state after the lists of an answer before the first absent one, and their number.

`expected` holds the access list hash in the header of each block that the node asked for.

EthLib chooses to refuse the whole answer when one entry is wrong.

The number tells the node from which block to ask again. -/
def catchUp (state : State) (expected : List Hash32) (lists : List Encoded) :
    Except CatchUpError (State × Nat) := do
  -- EIP-8189, §Validation: each list must have the hash in the header of its block.
  ensure (accessListsAnswer expected lists) .wrongAnswer
  -- Each list is read from the bytes that the check hashed.
  let bals : List BlockAccessList ← (listsBeforeGap lists).mapM fun entry =>
    (Codec.decode entry.bytes).mapError .decoding
  -- EIP-8189, §Application Order: the lists apply in strict block order.
  return (bals.foldl applyAccessList state, bals.length)

/-- Apply a snap/2 reply with one authenticated Glamsterdam header per requested block.

A wrong ID, header or list hash refuses the whole reply, even after the first absent list.

Local headers that do not hash to the request give the same error as a faulty reply. -/
def catchUpResponse (state : State) (headers : List (Blocks.Header .glamsterdam))
    (request response : SnapMessage) : Except CatchUpError (State × Nat) := do
  -- Match the request and the block hashes before checking and applying the lists.
  ensure (SnapMessage.matchesAccessListRequest headers request response) .wrongAnswer
  catchUp state (accessListHashes headers) response.encodedItems

end EthLib.Execution.Network
