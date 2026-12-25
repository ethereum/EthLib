module

public import EthLib.Execution.Blocks.ApplyAccessList

/-!
# `Execution.Network.SnapSync`

The state that a node on snap/2 builds while its pivot block moves.

The node downloads parts of the state, and the block access lists bring them to each new pivot.

EthLib chooses that a download only adds to what the node holds.

EthLib also chooses to apply each entry of a list, even at an account that the node lacks.

Sources: Synchronization Algorithm of [EIP-8189][eip8189], steps 3 to 6, and of [snap][snap].

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Execution.Blocks (BlockAccessList applyAccessList)
open EthLib.Execution.State (BlockState State)

/-- The state of a node after it writes a downloaded part of the state over what it holds.

The part has accounts, words of storage and codes of the state at the pivot.

On the wire, it comes in AccountRange, StorageRanges and ByteCodes answers.

EthLib chooses to add only: an account or a word that the part lacks stays as it is. -/
def writePart (state part : State) : State :=
  -- EthLib writes the part as the writes of a block that deletes and wipes nothing.
  BlockState.applyChanges
    { preState := state
      accountWrites := part.accounts.map fun _ account => some account
      storageWrites := part.storage
      -- EthLib does not check the codes of the part against their hashes here.
      codeWrites := part.code
      storageClears := ∅ }

/-- The state that a node on snap/2 holds after its pivot moved over some blocks, not the messages.

Each move has the list of the next block and what the node downloads there, which may be empty.

EthLib chooses to apply each entry of a list, even at an account that the node lacks. -/
def snapSync (held : State) (moves : List (BlockAccessList × State)) : State :=
  -- The node starts with what it downloaded at its first pivot.
  --
  -- The list brings what the node holds to the next block, and the download goes on there.
  --
  -- The answers that the node writes at one pivot form one part.
  --
  -- snap applies the state diff to the partial flat state.
  --
  -- Each list comes decoded and checked against its header, as the catch-up of EIP-8189 does.
  --
  -- EthLib applies the whole list, so it starts from the empty account where the node lacks one.
  moves.foldl (fun state (bal, part) => writePart (applyAccessList state bal) part) held

end EthLib.Execution.Network
