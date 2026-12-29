module

public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Rpc.BlockParam
public import EthLib.Execution.Rpc.Errors

/-!
# `Execution.Rpc.View`

The chain view of a node: the blocks that it holds when it answers a query, with their states.

Sources:

- [`block.yaml`][block], at commit `074c220` of execution-apis: the tags that name a block
- [EIP-1898][eip1898]: a query by hash that may require the block to be canonical

[block]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/block.yaml
[eip1898]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-1898.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.State (State stateRoot)
open EthLib.Execution.Transactions (Transaction TxType)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.JsonRpc (RpcError)

/-- A block that a node holds, with its hash, the state after it, its receipts and its logs. -/
structure BlockRecord where
  /-- The fork of the block. -/
  fork : Fork
  /-- The block. -/
  block : Block fork Transaction
  /-- The hash of its header. -/
  hash : Hash32
  /-- The state after the block. -/
  postState : State
  /-- The receipts of its transactions, in order, each with the type of its transaction. -/
  receipts : List (TxType × Receipt fork)
  /-- The logs of its transactions, in order. -/
  logs : List Log
  /-- The retained block access list, or none when it is unavailable or pruned. -/
  accessList : Option BlockAccessList := none

/-- The block as a recent block of a chain: its fork, its header and its ommers. -/
def BlockRecord.recent (r : BlockRecord) : RecentBlock :=
  ⟨r.fork, r.block.header, r.block.ommers⟩

/-- The record of a block that ran on a chain, with its hash and the state after it.

Its body runs again on that chain, for its receipts, its logs and its block access list. -/
def BlockRecord.ofRun (chain : BlockChain) {fork : Fork} (block : Block fork Transaction)
    (hash : Hash32) (state : State) : Except BlockError BlockRecord := do
  let result ← runBody chain block
  -- The block access list of EIP-7928, for a block whose header commits to one.
  let accessList := result.output.accessListHash.map
    fun _ => result.output.body.accessListBuilder.build
  return ⟨fork, block, hash, state, result.output.receipts, result.output.logs, accessList⟩

/-- The fork-ID context that a block gives: its hash and its timestamp if it is block zero.

Any later block gives none. -/
def BlockRecord.genesis (r : BlockRecord) : Option (Hash32 × Nat) :=
  -- EIP-6122: the fork hash starts from the hash of block 0, and a fork at its time is no fork.
  if r.block.header.number = 0 then some (r.hash, r.block.header.timestamp.toNat) else none

/-- The block that a safe or finalized hash of the consensus layer names.

A hash of thirty-two zero bytes names no block. -/
def namedBlock (hash : Hash32) : Option Hash32 :=
  -- Engine API of Paris: the safe and finalized hashes may be zero until the transition is final.
  if hash = Vector.replicate 32 0 then none else some hash

/-- The body observer that stops a frame when BLOCKHASH reads a hash that its block lacks.

The run then aborts with an unknown block hash. -/
def hashGuardedBody {fork : Fork} :
    BodyObserver (Except Evm.EvmError) (Except BlockError) fork where
  -- Each step of a system call passes the guard.
  observeSystemCall := Evm.hashGuard
  -- Each step of a transaction passes the guard.
  observeTransaction := Evm.hashGuard
  -- An error of a frame, an unknown block hash among them, aborts the body.
  abort := fun frameRun => frameRun.mapError .aborted
  -- It does nothing with a transaction.
  onTransaction := fun _transactionIndex _included _tx _output => pure ()

/-- The error of a block hash that BLOCKHASH reads and the node does not hold.

It is pruned history, code 4444, EthLib's choice. -/
def unknownHashError (n : Nat) : RpcError :=
  prunedHistoryUnavailable.toRpcError (some s!"block hash of block {n}")

/-- What a node holds when it answers a query.

A query of the execution JSON-RPC API names a block, and its answer reads that block. -/
structure ChainView where
  /-- The configuration of the chain. -/
  config : ChainConfig
  /-- The blocks before the lowest canonical block that its first transitions read, oldest first.

  The node holds neither their bodies nor their states, and takes them as given. -/
  history : List RecentBlock := []
  /-- The canonical chain, from the lowest block that the node holds to its head. -/
  canonical : List BlockRecord
  /-- The node holds at least one block. -/
  nonempty : canonical ≠ []
  /-- Other blocks that the node holds, off the canonical chain, which only a hash can name. -/
  side : List BlockRecord := []
  /-- The hash of the block that the consensus layer last named safe. -/
  safe : Option Hash32 := none
  /-- The hash of the block that the consensus layer last named finalized. -/
  finalized : Option Hash32 := none
  /-- A sample next block that the node built on top of the head, with contents of its choice.

  The tag `pending` names it. -/
  pending : Option BlockRecord := none
  /-- The network ID of the node. -/
  networkId : Nat
  /-- The genesis hash and timestamp, when the node has that fork-ID context. -/
  genesis : Option (Hash32 × Nat) := none
  /-- `FORK_NEXT_VALUE` of EIP-3675, the block that stands for Paris in the fork ID, if set. -/
  mergeForkBlock : Option Nat := none
  /-- The KZG trusted setup against which the proofs of a submitted blob transaction are checked.

  The exports pass the embedded setup. -/
  kzgSetup : Cryptography.Kzg.TrustedSetup

namespace ChainView

/-- The head: the last canonical block. -/
def head (v : ChainView) : BlockRecord :=
  v.canonical.getLast v.nonempty

/-- The index of the head in the canonical chain. -/
def headIndex (v : ChainView) : Fin v.canonical.length :=
  ⟨v.canonical.length - 1, by have := List.length_pos_iff.mpr v.nonempty; omega⟩

/-- The lowest block that the node holds: the first canonical block. -/
def lowest (v : ChainView) : BlockRecord :=
  v.canonical.head v.nonempty

/-- The chain after the canonical block at index `i`, which the block after it runs on.

Its recent blocks are the blocks of the history, then the canonical blocks up to index `i`. -/
def chainAt (v : ChainView) (i : Nat) (h : i < v.canonical.length) : BlockChain where
  config := v.config
  state := v.canonical[i].postState
  recent := v.history ++ (v.canonical.take (i + 1)).map BlockRecord.recent

/-- The view with a record appended to its canonical chain as the new head.

A block off the canonical chain with the same hash leaves the side blocks.

The pending block sat on the old head, so the new view has none. -/
def pushHead (v : ChainView) (r : BlockRecord) : ChainView :=
  { v with canonical := v.canonical ++ [r], nonempty := by simp,
           side := v.side.filter (·.hash != r.hash), pending := none }

/-- A record that the state transition gives: its block, run on a chain, gives its state.

The body gives its receipts, its logs and any retained block access list.

When the seal is not checked, the proof of work is left out. -/
def Follows (chain : BlockChain) (checkSeal : Bool) (r : BlockRecord) : Prop :=
  stateTransition chain r.block checkSeal = .ok r.postState ∧
    ∃ result, runBody chain r.block = .ok result ∧
      result.output.receipts = r.receipts ∧ result.output.logs = r.logs ∧
      ∀ bal, r.accessList = some bal → bal = result.output.body.accessListBuilder.build

/-- A view that the state transition gives, from its lowest block on.

The state of the lowest block and the blocks before it are inputs. -/
structure Valid (v : ChainView) (checkSeal : Bool) : Prop where
  /-- The hash of each block is the hash of its header. -/
  hash : ∀ r ∈ v.canonical ++ v.side, r.block.header.hash = .ok r.hash
  /-- The lowest block and each block off the canonical chain are at their header's active fork.

  A block off the canonical chain is checked for its hash and its fork only. -/
  fork : ∀ r ∈ v.lowest :: v.side,
    v.config.activeFork r.block.header.number r.block.header.timestamp.toNat = some r.fork
  /-- The last block of the history is the parent of the lowest block. -/
  history : ∀ b ∈ v.history.getLast?, b.header.hash = .ok v.lowest.block.header.parentHash
  /-- The state of the lowest block has the state root of its header. -/
  lowest : stateRoot keccak256 v.lowest.postState = .ok v.lowest.block.header.stateRoot
  /-- Each other canonical block follows the block before it by the state transition.

  When the seal is not checked, the proof of work is left out. -/
  follows : ∀ i (h : i + 1 < v.canonical.length),
    Follows (v.chainAt i (by omega)) checkSeal v.canonical[i + 1]
  /-- The pending block has the hash of its header, the head as parent, and its active fork.

  It is built on top of the head, and its contents are the node's own choice. -/
  pending : ∀ p, v.pending = some p →
    p.block.header.hash = .ok p.hash ∧ p.block.header.parentHash = v.head.hash ∧
      p.block.header.number = v.head.block.header.number + 1 ∧
      v.config.activeFork p.block.header.number p.block.header.timestamp.toNat = some p.fork

/-- The canonical block of a number, if the node holds one. -/
def byNumber (v : ChainView) (n : Nat) : Option BlockRecord :=
  v.canonical.find? (·.block.header.number == n)

/-- The canonical block of a hash, if the node holds one. -/
def canonicalByHash (v : ChainView) (h : Hash32) : Option BlockRecord :=
  v.canonical.find? (·.hash == h)

/-- The block of a hash, canonical or not, if the node holds one. -/
def byHash (v : ChainView) (h : Hash32) : Option BlockRecord :=
  (v.canonical ++ v.side).find? (·.hash == h)

/-- The block that a tag names, if any.

A safe or finalized hash that names no canonical block resolves to no block. -/
def byTag (v : ChainView) : BlockTag → Option BlockRecord
  -- The tags of the schema: the latest block is the head of the canonical chain.
  | .latest => some v.head
  -- The earliest block is the lowest block that the node holds.
  | .earliest => some v.lowest
  -- The safe and the finalized blocks are those of the consensus layer, when canonical.
  --
  -- Else the method answers as for an unknown block, as the schema says.
  | .safe => v.safe.bind v.canonicalByHash
  | .finalized => v.finalized.bind v.canonicalByHash
  -- The pending block is a sample next block on top of the head, if the node built one.
  | .pending => v.pending

/-- The error of a query by hash that requires a canonical block, when the block found is not. -/
def notCanonical : RpcError :=
  invalidInput.toRpcError (some "block is not canonical")

/-- The block that a block parameter names, or no block when the node holds none.

A query by hash that requires a canonical block fails when the block it finds is not one.

A block that the view does not find resolves to no block, and each method says what it answers. -/
def resolve (v : ChainView) : BlockParam → Except RpcError (Option BlockRecord)
  -- A number names a canonical block.
  | .number n => .ok (v.byNumber n)
  | .tag t => .ok (v.byTag t)
  -- EIP-1898: a hash names any block that the node holds.
  | .hash h requireCanonical =>
    match v.byHash h with
    -- EIP-1898 recommends -32001 for a block not found.
    --
    -- EthLib leaves the answer to each method.
    | none => .ok none
    | some r =>
      -- EIP-1898 recommends code -32000 for a block off the canonical chain when the flag is set.
      --
      -- EthLib follows it.
      if requireCanonical && (v.canonicalByHash h).isNone then .error notCanonical
      else .ok (some r)

/-- The error for a block that the node does not hold, from a method that lists pruned history.

A number below the lowest block that the node holds gets code 4444, any other block `otherwise`. -/
def missingBlockError (v : ChainView) (p : BlockParam) (otherwise : RpcError) : RpcError :=
  match p with
  | .number n =>
    if n < v.lowest.block.header.number then prunedHistoryUnavailable.toRpcError none
    else otherwise
  | _ => otherwise

end ChainView

end EthLib.Execution.Rpc
