module

public import EthLib.Base.Exports.ChainConfig
public import EthLib.Execution.Blocks.ApplyAccessList
public import EthLib.Execution.Blocks.GenesisFile
public import EthLib.Execution.Exports.Blocks
public import EthLib.Execution.Exports.Transactions

/-!
# `Exports.Transition`

The C-ABI export of the state transition of a block, callable from the Python C extension.

The chain crosses the boundary as three inputs.

- Its configuration is the typed value of its JSON, in the form of the chain configuration exports.
- Its state takes the form of the state root export.
- Its recent blocks, oldest first, are a list, each the fork name, the RLP header and RLP ommers.

The run takes the checks of the protocol verifiers as an argument.

The export of the transition sits in `Exports.LeanSphincs`.

It passes the leanSPHINCS check of EIP-8141.
-/

public section

namespace EthLib.Execution.Blocks.Exports

open EthLib.Exports (Result PyValue UnreadArgument executionForkOfName pyExport rejectArgument toPy
  toResult forkUpTo)
open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Transactions.Exports (stateEntryItem)

/-- A recent block from its fork name, its header and its ommers, each header in RLP form.

Each ommer is at the fork of its own number on the chain `config`. -/
def recentOf (config : ChainConfig) (block : String × ByteArray × List ByteArray) :
    Result RecentBlock := do
  let (name, header, ommers) := block
  let fork ← executionForkOfName name.toUTF8
  return { fork
           header := ← toResult "recent header rejected" (Codec.decode header)
           ommers := ← toResult "recent ommers rejected" (ommers.mapM fun ommer => do
             Header.ofItemAtNumber (forkAtBlock config) (← decode ommer)) }

/-- The chain that a configuration, a state and recent blocks give, as the exports take them.

The configuration is the typed value of its JSON, and the state takes the form of the root export.

A state or a recent block that does not decode has code 0, since the export reads it itself. -/
def chainOf (config : PyValue) (state : ByteArray)
    (recent : List (String × ByteArray × List ByteArray)) : Result BlockChain := do
  -- An input of the chain that does not decode has code 0, since the export reads it itself.
  let config ← ChainConfig.Exports.configOfJson config.toJson
  let pre ← toResult none
    ((State.Exports.ofInput state).mapError fun e => UnreadArgument.mk e.message)
  let recent ← toResult none
    ((recent.mapM (recentOf config)).mapError fun (_, m) => UnreadArgument.mk m)
  return { config, state := pre, recent }

/-- The accounts of a state as entries of the state root export, or the error of a missing code. -/
def accountsItem (state : Execution.State.State) : Except Execution.State.StateError Item :=
  .list <$> state.accounts.toList.mapM fun (address, account) =>
    stateEntryItem state address account

/-- The accounts of a state in RLP form, or the error of a missing code. -/
def accountsBytes (state : Execution.State.State) : Result ByteArray := do
  -- An account whose code the state lacks fails with the code of its state error.
  let accounts ← toResult none (accountsItem state)
  toResult none ((encode accounts).mapError fun e => UnreadArgument.mk s!"result: {reprStr e}")

/-- A block from the name of its fork and its RLP form, with its transactions decoded.

The block crosses the boundary in this form.

Each ommer is at the fork of its own number on the chain `config`.

A block or a transaction that does not decode has the code of its block error. -/
def blockOf (config : ChainConfig) (fork : String) (block : ByteArray) :
    Result ((fork : Fork) × Block fork Transactions.Transaction) := do
  -- The transition holds up to Hegotá and at the provisional fork, and fails at PQ.
  let fork ← executionForkOfName fork.toUTF8
  let raw : Block fork Item ← toResult none
    ((Block.decode (forkAtBlock config) block).mapError BlockError.encoding)
  let transactions ← raw.transactions.zipIdx.mapM fun (item, index) =>
    toResult none ((Transactions.decodeBodyTransaction fork item).mapError
      (BlockError.undecodableTransaction index))
  return ⟨fork, { raw with transactions }⟩

/-- The arguments of the state transition export.

They are the configuration of the chain, its state and its recent blocks.

Then come the fork and the block, and whether to check the seal of the proof of work. -/
abbrev TransitionArgs :=
  PyValue × ByteArray × List (String × ByteArray × List ByteArray) × String × ByteArray × Bool

/-- The state root of a state, and the RLP list of its accounts, as the chain takes it. -/
def encodeState (state : Execution.State.State) : Result (ByteArray × ByteArray) := do
  let root ← State.Exports.rootOf state
  -- An account whose code the state lacks fails with the code of its state error.
  return (root, ← accountsBytes state)

/-- Run the state transition of a block on a chain, and give the state after it.

`verifiers` are the checks of the protocol verifiers that proof frames run.

It is the transition of the specification with these checks.

With the default checks, which reject every leanSPHINCS proof, it is the specification's transition.

Without the seal check, the proof of work is left out, as for test chains that run without one.

It returns the state root, and the RLP list of the accounts of the state, as the chain takes it. -/
def stateTransitionOf (verifiers : Evm.ProofVerifiers) (args : TransitionArgs) :
    Result (ByteArray × ByteArray) := do
  let (config, state, recent, fork, block, checkSeal) := args
  -- The chain holds the given checks of the protocol verifiers.
  let chain := { (← chainOf config state recent) with verifiers }
  let ⟨_, block⟩ ← blockOf chain.config fork block
  -- A block that fails a check comes back as the code and the message of its block error.
  let post ← toResult none (stateTransition chain block checkSeal)
  encodeState post

/-- Apply a block access list to a state, and give the state after the list.

The state must hold no empty account ([EIP-7523][eip7523]): a list can delete one its block keeps.

On a part of the state, the result need not be right at an account or a slot that the part lacks.

At an address with no account, an entry starts from the empty account.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification -/
def applyBlockAccessListOf (args : ByteArray × ByteArray) : Result (ByteArray × ByteArray) := do
  let (state, bal) := args
  -- A state that does not read has code 0, since the export reads it itself.
  let pre ← toResult none
    ((State.Exports.ofInput state).mapError fun e => UnreadArgument.mk e.message)
  -- A list that does not decode has the code of its RLP error.
  let bal : BlockAccessList ← toResult "block access list rejected" (Codec.decode bal)
  encodeState (applyAccessList pre bal)

/-- Apply the block access list of a block from Glamsterdam to the state before the block.

The arguments are the state before the block, with no empty account, and the list in RLP form.

The list is not checked: other exports give its hash, and check its order and its size.

On a part of the state, the result need not be right at an account or a slot that the part lacks.

It returns the state root, to compare with the header, and the accounts of the state as RLP. -/
@[export eth_apply_block_access_list]
def applyBlockAccessListExport (args : PyValue) : Result PyValue :=
  pyExport applyBlockAccessListOf args

/-- The fields of a genesis header that a chain chooses, in the order of the header.

They are the beneficiary, difficulty, gas limit, time, extra data, mix hash and nonce.

Then come the base fee, the excess blob gas and the slot number.

The fields cross as a tuple of typed Python values. -/
abbrev GenesisFields :=
  Address × Nat × Nat × U256 × ByteArray × Bytes32 × Bytes8 × Nat × UInt64 × UInt64

/-- The genesis block at a fork, in RLP form, from the fields of its header and its state. -/
def encodeGenesis (fork : Fork) (params : GenesisParams) (alloc : State.State) :
    Result ByteArray := do
  let block ← toResult none (genesis fork params alloc)
  -- The body is empty, so its transactions take the form of RLP items.
  toResult none (({ block with transactions := ([] : List Item) }.encode).mapError
    fun e => UnreadArgument.mk s!"result: {reprStr e}")

/-- The genesis block at a fork, in RLP form, with the fields that the chain chooses. -/
def genesisOf (args : String × GenesisFields × ByteArray) : Result ByteArray := do
  let (fork, fields, state) := args
  let (coinbase, difficulty, gasLimit, timestamp, extraData, prevRandao, nonce, baseFeePerGas,
    excessBlobGas, slotNumber) := fields
  let params : GenesisParams := {
    coinbase := coinbase, difficulty := difficulty, gasLimit := gasLimit, timestamp := timestamp,
    extraData := extraData, prevRandao := prevRandao, nonce := nonce,
    baseFeePerGas := baseFeePerGas, excessBlobGas := excessBlobGas, slotNumber := slotNumber }
  let fork ← executionForkOfName fork.toUTF8
  -- The state is read by the export itself, so its errors have code 0.
  let alloc ← toResult none
    ((State.Exports.ofInput state).mapError fun e => UnreadArgument.mk e.message)
  encodeGenesis fork params alloc

/-- The genesis block at a fork, in RLP form, from the genesis file of the chain. -/
def genesisOfFileOf (args : String × PyValue) : Result ByteArray := do
  let (fork, file) := args
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  -- A genesis file crosses as the `dict` of its JSON.
  --
  -- The file is read by the export itself, so its errors have code 0.
  let (params, alloc) ← toResult none
    ((GenesisFile.read file.toJson).mapError fun e => UnreadArgument.mk e.message)
  encodeGenesis fork params alloc

/-- The genesis block at a fork, in RLP form, from the genesis file of the chain.

The arguments are the fork and the file as a `dict`. -/
@[export eth_genesis_block_of_file]
def genesisOfFileExport (args : PyValue) : Result PyValue :=
  pyExport genesisOfFileOf args

/-- The genesis block at a fork, in RLP form.

The arguments are the fork, the fields of the header that the chain chooses, and the state.

The fields are in the order of the header, from the beneficiary to the slot number. -/
@[export eth_genesis_block]
def genesisExport (args : PyValue) : Result PyValue :=
  pyExport genesisOf args

/-- The accounts of the contracts of EIP-8483, as RLP state entries.

They are the leanXMSS verifier and both PQ registration contracts.

genesis-generator#359, still open, adds them to the genesis allocation of hegota-devnet-1. -/
def pqRegistrationPredeploysOf : Result ByteArray :=
  -- The state holds the code of each account, so no state error can occur.
  accountsBytes (PqRegistrationPredeploys.installAll ⟨∅, ∅, ∅⟩)

/-- The accounts of the contracts of EIP-8483, as RLP state entries.

They are the leanXMSS verifier and both PQ registration contracts.

It takes no argument. -/
@[export eth_pq_registration_predeploys]
def pqRegistrationPredeploysExport : PyValue → Result PyValue
  | .tuple #[] => return toPy (← pqRegistrationPredeploysOf)
  | _ => rejectArgument none "expected no argument"

/-- The 40-byte message for an EIP-8483 proof of possession, given the chain ID and both keys. -/
@[export eth_xmss_registration_message]
def xmssRegistrationMessageExport (args : PyValue) : Result PyValue :=
  pyExport (fun (chainId, bls, xmss) =>
    pure (xmssRegistrationMessage chainId ⟨bls⟩ ⟨xmss⟩)) args

end EthLib.Execution.Blocks.Exports
