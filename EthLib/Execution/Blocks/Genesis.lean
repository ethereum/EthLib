module

public import EthLib.Execution.Blocks.BlockAccessList
public import EthLib.Execution.Blocks.Requests
public import EthLib.Execution.Blocks.Transition

/-!
# `Blocks.Genesis`

The genesis block of a chain: block 0, with no parent and an empty body.

Its header commits to the state that the chain starts with, its allocation.

Appendix I of the [Yellow Paper][yp], Shanghai version, gives the genesis block of its first chain.

The EIPs add the fields of later forks:

- [EIP-1559][eip-1559]: the base fee
- [EIP-4895][eip-4895]: the withdrawals root
- [EIP-4844][eip-4844]: the blob gas used and the excess blob gas
- [EIP-4788][eip-4788]: the parent beacon block root
- [EIP-7685][eip-7685]: the requests hash
- [EIP-7928][eip-7928]: the block access list hash
- [EIP-7843][eip-7843]: the slot number

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-1559]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-1559.md#specification
[eip-4895]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-4895.md#new-field-in-the-execution-payload-header-withdrawals-root
[eip-4844]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-4844.md#header-extension
[eip-4788]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-4788.md#block-structure-and-validity
[eip-7685]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7685.md#block-header
[eip-7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#block-structure-modification
[eip-7843]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7843.md#header-extension
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State (State stateRoot)
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The fields of a genesis header that a chain chooses. -/
structure GenesisParams where
  /-- The beneficiary. -/
  coinbase : Address
  /-- The difficulty. -/
  difficulty : Nat
  /-- The gas limit. -/
  gasLimit : Nat
  /-- The time, in seconds. -/
  timestamp : U256
  /-- The extra data. -/
  extraData : ByteArray
  /-- The mix hash, which holds the randomness of the beacon chain from Paris. -/
  prevRandao : Bytes32
  /-- The nonce. -/
  nonce : Bytes8
  /-- The base fee, from London.

  By EIP-1559, the first block of London has the initial base fee. -/
  baseFeePerGas : Nat := INITIAL_BASE_FEE
  /-- The excess blob gas, from Dencun. -/
  excessBlobGas : UInt64 := 0
  /-- The slot number, from Glamsterdam. -/
  slotNumber : UInt64 := 0

/-- The genesis header at `fork` over the state root `root`: no parent, an empty body. -/
def genesisHeader (fork : Fork) (params : GenesisParams) (root : Hash32) :
    Except BlockError (Header fork) := do
  -- Appendix I of the Yellow Paper gives values to the chosen fields for its own chain only.
  return {
    -- Appendix I: `H_p = 0_256`, no parent.
    parentHash := 0
    -- Appendix I: `H_o = KEC(RLP(()))`, the hash of no ommers.
    ommersHash := EMPTY_OMMER_HASH
    -- The chain chooses `H_c`, where Appendix I has `0_160`.
    coinbase := params.coinbase
    -- `H_r`: the root of the allocation.
    stateRoot := root
    -- §4.3.2: `H_t = TRIE(∅)`, no transaction, where Appendix I writes 0.
    transactionsRoot := ← (transactionsRoot []).mapError .trie
    -- §4.3.2: `H_e = TRIE(∅)`, no receipt, where Appendix I writes 0.
    receiptRoot := ← (receiptsRoot (fork := fork) []).mapError .trie
    -- Appendix I: `H_b = 0_2048`, no log.
    bloom := 0
    -- The chain chooses `H_d`, where Appendix I has `2^34`.
    difficulty := params.difficulty
    -- Appendix I: `H_i = 0`.
    number := 0
    -- The chain chooses `H_l`.
    gasLimit := params.gasLimit
    -- Appendix I, in its prose: `H_g = 0`, no gas used.
    gasUsed := 0
    -- The chain chooses `H_s`.
    timestamp := params.timestamp
    -- The chain chooses `H_x`.
    extraData := params.extraData
    -- The chain chooses `H_m`.
    prevRandao := params.prevRandao
    -- The chain chooses `H_n`, where Appendix I has `KEC((42))`.
    nonce := params.nonce
    -- EIP-1559, from London: the chain chooses the base fee.
    baseFeePerGas := fun _ => params.baseFeePerGas
    -- EIP-4895, from Shapella: `TRIE(∅)`, no withdrawal.
    withdrawalsRoot := Function.const _ (← (withdrawalsRoot []).mapError .trie)
    -- EIP-4844, from Dencun: no blob gas used.
    blobGasUsed := fun _ => 0
    -- EIP-4844, from Dencun: the chain chooses the excess blob gas.
    excessBlobGas := fun _ => params.excessBlobGas
    -- EIP-4788, from Dencun: no parent beacon block, so 0.
    parentBeaconBlockRoot := fun _ => 0
    -- EIP-7685, from Pectra: the hash of no request.
    requestsHash := fun _ => requestsHash []
    -- EIP-7928, from Glamsterdam: the hash of an empty block access list.
    blockAccessListHash := Function.const _ (← (BlockAccessList.hash []).mapError .encoding)
    -- EIP-7843, from Glamsterdam: the chain chooses the slot number.
    slotNumber := fun _ => params.slotNumber
  }

/-- The genesis block at `fork` of a chain that starts with the state `alloc`. -/
def genesis (fork : Fork) (params : GenesisParams) (alloc : State) :
    Except BlockError (Block fork Transaction) := do
  -- `TRIE(L_S(sigma))` of the allocation, §4.1.
  let root ← (stateRoot keccak256 alloc).mapError .trie
  return {
    header := ← genesisHeader fork params root
    -- Appendix I of the Yellow Paper: `B_T = ()`, no transaction.
    transactions := []
    -- Appendix I: `B_U = ()`, no ommer.
    ommers := []
    -- EIP-4895, from Shapella: the withdrawals, none at genesis.
    withdrawals := fun _ => []
  }

end EthLib.Execution.Blocks
