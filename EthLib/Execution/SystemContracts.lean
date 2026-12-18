module

public import EthLib.Base.Address
public import EthLib.Base.Fork

/-!
# `Execution.SystemContracts`

The contracts that a block calls outside any transaction, and the types of the requests they read.

The blocks call them from the system address, and no transaction changes their code.

Each EIP gives its contracts, and each but EIP-8483 gives their addresses:

- [EIP-4788][eip-4788], the beacon roots contract
- [EIP-2935][eip-2935], the history storage contract
- [EIP-7002][eip-7002], the withdrawal request contract
- [EIP-7251][eip-7251], the consolidation request contract
- [EIP-8282][eip-8282], the builder deposit and exit contracts, in Last Call
- [EIP-8483][eip-8483], the PQ registration contracts of validators and of builders, in Draft

[EIP-7685][eip-7685] gives each request list a type byte.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#specification
[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#specification
[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#configuration
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#constants
[eip-8282]: https://eips.ethereum.org/EIPS/eip-8282#constants
[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#specification
[eip-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#execution-layer
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-! ## Request types -/

/-- The type of the deposit requests, from EIP-6110. -/
def DEPOSIT_REQUEST_TYPE : UInt8 := 0

/-- The type of the withdrawal requests, from EIP-7002. -/
def WITHDRAWAL_REQUEST_TYPE : UInt8 := 1

/-- The type of the consolidation requests, from EIP-7251. -/
def CONSOLIDATION_REQUEST_TYPE : UInt8 := 2

/-- The type of the builder deposit requests, from EIP-8282, from Glamsterdam. -/
def BUILDER_DEPOSIT_REQUEST_TYPE : UInt8 := 3

/-- The type of the builder exit requests, from EIP-8282, from Glamsterdam. -/
def BUILDER_EXIT_REQUEST_TYPE : UInt8 := 4

/-- The type of the PQ registration requests of validators, from EIP-8483, from Hegotá.

[EIP-8483] gives `0x05` provisionally, the value of the consensus layer at Heze.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#execution-layer -/
def VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE : UInt8 := 5

/-- The type of the PQ registration requests of builders, from EIP-8483, from Hegotá.

[EIP-8483] gives `0x06` provisionally, the value of the consensus layer at Heze.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#execution-layer -/
def BUILDER_PQ_REGISTRATION_REQUEST_TYPE : UInt8 := 6

/-! ## The queues of EIP-8483

Each PQ registration contract keeps a queue of records in its storage.

A registration carries a key, PQ data and a leanXMSS proof of possession.

The contract queues the caller, the BLS key, the PQ data and, for a validator, a sweep threshold.

It drops the proof.

A consolidation of a validator carries a key and PQ data, no proof, and queues a zero threshold.

[EIP-8483] gives the queues, with a 40-byte leanXMSS key and a 2264-byte leanXMSS signature.

The leanXMSS of EthLib still comes from leanVM, with other sizes, so the sizes here are literals.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#pq-registration-request-contract
-/

/-- The most records that a block takes from the queue of validators, 1024, by EIP-8483. -/
def MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK : Nat := 1024

/-- The most records that a block takes from the queue of builders, 1024, by EIP-8483. -/
def MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK : Nat := 1024

/-- The bytes of the PQ data of a validator, 80: a leanXMSS key, then 40 bytes. -/
def VALIDATOR_PQ_DATA_SIZE : Nat :=
  -- A 40-byte leanXMSS key, `P ‖ root`, then 40 bytes that EIP-8483 leaves to a later fork.
  40 + 40

/-- The bytes of the input of a validator registration, 130.

It holds a BLS key, the PQ data, then a 2-byte sweep threshold. -/
def VALIDATOR_PQ_REGISTRATION_INPUT_SIZE : Nat := 48 + VALIDATOR_PQ_DATA_SIZE + 2

/-- The bytes of a consolidation of a validator, 128: a BLS key, then the PQ data. -/
def VALIDATOR_PQ_CONSOLIDATION_REQUEST_SIZE : Nat := 48 + VALIDATOR_PQ_DATA_SIZE

/-- The bytes of the input of a builder registration, 88: a BLS key, then a leanXMSS key. -/
def BUILDER_PQ_REGISTRATION_INPUT_SIZE : Nat :=
  -- The 40-byte key is `P ‖ root`, as for a validator.
  48 + 40

/-- The bytes of a validator registration, 2394: the input, then a leanXMSS signature. -/
def VALIDATOR_PQ_REGISTRATION_REQUEST_SIZE : Nat :=
  -- The 2264-byte signature: a 4-byte leaf index, 20-byte randomness, 80 chains, 32 siblings.
  VALIDATOR_PQ_REGISTRATION_INPUT_SIZE + 2264

/-- The bytes of a builder registration, 2352: the input, then a leanXMSS signature. -/
def BUILDER_PQ_REGISTRATION_REQUEST_SIZE : Nat :=
  -- The same 2264-byte signature as for a validator.
  BUILDER_PQ_REGISTRATION_INPUT_SIZE + 2264

/-- The bytes of a validator record, 150: the 20-byte caller, then the input. -/
def VALIDATOR_PQ_REGISTRATION_RECORD_SIZE : Nat := 20 + VALIDATOR_PQ_REGISTRATION_INPUT_SIZE

/-- The bytes of a builder record, 108: the 20-byte caller, then the input. -/
def BUILDER_PQ_REGISTRATION_RECORD_SIZE : Nat := 20 + BUILDER_PQ_REGISTRATION_INPUT_SIZE

/-! ## Addresses -/

/-- The beacon roots contract of EIP-4788. -/
def BEACON_ROOTS_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02)

/-- The history storage contract of EIP-2935. -/
def HISTORY_STORAGE_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0000F90827F1C53a10cb7A02335B175320002935)

/-- The withdrawal request contract of EIP-7002. -/
def WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x00000961Ef480Eb55e80D19ad83579A64c007002)

/-- The consolidation request contract of EIP-7251. -/
def CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0000BBdDc7CE488642fb579F8B00f3a590007251)

/-- The builder deposit contract of EIP-8282. -/
def BUILDER_DEPOSIT_CONTRACT_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0000bFF46984e3725691FA540a8C7589300D8282)

/-- The builder exit contract of EIP-8282. -/
def BUILDER_EXIT_CONTRACT_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x000064D678505ad48F8cCb093BC65613800E8282)

/-- The PQ registration contract of validators of EIP-8483, at its EIP-7997 address in sys-asm.

EIP-8483 leaves it open.

[sys-asm][salt] deploys the contract through the factory of EIP-7997, with salt 20016546.

[EIPs#12962][pr], still open, would put this address in the EIP.

[salt]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol
[pr]: https://github.com/ethereum/EIPs/pull/12962 -/
def VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x8874C93c00294137fc7f76089058d1cdf40A8483)

/-- The PQ registration contract of builders of EIP-8483, at its EIP-7997 address in sys-asm.

EIP-8483 leaves it open.

[sys-asm][salt] deploys the contract through the factory of EIP-7997, with salt 11116990.

[EIPs#12962][pr], still open, would put this address in the EIP.

[salt]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol
[pr]: https://github.com/ethereum/EIPs/pull/12962 -/
def BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0xB02e5E352e1aBbD14eBB6968110CAc90270b8483)

/-- The leanXMSS verifier that both PQ registration contracts of EIP-8483 call.

[sys-asm][salt] deploys it through the factory of EIP-7997, with salt 5845599.

It is no system contract: no block calls it.

[salt]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol -/
def LEANXMSS_VERIFIER_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0435CdB9d078c10dD7bf49838f916C1A260c8483)

/-! ## The system contracts -/

/-- How a block calls a system contract. -/
inductive SystemCallKind where
  /-- Before the transactions, unchecked: the block ignores a failure of the call. -/
  | start
  /-- After the withdrawals, checked and with no data: the call returns requests of the type. -/
  | requests (type : UInt8)
  deriving DecidableEq

/-- A system contract: its address, the first fork whose blocks call it, and how they call it.

Its name is the name of its address in its EIP. -/
structure SystemContract where
  /-- The name of the address, as its EIP writes it. -/
  name : String
  /-- The address of the contract. -/
  address : Address
  /-- The first fork whose blocks call the contract. -/
  since : Fork
  /-- How a block calls the contract. -/
  kind : SystemCallKind

/-- The beacon roots contract of EIP-4788, from Dencun. -/
def BEACON_ROOTS_CONTRACT : SystemContract :=
  ⟨"BEACON_ROOTS_ADDRESS", BEACON_ROOTS_ADDRESS, .dencun, .start⟩

/-- The history storage contract of EIP-2935, from Pectra. -/
def HISTORY_STORAGE_CONTRACT : SystemContract :=
  ⟨"HISTORY_STORAGE_ADDRESS", HISTORY_STORAGE_ADDRESS, .pectra, .start⟩

/-- The withdrawal request contract of EIP-7002, from Pectra. -/
def WITHDRAWAL_REQUEST_CONTRACT : SystemContract :=
  ⟨"WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS", WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS, .pectra,
    .requests WITHDRAWAL_REQUEST_TYPE⟩

/-- The consolidation request contract of EIP-7251, from Pectra. -/
def CONSOLIDATION_REQUEST_CONTRACT : SystemContract :=
  ⟨"CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS", CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS, .pectra,
    .requests CONSOLIDATION_REQUEST_TYPE⟩

/-- The builder deposit contract of EIP-8282, from Glamsterdam. -/
def BUILDER_DEPOSIT_CONTRACT : SystemContract :=
  ⟨"BUILDER_DEPOSIT_CONTRACT_ADDRESS", BUILDER_DEPOSIT_CONTRACT_ADDRESS, .glamsterdam,
    .requests BUILDER_DEPOSIT_REQUEST_TYPE⟩

/-- The builder exit contract of EIP-8282, from Glamsterdam. -/
def BUILDER_EXIT_CONTRACT : SystemContract :=
  ⟨"BUILDER_EXIT_CONTRACT_ADDRESS", BUILDER_EXIT_CONTRACT_ADDRESS, .glamsterdam,
    .requests BUILDER_EXIT_REQUEST_TYPE⟩

/-- The PQ registration contract of validators of EIP-8483, from Hegotá. -/
def VALIDATOR_PQ_REGISTRATION_CONTRACT : SystemContract :=
  ⟨"VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS",
    VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS, .hegota,
    .requests VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE⟩

/-- The PQ registration contract of builders of EIP-8483, from Hegotá. -/
def BUILDER_PQ_REGISTRATION_CONTRACT : SystemContract :=
  ⟨"BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS",
    BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS, .hegota,
    .requests BUILDER_PQ_REGISTRATION_REQUEST_TYPE⟩

/-- Every system contract, in the order in which a block calls them.

The request contracts come by ascending request type, as [EIP-7685][eip-7685] orders them.

[EIP-7773][eip-7773] schedules the builder contracts of EIP-8282 for Glamsterdam.

hegota-devnet-1 schedules the PQ registration contracts of EIP-8483 for Hegotá.

[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
[eip-7773]: https://github.com/ethereum/EIPs/blob/430e1563bfa9825a9b0d724d15a557196815e255/EIPS/eip-7773.md
-/
def SYSTEM_CONTRACTS : List SystemContract :=
  [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT, WITHDRAWAL_REQUEST_CONTRACT,
    CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT, BUILDER_EXIT_CONTRACT,
    VALIDATOR_PQ_REGISTRATION_CONTRACT, BUILDER_PQ_REGISTRATION_CONTRACT]

/-- The system contracts that a block at `fork` calls, in the order of the calls. -/
def systemContracts (fork : Fork) : List SystemContract :=
  SYSTEM_CONTRACTS.filter (·.since ≤ fork)

/-- The type of the requests of a contract, with its address, or none for a call at the start. -/
def SystemContract.requestContract? (contract : SystemContract) : Option (UInt8 × Address) :=
  match contract.kind with
  | .start => none
  | .requests type => some (type, contract.address)

/-- Whether an address is that of a system contract that a block at `fork` calls. -/
def isSystemContract (fork : Fork) (address : Address) : Bool :=
  (systemContracts fork).any (·.address == address)

end EthLib.Execution.Blocks
