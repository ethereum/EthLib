module

public import EthLib.Base.Address
public import EthLib.Base.Fork

/-!
# `Execution.SystemContracts`

The contracts that a block calls outside any transaction, and the types of the requests they read.

The blocks call them from the system address, and no transaction changes their code.

Each EIP gives the address of its contract:

- [EIP-4788][eip-4788], the beacon roots contract
- [EIP-2935][eip-2935], the history storage contract
- [EIP-7002][eip-7002], the withdrawal request contract
- [EIP-7251][eip-7251], the consolidation request contract
- [EIP-8282][eip-8282], the builder deposit and exit contracts, in Last Call

[EIP-7685][eip-7685] gives each request list a type byte.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#specification
[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#specification
[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#configuration
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#constants
[eip-8282]: https://eips.ethereum.org/EIPS/eip-8282#constants
[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#specification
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

/-- Every system contract, in the order in which a block calls them.

The request contracts come by ascending request type, as [EIP-7685][eip-7685] orders them.

[EIP-7773][eip-7773] schedules the builder contracts of EIP-8282 for Glamsterdam.

[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
[eip-7773]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7773.md
-/
def SYSTEM_CONTRACTS : List SystemContract :=
  [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT, WITHDRAWAL_REQUEST_CONTRACT,
    CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT, BUILDER_EXIT_CONTRACT]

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
