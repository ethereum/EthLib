module

public import EthLib.Base.RequestType
public import EthLib.Execution.Blocks.Requests
public import EthLib.Execution.Blocks.SystemCall.PqRegistrationDeployment

/-!
# `Blocks.SystemCall.Contracts`

The system contracts: their addresses, the forks whose blocks call them, and how.

Each address cites the section of its EIP that defines it.

EIP-8282 is in Last Call, and EIP-8483 is in Draft.

The addresses of EIP-8483 are not final, so the deployment module holds them.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-- The beacon roots contract: `BEACON_ROOTS_ADDRESS` of [EIP-4788][eip-4788].

It stores the hash tree roots of the recent beacon blocks, so the EVM can read them.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#specification -/
def BEACON_ROOTS_ADDRESS : Address :=
  Address.ofNat 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02

/-- The history storage contract: `HISTORY_STORAGE_ADDRESS` of [EIP-2935][eip-2935].

It stores the hashes of the recent blocks, so the EVM can read them from storage.

[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#specification -/
def HISTORY_STORAGE_ADDRESS : Address :=
  Address.ofNat 0x0000F90827F1C53a10cb7A02335B175320002935

/-- The withdrawal request contract: `WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS` of [EIP-7002][eip-7002].

It lets a validator trigger a withdrawal or an exit from its execution layer address.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#configuration -/
def WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS : Address :=
  Address.ofNat 0x00000961Ef480Eb55e80D19ad83579A64c007002

/-- The consolidation contract: `CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS` of [EIP-7251][eip-7251].

It lets a validator request a consolidation from its execution layer address.

[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer -/
def CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  Address.ofNat 0x0000BBdDc7CE488642fb579F8B00f3a590007251

/-- The builder deposit contract: `BUILDER_DEPOSIT_CONTRACT_ADDRESS` of [EIP-8282][eip-8282].

It queues the deposits of the builders of EIP-7732, for the consensus layer.

[eip-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#constants -/
def BUILDER_DEPOSIT_CONTRACT_ADDRESS : Address :=
  Address.ofNat 0x0000bFF46984e3725691FA540a8C7589300D8282

/-- The builder exit contract: `BUILDER_EXIT_CONTRACT_ADDRESS` of [EIP-8282][eip-8282].

It queues the exits of the builders of EIP-7732, for the consensus layer.

[eip-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#constants -/
def BUILDER_EXIT_CONTRACT_ADDRESS : Address :=
  Address.ofNat 0x000064D678505ad48F8cCb093BC65613800E8282

/-- How a block calls a system contract. -/
inductive SystemCallKind where
  /-- EIP-4788 and EIP-2935: before the transactions, and a failure of the call is ignored. -/
  | beforeTransactions
  /-- After the withdrawals, checked and with no data: the call returns requests of the type. -/
  | requests (requestType : RequestType)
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

/-- The beacon roots contract, which a block calls before its transactions from Dencun.

The block processing of [EIP-4788][eip-4788] sets the call; [EIP-7569][eip-7569] puts it in Dencun.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[eip-7569]: https://eips.ethereum.org/EIPS/eip-7569#included-eips -/
def BEACON_ROOTS_CONTRACT : SystemContract :=
  { name := "BEACON_ROOTS_ADDRESS"
    address := BEACON_ROOTS_ADDRESS
    since := .dencun
    kind := .beforeTransactions }

/-- The history storage contract, which a block calls before its transactions from Pectra.

The block processing of [EIP-2935][eip-2935] sets the call; [EIP-7600][eip-7600] puts it in Pectra.

[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
[eip-7600]: https://eips.ethereum.org/EIPS/eip-7600#core-eips -/
def HISTORY_STORAGE_CONTRACT : SystemContract :=
  { name := "HISTORY_STORAGE_ADDRESS"
    address := HISTORY_STORAGE_ADDRESS
    since := .pectra
    kind := .beforeTransactions }

/-- The withdrawal request contract, which a block calls after its transactions from Pectra.

Its requests have the type `WITHDRAWAL_REQUEST_TYPE`, 0x01, of the [configuration][eip-7002-type].

The system call of [EIP-7002][eip-7002] sets the call; [EIP-7600][eip-7600] puts it in Pectra.

[eip-7002-type]: https://eips.ethereum.org/EIPS/eip-7002#configuration
[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[eip-7600]: https://eips.ethereum.org/EIPS/eip-7600#core-eips -/
def WITHDRAWAL_REQUEST_CONTRACT : SystemContract :=
  { name := "WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS"
    address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS
    since := .pectra
    kind := .requests .withdrawal }

/-- The consolidation request contract, which a block calls after its transactions from Pectra.

Its requests have the type `CONSOLIDATION_REQUEST_TYPE`, 0x02, of the [constants][eip-7251-type].

The system call of [EIP-7251][eip-7251] sets the call; [EIP-7600][eip-7600] puts it in Pectra.

[eip-7251-type]: https://eips.ethereum.org/EIPS/eip-7251#execution-layer
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[eip-7600]: https://eips.ethereum.org/EIPS/eip-7600#core-eips -/
def CONSOLIDATION_REQUEST_CONTRACT : SystemContract :=
  { name := "CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS"
    address := CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS
    since := .pectra
    kind := .requests .consolidation }

/-- The builder deposit contract, which a block calls after its transactions from Glamsterdam.

Its requests have the type `BUILDER_DEPOSIT_REQUEST_TYPE`, 0x03, of the [constants][eip-8282].

The system call is in [EIP-8282][eip-8282-call]; [EIP-7773][eip-7773] puts it in Glamsterdam.

[eip-8282-call]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#system-call
[eip-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#constants
[eip-7773]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7773.md#eips-scheduled-for-inclusion -/
def BUILDER_DEPOSIT_CONTRACT : SystemContract :=
  { name := "BUILDER_DEPOSIT_CONTRACT_ADDRESS"
    address := BUILDER_DEPOSIT_CONTRACT_ADDRESS
    since := .glamsterdam
    kind := .requests .builderDeposit }

/-- The builder exit contract, which a block calls after its transactions from Glamsterdam.

Its requests have the type `BUILDER_EXIT_REQUEST_TYPE`, 0x04, of the [constants][eip-8282].

The system call is in [EIP-8282][eip-8282-call]; [EIP-7773][eip-7773] puts it in Glamsterdam.

[eip-8282-call]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#system-call
[eip-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#constants
[eip-7773]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7773.md#eips-scheduled-for-inclusion -/
def BUILDER_EXIT_CONTRACT : SystemContract :=
  { name := "BUILDER_EXIT_CONTRACT_ADDRESS"
    address := BUILDER_EXIT_CONTRACT_ADDRESS
    since := .glamsterdam
    kind := .requests .builderExit }

/-- The validator registration contract, which a block calls from Heze, after its transactions.

Its requests have the type `VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE`, 0x05, of EIP-8483.

The [system call][eip-8483-call] of EIP-8483 comes after those of EIP-7002, EIP-7251 and EIP-8282.

The Heze beacon chain specification lists EIP-8483 for Heze, §Introduction.

[eip-8483-call]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#system-call -/
def VALIDATOR_PQ_REGISTRATION_CONTRACT : SystemContract :=
  { name := "VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS"
    address := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    since := .heze
    kind := .requests .validatorPqRegistration }

/-- The builder registration contract, which a block calls last, from Heze.

Its requests have the type `BUILDER_PQ_REGISTRATION_REQUEST_TYPE`, 0x06, of EIP-8483.

Its [system call][eip-8483-call] follows the call to the validator registration contract.

The Heze beacon chain specification lists EIP-8483 for Heze, §Introduction.

[eip-8483-call]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#builder-pq-registration-request-contract -/
def BUILDER_PQ_REGISTRATION_CONTRACT : SystemContract :=
  { name := "BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS"
    address := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    since := .heze
    kind := .requests .builderPqRegistration }

/-- Every system contract, in the order in which a block calls them.

The request contracts come by ascending request type, as [EIP-7685][eip-7685] orders them.

[EIP-7773][eip-7773] schedules the builder contracts of EIP-8282 for Glamsterdam.

The Heze beacon chain specification lists EIP-8483 for Heze, §Introduction.

[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
[eip-7773]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7773.md#eips-scheduled-for-inclusion
-/
def SYSTEM_CONTRACTS : List SystemContract :=
  [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT, WITHDRAWAL_REQUEST_CONTRACT,
    CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT, BUILDER_EXIT_CONTRACT,
    VALIDATOR_PQ_REGISTRATION_CONTRACT, BUILDER_PQ_REGISTRATION_CONTRACT]

/-- The system contracts that a block at `fork` calls, in the order of the calls. -/
def systemContracts (fork : Fork) : List SystemContract :=
  SYSTEM_CONTRACTS.filter (·.since ≤ fork)

/-- A contract that a block reads requests from, with the type of those requests. -/
structure RequestContract where
  /-- The type of the requests that the contract returns. -/
  requestType : RequestType
  /-- The address of the contract. -/
  address : Address
  deriving DecidableEq, Repr

/-- The request contract of a system contract, or none for a call before the transactions. -/
def SystemContract.requestContract? (contract : SystemContract) : Option RequestContract :=
  match contract.kind with
  | .beforeTransactions => none
  | .requests requestType => some { requestType, address := contract.address }

end EthLib.Execution.Blocks
