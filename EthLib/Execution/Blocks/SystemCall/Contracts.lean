module

public import EthLib.Base.RequestType
public import EthLib.Execution.Blocks.Requests

/-!
# `Blocks.SystemCall.Contracts`

The system contracts: their addresses, the forks whose blocks call them, and how.

Each address cites the section of its EIP that defines it.

EIP-8282 is in Last Call, and EIP-8483 is in Draft.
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

[eip-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#constants -/
def BUILDER_DEPOSIT_CONTRACT_ADDRESS : Address :=
  Address.ofNat 0x0000bFF46984e3725691FA540a8C7589300D8282

/-- The builder exit contract: `BUILDER_EXIT_CONTRACT_ADDRESS` of [EIP-8282][eip-8282].

It queues the exits of the builders of EIP-7732, for the consensus layer.

[eip-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#constants -/
def BUILDER_EXIT_CONTRACT_ADDRESS : Address :=
  Address.ofNat 0x000064D678505ad48F8cCb093BC65613800E8282

/-- The PQ registration contract of validators of EIP-8483, at its EIP-7997 address in sys-asm.

EIP-8483 leaves it open.

[sys-asm][salt] deploys the contract through the factory of EIP-7997, with salt 20016546.

[EIPs#12962][pr], still open, would put this address in the EIP.

[salt]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol
[pr]: https://github.com/ethereum/EIPs/pull/12962 -/
def VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  Address.ofNat 0x8874C93c00294137fc7f76089058d1cdf40A8483

/-- The PQ registration contract of builders of EIP-8483, at its EIP-7997 address in sys-asm.

EIP-8483 leaves it open.

[sys-asm][salt] deploys the contract through the factory of EIP-7997, with salt 11116990.

[EIPs#12962][pr], still open, would put this address in the EIP.

[salt]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol
[pr]: https://github.com/ethereum/EIPs/pull/12962 -/
def BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  Address.ofNat 0xB02e5E352e1aBbD14eBB6968110CAc90270b8483

/-- The leanXMSS verifier that both PQ registration contracts of EIP-8483 call.

[sys-asm][salt] deploys it through the factory of EIP-7997, with salt 5845599.

It is no system contract: no block calls it.

[salt]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol -/
def LEANXMSS_VERIFIER_ADDRESS : Address :=
  Address.ofNat 0x0435CdB9d078c10dD7bf49838f916C1A260c8483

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

/-- The beacon roots contract of EIP-4788, from Dencun. -/
def BEACON_ROOTS_CONTRACT : SystemContract :=
  { name := "BEACON_ROOTS_ADDRESS"
    address := BEACON_ROOTS_ADDRESS
    since := .dencun
    kind := .beforeTransactions }

/-- The history storage contract of EIP-2935, from Pectra. -/
def HISTORY_STORAGE_CONTRACT : SystemContract :=
  { name := "HISTORY_STORAGE_ADDRESS"
    address := HISTORY_STORAGE_ADDRESS
    since := .pectra
    kind := .beforeTransactions }

/-- The withdrawal request contract of EIP-7002, from Pectra. -/
def WITHDRAWAL_REQUEST_CONTRACT : SystemContract :=
  { name := "WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS"
    address := WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS
    since := .pectra
    kind := .requests .withdrawal }

/-- The consolidation request contract of EIP-7251, from Pectra. -/
def CONSOLIDATION_REQUEST_CONTRACT : SystemContract :=
  { name := "CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS"
    address := CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS
    since := .pectra
    kind := .requests .consolidation }

/-- The builder deposit contract of EIP-8282, from Glamsterdam. -/
def BUILDER_DEPOSIT_CONTRACT : SystemContract :=
  { name := "BUILDER_DEPOSIT_CONTRACT_ADDRESS"
    address := BUILDER_DEPOSIT_CONTRACT_ADDRESS
    since := .glamsterdam
    kind := .requests .builderDeposit }

/-- The builder exit contract of EIP-8282, from Glamsterdam. -/
def BUILDER_EXIT_CONTRACT : SystemContract :=
  { name := "BUILDER_EXIT_CONTRACT_ADDRESS"
    address := BUILDER_EXIT_CONTRACT_ADDRESS
    since := .glamsterdam
    kind := .requests .builderExit }

/-- The PQ registration contract of validators of EIP-8483, from Hegotá. -/
def VALIDATOR_PQ_REGISTRATION_CONTRACT : SystemContract :=
  { name := "VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS"
    address := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    since := .hegota
    kind := .requests .validatorPqRegistration }

/-- The PQ registration contract of builders of EIP-8483, from Hegotá. -/
def BUILDER_PQ_REGISTRATION_CONTRACT : SystemContract :=
  { name := "BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS"
    address := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    since := .hegota
    kind := .requests .builderPqRegistration }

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

/-- Whether an address is that of a system contract that a block at `fork` calls. -/
def isSystemContract (fork : Fork) (address : Address) : Bool :=
  (systemContracts fork).any (·.address == address)

end EthLib.Execution.Blocks
