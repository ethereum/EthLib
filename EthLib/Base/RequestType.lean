module

/-!
# `Base.RequestType`

The type of an execution layer request, which both layers read.

Sources: [EIP-7685][eip-7685], with the types of [EIP-6110][eip-6110] and [EIP-7002][eip-7002].

Then the types of [EIP-7251][eip-7251] and [EIP-8282][eip-8282].

From Hegotá, the PQ registration types of [EIP-8483][eip-8483] follow.

[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#specification
[eip-6110]: https://eips.ethereum.org/EIPS/eip-6110
[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251
[eip-8282]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8282.md#constants
[eip-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#execution-layer
-/

@[expose] public section

namespace EthLib.Base

/-- The type of an execution layer request, the `request_type` of EIP-7685. -/
inductive RequestType where
  /-- A deposit request of EIP-6110. -/
  | deposit
  /-- A withdrawal request of EIP-7002. -/
  | withdrawal
  /-- A consolidation request of EIP-7251. -/
  | consolidation
  /-- A builder deposit request of EIP-8282. -/
  | builderDeposit
  /-- A builder exit request of EIP-8282. -/
  | builderExit
  /-- A PQ registration request of a validator, of EIP-8483, from Hegotá. -/
  | validatorPqRegistration
  /-- A PQ registration request of a builder, of EIP-8483, from Hegotá. -/
  | builderPqRegistration
  deriving DecidableEq, Repr

/-- The byte of the type, which starts each request list of EIP-7685. -/
@[simp] def RequestType.toByte : RequestType → UInt8
  -- EIP-6110: `DEPOSIT_REQUEST_TYPE`.
  | .deposit => 0x00
  -- EIP-7002: `WITHDRAWAL_REQUEST_TYPE`.
  | .withdrawal => 0x01
  -- EIP-7251: `CONSOLIDATION_REQUEST_TYPE`.
  | .consolidation => 0x02
  -- EIP-8282: `BUILDER_DEPOSIT_REQUEST_TYPE`.
  | .builderDeposit => 0x03
  -- EIP-8282: `BUILDER_EXIT_REQUEST_TYPE`.
  | .builderExit => 0x04
  -- EIP-8483 gives 0x05 provisionally, the value of the consensus layer at Heze.
  | .validatorPqRegistration => 0x05
  -- EIP-8483 gives 0x06 provisionally, the value of the consensus layer at Heze.
  | .builderPqRegistration => 0x06

end EthLib.Base
