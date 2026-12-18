module

/-!
# `Blocks.PqRegistrationQueues`

The queues of the PQ registration contracts of EIP-8483: their limits and record sizes.

Each PQ registration contract keeps a queue of records in its storage.

A registration carries a key, PQ data and a leanXMSS proof of possession.

The contract queues the caller, the BLS key, the PQ data and, for a validator, a sweep threshold.

It drops the proof.

A consolidation of a validator carries a key and PQ data, no proof, and queues a zero threshold.

[EIP-8483] gives the queues, with a 40-byte leanXMSS key and a 2264-byte leanXMSS signature.

The leanXMSS of EthLib still comes from leanVM, with other sizes, so the sizes here are literals.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks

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

end EthLib.Execution.Blocks
