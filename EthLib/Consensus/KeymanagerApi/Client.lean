module

public import EthLib.Consensus.KeymanagerApi.BuilderConfig
public import EthLib.Cryptography.Keystore

/-!
# `Consensus.KeymanagerApi.Client`

The state of a validator client that the calls of the Keymanager API read and change.

It holds the keys that the client signs with, and its slashing protection record by EIP-3076.

Storage, crash safety and the server machinery of the API are left to each client.

The settings that a client fixes at its start, such as the bounds of key derivation, are a value.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Lean Base Cryptography Cryptography.Bls

/-! ## The keys of a validator client -/

/-- A key that the validator client holds and signs with. -/
structure LocalKey where
  /-- The public key; an import derives it from the secret key. -/
  pubkey : BLSPubkey
  /-- The secret key. -/
  secretKey : Signatures.SecretKey
  /-- The derivation path that the keystore names, which may be empty. -/
  derivationPath : String
  /-- Whether the key cannot be deleted through the API. -/
  readonly : Bool

/-- The keys of a validator client and its slashing protection record. -/
structure KeyState where
  /-- The keys that the client holds, in the order they were imported. -/
  localKeys : List LocalKey
  /-- The keys that the client signs with through a remote signer. -/
  remoteKeys : List SignerDefinition
  /-- The record of what the keys signed, by EIP-3076. -/
  slashingProtection : Interchange
  /-- The fee recipient set for each key, latest first. -/
  feeRecipients : List (BLSPubkey × ExecutionAddress) := []
  /-- The gas limit set for each key, latest first. -/
  gasLimits : List (BLSPubkey × UInt64) := []
  /-- The graffiti set for each key, latest first. -/
  graffiti : List (BLSPubkey × String) := []
  /-- The builder configuration set for each key, latest first. -/
  builderConfigs : List (BLSPubkey × BuilderConfigSetting) := []

/-- Whether a key is active: the client holds it. -/
def KeyState.isActive (state : KeyState) (pubkey : BLSPubkey) : Bool :=
  -- EthLib reads an active key of the source as a key that the client holds locally.
  state.localKeys.any (·.pubkey == pubkey)

/-- Whether the client holds a key that cannot be deleted through the API. -/
def KeyState.isReadonly (state : KeyState) (pubkey : BLSPubkey) : Bool :=
  state.localKeys.any fun key => key.pubkey == pubkey && key.readonly

/-- Whether the client signs with a key through a remote signer. -/
def KeyState.isRemote (state : KeyState) (pubkey : BLSPubkey) : Bool :=
  state.remoteKeys.any (·.pubkey == pubkey)

/-- Whether a key is known to the client: held locally, or a remote key. -/
def KeyState.isKnown (state : KeyState) (pubkey : BLSPubkey) : Bool :=
  -- The schemas: a key already known is a duplicate; the import flow says a key currently active.
  --
  -- EthLib's reading: a key of either kind is known, for either import.
  state.isActive pubkey || state.isRemote pubkey

/-- The settings that a validator client fixes at its start, which the source leaves to it. -/
structure ClientConfig where
  /-- The bounds on the key derivation of a keystore, which the source does not set. -/
  kdfLimits : Keystore.KdfLimits
  /-- The fee recipient of a key with none set. -/
  defaultFeeRecipient : ExecutionAddress
  /-- The gas limit of a key with none set. -/
  defaultGasLimit : UInt64
  /-- The graffiti of a key with none set. -/
  defaultGraffiti : String
  /-- The builder configuration that a key without its own follows. -/
  defaultBuilderConfig : ClientBuilderConfig

end EthLib.Consensus.KeymanagerApi
