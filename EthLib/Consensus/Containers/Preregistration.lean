module

public import EthLib.Consensus.Preset
public import EthLib.Consensus.Types
public import EthLib.Cryptography.Vrf
public import EthLib.Cryptography.Xmss.Types
public import EthLib.Serialization.Ssz.Typed.Collections
public import EthLib.Serialization.Ssz.Typed.Container

/-!
# `Consensus.Containers.Preregistration`

From PQ: the preregistration and exit requests of the execution layer, and the stored records.

A deposit carries no signature from PQ, so the holder of a key may first bind its credentials.

A validator also binds its VRF root.

The system contract checks the signature of the binding, so the request carries none.

A record keeps the binding until a deposit uses it, or until it expires.

[EIP-8205][eip-8205] adds the preregistration, and [EIP-8530][eip-8530] its PQ form.

[eip-8205]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md
[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Cryptography.Xmss

/-- From PQ: the request that binds a validator key to withdrawal credentials and a VRF root. -/
structure ValidatorPreregistrationRequest where
  /-- The leanXMSS key of the validator. -/
  pubkey : XMSSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The root of the tree whose leaves commit to the validator's RANDAO secrets. -/
  vrfRoot : Cryptography.Vrf.VRFRoot
  deriving DecidableEq, Repr

instance : SszType ValidatorPreregistrationRequest :=
  .container ["pubkey", "withdrawal_credentials", "vrf_root"]
    (fun r => (r.pubkey, r.withdrawalCredentials, r.vrfRoot))
    (fun (pubkey, withdrawalCredentials, vrfRoot) => ⟨pubkey, withdrawalCredentials, vrfRoot⟩)

/-- From PQ: the record of a validator preregistration, with the epoch at which it expires. -/
structure ValidatorPreregistration where
  /-- The leanXMSS key of the validator. -/
  pubkey : XMSSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The root of the tree whose leaves commit to the validator's RANDAO secrets. -/
  vrfRoot : Cryptography.Vrf.VRFRoot
  /-- The first epoch at which the record no longer holds, fixed when it is stored. -/
  expiryEpoch : Epoch
  deriving DecidableEq, Repr

instance : SszType ValidatorPreregistration :=
  .container ["pubkey", "withdrawal_credentials", "vrf_root", "expiry_epoch"]
    (fun r => (r.pubkey, r.withdrawalCredentials, r.vrfRoot, r.expiryEpoch))
    (fun (pubkey, withdrawalCredentials, vrfRoot, expiryEpoch) =>
      ⟨pubkey, withdrawalCredentials, vrfRoot, expiryEpoch⟩)

/-- From PQ: the request that binds a builder key to withdrawal credentials.

A builder has no VRF root. -/
structure BuilderPreregistrationRequest where
  /-- The leanXMSS key of the builder. -/
  pubkey : XMSSPubkey
  /-- The commitment to the address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  deriving DecidableEq, Repr

instance : SszType BuilderPreregistrationRequest :=
  .container ["pubkey", "withdrawal_credentials"]
    (fun r => (r.pubkey, r.withdrawalCredentials))
    (fun (pubkey, withdrawalCredentials) => ⟨pubkey, withdrawalCredentials⟩)

/-- From PQ: the record of a builder preregistration, with the epoch at which it expires. -/
structure BuilderPreregistration where
  /-- The leanXMSS key of the builder. -/
  pubkey : XMSSPubkey
  /-- The commitment to the address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The first epoch at which the record no longer holds, fixed when it is stored. -/
  expiryEpoch : Epoch
  deriving DecidableEq, Repr

instance : SszType BuilderPreregistration :=
  .container ["pubkey", "withdrawal_credentials", "expiry_epoch"]
    (fun r => (r.pubkey, r.withdrawalCredentials, r.expiryEpoch))
    (fun (pubkey, withdrawalCredentials, expiryEpoch) =>
      ⟨pubkey, withdrawalCredentials, expiryEpoch⟩)

/-- From PQ: the request of the execution layer that a validator exit.

The system contract checks the signature of the exit by the key, so the request carries none.

[EIP-8531] adds the request.

[Its contract][entry point] takes only a signature at one of the reserved leaves.

[EIP-8531]: https://github.com/ethereum/EIPs/blob/caebdb20acad081f068a882f6b834838aa5fe421/EIPS/eip-8531.md#request-types-and-encoding
[entry point]: https://github.com/ethereum/EIPs/blob/caebdb20acad081f068a882f6b834838aa5fe421/EIPS/eip-8531.md#entry-point -/
structure VoluntaryExitRequest where
  /-- The leanXMSS key of the validator. -/
  pubkey : XMSSPubkey
  deriving DecidableEq, Repr

instance : SszType VoluntaryExitRequest :=
  .container ["pubkey"] (fun r => r.pubkey) (fun pubkey => ⟨pubkey⟩)

/-- From PQ: the validator preregistration requests of one execution payload, with a limit. -/
abbrev ValidatorPreregistrationRequests (preset : Preset) :=
  LimitedProgressiveList ValidatorPreregistrationRequest
    preset.MAX_VALIDATOR_PREREGISTRATION_REQUESTS_PER_PAYLOAD.toNat

/-- From PQ: the builder preregistration requests of one execution payload, with a limit. -/
abbrev BuilderPreregistrationRequests (preset : Preset) :=
  LimitedProgressiveList BuilderPreregistrationRequest
    preset.MAX_BUILDER_PREREGISTRATION_REQUESTS_PER_PAYLOAD.toNat

/-- From PQ: the validator preregistrations that the state keeps. -/
abbrev ValidatorPreregistrations := ProgressiveList ValidatorPreregistration

/-- From PQ: the builder preregistrations that the state keeps. -/
abbrev BuilderPreregistrations := ProgressiveList BuilderPreregistration

/-- From PQ: the voluntary exit requests of one execution payload, with a limit. -/
abbrev VoluntaryExitRequests (preset : Preset) :=
  LimitedProgressiveList VoluntaryExitRequest preset.MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD.toNat

end EthLib.Consensus
