module

public import EthLib.Consensus.Containers.Misc
public import EthLib.Serialization.Ssz.Typed.Rooted

/-!
# `Consensus.Containers.Builder`

From Gloas: the registry of builders, their payments and withdrawals, and their requests.

A builder stakes ether to sell execution payloads to proposers, apart from the validators.

A bid offers the proposer a value, paid from the balance of the builder.

[EIP-7732] adds the builders, and [EIP-8282] their deposit and exit requests.

On 2026-11-03 both EIPs were in Last Call.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#new-containers
[EIP-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#consensus-layer-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

/-- A builder in the registry of builders; its layout depends on the fork. -/
structure Builder where
  /-- Before PQ: the BLS public key of the builder.

  From PQ: the 48 bytes that requests name the builder by, 8 zero bytes then its leanXMSS key. -/
  pubkey : BLSPubkey
  /-- The version of the builder. -/
  version : UInt8
  /-- The address that receives the withdrawals of the builder. -/
  executionAddress : ExecutionAddress
  /-- The balance of the builder. -/
  balance : Gwei
  /-- The epoch of the first deposit of the builder. -/
  depositEpoch : Epoch
  /-- The epoch from which the builder can withdraw its balance. -/
  withdrawableEpoch : Epoch
  /-- From PQ: the leanXMSS public key of the builder. -/
  xmssPubkey : XMSSPubkey
  deriving DecidableEq, Repr

namespace Builder

/-- The leanXMSS key that a builder with a key gets: from PQ its last 40 bytes, else zero. -/
def xmssPubkeyAt (fork : Fork) (pubkey : BLSPubkey) : XMSSPubkey :=
  if .pq ≤ fork then ⟨pubkey.bytes.extract 8 48⟩ else Validator.zeroXmssPubkey

/-- Before PQ: the six fields of Gloas, with the BLS key; the leanXMSS key reads back as zero. -/
@[instance_reducible] def sszGloas : SszType Builder :=
  .container ["pubkey", "version", "execution_address", "balance", "deposit_epoch",
      "withdrawable_epoch"]
    (fun b => (b.pubkey, b.version, b.executionAddress, b.balance, b.depositEpoch,
      b.withdrawableEpoch))
    (fun (pubkey, version, executionAddress, balance, depositEpoch, withdrawableEpoch) =>
      { pubkey, version, executionAddress, balance, depositEpoch, withdrawableEpoch,
        xmssPubkey := Validator.zeroXmssPubkey })

/-- From PQ: the same six fields, with the leanXMSS key in the place of the BLS key.

The 48-byte key field reads back as the request form of the leanXMSS key. -/
@[instance_reducible] def sszPq : SszType Builder :=
  .container ["pubkey", "version", "execution_address", "balance", "deposit_epoch",
      "withdrawable_epoch"]
    (fun b => (b.xmssPubkey, b.version, b.executionAddress, b.balance, b.depositEpoch,
      b.withdrawableEpoch))
    (fun (xmssPubkey, version, executionAddress, balance, depositEpoch, withdrawableEpoch) =>
      ⟨requestPubkey xmssPubkey, version, executionAddress, balance, depositEpoch,
        withdrawableEpoch, xmssPubkey⟩)

/-- The layout of a builder in the registry: the PQ one from PQ, the Gloas one before. -/
@[instance_reducible] def sszAt (fork : Fork) : SszType Builder :=
  if .pq ≤ fork then sszPq else sszGloas

/-- The fields that the layout at a fork omits are the ones its decoding gives back.

From PQ the 48-byte key is the request form of the leanXMSS key; before PQ, that key is zero. -/
def KeysAt (fork : Fork) (builder : Builder) : Prop :=
  if .pq ≤ fork then builder.pubkey = requestPubkey builder.xmssPubkey
  else builder.xmssPubkey = Validator.zeroXmssPubkey

instance {fork : Fork} {builder : Builder} : Decidable (KeysAt fork builder) := by
  unfold KeysAt
  infer_instance

end Builder

/-- An amount that a builder owes, waiting in the queue until it is paid. -/
structure BuilderPendingWithdrawal where
  /-- The address that receives the amount. -/
  feeRecipient : ExecutionAddress
  /-- The amount. -/
  amount : Gwei
  /-- The builder that pays it. -/
  builderIndex : BuilderIndex
  deriving DecidableEq, Repr

instance : SszType BuilderPendingWithdrawal :=
  .container ["fee_recipient", "amount", "builder_index"]
    (fun w => (w.feeRecipient, w.amount, w.builderIndex))
    (fun (feeRecipient, amount, builderIndex) => { feeRecipient, amount, builderIndex })

/-- The payment of a bid, with the attesting balance that supports its block so far.

The payment enters the queue of withdrawals once enough balance supports the block. -/
structure BuilderPendingPayment where
  /-- The effective balance of the attesters that support the block. -/
  weight : Gwei
  /-- The withdrawal that pays the bid. -/
  withdrawal : BuilderPendingWithdrawal
  /-- The proposer of the block. -/
  proposerIndex : ValidatorIndex
  deriving DecidableEq, Repr

instance : SszType BuilderPendingPayment :=
  .container ["weight", "withdrawal", "proposer_index"]
    (fun p => (p.weight, p.withdrawal, p.proposerIndex))
    (fun (weight, withdrawal, proposerIndex) => { weight, withdrawal, proposerIndex })

/-- A pending payment has only fixed-size fields, so it mixes in no count. -/
instance : SszType.CountsBounded BuilderPendingPayment := ⟨by decide⟩

/-- The payment of no bid: every field is zero. -/
def BuilderPendingPayment.empty : BuilderPendingPayment :=
  { weight := 0
    withdrawal := { feeRecipient := Vector.replicate 20 0, amount := 0, builderIndex := 0 }
    proposerIndex := 0 }

/-- A deposit to a builder, as the execution layer reports it.

It has the fields of a deposit request of a validator, without the index. -/
structure BuilderDepositRequest where
  /-- The public key of the builder. -/
  pubkey : BLSPubkey
  /-- The withdrawal credentials, which name the address of the builder. -/
  withdrawalCredentials : Bytes32
  /-- The amount deposited. -/
  amount : Gwei
  /-- The signature of the deposit message, by the key of the builder. -/
  signature : BLSSignature
  deriving DecidableEq, Repr

instance : SszType BuilderDepositRequest :=
  .container ["pubkey", "withdrawal_credentials", "amount", "signature"]
    (fun d => (d.pubkey, d.withdrawalCredentials, d.amount, d.signature))
    (fun (pubkey, withdrawalCredentials, amount, signature) =>
      { pubkey, withdrawalCredentials, amount, signature })

/-- A request, sent from the address of a builder, to exit that builder. -/
structure BuilderExitRequest where
  /-- The address that sent the request. -/
  sourceAddress : ExecutionAddress
  /-- The key of the builder. -/
  pubkey : BLSPubkey
  deriving DecidableEq, Repr

instance : SszType BuilderExitRequest :=
  .container ["source_address", "pubkey"] (fun r => (r.sourceAddress, r.pubkey))
    (fun (sourceAddress, pubkey) => { sourceAddress, pubkey })

/-- The registry of builders, of any length, in the layout of the fork. -/
def Builders (_fork : Fork) : Type := ProgressiveList Builder

instance {fork : Fork} : SszType (Builders fork) :=
  @instSszTypeProgressiveList Builder (Builder.sszAt fork)

/-- The queue of builder withdrawals, with no limit on its length. -/
abbrev BuilderPendingWithdrawals := ProgressiveList BuilderPendingWithdrawal

/-- The builder deposit requests of one execution payload, a progressive list with a limit. -/
abbrev BuilderDepositRequests (preset : Preset) :=
  LimitedProgressiveList BuilderDepositRequest preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat

/-- The builder exit requests of one execution payload, a progressive list with a limit. -/
abbrev BuilderExitRequests (preset : Preset) :=
  LimitedProgressiveList BuilderExitRequest preset.MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD.toNat

/-- The payments of the bids of the previous epoch, then of the current epoch, one per slot.

They keep their Merkle tree, since every slot takes the root of the state. -/
abbrev BuilderPendingPayments (preset : Preset) :=
  RootedVector BuilderPendingPayment (2 * preset.SLOTS_PER_EPOCH.toNat)

end EthLib.Consensus
