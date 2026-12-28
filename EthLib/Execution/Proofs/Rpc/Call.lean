module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Rpc.Call
import ToMathlib.Data.ByteArray
import EthLib.Base.Proofs.U256
import EthLib.Base.Proofs.Uint64
import EthLib.Execution.Proofs.State.Frame
public import EthLib.Execution.Proofs.Rpc.Raw

/-!
# Proofs: `eth_call`

A call answers from the message that it prepares, on the state after the block that it names.

A request makes a transaction exactly when it passes the checks of its fields.

That transaction keeps the fields of the request.

The blobs, the commitments, the proofs and the type of a request change no answer of the call.

A request without a fee, from a sender that holds its value, never gets code 809.

That code means insufficient funds.

An empty list of blob hashes, or a blob fee cap without them, fails with code -32000.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc (RpcError)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

/-- A number too large for its field fails with the code of invalid parameters. -/
private theorem callWord_error {what : String} {n : Nat} {e : RpcError}
    (h : callWord what n = .error e) : e.code = -32602 := by
  unfold callWord at h
  split at h <;> cases h
  rfl

/-- A number too large for 64 bits fails with the code of invalid parameters. -/
private theorem callUint64_error {what : String} {n : Nat} {e : RpcError}
    (h : callUint64 what n = .error e) : e.code = -32602 := by
  unfold callUint64 at h
  split at h <;> cases h
  rfl

/-- A failed check of a parameter has the code of invalid parameters. -/
private theorem ensure_param {condition : Prop} [Decidable condition] {reason : String}
    {e : RpcError} (h : ensure condition (callParamError reason) = .error e) :
    e.code = -32602 := by
  rw [eq_of_ensure_eq_error h]
  rfl

/-- A request that makes no transaction fails with the code of invalid parameters. -/
private theorem toTransaction_error {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {e : RpcError}
    (h : tx.toTransaction chainId nonce gas maxFee = .error e) : e.code = -32602 := by
  unfold GenericTransaction.toTransaction at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, reduceCtorEq,
    Except.error.injEq] at h
  all_goals subst h
  all_goals first
    | exact callWord_error (by assumption)
    | exact callUint64_error (by assumption)
    | exact ensure_param (by assumption)
    | rfl

/-- A number that fits its field keeps its value. -/
private theorem callWord_ok {what : String} {n : Nat} {x : U256}
    (h : callWord what n = .ok x) : x.toNat = n := by
  unfold callWord at h
  split at h <;> cases h
  exact (U256.ofNat?_eq_some_iff.mp ‹_›).symm

/-- A number that fits its field is below `2 ^ 256`. -/
private theorem lt_of_callWord_ok {what : String} {n : Nat} {x : U256}
    (h : callWord what n = .ok x) : n < 2 ^ 256 :=
  callWord_ok h ▸ x.isLt

/-- A number that fits 64 bits keeps its value. -/
private theorem callUint64_ok {what : String} {n : Nat} {x : UInt64}
    (h : callUint64 what n = .ok x) : x.toNat = n := by
  unfold callUint64 at h
  split at h <;> cases h
  exact (Uint64.ofNat?_eq_some_iff.mp ‹_›).symm

/-- A number that fits 64 bits is below `2 ^ 64`. -/
private theorem lt_of_callUint64_ok {what : String} {n : Nat} {x : UInt64}
    (h : callUint64 what n = .ok x) : n < 2 ^ 64 :=
  callUint64_ok h ▸ x.toNat_lt

/-- A request makes a transaction exactly when it passes each check below. -/
theorem exists_toTransaction_eq_ok_iff {tx : GenericTransaction} {chainId : UInt64}
    -- Take the nonce, the gas limit and the fee cap that the call gives.
    {nonce gas maxFee : Nat} :
    -- The request converts to some transaction exactly when every check below holds.
    (∃ t, tx.toTransaction chainId nonce gas maxFee = .ok t) ↔
      -- The request has a kind: a type it names is a transaction type.
      ∃ kind, tx.kind = some kind ∧
      -- A fee cap or a priority fee needs type 2 or more.
      (kind = .legacy ∨ kind = .accessList →
        tx.maxFeePerGas = none ∧ tx.maxPriorityFeePerGas = none) ∧
      -- A gas price needs type 1 or less.
      (kind ≠ .legacy → kind ≠ .accessList → tx.gasPrice = none) ∧
      -- An access list needs type 1 or more.
      (kind = .legacy → tx.accessList = none) ∧
      -- Blob hashes or a blob fee cap need type 3.
      (kind ≠ .blob → tx.blobVersionedHashes = none ∧ tx.maxFeePerBlobGas = none) ∧
      -- Authorizations need type 4.
      (kind ≠ .setCode → tx.authorizationList = none) ∧
      -- A chain that the request names is the chain of the node.
      (∀ c, tx.chainId = some c → c = chainId.toNat) ∧
      -- Type 3 and type 4 need a recipient.
      (kind = .blob ∨ kind = .setCode → tx.to.isSome) ∧
      -- The nonce and the gas limit that the call gives are below `2 ^ 256`.
      nonce < 2 ^ 256 ∧ gas < 2 ^ 256 ∧
      -- The value of the request, or 0, is below `2 ^ 256`.
      tx.value.getD 0 < 2 ^ 256 ∧
      -- The priority fee of the request, or 0, is below `2 ^ 256`.
      tx.maxPriorityFeePerGas.getD 0 < 2 ^ 256 ∧
      -- The fee cap that the call gives is below `2 ^ 256`.
      maxFee < 2 ^ 256 ∧
      -- The gas price and the blob fee cap of the request, or 0 for each, are below `2 ^ 256`.
      tx.gasPrice.getD 0 < 2 ^ 256 ∧ tx.maxFeePerBlobGas.getD 0 < 2 ^ 256 ∧
      -- For type 4, the nonce is below `2 ^ 64`.
      (kind = .setCode → nonce < 2 ^ 64) := by
  constructor
  · rintro ⟨t, h⟩
    unfold GenericTransaction.toTransaction at h
    simp only [bind, Except.bind] at h
    repeat' (split at h)
    all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, reduceCtorEq,
      Except.ok.injEq] at h
    all_goals
      have := lt_of_callWord_ok (what := "nonce") (by assumption)
      have := lt_of_callWord_ok (what := "gas") (by assumption)
      have := lt_of_callWord_ok (what := "value") (by assumption)
      have := lt_of_callWord_ok (what := "maxPriorityFeePerGas") (by assumption)
      have := lt_of_callWord_ok (what := "maxFeePerGas") (by assumption)
      have := lt_of_callWord_ok (what := "gasPrice") (by assumption)
      try have := lt_of_callWord_ok (what := "maxFeePerBlobGas") (by assumption)
      -- Type 4 checks the word of the nonce again, against `2 ^ 64`.
      try have := lt_of_callUint64_ok (what := "nonce") (by assumption)
      try have := callWord_ok (what := "nonce") (by assumption)
      simp only [ensure_ok_iff] at *
    -- The kind of the request witnesses each check.
    all_goals
      refine ⟨_, ‹tx.kind = some _›, ?_⟩
      cases ‹TxType› <;> simp_all
  · rintro ⟨kind, hk, h1, h2, h3, h4, h5, h6, h7, hn, hg, hv, hp, hm, hgp, hb, h64⟩
    unfold GenericTransaction.toTransaction
    cases kind <;>
    rcases hc : tx.chainId with _ | c <;>
    rcases hto : tx.to with _ | to <;>
    simp_all [ensure, callWord, callUint64, U256.ofNat?, Uint64.ofNat?, Nat.mod_eq_of_lt hn,
      bind, Except.bind, pure, Except.pure]

/-- The blobs, commitments and proofs of a request leave the result of the conversion unchanged.

So the conversion rejects none of them, whatever the kind of the request. -/
theorem toTransaction_sidecar (tx : GenericTransaction) (chainId : UInt64) (nonce gas maxFee : Nat)
    (blobs commitments proofs : Option (List ByteArray)) :
    { tx with blobs, commitments, proofs }.toTransaction chainId nonce gas maxFee =
      tx.toTransaction chainId nonce gas maxFee :=
  rfl

/-- The blobs, commitments and proofs of a request leave the answer of the call unchanged. -/
theorem ethCall_sidecar (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (choices : CallChoices) (blobs commitments proofs : Option (List ByteArray)) :
    v.ethCall { tx with blobs, commitments, proofs } p choices = v.ethCall tx p choices :=
  rfl

/-- The fields of the transaction of a request, all at once, for the lemmas below. -/
private theorem toTransaction_fields {tx : GenericTransaction} {chainId : UInt64}
    -- Take the nonce, the gas limit and the fee cap that the call gives, and a transaction.
    {nonce gas maxFee : Nat} {t : Transaction}
    -- The request converts to the transaction `t`.
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    -- The transaction has the kind of the request.
    tx.kind = some t.type ∧
      -- It has the nonce and the gas limit that the call gives.
      t.nonce.toNat = nonce ∧ t.gas.toNat = gas ∧
      -- It has the value of the request, or 0.
      t.value.toNat = tx.value.getD 0 ∧
      -- It has the recipient of the request.
      t.to = tx.to ∧
      -- It has the input of the request, or no data.
      t.data = tx.input.getD .empty ∧
      -- It has the access list of the request, or an empty one.
      t.accesses = tx.accessList.getD [] ∧
      -- It has the authorizations of the request, or none.
      t.authorizations = tx.authorizationList.getD [] ∧
      -- It has the blob hashes of the request, or none.
      t.blobHashes = tx.blobVersionedHashes.getD [] ∧
      -- Its fee cap is the gas price or 0 for types 0 and 1, and the given fee cap otherwise.
      t.maxFeePerGas =
        (if t.type = .legacy ∨ t.type = .accessList then tx.gasPrice.getD 0 else maxFee) ∧
      -- Its blob fee cap is that of the request, or 0.
      t.maxFeePerBlobGas = tx.maxFeePerBlobGas.getD 0 ∧
      -- For types 0 and 1 it pays the gas price, else the capped priority fee plus the base fee.
      (∀ baseFee, effectiveGasPrice baseFee t =
        if t.type = .legacy ∨ t.type = .accessList then tx.gasPrice.getD 0 else
          min (tx.maxPriorityFeePerGas.getD 0) (maxFee - baseFee) + baseFee) ∧
      -- From type 1, it names the chain of the node at every fork.
      (t.type ≠ .legacy → ∀ fork, t.chainId fork = .ok (some (.ofNat 256 chainId.toNat))) ∧
      -- It already has the signature of 0 that a simulation uses.
      t.unsigned = t := by
  unfold GenericTransaction.toTransaction at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, reduceCtorEq,
    Except.ok.injEq] at h
  all_goals subst h
  all_goals
    have := callWord_ok (what := "nonce") (by assumption)
    have := callWord_ok (what := "gas") (by assumption)
    have := callWord_ok (what := "value") (by assumption)
    have := callWord_ok (what := "maxPriorityFeePerGas") (by assumption)
    have := callWord_ok (what := "maxFeePerGas") (by assumption)
    have := callWord_ok (what := "gasPrice") (by assumption)
    try have := callWord_ok (what := "maxFeePerBlobGas") (by assumption)
    try have := callUint64_ok (what := "nonce") (by assumption)
    have := lt_of_callWord_ok (what := "nonce") (by assumption)
    simp only [ensure_ok_iff] at *
  all_goals simp_all [Transaction.type, Transaction.nonce, Transaction.gas,
    Transaction.value, Transaction.to, Transaction.data, Transaction.accesses,
    Transaction.authorizations,
    Transaction.blobHashes, Transaction.maxFeePerGas, Transaction.maxFeePerBlobGas,
    effectiveGasPrice, effectiveGasPrice.feeMarket, Transaction.chainId, Transaction.unsigned]
  -- Only type 4 is left, which no branch names.
  all_goals cases ‹TxType› <;> simp_all

/-- The transaction of a request has the kind of the request. -/
theorem type_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    tx.kind = some t.type :=
  (toTransaction_fields h).1

/-- The kind that the fields of a request imply is active exactly when each field it supplies is.

The fields are those that can set the kind.

A field counts even when it is zero or an empty list. -/
theorem inferredKind_since_le_iff {tx : GenericTransaction} {fork : Fork} :
    tx.inferredKind.since ≤ fork ↔
      (tx.accessList.isSome → Fork.berlin ≤ fork) ∧
      ((tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome) → Fork.london ≤ fork) ∧
      ((tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome) → Fork.dencun ≤ fork) ∧
      (tx.authorizationList.isSome → Fork.pectra ≤ fork) := by
  -- Each fork bound implies the bounds of the earlier forks.
  have earlier {a b : Fork} (hab : a ≤ b) : b ≤ fork → a ≤ fork := Nat.le_trans hab
  have hBerlin := earlier (by decide : Fork.berlin ≤ .london)
  have hLondon := earlier (by decide : Fork.london ≤ .dencun)
  have hDencun := earlier (by decide : Fork.dencun ≤ .pectra)
  -- The field of the latest fork sets the kind, one branch per kind.
  unfold GenericTransaction.inferredKind
  repeat' split
  -- The bounds above close each branch.
  all_goals simp_all [TxType.since, Fork.frontier_le] <;> grind only

/-- The transaction of a request is active at a fork exactly when each field it supplies is. -/
theorem type_since_le_iff_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    -- Take the nonce, the gas limit and the fee cap that the call gives, a transaction and a fork.
    {nonce gas maxFee : Nat} {t : Transaction} {fork : Fork}
    -- The request without its type, as the call reads it, converts to the transaction `t`.
    (h : { tx with type := none }.toTransaction chainId nonce gas maxFee = .ok t) :
    -- The kind of `t` exists at the fork exactly when each field that can set the kind allows it.
    t.type.since ≤ fork ↔
      -- An access list, even an empty one, needs Berlin or later.
      (tx.accessList.isSome → Fork.berlin ≤ fork) ∧
      -- A fee cap or a priority fee, even of zero, needs London or later.
      ((tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome) → Fork.london ≤ fork) ∧
      -- Blob hashes or a blob fee cap, even empty or zero, need Dencun or later.
      ((tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome) → Fork.dencun ≤ fork) ∧
      -- Authorizations, even an empty list, need Pectra or later.
      (tx.authorizationList.isSome → Fork.pectra ≤ fork) := by
  -- The request without its type has the kind its fields imply.
  have hk := type_of_toTransaction_eq_ok h
  simp only [GenericTransaction.kind, Option.some.injEq] at hk
  exact hk ▸ inferredKind_since_le_iff

/-- The transaction of a request has the nonce that the call gives. -/
theorem nonce_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.nonce.toNat = nonce :=
  (toTransaction_fields h).2.1

/-- The transaction of a request has the gas limit that the call gives. -/
theorem gas_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.gas.toNat = gas :=
  (toTransaction_fields h).2.2.1

/-- The transaction of a request has the value of the request, or 0. -/
theorem value_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.value.toNat = tx.value.getD 0 :=
  (toTransaction_fields h).2.2.2.1

/-- The transaction of a request has the recipient of the request. -/
theorem to_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.to = tx.to :=
  (toTransaction_fields h).2.2.2.2.1

/-- The transaction of a request has the input of the request, or no data. -/
theorem data_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.data = tx.input.getD .empty :=
  (toTransaction_fields h).2.2.2.2.2.1

/-- The transaction of a request has the access list of the request, or none. -/
theorem accesses_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.accesses = tx.accessList.getD [] :=
  (toTransaction_fields h).2.2.2.2.2.2.1

/-- The transaction of a request has the authorizations of the request, or none. -/
theorem authorizations_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.authorizations = tx.authorizationList.getD [] :=
  (toTransaction_fields h).2.2.2.2.2.2.2.1

/-- The transaction of a request has the blob hashes of the request, or none. -/
theorem blobHashes_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.blobHashes = tx.blobVersionedHashes.getD [] :=
  (toTransaction_fields h).2.2.2.2.2.2.2.2.1

/-- The fee cap of the transaction is the gas price of the request, or 0, up to type 1.

From type 2 it is the cap that the call gives, not the one that the request names. -/
theorem maxFeePerGas_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.maxFeePerGas =
      if t.type = .legacy ∨ t.type = .accessList then tx.gasPrice.getD 0 else maxFee :=
  (toTransaction_fields h).2.2.2.2.2.2.2.2.2.1

/-- The blob fee cap of the transaction is that of the request, or 0. -/
theorem maxFeePerBlobGas_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.maxFeePerBlobGas = tx.maxFeePerBlobGas.getD 0 :=
  (toTransaction_fields h).2.2.2.2.2.2.2.2.2.2.1

/-- The price per gas of the transaction is the gas price of the request up to type 1.

From type 2 it is the base fee plus the priority fee of the request.

That priority fee is cut to the fee cap minus the base fee, or to 0 below the base fee. -/
theorem effectiveGasPrice_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    ∀ baseFee, effectiveGasPrice baseFee t =
      if t.type = .legacy ∨ t.type = .accessList then tx.gasPrice.getD 0 else
        min (tx.maxPriorityFeePerGas.getD 0) (maxFee - baseFee) + baseFee :=
  (toTransaction_fields h).2.2.2.2.2.2.2.2.2.2.2.1

/-- From type 1, the transaction of a request names the chain of the node at every fork. -/
theorem chainId_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.type ≠ .legacy → ∀ fork, t.chainId fork = .ok (some (.ofNat 256 chainId.toNat)) :=
  (toTransaction_fields h).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The transaction of a request has a signature of 0. -/
theorem unsigned_of_toTransaction_eq_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.unsigned = t :=
  (toTransaction_fields h).2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Successful preparation needs each supplied field that can set the kind.

Each one must be active at the fork of the call.

The [rules of `eth_call`][rules] count zero values and empty lists.

[rules]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/execute.yaml#L11-L16
-/
theorem fields_active_of_prepareCallIn_eq_ok {tx : GenericTransaction} {ce : CallEnvironment}
    {state : State.State} {c : CallChoices} {precompiles : Address → Option Address}
    {s : CallSetup} (h : prepareCallIn tx ce state c precompiles = .ok s) :
    (tx.accessList.isSome → Fork.berlin ≤ ce.fork) ∧
      ((tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome) → Fork.london ≤ ce.fork) ∧
      ((tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome) → Fork.dencun ≤ ce.fork) ∧
      (tx.authorizationList.isSome → Fork.pectra ≤ ce.fork) := by
  -- Preparation converts the request after the checks of the blob hashes.
  simp only [prepareCallIn, bind_unit_ok_iff] at h
  obtain ⟨-, -, h⟩ := h
  obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
  apply (type_since_le_iff_of_toTransaction_eq_ok ht).mp
  -- With or without the priority fee check, the kind must be active.
  split at h <;> simp only [bind_unit_ok_iff, ensure_ok_iff] at h
  · exact h.2.1
  · exact h.1

/-- The transaction of a request keeps its value, its recipient and its data. -/
private theorem toTransaction_ok {tx : GenericTransaction} {chainId : UInt64}
    {nonce gas maxFee : Nat} {t : Transaction}
    (h : tx.toTransaction chainId nonce gas maxFee = .ok t) :
    t.value.toNat = tx.value.getD 0 ∧ t.to = tx.to ∧ t.data = tx.input.getD .empty :=
  ⟨value_of_toTransaction_eq_ok h, to_of_toTransaction_eq_ok h, data_of_toTransaction_eq_ok h⟩

/-- What an error of the setup is not.

It never has the revert code.

With no fee, it has the code of the balance failure only on a block that `p` names.

The sender then holds less than the value, after that block. -/
private def SetupError (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (c : CallChoices) (e : RpcError) : Prop :=
  e.code ≠ 3 ∧ (tx.namesFee = false → e.code = insufficientFunds.code →
    ∃ r, v.resolve p = .ok (some r) ∧
      (r.account (tx.sender.getD c.sender)).balance.toNat < tx.value.getD 0)

/-- An error whose code is neither 3 nor 809 is an error of the setup. -/
private theorem setupError_of_code {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {e : RpcError} {k : Int} (h : e.code = k) (h3 : k ≠ 3) (h809 : k ≠ 809) :
    SetupError v tx p c e :=
  ⟨h ▸ h3, fun _ he => (h809 (h.symm.trans he)).elim⟩

/-- The revert error determines the output of the revert. -/
private theorem revertError_inj {a b : ByteArray} (h : revertError a = revertError b) :
    a = b := by
  have hd := congrArg (fun e : RpcError => e.data) h
  simp only [revertError, Serialization.JsonRpc.dataJson, Option.some.injEq] at hd
  have hl : a.toList = b.toList := by
    have h2 := congrArg (Serialization.JsonRpc.bytes "") hd
    rw [Serialization.JsonRpc.bytes_hexString, Serialization.JsonRpc.bytes_hexString,
      Except.ok.injEq] at h2
    exact List.toByteArray_inj.mp h2
  rw [ByteArray.toList_eq_toList_data, ByteArray.toList_eq_toList_data] at hl
  cases a; cases b
  simp only [Array.toList_inj] at hl
  rw [hl]

/-- No halt answers code 3 or code 809. -/
private theorem haltError_code (e : EvmError) :
    (haltError e).code ≠ 3 ∧ (haltError e).code ≠ 809 := by
  unfold haltError
  split <;> decide

/-- Taking the nonce, and the fee when one is named, fails only when a fee is named. -/
private theorem bought_error {b : Bool} {fork fork' : Fork} {env : BlockEnvironment fork'}
    {st : TransactionState} {a : Address} {t : Transaction} {g : State.StateError → RpcError}
    {e : RpcError}
    (h : (if b = true then buyGas env st a t else st.incrementNonce fork a).mapError g =
      .error e) :
    b = true ∧ ∃ s, g s = e := by
  obtain ⟨s, hs, rfl⟩ := mapError_eq_error h
  split at hs
  · exact ⟨‹_›, s, rfl⟩
  · obtain ⟨st', hok⟩ := State.TransactionState.incrementNonce_isOk fork st a
    rw [hok] at hs
    cases hs

/-- Taking the nonce, and the fee when one is named, keeps the block state of the transaction.

With no fee, it keeps the balance of the sender. -/
private theorem bought_ok {b : Bool} {fork fork' : Fork} {env : BlockEnvironment fork'}
    {st st' : TransactionState} {a : Address} {t : Transaction}
    {g : State.StateError → RpcError}
    (h : (if b = true then buyGas env st a t else st.incrementNonce fork a).mapError g =
      .ok st') :
    st'.blockState = st.blockState ∧
      (b = false → (st'.getAccount a).balance = (st.getAccount a).balance) := by
  have h := mapError_ok_iff.mp h
  split at h
  · exact ⟨blockState_buyGas h, by simp_all⟩
  · refine ⟨State.TransactionState.blockState_incrementNonce h, fun _ => ?_⟩
    rw [(State.TransactionState.getAccount_incrementNonce h).1]

/-- A transaction with no write yet reads the accounts of the state after the block. -/
private theorem getAccount_ofBlock {r : BlockRecord} {a : Address} :
    (TransactionState.ofBlock { preState := r.postState
                                accountWrites := ∅
                                storageWrites := ∅
                                codeWrites := ∅
                                storageClears := ∅ }).getAccount a = r.account a := by
  simp [TransactionState.getAccount, TransactionState.getAccountOptional,
    TransactionState.ofBlock, BlockRecord.account]

/-- The first message of a transaction comes from the sender at depth 0, to the recipient.

It carries the value of the transaction, and the data of a call to a recipient. -/
private theorem transactionStart_ok {fork : Fork} {env : BlockEnvironment fork}
    {sender target : Address} {price intrinsic : Nat} {t : Transaction}
    {precompiles : Address → Option Address} {ms : Message fork × Substate}
    (h : transactionStart env sender target price intrinsic t precompiles = .ok ms) :
    ms.1.caller = sender ∧ ms.1.target = t.to ∧ ms.1.depth = 0 ∧ ms.1.value = t.value ∧
      (t.to.isSome → ms.1.calldata = t.data) := by
  unfold transactionStart at h
  simp only [transactionMessage_eq] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, fun call => by simp [call]⟩

/-- A transaction runs the message that `transactionStart` builds, once it has bought its gas. -/
theorem runTransaction_eq_transactionStart {fork : Fork} (Meter : Type) [GasMeter Meter]
    -- The gas meter obeys the laws of a gas meter.
    [LawfulGasMeter Meter]
    -- Take the block environment and the state of the block so far.
    (env : BlockEnvironment fork) (block : BlockState)
    -- Take what the transaction brings to its run, and the transaction.
    (included : Included) (tx : Transaction) :
    -- The run is these steps, which build the message by the same steps as a call.
    runTransaction Meter env block included tx = (do
      let state := TransactionState.ofBlock block
      let sender := included.sender
      let target ← messageTarget sender (state.getAccount sender).nonce.toNat tx
      let state ← (buyGas env state sender tx).mapError .state
      let (message, substate) ←
        transactionStart env sender target included.gasPrice included.intrinsicGas tx
      let output ← processMessageCall (Meter := Meter) env.chainId.toNat message state substate
        tx.authorizations (paidWrites sender target tx)
      let gasLeft := output.gasLeft + output.reservoir
      let blockGas := transactionBlockGas fork sender tx gasLeft output.refund output.stateGasUsed
      let gasBeforeRefund := gasUsed fork sender tx gasLeft 0
      let (state, gasUsed) ←
        (settleGas env output.state sender tx gasLeft output.refund).mapError .state
      let state ← (deleteAccounts fork state output).mapError .state
      return ⟨state, gasUsed, blockGas, output.logs, output.simulatedLogs, output.error,
        output.output, gasBeforeRefund,
        refundOf fork (tx.gas.toNat - gasLeft) output.refund⟩) := by
  rw [runTransaction_unfold]
  unfold transactionStart
  simp only [bind_assoc, pure_bind]

/-- A call ready to run has a sender whose nonce, in the state it reads, is below `2^64 - 1`. -/
theorem prepareCallIn_nonce_lt {tx : GenericTransaction} {ce : CallEnvironment}
    -- Take the state, the choices, the moves of precompiles and the prepared call.
    {state : State.State} {c : CallChoices} {precompiles : Address → Option Address}
    {s : CallSetup}
    -- The call prepares to `s` on `state`.
    (h : prepareCallIn tx ce state c precompiles = .ok s) :
    -- The sender of the request, or the chosen one, has a nonce below `2^64 - 1` in `state`.
    ((state.getAccountOptional (tx.sender.getD c.sender)).getD State.EMPTY_ACCOUNT).nonce <
      State.MAX_NONCE := by
  unfold prepareCallIn at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  all_goals
    have hnonce := ensure_ok_iff.mp (by assumption : ensure
      (((TransactionState.ofBlock _).getAccount _).nonce < State.MAX_NONCE) _ = .ok _)
    simpa [TransactionState.getAccount, TransactionState.getAccountOptional,
      TransactionState.ofBlock] using hnonce

namespace ChainView

/-- A block parameter fails only for a block that is not canonical, code -32000. -/
private theorem resolve_error {v : ChainView} {p : BlockParam} {e : RpcError}
    (h : v.resolve p = .error e) : e.code = -32000 := by
  unfold resolve at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h
      rfl

/-- A setup that fails never answers the revert code.

With no fee, it fails for the balance only when the sender holds less than the value. -/
private theorem prepareCall_error {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {e : RpcError} (h : v.prepareCall tx p c = .error e) :
    SetupError v tx p c e := by
  unfold prepareCall ofBlock prepareCallIn at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, reduceCtorEq,
    Except.error.injEq] at h
  all_goals subst h
  all_goals first
    | exact setupError_of_code (resolve_error (by assumption)) (by decide) (by decide)
    | exact setupError_of_code (k := -32001) rfl (by decide) (by decide)
    | exact setupError_of_code (toTransaction_error (by assumption)) (by decide) (by decide)
    | obtain ⟨_, -, rfl⟩ := mapError_eq_error (by assumption)
      exact setupError_of_code rfl (by decide) (by decide)
    | exact setupError_of_code (congrArg RpcError.code (eq_of_ensure_eq_error (by assumption)))
        (by decide) (by decide)
    | -- Only a named fee can fail for the balance while it is paid.
      obtain ⟨hb, s, rfl⟩ := bought_error (by assumption)
      refine ⟨?_, fun hf => absurd (hb.symm.trans hf) (by decide)⟩
      cases s <;>
        simp [callInternalError, internalError, insufficientFunds, ErrorCode.toRpcError]
    | -- A value check fails only when the sender holds less than the value.
      obtain ⟨hn, rfl⟩ := ensure_eq_error_iff.mp
        (by assumption : ensure _ insufficientFunds.toRpcError = .error _)
      refine ⟨by decide, fun hf _ => ⟨_, by assumption, ?_⟩⟩
      obtain ⟨hval, -, -⟩ := toTransaction_ok (by assumption)
      first
        | rw [(bought_ok (by assumption)).2 hf] at hn
        | skip
      rw [getAccount_ofBlock, hval] at hn
      dsimp only at hn
      omega

/-- What a call ready to run holds. -/
private theorem prepareCall_ok {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    -- Take the choices of the call and the prepared call.
    {c : CallChoices} {s : CallSetup}
    -- The call prepares to `s` for the request at the block parameter.
    (h : v.prepareCall tx p c = .ok s) :
    -- The parameter resolves to a block `r`.
    ∃ r, v.resolve p = .ok (some r) ∧
      -- The prepared state sits on the state after `r`, with no writes.
      s.state.blockState = { preState := r.postState
                             accountWrites := ∅
                             storageWrites := ∅
                             codeWrites := ∅
                             storageClears := ∅ } ∧
      -- The sender is that of the request, or the chosen one.
      s.sender = tx.sender.getD c.sender ∧
      -- The message comes from the sender.
      s.message.caller = s.sender ∧
      -- The message goes to the recipient of the request.
      s.message.target = tx.to ∧
      -- The message is at depth 0.
      s.message.depth = 0 ∧
      -- The message carries the value of the request, or 0.
      s.message.value.toNat = tx.value.getD 0 ∧
      -- With a recipient, the message data is the input of the request, or no data.
      (tx.to.isSome → s.message.calldata = tx.input.getD .empty) ∧
      -- The balance of the sender after `r` covers the value.
      tx.value.getD 0 ≤ (r.account (tx.sender.getD c.sender)).balance.toNat := by
  obtain ⟨r, hr, h⟩ := ofBlock_eq_ok.mp h
  refine ⟨r, hr, ?_⟩
  unfold prepareCallIn at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  all_goals subst h
  all_goals
    obtain ⟨hval, hto, hdata⟩ := toTransaction_ok (by assumption)
    obtain ⟨hcaller, htarget, hdepth, hvalue, hmdata⟩ :=
      transactionStart_ok (mapError_ok_iff.mp (by assumption))
    have hbal := ensure_ok_iff.mp (by assumption : ensure
      (_ ≤ ((TransactionState.ofBlock _).getAccount _).balance.toNat)
      insufficientFunds.toRpcError = .ok _)
    refine ⟨?_, rfl, hcaller, htarget.trans hto, hdepth, hvalue ▸ hval,
      fun h => (hmdata (hto ▸ h)).trans hdata, ?_⟩
    · rw [(bought_ok (by assumption)).1]
      rfl
    · rw [getAccount_ofBlock] at hbal
      dsimp only at hval
      omega

/-- The call ignores the type of the request: with any type, it prepares the call of no type. -/
theorem prepareCall_type (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (c : CallChoices) (type : Option UInt8) :
    v.prepareCall { tx with type } p c = v.prepareCall tx p c := rfl

/-- `eth_call` ignores the type of the request: any type gives the answer of no type. -/
theorem ethCall_type (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (c : CallChoices) (type : Option UInt8) :
    v.ethCall { tx with type } p c = v.ethCall tx p c := rfl

/-- A request with an empty list of blob hashes is rejected with code -32000.

This holds on a block that the view holds. -/
theorem prepareCall_emptyBlobHashes {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {r : BlockRecord} (hr : v.resolve p = .ok (some r))
    (h : tx.blobVersionedHashes = some []) :
    v.prepareCall tx p c = .error (callRuleError "blobVersionedHashes: empty") := by
  simp [prepareCall, prepareCallIn, ofBlock, hr, h, ensure, bind, Except.bind]

/-- A request with a blob fee cap and no blob hashes is rejected with code -32000.

This holds on a block that the view holds. -/
theorem prepareCall_blobFeeWithoutHashes {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {c : CallChoices} {r : BlockRecord} (hr : v.resolve p = .ok (some r))
    (hfee : tx.maxFeePerBlobGas.isSome)
    (h : tx.blobVersionedHashes = none) :
    v.prepareCall tx p c = .error (callRuleError "maxFeePerBlobGas: no blobVersionedHashes") := by
  simp [prepareCall, prepareCallIn, ofBlock, hr, hfee, h, ensure, bind, Except.bind]

/-- A prepared call uses the gas of the request, or that of the node or the block. -/
private theorem prepareCallIn_gas {tx : GenericTransaction} {ce : CallEnvironment}
    {state : EthLib.Execution.State.State} {c : CallChoices} {s : CallSetup}
    (h : prepareCallIn tx ce state c = .ok s) :
    s.transaction.gas.toNat = tx.gas.getD (c.gasLimit.getD
      (if tx.namesFee then ce.blockEnv
        else { ce.blockEnv with baseFeePerGas := fun _ => 0 }).gasLimit) := by
  unfold prepareCallIn at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  all_goals subst h
  all_goals exact gas_of_toTransaction_eq_ok (by assumption)

/-- A prepared call uses its explicit gas limit. -/
theorem prepareCall_gas_of_some {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {s : CallSetup} {g : Nat} (h : v.prepareCall tx p c = .ok s)
    (hg : tx.gas = some g) : s.transaction.gas.toNat = g := by
  obtain ⟨_, _, hb⟩ := ofBlock_eq_ok.mp h
  simpa [hg] using prepareCallIn_gas hb

/-- The request with the gas limit of its prepared call prepares the same call. -/
theorem prepareCall_gas_self {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {s : CallSetup} (h : v.prepareCall tx p c = .ok s) :
    v.prepareCall { tx with gas := some s.transaction.gas.toNat } p c = .ok s := by
  obtain ⟨r, hr, hb⟩ := ofBlock_eq_ok.mp h
  refine ofBlock_eq_ok.mpr ⟨r, hr, ?_⟩
  rw [prepareCallIn_gas hb]
  exact hb

/-- The request with the gas limit of its prepared call runs the same call. -/
theorem runCall_gas_self {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {s : CallSetup} (h : v.prepareCall tx p c = .ok s) :
    v.runCall { tx with gas := some s.transaction.gas.toNat } p c = v.runCall tx p c := by
  unfold runCall
  rw [prepareCall_gas_self h, h]

/-- A call prepares, runs its message, and answers from the output of that message. -/
private theorem ethCall_eq {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} :
    v.ethCall tx p c = (do
      let s ← v.prepareCall tx p c
      let o ← s.run.mapError abortError
      callAnswer o) := by
  unfold ethCall runCall
  rcases v.prepareCall tx p c with e | s <;> simp only [bind, Except.bind]
  rcases s.run with e | o <;> rfl

/-- Only preparation can give the code for invalid parameters. -/
private theorem invalidParams_iff_prepareCall {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {c : CallChoices} :
    (∃ e, v.ethCall tx p c = .error e ∧ e.code = -32602) ↔
      ∃ e, v.prepareCall tx p c = .error e ∧ e.code = -32602 := by
  rw [ethCall_eq]
  cases v.prepareCall tx p c with
  | error => simp [bind, Except.bind]
  | ok s =>
    -- Neither an abort nor an error of the message gives this code.
    simp only [bind, Except.bind, reduceCtorEq, false_and, exists_false, iff_false]
    cases s.run with
    | error e => cases e <;> simp [Except.mapError, abortError, unknownHashError,
        callInternalError, internalError, prunedHistoryUnavailable, ErrorCode.toRpcError]
    | ok o =>
      simp only [Except.mapError, callAnswer]
      split
      · simp
      · simp [revertError, executionReverted]
      · simp only [Except.error.injEq, exists_eq_left']
        unfold haltError
        split <;> decide

/-- Once both blob checks pass, only conversion can give the code for invalid parameters. -/
private theorem invalidParams_iff_conversion
    -- Take the request, environment, state and choices of the node.
    (tx : GenericTransaction) (ce : CallEnvironment) (r : BlockRecord) (c : CallChoices)
    -- The request gives no empty list of hashes.
    (hashes : tx.blobVersionedHashes ≠ some [])
    -- A blob fee cap comes with hashes.
    (fee : tx.maxFeePerBlobGas.isSome → tx.blobVersionedHashes.isSome) :
    -- Preparation answers with invalid parameters exactly when conversion fails.
    (∃ e, prepareCallIn tx ce r.postState c = .error e ∧ e.code = -32602) ↔
      ¬ ∃ t, { tx with type := none }.toTransaction ce.blockEnv.chainId
        -- Use the nonce of the sender and the gas limit of the call.
        (r.account (tx.sender.getD c.sender)).nonce.toNat
        (tx.gas.getD (c.gasLimit.getD ce.blockEnv.gasLimit))
        -- No fee gives a cap of zero.
        (if tx.namesFee then tx.maxFeePerGas.getD
          (baseFeeOf ce.blockEnv + tx.maxPriorityFeePerGas.getD 0) else 0) = .ok t := by
  have paired : ¬ (tx.maxFeePerBlobGas.isSome ∧ tx.blobVersionedHashes.isNone) :=
    fun h => Option.isSome_iff_ne_none.mp (fee h.1) (Option.isNone_iff_eq_none.mp h.2)
  -- Dropping the type keeps whether the request names a fee.
  have named : { tx with type := none }.namesFee = tx.namesFee := rfl
  have check {P : Prop} [Decidable P] (h : P) (e : RpcError) : ensure P e = .ok () :=
    ensure_ok_iff.mpr h
  cases hfee : tx.namesFee <;>
    simp only [prepareCallIn, check hashes, check paired, ok_bind, getAccount_ofBlock,
      named, hfee, Bool.false_eq_true, ↓reduceIte]
  all_goals
    generalize ht : GenericTransaction.toTransaction _ _ _ _ _ = converted
    cases converted with
    | error e => simp [bind, Except.bind, toTransaction_error ht]
    | ok t =>
      -- Every later check has its own code, including the two balance checks.
      simp only [Except.ok.injEq, exists_eq', not_true_eq_false, iff_false]
      rintro ⟨e, failed, code⟩
      simp only [bind, Except.bind] at failed
      repeat' (split at failed)
      all_goals simp only [pure, Except.pure, reduceCtorEq, Except.error.injEq] at failed
      all_goals subst e
      all_goals first
        | obtain rfl := eq_of_ensure_eq_error (by assumption)
          exact absurd code (by decide)
        | obtain ⟨s, -, rfl⟩ := mapError_eq_error (by assumption)
          first
            | exact absurd code (by decide)
            | cases s <;> simp [callInternalError, internalError, insufficientFunds,
                ErrorCode.toRpcError] at code

/-- Exactly when EthLib answers a decoded `eth_call` request with code `-32602`. -/
theorem ethCall_invalidParams_iff
    -- Take the view, request, block parameter and choices of the node.
    {v : ChainView} {tx : GenericTransaction} {p : BlockParam} {c : CallChoices} :
    -- The call answers with the code for invalid parameters exactly in the cases below.
    (∃ e, v.ethCall tx p c = .error e ∧ e.code = -32602) ↔
      -- The parameter resolves to a block of the view.
      ∃ r, v.resolve p = .ok (some r) ∧
        -- The list of hashes, if given, is not empty.
        tx.blobVersionedHashes ≠ some [] ∧
        -- A blob fee cap comes with hashes.
        (tx.maxFeePerBlobGas.isSome → tx.blobVersionedHashes.isSome) ∧
        -- At least one of these errors occurs, with the block environment the node chose.
        (let env := (c.environment v r).blockEnv
         -- A gas price conflicts with a fee cap, a priority fee, blobs or authorizations.
         (tx.gasPrice.isSome ∧ (tx.maxFeePerGas.isSome ∨ tx.maxPriorityFeePerGas.isSome ∨
           tx.blobVersionedHashes.isSome ∨ tx.authorizationList.isSome)) ∨
         -- Authorizations conflict with blobs.
         (tx.authorizationList.isSome ∧ tx.blobVersionedHashes.isSome) ∨
         -- A request with blobs or authorizations lacks a recipient.
         ((tx.blobVersionedHashes.isSome ∨ tx.authorizationList.isSome) ∧ tx.to = none) ∨
         -- The request names another chain.
         (∃ id, tx.chainId = some id ∧ id ≠ env.chainId.toNat) ∨
         -- The gas limit of the call does not fit in a word.
         2 ^ 256 ≤ tx.gas.getD (c.gasLimit.getD env.gasLimit) ∨
         -- The value does not fit.
         2 ^ 256 ≤ tx.value.getD 0 ∨
         -- The gas price does not fit.
         2 ^ 256 ≤ tx.gasPrice.getD 0 ∨
         -- The priority fee does not fit.
         2 ^ 256 ≤ tx.maxPriorityFeePerGas.getD 0 ∨
         -- The blob fee cap does not fit.
         2 ^ 256 ≤ tx.maxFeePerBlobGas.getD 0 ∨
         -- A fee is named, and the fee cap, by default base fee plus priority fee, does not fit.
         (tx.namesFee = true ∧
           2 ^ 256 ≤ tx.maxFeePerGas.getD (baseFeeOf env + tx.maxPriorityFeePerGas.getD 0))) := by
  rw [invalidParams_iff_prepareCall]
  -- Resolution and the two blob checks take precedence over conversion.
  cases hr : v.resolve p with
  | error e => simp [prepareCall, ofBlock, hr, bind, Except.bind, resolve_error hr]
  | ok record =>
    cases record with
    | none => simp [prepareCall, ofBlock, hr, bind, Except.bind, throw_eq_error,
        unknownResourceError, resourceNotFound, ErrorCode.toRpcError]
    | some r =>
      simp only [Except.ok.injEq, Option.some.injEq, exists_eq_left']
      by_cases hashes : tx.blobVersionedHashes = some []
      · simp [prepareCall_emptyBlobHashes hr hashes, hashes, callRuleError, invalidInput,
          ErrorCode.toRpcError]
      by_cases fee : tx.maxFeePerBlobGas.isSome → tx.blobVersionedHashes.isSome
      case neg =>
        obtain ⟨cap, absent⟩ := not_imp.mp fee
        have missing := Option.not_isSome_iff_eq_none.mp absent
        simp [prepareCall_blobFeeWithoutHashes hr cap missing, cap, missing, callRuleError,
          invalidInput, ErrorCode.toRpcError]
      simp only [hashes, ne_eq, not_false_eq_true, true_and, prepareCall, ofBlock, hr,
        ok_bind]
      rw [invalidParams_iff_conversion tx _ r c hashes fee, exists_toTransaction_eq_ok_iff]
      -- The nonce comes from the account, so it fits even for an authorization request.
      have small := (r.account (tx.sender.getD c.sender)).nonce.toNat_lt
      have fits : (r.account (tx.sender.getD c.sender)).nonce.toNat < 2 ^ 256 := by omega
      -- With the type dropped, the highest fork required by a field decides the kind.
      simp only [GenericTransaction.kind, Option.some.injEq, exists_eq_left', fits, small,
        true_and, implies_true, and_true, GenericTransaction.inferredKind]
      -- Compare each kind's checks with the list of errors.
      simp only [Option.isSome_iff_ne_none, Bool.or_eq_true] at fee ⊢
      grind only

/-- A call gives a setup and an output exactly when it prepares and its message runs to them. -/
theorem runCall_eq_ok {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {s : CallSetup} {o : Transactions.CallOutput} :
    v.runCall tx p c = .ok (s, o) ↔ v.prepareCall tx p c = .ok s ∧ s.run = .ok o := by
  unfold runCall
  rcases v.prepareCall tx p c with e | s' <;> simp [bind, Except.bind]
  rcases hrun : s'.run with e | o' <;> simp [Except.mapError, pure, Except.pure]
  all_goals rintro rfl
  all_goals simp [hrun]

/-- A call answers the data `out` exactly when its message ends without an error.

The output of the message is then `out`. -/
theorem ethCall_eq_ok_iff {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {out : ByteArray} :
    v.ethCall tx p c = .ok out ↔
      ∃ s o, v.prepareCall tx p c = .ok s ∧ s.run = .ok o ∧ o.error = none ∧ o.output = out := by
  rw [ethCall_eq]
  rcases v.prepareCall tx p c with e | s <;> simp [bind, Except.bind]
  rcases s.run with e | o <;> simp [Except.mapError, callAnswer]
  split <;> simp_all

/-- A prepared call resolves a block whose fork activates each field that can set the kind. -/
theorem fields_active_of_prepareCall_eq_ok {v : ChainView} {tx : GenericTransaction}
    -- Take the block parameter, the choices of the call and the prepared call.
    {p : BlockParam} {c : CallChoices} {s : CallSetup}
    -- The call prepares to `s`, whether its run later succeeds or reverts.
    (h : v.prepareCall tx p c = .ok s) :
    -- The parameter resolves to a block `r`.
    ∃ r, v.resolve p = .ok (some r) ∧
      -- With an access list, the chosen fork for `r` is Berlin or later.
      (tx.accessList.isSome → Fork.berlin ≤ (c.environment v r).fork) ∧
      -- With a fee cap or a priority fee, the chosen fork is London or later.
      ((tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome) →
        Fork.london ≤ (c.environment v r).fork) ∧
      -- With blob hashes or a blob fee cap, the chosen fork is Dencun or later.
      ((tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome) →
        Fork.dencun ≤ (c.environment v r).fork) ∧
      -- With authorizations, the chosen fork is Pectra or later.
      (tx.authorizationList.isSome → Fork.pectra ≤ (c.environment v r).fork) := by
  obtain ⟨r, hr, hprep⟩ := ofBlock_eq_ok.mp h
  exact ⟨r, hr, fields_active_of_prepareCallIn_eq_ok hprep⟩

/-- A call that returns data meets the bounds of a prepared call on the fields of its kind. -/
theorem fields_active_of_ethCall_eq_ok {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    -- Take the choices of the call and its output.
    {c : CallChoices} {out : ByteArray}
    -- The call returns the data `out`.
    (h : v.ethCall tx p c = .ok out) :
    -- The parameter resolves to a block `r`.
    ∃ r, v.resolve p = .ok (some r) ∧
      -- With an access list, the chosen fork for `r` is Berlin or later.
      (tx.accessList.isSome → Fork.berlin ≤ (c.environment v r).fork) ∧
      -- With a fee cap or a priority fee, the chosen fork is London or later.
      ((tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome) →
        Fork.london ≤ (c.environment v r).fork) ∧
      -- With blob hashes or a blob fee cap, the chosen fork is Dencun or later.
      ((tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome) →
        Fork.dencun ≤ (c.environment v r).fork) ∧
      -- With authorizations, the chosen fork is Pectra or later.
      (tx.authorizationList.isSome → Fork.pectra ≤ (c.environment v r).fork) := by
  obtain ⟨s, -, hs, -⟩ := ethCall_eq_ok_iff.mp h
  exact fields_active_of_prepareCall_eq_ok hs

/-- A call answers the revert error with data `d` exactly when its message reverts.

The output of the revert is then `d`. -/
theorem ethCall_eq_revertError_iff {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {d : ByteArray} :
    v.ethCall tx p c = .error (revertError d) ↔
      ∃ s o, v.prepareCall tx p c = .ok s ∧ s.run = .ok o ∧ o.error = some .revert ∧
        o.output = d := by
  rw [ethCall_eq]
  rcases hp : v.prepareCall tx p c with e | s
  · simp only [bind, Except.bind, Except.error.injEq, reduceCtorEq, false_and, exists_false,
      iff_false]
    rintro rfl
    exact (prepareCall_error hp).1 rfl
  · simp only [bind, Except.bind, Except.ok.injEq, exists_and_left, exists_eq_left']
    rcases s.run with e | o
    · simp only [Except.mapError, reduceCtorEq, false_and, exists_false, iff_false]
      intro h
      have := congrArg RpcError.code (Except.error.inj h)
      cases e <;> simp [abortError, callInternalError, revertError, internalError,
        executionReverted, unknownHashError, prunedHistoryUnavailable, ErrorCode.toRpcError] at this
    · simp only [Except.mapError, Except.ok.injEq, exists_eq_left', callAnswer]
      split
      · simp_all
      · simp_all only [Except.error.injEq, true_and]
        exact ⟨revertError_inj, congrArg _⟩
      · rename_i e hne heq
        simp only [Except.error.injEq]
        exact ⟨fun h => absurd (congrArg RpcError.code h) (haltError_code _).1,
          fun h => (hne (Option.some.inj (heq.symm.trans h.1))).elim⟩

/-- The message of a call on the block `r` runs on the state after `r`.

It starts at depth 0, from the sender to the recipient, with the value of the request.

A call to a recipient carries the input of the request as its data. -/
theorem prepareCall_message {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {r : BlockRecord} {s : CallSetup}
    -- The block parameter resolves to the record `r`.
    (hr : v.resolve p = .ok (some r))
    -- Preparing the call gives the setup `s`.
    (h : v.prepareCall tx p c = .ok s) :
    -- The state of the call is the state after `r`, with no writes.
    s.state.blockState = { preState := r.postState
                           accountWrites := ∅
                           storageWrites := ∅
                           codeWrites := ∅
                           storageClears := ∅ } ∧
      -- The sender is that of the request, or the chosen one, and the message comes from it.
      s.sender = tx.sender.getD c.sender ∧ s.message.caller = s.sender ∧
      -- The message goes to the recipient of the request, at depth 0.
      s.message.target = tx.to ∧ s.message.depth = 0 ∧
      -- It carries the value of the request.
      s.message.value.toNat = tx.value.getD 0 ∧
      -- A call to a recipient carries the input of the request as its calldata.
      (tx.to.isSome → s.message.calldata = tx.input.getD .empty) := by
  obtain ⟨r', hr', hblockState, hsender, hcaller, htarget, hdepth, hvalue, hdata, -⟩ :=
    prepareCall_ok h
  obtain rfl : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hr))
  exact ⟨hblockState, hsender, hcaller, htarget, hdepth, hvalue, hdata⟩

/-- A call that names no fee takes no wei from its sender before its message runs. -/
theorem prepareCall_balance_of_namesFee_false {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {c : CallChoices} {r : BlockRecord} {s : CallSetup}
    (hfee : tx.namesFee = false) (hr : v.resolve p = .ok (some r))
    (h : v.prepareCall tx p c = .ok s) :
    (s.state.getAccount s.sender).balance = (r.account s.sender).balance := by
  obtain ⟨r', hr', h⟩ := ofBlock_eq_ok.mp h
  obtain rfl : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hr))
  unfold prepareCallIn at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals simp only [pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h
  all_goals subst h
  all_goals exact ((bought_ok (by assumption)).2 hfee).trans (congrArg _ getAccount_ofBlock)

/-- A call that names no fee never fails for the balance of a sender that holds its value.

The balance is read after the block `r`. -/
theorem ethCall_ne_insufficientFunds {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {r : BlockRecord} {e : RpcError} (hfee : tx.namesFee = false)
    (hr : v.resolve p = .ok (some r))
    (hvalue : tx.value.getD 0 ≤ (r.account (tx.sender.getD c.sender)).balance.toNat) :
    -- The call never fails with code 809, insufficient funds.
    v.ethCall tx p c = .error e → e.code ≠ insufficientFunds.code := by
  rw [ethCall_eq]
  rcases hp : v.prepareCall tx p c with e' | s
  · simp only [bind, Except.bind, Except.error.injEq]
    rintro rfl hcode
    obtain ⟨r', hr', hlt⟩ := (prepareCall_error hp).2 hfee hcode
    obtain rfl : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hr))
    omega
  · simp only [bind, Except.bind]
    rcases s.run with e' | o
    · simp only [Except.mapError, Except.error.injEq]
      rintro rfl
      cases e' <;> simp [abortError, callInternalError, internalError, insufficientFunds,
        unknownHashError, prunedHistoryUnavailable, ErrorCode.toRpcError]
    · simp only [Except.mapError, callAnswer]
      split
      · simp
      · simp only [Except.error.injEq]
        rintro rfl
        simp [revertError, executionReverted, insufficientFunds]
      · simp only [Except.error.injEq]
        rintro rfl
        exact (haltError_code _).2

/-- A call whose sender holds less than its value, after the block `r`, answers no data. -/
theorem ethCall_ne_ok_of_balance_lt_value {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {c : CallChoices} {r : BlockRecord} {out : ByteArray}
    (hr : v.resolve p = .ok (some r))
    (hbalance : (r.account (tx.sender.getD c.sender)).balance.toNat < tx.value.getD 0) :
    v.ethCall tx p c ≠ .ok out := by
  intro h
  obtain ⟨s, -, hs, -⟩ := ethCall_eq_ok_iff.mp h
  obtain ⟨r', hr', -, -, -, -, -, -, -, hle⟩ := prepareCall_ok hs
  obtain rfl : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hr))
  omega

/-- A call prepared on the block `r` has a sender whose nonce after `r` is below `2^64 - 1`. -/
theorem prepareCall_nonce_lt {v : ChainView} {tx : GenericTransaction} {p : BlockParam}
    {c : CallChoices} {r : BlockRecord} {s : CallSetup}
    -- The parameter names the block `r`, and the call prepares to `s`.
    (hr : v.resolve p = .ok (some r)) (h : v.prepareCall tx p c = .ok s) :
    -- The sender has a nonce below `2^64 - 1` after `r`.
    (r.account (tx.sender.getD c.sender)).nonce < State.MAX_NONCE := by
  obtain ⟨r', hr', h⟩ := ofBlock_eq_ok.mp h
  obtain rfl : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hr))
  exact prepareCallIn_nonce_lt h

/-- A call whose sender has the nonce `2^64 - 1` after the block `r` gives no answer. -/
theorem ethCall_ne_ok_of_nonce_eq_max {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {c : CallChoices} {r : BlockRecord} {out : ByteArray}
    -- The parameter names the block `r`.
    (hr : v.resolve p = .ok (some r))
    -- The sender has the nonce `2^64 - 1` after `r`.
    (hnonce : (r.account (tx.sender.getD c.sender)).nonce = State.MAX_NONCE) :
    -- The method gives no answer.
    v.ethCall tx p c ≠ .ok out := by
  intro h
  obtain ⟨s, -, hs, -⟩ := ethCall_eq_ok_iff.mp h
  exact UInt64.lt_irrefl _ (hnonce ▸ prepareCall_nonce_lt hr hs)

/-- A traced call whose sender has the nonce `2^64 - 1` in its overridden state gives no trace. -/
theorem traceCall_ne_ok_of_nonce_eq_max {v : ChainView} {tx : GenericTransaction}
    {p : BlockParam} {config : TraceCallConfig} {c : CallChoices} {r : BlockRecord}
    {answer : Lean.Json}
    -- The trace reads the block `r`.
    (hr : v.traceCallBlock p = .ok r)
    -- The sender has the nonce `2^64 - 1` once the overrides of the accounts apply.
    (hnonce : (((overrideState (c.environment v r).fork r.postState
        config.stateOverrides).getAccountOptional (tx.sender.getD c.sender)).getD
          State.EMPTY_ACCOUNT).nonce = State.MAX_NONCE) :
    -- The method gives no trace.
    v.traceCall tx p config c ≠ .ok answer := by
  intro h
  unfold traceCall at h
  rcases hs : v.prepareTraceCall tx p config c with e | s
  · simp [hs, bind, Except.bind] at h
  unfold prepareTraceCall at hs
  simp only [hr, bind, Except.bind] at hs
  split at hs
  · simp [throw, throwThe, MonadExceptOf.throw] at hs
  rcases hm : checkMoves (c.environment v r).fork config.stateOverrides with e | u
  · simp [hm] at hs
  simp only [hm] at hs
  exact UInt64.lt_irrefl _ (hnonce ▸ prepareCallIn_nonce_lt hs)

end ChainView

end EthLib.Execution.Rpc
