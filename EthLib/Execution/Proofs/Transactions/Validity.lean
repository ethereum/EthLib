module

public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Transactions.Validity
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
import EthLib.Execution.Proofs.State.Nonce

/-!
# Proofs: the intrinsic gas and the rules of a transaction

The theorems bound the intrinsic gas, and through it the counts of the parts it prices.

They also give the exact condition for a transaction to pass each of its rules.

They say when the call data floor raises the least gas limit, and by how much.

They also tie valid blob hashes to the word returned by BLOBHASH.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts

/-! ## The intrinsic gas -/

/-- The base is 21000 before Glamsterdam, and then it depends on the recipient and the value. -/
theorem baseCost_eq
    -- The fork, the sender and the transaction are arbitrary.
    (fork : Fork) (sender : Address) (tx : Transaction) :
    -- The base cost of the transaction is the price below.
    baseCost fork sender tx =
      -- From Glamsterdam, the base is the price of the sender plus a price for the recipient.
      if fork ≥ .glamsterdam then
        TX_BASE_COST + match tx.to with
        -- A creation adds the price of the access of a creation.
        | none => CREATE_ACCESS
        -- A call to the sender adds nothing.
        | some to => if to = sender then 0 else
            -- A call to another account adds a cold access, and a value price if it sends value.
            accountAccessCost fork .cold + if tx.value = 0 then 0 else TX_VALUE_COST
      -- Before Glamsterdam, the base is 21000.
      else TX_BASE := by
  by_cases hf : fork ≥ .glamsterdam
  · cases ht : tx.to with
    | none => simp [baseCost, baseCostCase, BaseCostCase.cost, hf, ht]
    | some to =>
      by_cases hs : to = sender
      · simp [baseCost, baseCostCase, BaseCostCase.cost, hf, ht, hs]
      · by_cases hv : tx.value = 0 <;>
          simp only [baseCost, baseCostCase, BaseCostCase.cost, hf, ht, hs, hv, ↓reduceIte,
            Nat.add_zero]
  · simp [baseCost, baseCostCase, BaseCostCase.cost, hf]

/-- The intrinsic gas is the sum of its six terms. -/
theorem intrinsicGas_eq (fork : Fork) (sender : Address) (tx : Transaction) :
    intrinsicGas fork sender tx = baseCost fork sender tx + dataCost fork tx.data +
      (if tx.to.isNone then createCost fork tx.data.size else 0) +
      accessListCost fork tx.accesses + accessListDataCost fork tx.accesses +
      authorizationCost fork * tx.authorizations.length := by
  by_cases h : tx.to.isNone <;>
    simp [intrinsicGas, intrinsicGasBreakdown, IntrinsicGasBreakdown.total, baseCost, dataCost,
      createCost, accessListCost, h]

/-- Before Glamsterdam, the base is 21000 whoever the sender is. -/
theorem baseCost_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam) (sender : Address)
    (tx : Transaction) : baseCost fork sender tx = TX_BASE := by
  have hn : ¬ fork ≥ Fork.glamsterdam := Nat.not_le.mpr h
  simp [baseCost_eq, hn]

/-- Before Glamsterdam, the intrinsic gas does not depend on the sender. -/
theorem intrinsicGas_sender_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam)
    (sender sender' : Address) (tx : Transaction) :
    intrinsicGas fork sender tx = intrinsicGas fork sender' tx := by
  simp only [intrinsicGas_eq, baseCost_of_lt_glamsterdam h]

/-- Before Glamsterdam, the least gas limit does not depend on the sender. -/
theorem minimumGas_sender_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam)
    (sender sender' : Address) (tx : Transaction) :
    minimumGas fork sender tx = minimumGas fork sender' tx := by
  simp only [minimumGas, calldataFloor, intrinsicGas_eq, baseCost_of_lt_glamsterdam h]

/-- The base is at least 12000, the price of the sender, at every fork. -/
theorem TX_BASE_COST_le_baseCost (fork : Fork) (sender : Address) (tx : Transaction) :
    TX_BASE_COST ≤ baseCost fork sender tx := by
  rw [baseCost_eq]
  split
  · omega
  · simp [TX_BASE_COST, TX_BASE]

/-- The intrinsic gas is at least 12000, the price of the sender, at every fork. -/
theorem TX_BASE_COST_le_intrinsicGas (fork : Fork) (sender : Address) (tx : Transaction) :
    TX_BASE_COST ≤ intrinsicGas fork sender tx := by
  have := TX_BASE_COST_le_baseCost fork sender tx
  rw [intrinsicGas_eq]
  omega

/-- Before Glamsterdam, the intrinsic gas is at least 21000. -/
theorem TX_BASE_le_intrinsicGas {fork : Fork} (h : fork < .glamsterdam) (sender : Address)
    (tx : Transaction) : TX_BASE ≤ intrinsicGas fork sender tx := by
  rw [intrinsicGas_eq, baseCost_of_lt_glamsterdam h]
  omega

/-- A byte string has at most as many zero bytes as bytes. -/
theorem zeroBytes_le_size (data : ByteArray) : zeroBytes data ≤ data.size := by
  unfold zeroBytes
  calc _ ≤ data.data.toList.length := List.countP_le_length
    _ = data.size := Array.length_toList

/-- The zero bytes of two byte strings add up. -/
theorem zeroBytes_append (a b : ByteArray) : zeroBytes (a ++ b) = zeroBytes a + zeroBytes b := by
  simp only [zeroBytes, ByteArray.data_append, Array.toList_append, List.countP_append]

/-- The price of call data is the sum of the prices of zero and nonzero bytes. -/
theorem dataCost_eq (fork : Fork) (data : ByteArray) :
    dataCost fork data = TX_DATA_PER_ZERO * zeroBytes data +
      txDataNonZeroCost fork * (data.size - zeroBytes data) :=
  rfl

/-- The price of call data adds up over concatenation. -/
theorem dataCost_append (fork : Fork) (a b : ByteArray) :
    dataCost fork (a ++ b) = dataCost fork a + dataCost fork b := by
  have ha := zeroBytes_le_size a
  have hb := zeroBytes_le_size b
  simp only [dataCost_eq, zeroBytes_append, ByteArray.size_append]
  rw [show a.size + b.size - (zeroBytes a + zeroBytes b) =
    (a.size - zeroBytes a) + (b.size - zeroBytes b) by omega]
  simp only [Nat.mul_add]
  omega

/-- More call data never costs less. -/
theorem dataCost_le_append (fork : Fork) (a b : ByteArray) :
    dataCost fork a ≤ dataCost fork (a ++ b) := by
  rw [dataCost_append]
  omega

/-- From Istanbul, call data costs the standard price of a token for each of its tokens.

[EIP-7623](https://eips.ethereum.org/EIPS/eip-7623#specification) writes the price so. -/
theorem dataCost_eq_calldataTokens {fork : Fork} (h : fork ≥ .istanbul) (data : ByteArray) :
    dataCost fork data = TX_DATA_TOKEN_STANDARD * calldataTokens data := by
  -- From Istanbul a zero byte costs 4 and a nonzero byte 16, one and four tokens of 4 gas.
  simp only [dataCost_eq, calldataTokens, txDataNonZeroCost, h, ite_true, TX_DATA_PER_ZERO,
    TX_DATA_TOKEN_STANDARD]
  omega

/-- The tokens of call data add up over concatenation. -/
theorem calldataTokens_append (a b : ByteArray) :
    calldataTokens (a ++ b) = calldataTokens a + calldataTokens b := by
  have ha := zeroBytes_le_size a
  have hb := zeroBytes_le_size b
  simp only [calldataTokens, zeroBytes_append, ByteArray.size_append]
  omega

/-- Call data has at least one token per byte. -/
theorem size_le_calldataTokens (data : ByteArray) : data.size ≤ calldataTokens data := by
  have h := zeroBytes_le_size data
  simp only [calldataTokens]
  omega

/-- Call data has at most four tokens per byte. -/
theorem calldataTokens_le_four_mul_size (data : ByteArray) :
    calldataTokens data ≤ 4 * data.size := by
  have h := zeroBytes_le_size data
  simp only [calldataTokens]
  omega

/-- The floor tokens of call data add up over concatenation, at every fork. -/
theorem floorTokens_append (fork : Fork) (a b : ByteArray) :
    floorTokens fork (a ++ b) = floorTokens fork a + floorTokens fork b := by
  unfold floorTokens
  split <;> simp [calldataTokens_append, ByteArray.size_append, Nat.mul_add]

/-- The creation term beyond the base combines deployment and init code prices. -/
theorem createCost_eq (fork : Fork) (size : Nat) :
    createCost fork size = (if fork ≥ .glamsterdam then 0 else txCreateCost fork) +
      (if fork ≥ .shapella then initCodeCost size else 0) :=
  rfl

/-- The price of an access list sums the price of each entry and its keys. -/
theorem accessListCost_eq_sum (fork : Fork) (accessList : List Access) :
    accessListCost fork accessList =
      (accessList.map fun a => accessListAddressCost fork +
        accessListStorageKeyCost fork * a.slots.length).sum := by
  induction accessList with
  | nil => simp [accessListCost, accessListCharges]
  | cons a rest ih =>
    simp only [accessListCost, accessListCharges, List.length_cons, List.map_cons,
      List.sum_cons, Nat.mul_succ, Nat.mul_add] at ih ⊢
    omega

/-- The price of access lists adds up over concatenation. -/
theorem accessListCost_append (fork : Fork) (a b : List Access) :
    accessListCost fork (a ++ b) = accessListCost fork a + accessListCost fork b := by
  simp [accessListCost_eq_sum, List.map_append, List.sum_append]

/-- A longer access list never costs less. -/
theorem accessListCost_le_append (fork : Fork) (a b : List Access) :
    accessListCost fork a ≤ accessListCost fork (a ++ b) := by
  rw [accessListCost_append]
  omega

/-- The bytes of access lists add up over concatenation. -/
theorem accessListBytes_append (a b : List Access) :
    accessListBytes (a ++ b) = accessListBytes a + accessListBytes b := by
  simp [accessListBytes, List.map_append, List.sum_append]

/-- An access list has at least 20 bytes per address. -/
theorem twenty_mul_length_le_accessListBytes (accessList : List Access) :
    20 * accessList.length ≤ accessListBytes accessList := by
  induction accessList with
  | nil => simp [accessListBytes]
  | cons a rest ih =>
    simp only [accessListBytes, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- The data price of access lists adds up over concatenation, at every fork. -/
theorem accessListDataCost_append (fork : Fork) (a b : List Access) :
    accessListDataCost fork (a ++ b) = accessListDataCost fork a + accessListDataCost fork b := by
  unfold accessListDataCost
  split <;> simp [accessListBytes_append, Nat.mul_add]

/-- Before Glamsterdam, an access list has no data price. -/
theorem accessListDataCost_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam)
    (accessList : List Access) : accessListDataCost fork accessList = 0 := by
  have hn : ¬ fork ≥ Fork.glamsterdam := Nat.not_le.mpr h
  simp [accessListDataCost, hn]

/-- From Glamsterdam, an access list costs 64 gas per byte of data.

EIP-7981 counts four tokens per byte, and EIP-7976 prices a token at 16 gas. -/
theorem accessListDataCost_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam)
    (accessList : List Access) :
    accessListDataCost fork accessList = 64 * accessListBytes accessList := by
  -- Four floor tokens per byte, at the floor price of 16 gas from Glamsterdam.
  simp [accessListDataCost, h, txDataTokenFloor, TX_DATA_TOKEN_STANDARD]

/-- The least gas limit covers the intrinsic gas. -/
theorem intrinsicGas_le_minimumGas (fork : Fork) (sender : Address) (tx : Transaction) :
    intrinsicGas fork sender tx ≤ minimumGas fork sender tx := by
  unfold minimumGas
  split <;> omega

/-- From Pectra, the least gas limit covers the call data floor. -/
theorem calldataFloor_le_minimumGas {fork : Fork} (hFork : fork ≥ .pectra) (sender : Address)
    (tx : Transaction) : calldataFloor fork sender tx ≤ minimumGas fork sender tx := by
  simp only [minimumGas, hFork, ↓reduceIte]
  omega

/-- A gas limit covers the least gas limit exactly when it covers each of its parts.

They are the intrinsic gas and, from Pectra, the call data floor.

[EIP-7623](https://eips.ethereum.org/EIPS/eip-7623#specification) rejects a lower gas limit. -/
theorem minimumGas_le_iff
    {fork : Fork} {sender : Address} {tx : Transaction} {gasLimit : Nat} :
    minimumGas fork sender tx ≤ gasLimit ↔
      -- The gas limit covers the intrinsic gas.
      intrinsicGas fork sender tx ≤ gasLimit ∧
        -- From Pectra, it covers the call data floor.
        (fork ≥ .pectra → calldataFloor fork sender tx ≤ gasLimit) := by
  by_cases hFork : fork ≥ .pectra <;> simp [minimumGas, hFork, Nat.max_le]

/-- Each data byte, access list address, access list key and authorization costs at least 4 gas.

So 4 times their count is at most the intrinsic gas, at every fork. -/
theorem four_mul_itemCount_le_intrinsicGas (fork : Fork) (sender : Address) (tx : Transaction) :
    -- Four times the count of bytes of data,
    4 * (tx.data.size +
      -- of addresses of the access list,
      tx.accesses.length +
      -- of storage keys of the access list,
      (tx.accesses.map fun access => access.slots.length).sum +
      -- and of authorizations, is at most the intrinsic gas.
      tx.authorizations.length) ≤ intrinsicGas fork sender tx := by
  -- A zero byte costs 4, `G_txdatazero` of Yellow Paper Appendix G.
  have zeros := zeroBytes_le_size tx.data
  -- A nonzero byte costs 68, and 16 from Istanbul (EIP-2028, Specification).
  have nonzero : 4 ≤ txDataNonZeroCost fork := by unfold txDataNonZeroCost; split <;> omega
  -- An address costs 2400 (EIP-2930, Parameters).
  --
  -- It costs 2900 from Glamsterdam (EIP-8038, Parameters).
  have address : 4 ≤ accessListAddressCost fork := by
    unfold accessListAddressCost
    split
    · rename_i glamsterdam
      simp only [accountAccessCost, WARM_ACCESS, glamsterdam, ↓reduceIte]
      decide
    · omega
  -- A storage key costs 1900 (EIP-2930, Parameters).
  --
  -- It costs 2000 from Glamsterdam (EIP-8038, Parameters).
  have key : 4 ≤ accessListStorageKeyCost fork := by
    unfold accessListStorageKeyCost
    split
    · decide
    · omega
  -- An authorization costs 25000 (EIP-7702, Parameters).
  --
  -- From Glamsterdam it costs `EXECUTION_PER_AUTH_BASE_COST`, 7816 (EIP-8037, Parameter changes).
  have authorization : 4 ≤ authorizationCost fork := by unfold authorizationCost; split <;> decide
  have := Nat.mul_le_mul_right (tx.data.size - zeroBytes tx.data) nonzero
  have := Nat.mul_le_mul_right tx.accesses.length address
  have := Nat.mul_le_mul_right (tx.accesses.map fun access => access.slots.length).sum key
  have := Nat.mul_le_mul_right tx.authorizations.length authorization
  rw [intrinsicGas_eq, dataCost_eq]
  simp only [accessListCost, accessListCharges, TX_DATA_PER_ZERO]
  omega

/-- A gas limit that covers the least gas limit covers 4 gas for each priced item.

The items are the data bytes, the access list addresses and keys, and the authorizations.

So their total count is at most a quarter of the gas limit. -/
theorem itemCount_le_div_four_of_minimumGas_le {fork : Fork} {sender : Address}
    {tx : Transaction} {gasLimit : Nat}
    -- The gas limit covers the least gas limit of the transaction.
    (covers : minimumGas fork sender tx ≤ gasLimit) :
    -- The count of bytes of data, of addresses and of storage keys of the access list,
    tx.data.size + tx.accesses.length + (tx.accesses.map fun access => access.slots.length).sum +
      -- and of authorizations, is at most a quarter of the gas limit.
      tx.authorizations.length ≤ gasLimit / 4 := by
  have := four_mul_itemCount_le_intrinsicGas fork sender tx
  -- The least gas limit covers the intrinsic gas.
  --
  -- From Pectra, the floor of EIP-7623 (Specification) can only raise it.
  have := intrinsicGas_le_minimumGas fork sender tx
  omega

/-! ## When the call data floor binds -/

/-- From Pectra, before Glamsterdam, the floor balances the intrinsic gas up to a gain.

The floor plus its missing charges is the intrinsic gas plus the gain, 6 gas per token.

The gain is the extra price of call data at the floor.

The missing charges are the creation, the price per entry of the access list and the authorizations.
-/
theorem calldataFloor_add_of_lt_glamsterdam {fork : Fork} (hFork : fork ≥ .pectra)
    (hBefore : fork < .glamsterdam) (sender : Address) (tx : Transaction) :
    calldataFloor fork sender tx + ((if tx.to.isNone then createCost fork tx.data.size else 0) +
        accessListCost fork tx.accesses + authorizationCost fork * tx.authorizations.length) =
      intrinsicGas fork sender tx + 6 * calldataTokens tx.data := by
  -- A token costs 10 gas at the floor and 4 in the intrinsic gas.
  have istanbul : fork ≥ .istanbul := Nat.le_trans (by decide) hFork
  have early : ¬ fork ≥ .glamsterdam := Nat.not_le.mpr hBefore
  simp only [calldataFloor, floorTokens, early, ↓reduceIte,
    txDataTokenFloor_of_lt_glamsterdam hBefore, intrinsicGas_eq,
    dataCost_eq_calldataTokens istanbul, accessListDataCost_of_lt_glamsterdam hBefore,
    TX_DATA_TOKEN_STANDARD]
  omega

/-- From Glamsterdam, the floor plus its missing charges is the intrinsic gas plus a premium.

The premium is the extra price of call data at the floor: 60 gas per zero byte, 48 per other byte.

The missing charges are the creation, the price per entry of the access list and the authorizations.
-/
theorem calldataFloor_add_of_glamsterdam_le {fork : Fork} (hFork : fork ≥ .glamsterdam)
    (sender : Address) (tx : Transaction) :
    calldataFloor fork sender tx + ((if tx.to.isNone then createCost fork tx.data.size else 0) +
        accessListCost fork tx.accesses + authorizationCost fork * tx.authorizations.length) =
      intrinsicGas fork sender tx +
        (60 * zeroBytes tx.data + 48 * (tx.data.size - zeroBytes tx.data)) := by
  -- A byte costs 64 gas at the floor, against 4 or 16 in the intrinsic gas.
  have istanbul : fork ≥ .istanbul := Nat.le_trans (by decide) hFork
  have zeros := zeroBytes_le_size tx.data
  -- The base and the data price of the access list occur on both sides.
  simp only [calldataFloor, floorTokens, hFork, ↓reduceIte,
    txDataTokenFloor_of_glamsterdam_le hFork, intrinsicGas_eq,
    dataCost_eq_calldataTokens istanbul, TX_DATA_TOKEN_STANDARD, calldataTokens]
  omega

/-- From Pectra, before Glamsterdam, the floor binds exactly when its gain exceeds what it lacks.

The floor binds when it exceeds the intrinsic gas.

The gain is 6 gas per token. -/
theorem intrinsicGas_lt_calldataFloor_iff_of_lt_glamsterdam {fork : Fork}
    (hFork : fork ≥ .pectra) (hBefore : fork < .glamsterdam) (sender : Address)
    (tx : Transaction) :
    intrinsicGas fork sender tx < calldataFloor fork sender tx ↔
      (if tx.to.isNone then createCost fork tx.data.size else 0) +
          accessListCost fork tx.accesses + authorizationCost fork * tx.authorizations.length <
        6 * calldataTokens tx.data := by
  have := calldataFloor_add_of_lt_glamsterdam hFork hBefore sender tx
  omega

/-- From Glamsterdam, the floor binds exactly when its premium exceeds its missing charges.

The floor binds when it exceeds the intrinsic gas.

The premium is 60 gas per zero byte and 48 per other byte. -/
theorem intrinsicGas_lt_calldataFloor_iff_of_glamsterdam_le {fork : Fork}
    (hFork : fork ≥ .glamsterdam) (sender : Address) (tx : Transaction) :
    intrinsicGas fork sender tx < calldataFloor fork sender tx ↔
      (if tx.to.isNone then createCost fork tx.data.size else 0) +
          accessListCost fork tx.accesses + authorizationCost fork * tx.authorizations.length <
        60 * zeroBytes tx.data + 48 * (tx.data.size - zeroBytes tx.data) := by
  have := calldataFloor_add_of_glamsterdam_le hFork sender tx
  omega

/-- From Pectra, before Glamsterdam, the least gas limit is the intrinsic gas plus an excess. -/
theorem minimumGas_eq_of_lt_glamsterdam
    -- The fork is Pectra or later.
    {fork : Fork} (hFork : fork ≥ .pectra)
    -- The fork is before Glamsterdam.
    (hBefore : fork < .glamsterdam)
    -- Take the sender and the transaction.
    (sender : Address) (tx : Transaction) :
    -- The least gas limit is the intrinsic gas plus an excess.
    minimumGas fork sender tx =
      intrinsicGas fork sender tx +
        -- The excess is 6 gas per token less the missing charges, and 0 if those are larger.
        (6 * calldataTokens tx.data -
          -- The missing charges are those of a creation, the access list and the authorizations.
          ((if tx.to.isNone then createCost fork tx.data.size else 0) +
            accessListCost fork tx.accesses +
            authorizationCost fork * tx.authorizations.length)) := by
  have := calldataFloor_add_of_lt_glamsterdam hFork hBefore sender tx
  simp only [minimumGas, hFork, ↓reduceIte]
  omega

/-- From Glamsterdam, the least gas limit is the intrinsic gas plus an excess. -/
theorem minimumGas_eq_of_glamsterdam_le
    -- The fork is Glamsterdam or later.
    {fork : Fork} (hFork : fork ≥ .glamsterdam)
    -- Take the sender and the transaction.
    (sender : Address) (tx : Transaction) :
    -- The least gas limit is the intrinsic gas plus an excess.
    minimumGas fork sender tx =
      intrinsicGas fork sender tx +
        -- The excess is 60 gas per zero byte and 48 per other byte, less the missing charges, or 0.
        (60 * zeroBytes tx.data + 48 * (tx.data.size - zeroBytes tx.data) -
          -- The missing charges are those of a creation, the access list and the authorizations.
          ((if tx.to.isNone then createCost fork tx.data.size else 0) +
            accessListCost fork tx.accesses +
            authorizationCost fork * tx.authorizations.length)) := by
  have := calldataFloor_add_of_glamsterdam_le hFork sender tx
  have hPectra : fork ≥ .pectra := Nat.le_trans (by decide) hFork
  simp only [minimumGas, hPectra, ↓reduceIte]
  omega

/-! ## A valid transaction -/

/-- A transaction passes the type, gas, nonce and fee rules exactly when it satisfies each of them.
-/
theorem validateTransaction_eq_ok_iff
    -- Take the fork, the sender, the transaction and an amount of gas.
    {fork : Fork} {sender : Address} {tx : Transaction}
    {gas : Nat} :
    -- The transaction passes the type, gas, nonce and fee rules with `gas` exactly when these hold.
    validateTransaction fork sender tx = .ok gas ↔
      -- It then returns its intrinsic gas.
      gas = intrinsicGas fork sender tx ∧
        -- Its gas limit covers the least gas limit of the fork.
        minimumGas fork sender tx ≤ tx.gas.toNat ∧
        -- Its nonce is below `2^64 - 1`.
        tx.nonce.toNat < State.MAX_NONCE.toNat ∧
        -- From Shapella its init code has at most the size that the fork allows.
        (tx.to = none → (maxInitCodeSize fork).all (tx.data.size ≤ ·)) ∧
        -- From Fusaka to BPO5 its gas limit is at most `2^24`.
        (fork ≥ .fusaka → fork < .glamsterdam → tx.gas.toNat ≤ TX_MAX_GAS_LIMIT) ∧
        -- From Glamsterdam, three more rules hold.
        (fork ≥ .glamsterdam →
          -- From Glamsterdam its gas limit is at most `2^32 - 1`.
          tx.gas.toNat ≤ TX_MAX_TOTAL_GAS_LIMIT ∧
            -- From Glamsterdam its least gas limit is at most `2^24`.
            minimumGas fork sender tx ≤ TX_MAX_GAS_LIMIT ∧
            -- From Glamsterdam its blobs and its authorizations pass their rules.
            checkContents fork tx = .ok ()) ∧
        -- Its fees are not inverted: its priority fee per gas is at most its maximum fee per gas.
        validateTransaction.feesInverted tx = false ∧
        -- Its type exists at the fork.
        tx.type.since ≤ fork := by
  unfold validateTransaction
  by_cases hg : fork ≥ .glamsterdam
  · have hlt : ¬ fork < .glamsterdam := Nat.not_lt.mpr hg
    simp only [hg, ↓reduceIte, bind_unit_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq, hlt, false_implies, implies_true, forall_const, true_and,
      Bool.false_eq_true]
    constructor
    · rintro ⟨hType, hNonce, hInit, hTotal, hFees, hContents, hMin, hBound, rfl⟩
      exact ⟨rfl, hMin, hNonce, hInit, ⟨hTotal, hBound, hContents⟩, hFees, hType⟩
    · rintro ⟨rfl, hMin, hNonce, hInit, ⟨hTotal, hBound, hContents⟩, hFees, hType⟩
      exact ⟨hType, hNonce, hInit, hTotal, hFees, hContents, hMin, hBound, rfl⟩
  · have hlt : fork < .glamsterdam := Nat.lt_of_not_le hg
    simp only [hg, ↓reduceIte, bind_unit_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq, hlt, false_implies, forall_const, true_and, Bool.false_eq_true]
    constructor
    · rintro ⟨hType, hMin, hInit, hCap, hNonce, hFees, rfl⟩
      exact ⟨rfl, hMin, hNonce, hInit, hCap, hFees, hType⟩
    · rintro ⟨rfl, hMin, hNonce, hInit, hCap, hFees, hType⟩
      exact ⟨hType, hMin, hInit, hCap, hNonce, hFees, rfl⟩

/-- Before Glamsterdam, the gas, nonce and fee rules give the same result for every sender. -/
theorem validateTransaction_sender_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam)
    (sender sender' : Address) (tx : Transaction) :
    validateTransaction fork sender tx = validateTransaction fork sender' tx := by
  unfold validateTransaction
  rw [minimumGas_sender_of_lt_glamsterdam h sender sender' tx,
    intrinsicGas_sender_of_lt_glamsterdam h sender sender' tx]

/-- What a transaction that passes the gas, nonce and fee rules satisfies. -/
theorem validateTransaction_ok
    -- Take the fork, the sender, the transaction and an amount of gas.
    {fork : Fork} {sender : Address} {tx : Transaction} {gas : Nat}
    -- The transaction passes the gas, nonce and fee rules and returns `gas`.
    (h : validateTransaction fork sender tx = .ok gas) :
    -- It returns its intrinsic gas.
    gas = intrinsicGas fork sender tx ∧
      -- Its gas limit covers the least gas limit of the fork.
      minimumGas fork sender tx ≤ tx.gas.toNat ∧
      -- Its nonce is below `2^64 - 1`.
      tx.nonce.toNat < State.MAX_NONCE.toNat ∧
      -- From Shapella its init code has at most the size that the fork allows.
      (tx.to = none → (maxInitCodeSize fork).all (tx.data.size ≤ ·)) ∧
      -- From Fusaka to BPO5 its gas limit is at most `2^24`.
      (fork ≥ .fusaka → fork < .glamsterdam → tx.gas.toNat ≤ TX_MAX_GAS_LIMIT) ∧
      -- From Glamsterdam, two more rules hold.
      (fork ≥ .glamsterdam →
        -- From Glamsterdam its gas limit is at most `2^32 - 1`.
        tx.gas.toNat ≤ TX_MAX_TOTAL_GAS_LIMIT ∧
          -- From Glamsterdam its least gas limit is at most `2^24`.
          minimumGas fork sender tx ≤ TX_MAX_GAS_LIMIT) := by
  obtain ⟨hGas, hMin, hNonce, hInit, hCap, hAfter, -⟩ := validateTransaction_eq_ok_iff.mp h
  exact ⟨hGas, hMin, hNonce, hInit, hCap, fun hg => ⟨(hAfter hg).1, (hAfter hg).2.1⟩⟩

/-- A transaction that passes the rules, lifted or not, has a nonce below the greatest.

No lifted rule of a simulation skips the nonce rule. -/
theorem validateTransaction_nonce_lt {fork : Fork} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} {gas : Nat}
    -- The transaction passes the rules, with the rules that a simulation may lift.
    (h : validateTransaction fork sender tx lifted = .ok gas) :
    tx.nonce.toNat < State.MAX_NONCE.toNat := by
  rw [State.MAX_NONCE_toNat]
  unfold validateTransaction at h
  by_cases hg : fork ≥ .glamsterdam
  · by_cases a : lifted.totalGasCap <;> by_cases b : lifted.gasCap <;>
    simp [hg, a, b, bind_unit_ok_iff, ensure_ok_iff, pure, Except.pure] at h <;> exact h.2.1
  · by_cases b : lifted.gasCap <;>
    simp [hg, b, bind_unit_ok_iff, ensure_ok_iff, pure, Except.pure] at h <;> grind

/-- A transaction that passes the type, gas, nonce and fee rules has a type that the fork has. -/
theorem validateTransaction_type_since_le {fork : Fork} {sender : Address} {tx : Transaction}
    {gas : Nat} (h : validateTransaction fork sender tx = .ok gas) : tx.type.since ≤ fork := by
  obtain ⟨-, -, -, -, -, -, -, hType⟩ := validateTransaction_eq_ok_iff.mp h
  exact hType

/-- Before Glamsterdam, rules that keep the caps at `2^24` give the check of a real block. -/
theorem validateTransaction_of_gasCap {fork : Fork} (hg : fork < .glamsterdam) {sender : Address}
    {tx : Transaction} {lifted : LiftedRules} (h : lifted.gasCap = false) :
    validateTransaction fork sender tx lifted = validateTransaction fork sender tx := by
  have hng : ¬ fork ≥ .glamsterdam := Nat.not_le.mpr hg
  simp [validateTransaction, hng, h]

/-- From Fusaka to BPO5, unless the cap is lifted, a valid transaction has at most `2^24` gas. -/
theorem validateTransaction_gas_le_of_gasCap {fork : Fork} (hf : fork ≥ .fusaka)
    (hg : fork < .glamsterdam) {sender : Address} {tx : Transaction} {lifted : LiftedRules}
    (h : lifted.gasCap = false) {gas : Nat}
    (valid : validateTransaction fork sender tx lifted = .ok gas) :
    tx.gas.toNat ≤ TX_MAX_GAS_LIMIT := by
  rw [validateTransaction_of_gasCap hg h] at valid
  exact (validateTransaction_ok valid).2.2.2.2.1 hf hg

/-- From Fusaka, a valid transaction has a gas limit of at most `2^32 - 1`.

Up to BPO5 the cap is lower, at `2^24`. -/
theorem validateTransaction_gas_le_of_fusaka {fork : Fork} (hf : fork ≥ .fusaka)
    {sender : Address} {tx : Transaction} {gas : Nat}
    (h : validateTransaction fork sender tx = .ok gas) :
    tx.gas.toNat ≤ TX_MAX_TOTAL_GAS_LIMIT := by
  obtain ⟨-, -, -, -, hCap, hTotal⟩ := validateTransaction_ok h
  by_cases hg : fork ≥ .glamsterdam
  · exact (hTotal hg).1
  -- From Fusaka to BPO5 the cap is `2^24`, below `2^32 - 1`.
  · exact Nat.le_trans (hCap hf (Nat.lt_of_not_le hg)) (by decide)

/-- A valid transaction has a gas limit of at least 12000, the price of its sender. -/
theorem validateTransaction_gas_ge {fork : Fork} {sender : Address} {tx : Transaction} {gas : Nat}
    (h : validateTransaction fork sender tx = .ok gas) : TX_BASE_COST ≤ tx.gas.toNat := by
  obtain ⟨-, hMin, -⟩ := validateTransaction_ok h
  have := TX_BASE_COST_le_intrinsicGas fork sender tx
  have := intrinsicGas_le_minimumGas fork sender tx
  omega

/-- What a transaction that passes every rule alone satisfies.

It signs no chain or the chain of the network, and its signature names the sender.

Its gas and nonce pass the rules for that sender.

Its blobs and authorizations pass the rules. -/
theorem checkTransaction_ok {fork : Fork} {chainId : UInt64} {tx : Transaction}
    {sender : Address} {gas : Nat} (h : checkTransaction fork chainId tx = .ok (sender, gas)) :
    checkChainId fork chainId tx = .ok () ∧ recoverSender fork tx = .ok sender ∧
      validateTransaction fork sender tx = .ok gas ∧ checkContents fork tx = .ok () := by
  unfold checkTransaction at h
  by_cases hg : fork < .glamsterdam
  · simp only [hg, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨⟩, hc, a, hs, g, hv, ⟨⟩, hk, rfl, rfl⟩ := h
    exact ⟨hc, hs, hv, hk⟩
  · simp only [hg, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨⟩, hc, a, hs, g, hv, rfl, rfl⟩ := h
    exact ⟨hc, hs, hv,
      ((validateTransaction_eq_ok_iff.mp hv).2.2.2.2.2.1 (Nat.le_of_not_lt hg)).2.2⟩

/-- A transaction alone passes exactly when each of its four checks passes.

They check the chain, the signature, the gas, nonce and fee rules, and the contents. -/
theorem checkTransaction_eq_ok_iff {fork : Fork} {chainId : UInt64} {tx : Transaction}
    {sender : Address} {gas : Nat} :
    checkTransaction fork chainId tx = .ok (sender, gas) ↔
      checkChainId fork chainId tx = .ok () ∧ recoverSender fork tx = .ok sender ∧
        validateTransaction fork sender tx = .ok gas ∧ checkContents fork tx = .ok () := by
  refine ⟨checkTransaction_ok, fun ⟨hc, hs, hv, hk⟩ => ?_⟩
  by_cases hg : fork < .glamsterdam <;>
    simp only [checkTransaction, hc, hs, hv, hk, hg, ↓reduceIte, bind, Except.bind, pure,
      Except.pure]

/-- A transaction passes the chain check exactly when it signs no chain or the chain `chainId`.

Reading the chain of a legacy transaction can fail, and the check then fails too. -/
theorem checkChainId_eq_ok_iff {fork : Fork} {chainId : UInt64} {tx : Transaction} :
    checkChainId fork chainId tx = .ok () ↔
      ∃ signed, tx.chainId fork = .ok signed ∧
        ∀ c, signed = some c → c.toNat = chainId.toNat := by
  unfold checkChainId
  cases hc : tx.chainId fork with
  | error e => simp [bind, Except.bind]
  | ok signed =>
    cases signed with
    | none => simp [bind, Except.bind]
    | some c =>
      by_cases heq : c.toNat = chainId.toNat <;> simp [bind, Except.bind, heq]

/-- When reading the chain of a transaction fails, the chain check fails with the same error. -/
theorem checkChainId_eq_error_of_chainId {fork : Fork} {chainId : UInt64} {tx : Transaction}
    {e : TransactionError} (h : tx.chainId fork = .error e) :
    checkChainId fork chainId tx = .error e := by
  simp only [checkChainId, h, bind, Except.bind]

/-- Reading the chain of a transaction never fails with a wrong-chain error. -/
private theorem chainId_ne_wrongChainId (fork : Fork) (tx : Transaction) (a b : Nat) :
    tx.chainId fork ≠ .error (.wrongChainId a b) := by
  cases tx
  case legacy tx =>
    simp only [Transaction.chainId, Functor.map, Except.map]
    cases h : legacyRecovery fork tx.v with
    | ok r => simp
    | error e =>
      unfold legacyRecovery at h
      repeat' split at h
      all_goals cases h
      all_goals simp
  all_goals simp [Transaction.chainId]

/-- The chain check fails with a wrong chain exactly when the transaction signs another chain.

The error holds the chain of the network, then the signed chain. -/
theorem checkChainId_eq_wrongChainId_iff {fork : Fork} {chainId : UInt64}
    {tx : Transaction} {expected actual : Nat} :
    checkChainId fork chainId tx = .error (.wrongChainId expected actual) ↔
      expected = chainId.toNat ∧ ∃ c : U256, tx.chainId fork = .ok (some c) ∧
        actual = c.toNat ∧ c.toNat ≠ chainId.toNat := by
  cases hChain : tx.chainId fork with
  | error e =>
    rw [checkChainId_eq_error_of_chainId hChain]
    constructor
    · intro h
      have he := Except.error.inj h
      exact (chainId_ne_wrongChainId fork tx expected actual (he ▸ hChain)).elim
    · rintro ⟨_, c, h, _, _⟩
      nomatch h
  | ok chain =>
    cases chain with
    | none => simp [checkChainId, hChain, bind, Except.bind]
    | some c =>
      by_cases h : c.toNat = chainId.toNat
      · simp [checkChainId, hChain, bind, Except.bind, h]
      · simp [checkChainId, hChain, bind, Except.bind, h, eq_comm]

open Cryptography.Kzg (VersionedHash VERSIONED_HASH_VERSION_KZG)

private theorem checkVersions_eq_ok_iff (hashes : List VersionedHash) (start : Nat) :
    checkContents.checkVersions hashes start = .ok () ↔
      ∀ h ∈ hashes, h.bytes[0] = VERSIONED_HASH_VERSION_KZG := by
  induction hashes generalizing start with
  | nil => simp [checkContents.checkVersions]
  | cons h hs ih =>
    by_cases valid : h.bytes[0] = VERSIONED_HASH_VERSION_KZG <;>
      simp [checkContents.checkVersions, valid, ih]

private theorem checkVersions_eq_error_iff (hashes : List VersionedHash) (start index : Nat)
    (hash : VersionedHash) :
    checkContents.checkVersions hashes start = .error (.invalidBlobVersionedHash index hash) ↔
      ∃ (i : Nat) (hi : i < hashes.length), start + i = index ∧ hashes[i] = hash ∧
        hashes[i].bytes[0] ≠ VERSIONED_HASH_VERSION_KZG ∧
        ∀ h ∈ hashes.take i, h.bytes[0] = VERSIONED_HASH_VERSION_KZG := by
  induction hashes generalizing start with
  | nil => simp [checkContents.checkVersions]
  | cons h hs ih =>
    -- The first bad hash is either the head or a hash in the tail after a valid head.
    simp only [List.length_cons]
    rw [Nat.exists_lt_succ_left']
    by_cases valid : h.bytes[0] = VERSIONED_HASH_VERSION_KZG <;>
      simp [checkContents.checkVersions, valid, ih, Nat.add_assoc, Nat.add_comm 1]

/-- The version error names exactly the first hash with the wrong version and its index.

It needs the count check to pass first. -/
theorem checkContents_eq_invalidBlobVersionedHash_iff {fork : Fork} {b : BlobTransaction}
    {index : Nat} {hash : VersionedHash} :
    checkContents fork (.blob b) = .error (.invalidBlobVersionedHash index hash) ↔
      (fork ≥ .fusaka → b.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION) ∧
      ∃ hi : index < b.blobVersionedHashes.length, b.blobVersionedHashes[index] = hash ∧
        hash.bytes[0] ≠ VERSIONED_HASH_VERSION_KZG ∧
        ∀ h ∈ b.blobVersionedHashes.take index, h.bytes[0] = VERSIONED_HASH_VERSION_KZG := by
  simp only [checkContents]
  split
  · rename_i hempty
    simp [List.isEmpty_iff.mp hempty]
  split
  · rename_i hcount
    simp [hcount.1, Nat.not_le.mpr hcount.2]
  · rename_i hcount
    simp only [not_and, Nat.not_lt] at hcount
    rw [and_iff_right hcount, checkVersions_eq_error_iff]
    constructor
    · rintro ⟨i, hi, rfl, found, bad, before⟩
      simp only [Nat.zero_add]
      exact ⟨hi, found, found ▸ bad, before⟩
    · rintro ⟨hi, found, bad, before⟩
      exact ⟨index, hi, Nat.zero_add index, found, found ▸ bad, before⟩

/-- The blobs and authorizations of a transaction pass exactly when the rules of its type hold. -/
theorem checkContents_eq_ok_iff {fork : Fork} {tx : Transaction} :
    -- The check passes exactly when the rules below hold, so other transaction types always pass.
    checkContents fork tx = .ok () ↔
      -- A blob transaction has at least one blob.
      (∀ b, tx = .blob b → b.blobVersionedHashes ≠ [] ∧
        -- From Fusaka, it has at most `MAX_BLOBS_PER_TRANSACTION` blobs, which is 6.
        (fork ≥ .fusaka → b.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION) ∧
        -- Each of its versioned hashes starts with the KZG version byte.
        ∀ h ∈ b.blobVersionedHashes, h.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG) ∧
      -- A set code transaction has at least one authorization.
      ∀ a, tx = .setCode a → a.authorizations ≠ [] := by
  cases tx with
  | blob b =>
    have key : checkContents fork (.blob b) = .ok () ↔ b.blobVersionedHashes ≠ [] ∧
        (fork ≥ .fusaka → b.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION) ∧
        ∀ h ∈ b.blobVersionedHashes, h.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
      simp only [checkContents]
      by_cases hempty : b.blobVersionedHashes.isEmpty = true
      · simp [List.isEmpty_iff.mp hempty]
      simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      have hne : b.blobVersionedHashes ≠ [] := fun h => hempty (List.isEmpty_iff.mpr h)
      by_cases hcount : fork ≥ .fusaka ∧ MAX_BLOBS_PER_TRANSACTION < b.blobVersionedHashes.length
      · have hlt := hcount.2
        simp only [hcount, and_self, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro _ hle
        exact absurd (hle trivial) (Nat.not_le.mpr hlt)
      simp only [hcount, ↓reduceIte]
      have hle : fork ≥ .fusaka → b.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION :=
        fun hf => Nat.not_lt.mp fun hlt => hcount ⟨hf, hlt⟩
      rw [and_iff_right hne, and_iff_right hle, checkVersions_eq_ok_iff]
    simpa using key
  | setCode a =>
    have key : checkContents fork (.setCode a) = .ok () ↔ a.authorizations ≠ [] := by
      simp only [checkContents]
      by_cases hempty : a.authorizations.isEmpty = true
      · simp [List.isEmpty_iff.mp hempty]
      simp only [hempty, Bool.false_eq_true, ↓reduceIte, true_iff]
      exact fun h => hempty (List.isEmpty_iff.mpr h)
    simpa using key
  | _ => simp [checkContents]


/-- Each in-range hash of a valid blob transaction carries the KZG version byte in its top byte.

Source: [EIP-4844][eip4844].

[eip4844]: https://eips.ethereum.org/EIPS/eip-4844#specification -/
theorem toNat_blobHash_div_of_checkContents {fork : Fork} {tx : BlobTransaction} {index : U256}
    -- The blob transaction passes its content checks at the fork.
    (valid : checkContents fork (.blob tx) = .ok ())
    -- The queried index is within the blob hashes of the transaction.
    (inRange : index.toNat < tx.blobVersionedHashes.length) :
    -- The top byte of the word returned by BLOBHASH is the KZG version byte.
    (blobHash tx.blobVersionedHashes index).toNat / 2 ^ 248 =
      Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG.toNat := by
  -- Validity fixes the leading byte of every versioned hash to the KZG version byte.
  obtain ⟨-, -, versions⟩ := (checkContents_eq_ok_iff.mp valid).1 tx rfl
  have version := versions tx.blobVersionedHashes[index.toNat] (List.getElem_mem inRange)
  rw [blobHash_of_lt inRange, U256.toNat_fromBeBytes]
  -- Split the 32-byte big-endian word at its leading byte and bound the remaining 31 bytes.
  have hlen : tx.blobVersionedHashes[index.toNat].bytes.toList.length = 32 := by simp
  cases hlist : tx.blobVersionedHashes[index.toNat].bytes.toList with
  | nil => simp [hlist] at hlen
  | cons head rest =>
    have hhead : head = tx.blobVersionedHashes[index.toNat].bytes[0] := by
      have h0 : tx.blobVersionedHashes[index.toNat].bytes.toList[0]? = some head := by
        rw [hlist]; rfl
      rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega : 0 < 32)] at h0
      exact (Option.some.inj h0).symm
    have hrest : rest.length = 31 := by
      rw [hlist] at hlen
      simp at hlen
      omega
    have hlt : ByteOrder.ofBE rest < 2 ^ 248 := by
      have h := ByteOrder.ofBE_lt rest
      rw [hrest] at h
      exact h
    rw [ByteOrder.ofBE_cons, hrest, hhead, version]
    have hpow : (256 : Nat) ^ 31 = 2 ^ 248 := by decide
    rw [hpow, Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 248),
      Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- On a valid blob transaction, BLOBHASH returns zero exactly when the index is past the blobs.

Source: [EIP-4844][eip4844].

[eip4844]: https://eips.ethereum.org/EIPS/eip-4844#specification -/
theorem blobHash_eq_zero_iff_of_checkContents {fork : Fork} {tx : BlobTransaction} {index : U256}
    -- The blob transaction passes its content checks at the fork.
    (valid : checkContents fork (.blob tx) = .ok ()) :
    -- The word returned by BLOBHASH is zero exactly at or past the end of the blob list.
    blobHash tx.blobVersionedHashes index = 0 ↔ tx.blobVersionedHashes.length ≤ index.toNat := by
  constructor
  · intro zero
    exact Nat.le_of_not_lt fun inRange => by
      have top := toNat_blobHash_div_of_checkContents valid inRange
      rw [zero] at top
      simp [Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG] at top
  · exact blobHash_of_le

end EthLib.Execution.Transactions
