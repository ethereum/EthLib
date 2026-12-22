module

public import EthLib.Execution.Evm.Op
public import EthLib.Execution.Evm.Step

/-!
# `Evm.Instructions.Storage`

SLOAD and SSTORE: read and write a word of the storage of the account whose code runs.

Appendix H.2 of the Yellow Paper, Berlin version, defines the rule up to Berlin.

Source: [`Paper.tex` at `beacfbd`][yp-berlin] of the Yellow Paper.

The EIPs that change the rule:

- [EIP-1716][eip1716], Petersburg without the rule of EIP-1283
- [EIP-2200][eip2200], net gas metering and the 2300 sentry
- [EIP-2929][eip2929], the cold and warm accesses to a slot
- [EIP-3529][eip3529], the smaller refund to clear a slot
- [EIP-8037][eip8037], the state gas of a new slot
- [EIP-8038][eip8038], the write price and the larger refund to clear a slot

[yp-berlin]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip1716]: https://eips.ethereum.org/EIPS/eip-1716#specification
[eip2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[eip2929]: https://eips.ethereum.org/EIPS/eip-2929#sstore-changes
[eip3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
[eip8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#sstore-pricing
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The kind of an access to a slot of an address, and the frame after the access.

From Berlin, the access is cold when the transaction has not yet accessed the slot.

It then adds the slot to the accessed storage keys.

Before Berlin, every access is warm, and the frame stays as it is. -/
def accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    AccessKind × Evm fork Meter :=
  -- EIP-2929: a pair not yet in the accessed storage keys is a cold access.
  --
  -- The pair then joins the accessed storage keys.
  if fork ≥ .berlin then
    let accessed := evm.substate.accessedStorageKeys
    let keys := accessed.getD address ∅
    (AccessKind.of key keys,
      { evm with
        substate := { evm.substate with
          accessedStorageKeys := accessed.insert address (keys.insert key) } })
  else (.warm, evm)

/-- The price of SSTORE when the write leaves the slot as it is, or the slot is already dirty.

It is the price of SLOAD up to Berlin, and of a warm access from Berlin. -/
def sstoreReadCost (fork : Fork) : Nat :=
  -- `WARM_STORAGE_READ_COST` from Berlin (EIP-2929, SSTORE changes).
  if fork ≥ .berlin then WARM_ACCESS
  -- Before, the price of SLOAD, `SLOAD_GAS` from Istanbul (EIP-2200, Specification).
  else sloadCost fork .warm

/-- The price of SSTORE to change a slot whose original value is not zero.

From Berlin, it leaves out the price of a cold access, which SSTORE adds on its own. -/
def sstoreResetCost (fork : Fork) : Nat :=
  -- From Berlin, `5000 - COLD_SLOAD_COST`: SSTORE adds the cold access itself (EIP-2929).
  if fork ≥ .berlin then COLD_STORAGE_WRITE - COLD_STORAGE_ACCESS
  -- Before, 5000: `SSTORE_RESET_GAS` from Istanbul (EIP-2200), the Yellow Paper's before.
  else COLD_STORAGE_WRITE

/-- The kind of an SSTORE write, which sets its price. -/
inductive SstoreWrite where
  /-- From Istanbul, the new value is the current value, so the write changes nothing. -/
  | unchanged
  /-- From Istanbul, the write changes a dirty slot.

  Its current value is neither its original value nor the new value. -/
  | dirty
  /-- Up to BPO5, a zero slot becomes nonzero.

  From Istanbul, the slot is also clean: its original value is its current value. -/
  | set
  /-- Before Istanbul, any other write.

  From Istanbul to BPO5, a clean slot with a nonzero value changes. -/
  | reset
  /-- From Glamsterdam, a clean slot changes, whatever its value. -/
  | clean
  deriving DecidableEq, Repr

/-- The case of an SSTORE: how it prices the write, and which refunds and state gas apply. -/
structure SstoreCase where
  /-- How the write is priced. -/
  write : SstoreWrite
  /-- Whether the write adds the refund to clear a slot. -/
  clears : Bool
  /-- From Istanbul, whether the write takes back the refund to clear a slot.

  An earlier write of the transaction added that refund. -/
  unclears : Bool
  /-- From Istanbul, whether the write puts back the original value of a changed slot. -/
  restores : Bool
  /-- From Glamsterdam, whether the write fills a new slot, which charges state gas. -/
  fills : Bool
  /-- From Glamsterdam, whether the write clears a slot that the transaction filled.

  That write refills the state gas of the new slot. -/
  refills : Bool
  deriving DecidableEq, Repr

/-- The case of an SSTORE at `fork`, from the original, current and new values of the slot.

The original value is the value before the transaction. -/
@[inline]
def sstoreCase (fork : Fork) (original current new : U256) : SstoreCase :=
  -- From Istanbul, net gas metering by EIP-2200: the case depends on all three values.
  if fork ≥ .istanbul then
    { -- EIP-2200 tests the no-op first, then the clean slot, and the dirty slot last.
      --
      -- Once the write changes the slot, the clean and the dirty slot exclude each other.
      --
      -- From Glamsterdam, EIP-8038 prices every write to a clean slot the same.
      write :=
        if current = new then .unchanged
        else if original ≠ current then .dirty
        else if fork ≥ .glamsterdam then .clean
        else if original = 0 then .set
        else .reset
      -- EIP-2200: with a nonzero original and current, a new value of 0 adds the refund.
      --
      -- For a clean slot, `original = current`, so this covers both cases of the EIP.
      clears := current ≠ new ∧ original ≠ 0 ∧ current ≠ 0 ∧ new = 0
      -- A current value of 0, on a slot with a nonzero original, removes that refund again.
      unclears := current ≠ new ∧ original ≠ 0 ∧ current = 0
      -- An original value equal to the new value resets the slot.
      restores := current ≠ new ∧ original = new
      -- EIP-8037: a new slot has original 0, current 0 and new `x > 0`.
      fills := fork ≥ .glamsterdam ∧ original = 0 ∧ current = 0 ∧ new ≠ 0
      -- EIP-8037: a slot cleared back to 0 has original 0, current `x > 0` and new 0.
      refills := fork ≥ .glamsterdam ∧ original = 0 ∧ current ≠ 0 ∧ new = 0 }
  -- Before Istanbul, the rule before EIP-2200, by the current and new values alone.
  --
  -- EIP-1283 never ran on mainnet, so Constantinople keeps the rule of Petersburg, by EIP-1716.
  else
    { -- The set price when a zero slot becomes nonzero, otherwise the reset price.
      write := if new ≠ 0 ∧ current = 0 then .set else .reset
      -- The refund to clear a slot when a nonzero slot becomes zero.
      clears := new = 0 ∧ current ≠ 0
      unclears := false
      restores := false
      fills := false
      refills := false }

/-- The price of SSTORE in execution gas, from the original, current and new values of the slot.

The access to the slot is cold or warm. -/
def sstoreCost (fork : Fork) (original current new : U256) (access : AccessKind) : Nat :=
  -- From Glamsterdam, EIP-8038: the access, 2100 when cold and 100 when warm.
  let accessCost := match access with
    | .cold => COLD_STORAGE_ACCESS
    | .warm => WARM_ACCESS
  -- From Berlin to BPO5, EIP-2929: a cold pair costs an additional `COLD_SLOAD_COST` gas, 2100.
  --
  -- The access is cold when it is the first access to the slot in the transaction.
  --
  -- No access is cold before Berlin, and the rule before EIP-2200 has no surcharge.
  let surcharge := match access with
    | .cold => if fork ≥ .istanbul then COLD_STORAGE_ACCESS else 0
    | .warm => 0
  match (sstoreCase fork original current new).write with
  -- EIP-2200: the no-op and the dirty slot cost `SLOAD_GAS`, as much as a read.
  --
  -- From Glamsterdam, EIP-8038: they cost only the access.
  | .unchanged | .dirty =>
    if fork ≥ .glamsterdam then accessCost else surcharge + sstoreReadCost fork
  -- `G_sset` of the paper, `SSTORE_SET_GAS` from Istanbul: 20000.
  | .set => surcharge + STORAGE_SET
  -- `G_sreset` of the paper, `SSTORE_RESET_GAS` from Istanbul: 5000, and 2900 from Berlin.
  | .reset => surcharge + sstoreResetCost fork
  -- EIP-8038: the access, and `STORAGE_WRITE`, 10000 more, for a write that moves the slot.
  --
  -- The state gas of a new slot is charged apart.
  | .clean => accessCost + STORAGE_WRITE

/-- The change of the refund counter by SSTORE, from the original, current and new values. -/
def sstoreRefund (fork : Fork) (original current new : U256) : Int :=
  -- EIP-2200's `SSTORE_CLEARS_SCHEDULE`, which EIP-3529 and EIP-8038 change.
  --
  -- It is 15000 before London, 4800 from London, and 11616 from Glamsterdam.
  let clear : Int := storageClearRefund fork
  let case := sstoreCase fork original current new
  (if case.clears then clear else 0) - (if case.unclears then clear else 0) +
    -- From Istanbul, a write that resets the slot gives back the price of the first write.
    (if case.restores then
      -- From Glamsterdam, EIP-8038 rule 3: `STORAGE_WRITE` is refunded, the 10000.
      if fork ≥ .glamsterdam then (STORAGE_WRITE : Int)
      -- An original value of 0 adds `SSTORE_SET_GAS - SLOAD_GAS` to the refund counter.
      else if original = 0 then (STORAGE_SET : Int) - sstoreReadCost fork
      -- Any other adds `SSTORE_RESET_GAS - SLOAD_GAS`.
      else (sstoreResetCost fork : Int) - sstoreReadCost fork
    else 0)

/-- The state gas that SSTORE charges at fork `fork`: from Glamsterdam, that of a new slot. -/
def sstoreStateGas (fork : Fork) (original current new : U256) : Nat :=
  -- EIP-8037: a new slot charges `STATE_BYTES_PER_STORAGE_SET * CPSB` of state gas.
  --
  -- That is the state gas of 64 bytes.
  if (sstoreCase fork original current new).fills then STORAGE_SET_STATE_GAS else 0

/-- The state gas that SSTORE refills at fork `fork`.

From Glamsterdam, a slot that was zero at the start of the transaction can go back to zero.

That write refills the state gas of a new slot. -/
def sstoreStateRefill (fork : Fork) (original current new : U256) : Nat :=
  -- EIP-8037: a slot cleared back to 0 refills `STATE_BYTES_PER_STORAGE_SET * CPSB` of state gas.
  if (sstoreCase fork original current new).refills then STORAGE_SET_STATE_GAS else 0

/-- SLOAD: replace a key with the word at that key of the storage of the current account. -/
def sloadStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- `0x54` SLOAD: `mu'_s[0] = sigma[I_a]_s[mu_s[0]]`.
  let (word, evm) ← popWord evm
  let key := U256.toBeBytes word
  let address := evm.message.currentTarget
  -- `A'_K = A_K union {(I_a, mu_s[0])}`, from Berlin.
  let (access, evm) := accessStorageKey evm address key
  -- The price of a cold or a warm read.
  let evm ← chargeGas evm (sloadCost fork access)
  -- The read, which EIP-7928 records.
  let evm := recordStorageRead evm address key
  let evm ← pushWord evm (evm.state.getStorage address key)
  return advance evm

/-- SSTORE: write a word at a key of the storage of the current account.

It pays and changes the refund counter by the original, current and new values of the slot. -/
def sstoreStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- SSTORE fails in a static frame.
  --
  -- From Glamsterdam, the static check comes first, before any other step.
  --
  -- So a static frame records no read for EIP-7928.
  if fork ≥ .glamsterdam ∧ evm.message.isStatic then throw .writeInStaticContext
  -- `0x55` SSTORE: the key `mu_s[0]`, then the new value `mu_s[1]`.
  let (word, evm) ← popWord evm
  let (new, evm) ← popWord evm
  -- EIP-2200: from Istanbul, the frame fails when its gas left is at most the gas stipend, 2300.
  if fork ≥ .istanbul ∧ GasMeter.gasLeft evm.gas ≤ CALL_STIPEND then
    throw .outOfGas
  else
    let key := U256.toBeBytes word
    let address := evm.message.currentTarget
    -- The original value, at the start of the transaction, and the current value.
    let original := evm.state.getStorageOriginal address key
    let current := evm.state.getStorage address key
    -- EIP-2929: the pair joins the accessed storage keys, before the charge.
    let (access, evm) := accessStorageKey evm address key
    -- The read of the slot, which EIP-7928 records once the stipend check passes.
    --
    -- That read stays even when the write then lacks gas.
    let evm := recordStorageRead evm address key
    keepReads evm id do
      -- From Glamsterdam: the refill, then execution gas, then state gas, in that order.
      --
      -- A write that puts a new slot back to zero first refills the state gas that the slot paid.
      --
      -- EIP-8037 meters state gas at the end of the execution of the opcode.
      --
      -- The order does not show: a refill write is warm, and pays 100 of the 2300 left.
      let evm := refillStateGas evm (sstoreStateRefill fork original current new)
      let evm ← chargeGas evm (sstoreCost fork original current new access)
      let evm ← chargeStateGas evm (sstoreStateGas fork original current new)
      -- Before Glamsterdam, the static check of EIP-214 comes after the price.
      if evm.message.isStatic then
        throw .writeInStaticContext
      else
        -- `sigma'[I_a]_s[mu_s[0]] = mu_s[1]`.
        let state ← (evm.state.setStorage address key new).mapError .state
        let refundCounter := evm.substate.refundCounter + sstoreRefund fork original current new
        return advance { evm with state, substate := { evm.substate with refundCounter } }

/-- A successful SSTORE passed both checks and popped two words, then wrote the slot or halted. -/
theorem sstoreStep_eq_ok {evm after : Evm fork Meter}
    -- The step of SSTORE succeeds with the frame `after`.
    (h : sstoreStep evm = .ok after) :
    -- The static check of Glamsterdam passes: the fork is earlier, or the frame is not static.
    ¬(fork ≥ .glamsterdam ∧ evm.message.isStatic) ∧
    -- The first pop gives the key as the word `word`, and the frame `e1`.
    ∃ word e1 new e2, popWord evm = .ok (word, e1) ∧
      -- The second pop gives the new value `new`, and the frame `e2`.
      popWord e1 = .ok (new, e2) ∧
      -- The stipend check passes: the fork is before Istanbul, or more than 2300 gas is left.
      ¬(fork ≥ .istanbul ∧ GasMeter.gasLeft e2.gas ≤ CALL_STIPEND) ∧
      -- The address `address` is the current account.
      let address := e2.message.currentTarget
      -- The key `key` is the word as 32 big-endian bytes.
      let key := U256.toBeBytes word
      -- The value `original` is that of the slot at the start of the transaction.
      let original := e2.state.getStorageOriginal address key
      -- The value `current` is that of the slot now.
      let current := e2.state.getStorage address key
      -- The frame `e3` follows the access to the slot and the record of its read.
      let e3 := recordStorageRead (accessStorageKey e2 address key).2 address key
      -- The change `refund` of the refund counter comes from the three values.
      let refund := sstoreRefund fork original current new
      -- Either the write pays and sets the slot, as below.
      ((∃ e4 e5 state,
          -- The refill of state gas, then the price of the write, give the frame `e4`.
          chargeGas (refillStateGas e3 (sstoreStateRefill fork original current new))
            (sstoreCost fork original current new (accessStorageKey e2 address key).1) = .ok e4 ∧
          -- The charge of state gas gives the frame `e5`.
          chargeStateGas e4 (sstoreStateGas fork original current new) = .ok e5 ∧
          -- The frame may change the state.
          e5.message.isStatic = false ∧
          -- Setting the slot to `new` gives the state `state`.
          (e5.state.setStorage address key new).mapError EvmError.state = .ok state ∧
          -- The step moves on with that state, and the refund counter changed by `refund`.
          after = advance { e5 with state, substate := { e5.substate with
            refundCounter := e5.substate.refundCounter + refund } }) ∨
        -- Or the frame halts with an error `e`.
        ∃ e : EvmError,
          -- The error does not abort the run.
          e.aborts = false ∧
          -- The halt starts from `e3`, so the read of the slot stays recorded.
          after = exceptionalHalt e3 e) := by
  unfold sstoreStep at h
  split at h
  · cases h
  rename_i hstatic
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨new, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  rename_i hstipend
  refine ⟨hstatic, word, e1, new, e2, h1, h2, hstipend, ?_⟩
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, keep, rfl⟩
  · left
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h
    rename_i dynamic
    obtain ⟨state, hstate, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ⟨e4, e5, state, h4, h5, by simpa only [Bool.not_eq_true] using dynamic, hstate, rfl⟩
  · exact .inr ⟨e, keep, rfl⟩

/-- The instruction of an opcode that uses storage, or none for another opcode. -/
def storageStep : Op → Option (Evm fork Meter → Except EvmError (Evm fork Meter))
  | .sload => some sloadStep
  | .sstore => some sstoreStep
  | _ => none

end EthLib.Execution.Evm
