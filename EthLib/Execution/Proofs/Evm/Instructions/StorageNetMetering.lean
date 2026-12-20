module

public import EthLib.Execution.Proofs.Evm.Instructions.Storage

/-!
# Proofs: net metering of the writes of a transaction to one slot

A transaction can write one slot many times.

Each write meets the value that the write before left, and the first meets the original value.

The writes are those that stay: a frame that reverts rolls a write back, and is out of this model.

From Glamsterdam, the charges and refunds of all these writes net to what the last value needs:

- the write price, only when the last value differs from the original value;
- the refund to clear a slot, only when a nonzero slot ends at zero;
- the state gas of a new slot, only when a zero slot ends nonzero.

Each write also pays for its access to the slot.

From Istanbul to BPO5, the writes pay the price to set or reset the slot, less a read.

They pay it, and give back the refund to clear a slot, on the same conditions.

Source: [EIP-8038][eip8038], the pricing of SSTORE, and [EIP-8037][eip8037], its state gas.

From Istanbul to BPO5: [EIP-2200][eip2200], net metering, and [EIP-3529][eip3529], the refund.

From Berlin: [EIP-2929][eip2929], the cold surcharge.

[eip2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[eip2929]: https://eips.ethereum.org/EIPS/eip-2929#sstore-changes
[eip3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
[eip8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#sstore-pricing
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork}

/-- A sum over writes telescopes when each write adds the change of a potential.

Each write meets the start value, or the value of the write before. -/
private theorem sum_steps_telescope (φ : U256 → Int) (f : U256 → U256 × Bool → Int)
    (hf : ∀ current write, f current write = φ write.1 - φ current) :
    ∀ (start : U256) (writes : List (U256 × Bool)),
      (((start :: writes.map Prod.fst).zip writes).map fun p => f p.1 p.2).sum =
        φ ((writes.map Prod.fst).getLastD start) - φ start
  | start, [] => by simp
  | start, w :: ws => by
    have ih := sum_steps_telescope φ f hf w.1 ws
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.getLastD_cons] at ih ⊢
    rw [ih, hf]
    omega

/-- From Glamsterdam, the write price of one write, net of its restore refund, moves a potential.

The potential of a value is the write price when it differs from the original value. -/
private theorem sstore_write_step (h : fork ≥ .glamsterdam) (original current new : U256)
    (cold : Bool) :
    ((sstoreCost fork original current new cold : Int) - sloadCost fork cold -
        if (sstoreCase fork original current new).restores then (STORAGE_WRITE : Int) else 0) =
      (if new ≠ original then (STORAGE_WRITE : Int) else 0) -
        if current ≠ original then (STORAGE_WRITE : Int) else 0 := by
  have hb : fork ≥ .berlin := Nat.le_trans (by decide) h
  have hi : fork ≥ .istanbul := Nat.le_trans (by decide) h
  simp only [sstoreCost_eq, h, sloadCost, hb, sstoreCase, hi, ite_true, decide_eq_true_eq]
  by_cases a : current = new <;> by_cases b : original = current <;>
    by_cases c : original = new <;> cases cold <;> simp_all <;> grind

/-- From Glamsterdam, the write prices of a transaction's writes to one slot net to at most one.

Net of accesses and restore refunds, the writes pay it once if the last value is not the original.

Each write is a pair: the new value, and whether its access is cold. -/
theorem sstore_write_net (h : fork ≥ .glamsterdam) (original : U256)
    (writes : List (U256 × Bool)) :
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, cold) =>
        (sstoreCost fork original current new cold : Int) - sloadCost fork cold -
          if (sstoreCase fork original current new).restores then (STORAGE_WRITE : Int)
          else 0).sum =
      if (writes.map Prod.fst).getLastD original ≠ original then (STORAGE_WRITE : Int) else 0 := by
  -- A write that changes a clean slot pays the write price.
  --
  -- A write that restores the original value gets that price back as a refund.
  have := sum_steps_telescope (fun x => if x ≠ original then (STORAGE_WRITE : Int) else 0)
    (fun current write =>
      (sstoreCost fork original current write.1 write.2 : Int) - sloadCost fork write.2 -
        if (sstoreCase fork original current write.1).restores then (STORAGE_WRITE : Int)
        else 0)
    (fun current write => sstore_write_step h original current write.1 write.2)
    original writes
  simpa using this

/-- From Istanbul, the clear refunds of a transaction's writes to one slot net to at most one. -/
theorem sstore_clear_net
    -- The fork is Istanbul or later.
    (h : fork ≥ .istanbul)
    -- Let `original` be the original value, and each write a pair of a new value and a cold flag.
    (original : U256) (writes : List (U256 × Bool)) :
    -- Sum over the writes, each of which meets the original value or the value of the write before.
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, _) =>
        -- The case of the write comes from the original, current and new values.
        let case := sstoreCase fork original current new
        -- A write that clears the slot adds the refund of a clear.
        (if case.clears then ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) else 0) -
          -- A write that sets the cleared slot again takes that refund back.
          if case.unclears then ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) else 0).sum =
      -- The sum is one refund of a clear when a nonzero original value ends at zero.
      if original ≠ 0 ∧ (writes.map Prod.fst).getLastD original = 0 then
        ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int)
      -- Otherwise the sum is zero.
      else 0 := by
  generalize ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) = R
  have := sum_steps_telescope (fun x => if original ≠ 0 ∧ x = 0 then R else 0)
    (fun current write =>
      let case := sstoreCase fork original current write.1
      (if case.clears then R else 0) - if case.unclears then R else 0)
    (fun current ⟨new, _⟩ => by
      simp only [sstoreCase, h, ite_true, decide_eq_true_eq]
      by_cases a : current = new <;> by_cases z : original = 0 <;> by_cases zc : current = 0 <;>
        by_cases zn : new = 0 <;> simp_all <;> omega)
    original writes
  simpa using this

/-- From Glamsterdam, the charges and refunds of a transaction's writes to one slot net out. -/
theorem sstore_net
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    -- Let `original` be the original value of the slot.
    (original : U256)
    -- Each write is a pair: the new value, and whether its access is cold.
    (writes : List (U256 × Bool)) :
    -- Sum over the writes, each of which meets the original value or the value of the write before.
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, cold) =>
        -- Each write adds its price less that of its access to the slot.
        (sstoreCost fork original current new cold : Int) - sloadCost fork cold -
          -- Each write subtracts the change of the refund counter that it makes.
          sstoreRefund fork original current new).sum =
      -- The sum has the write price once if the last value is not the original.
      (if (writes.map Prod.fst).getLastD original ≠ original then (STORAGE_WRITE : Int) else 0) -
        -- It gives back one refund of a clear if a nonzero original value ends at zero.
        if original ≠ 0 ∧ (writes.map Prod.fst).getLastD original = 0 then
          ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int)
        else 0 := by
  have hb : fork ≥ .berlin := Nat.le_trans (by decide) h
  have hi : fork ≥ .istanbul := Nat.le_trans (by decide) h
  generalize hR : ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) = R
  have := sum_steps_telescope
    (fun x => (if x ≠ original then (STORAGE_WRITE : Int) else 0) -
      if original ≠ 0 ∧ x = 0 then R else 0)
    (fun current write =>
      (sstoreCost fork original current write.1 write.2 : Int) - sloadCost fork write.2 -
        sstoreRefund fork original current write.1)
    (fun current ⟨new, cold⟩ => by
      simp only [sstoreCost_eq, sstoreRefund_eq, h, hi, sloadCost, hb, hR, ite_true]
      by_cases a : current = new <;> by_cases b : original = current <;>
        by_cases c : original = new <;> by_cases z : original = 0 <;>
        by_cases zc : current = 0 <;> by_cases zn : new = 0 <;> cases cold <;>
        simp_all <;> grind)
    original writes
  simpa using this

/-- From Istanbul to BPO5, the charges and refunds of a transaction's writes to one slot net out. -/
theorem sstore_net_of_lt_glamsterdam
    -- The fork is Istanbul or later.
    (h : fork ≥ .istanbul)
    -- The fork is before Glamsterdam.
    (hlt : fork < .glamsterdam)
    -- Let `original` be the original value of the slot.
    (original : U256)
    -- Each write is a pair: the new value, and whether its access is cold.
    (writes : List (U256 × Bool)) :
    -- Sum over the writes, each of which meets the original value or the value of the write before.
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, cold) =>
        -- Each write adds its price.
        (sstoreCost fork original current new cold : Int) -
          -- Each write subtracts the cold surcharge if its access is cold, and a read.
          (if cold then (COLD_STORAGE_ACCESS : Int) else 0) - sstoreReadCost fork -
          -- Each write subtracts the change of the refund counter that it makes.
          sstoreRefund fork original current new).sum =
      -- The sum has one price if the last value is not the original.
      (if (writes.map Prod.fst).getLastD original ≠ original then
          -- That price is a set from an original zero, else a reset, less a read.
          (if original = 0 then (STORAGE_SET : Int) else sstoreResetCost fork) -
            sstoreReadCost fork
        else 0) -
        -- It gives back one refund of a clear if a nonzero original value ends at zero.
        if original ≠ 0 ∧ (writes.map Prod.fst).getLastD original = 0 then
          ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int)
        else 0 := by
  have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hlt
  generalize hR : ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) = R
  have := sum_steps_telescope
    (fun x => (if x ≠ original then
        (if original = 0 then (STORAGE_SET : Int) else sstoreResetCost fork) - sstoreReadCost fork
      else 0) - if original ≠ 0 ∧ x = 0 then R else 0)
    (fun current write =>
      (sstoreCost fork original current write.1 write.2 : Int) -
        (if write.2 then (COLD_STORAGE_ACCESS : Int) else 0) - sstoreReadCost fork -
        sstoreRefund fork original current write.1)
    (fun current ⟨new, cold⟩ => by
      simp only [sstoreCost_eq, sstoreRefund_eq, h, hg, hR, ite_true, ite_false]
      by_cases a : current = new <;> by_cases b : original = current <;>
        by_cases c : original = new <;> by_cases z : original = 0 <;>
        by_cases zc : current = 0 <;> by_cases zn : new = 0 <;> cases cold <;>
        simp_all <;> grind)
    original writes
  simpa using this

/-- From Glamsterdam, the state gas of a transaction's writes to a slot nets to at most one slot. -/
theorem sstore_state_net
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    -- Let `original` be the original value of the slot.
    (original : U256)
    -- Each write is a pair: the new value, and whether its access is cold.
    (writes : List (U256 × Bool)) :
    -- Sum over the writes, each of which meets the original value or the value of the write before.
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, _) =>
        -- A nonzero write to a slot zero now and at the start adds the state gas of a new slot.
        (sstoreStateGas fork original current new : Int) -
          -- A write that clears that slot again subtracts the state gas it refills.
          sstoreStateRefill fork original current new).sum =
      -- The sum is the state gas of a new slot when a zero original value ends nonzero.
      if original = 0 ∧ (writes.map Prod.fst).getLastD original ≠ 0 then
        (STORAGE_SET_STATE_GAS : Int)
      -- Otherwise the sum is zero.
      else 0 := by
  have := sum_steps_telescope
    (fun x => if original = 0 ∧ x ≠ 0 then (STORAGE_SET_STATE_GAS : Int) else 0)
    (fun current write =>
      (sstoreStateGas fork original current write.1 : Int) -
        sstoreStateRefill fork original current write.1)
    (fun current ⟨new, _⟩ => by
      simp only [sstoreStateGas_eq, sstoreStateRefill_eq, h, true_and]
      by_cases z : original = 0 <;> by_cases zc : current = 0 <;> by_cases zn : new = 0 <;>
        simp_all)
    original writes
  simpa using this

end EthLib.Execution.Evm
