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
[eip8038]: https://eips.ethereum.org/EIPS/eip-8038#sstore-pricing
[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#gas-accounting-for-sstore-opcode-level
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

/-- From Istanbul, the clear refunds of a transaction's writes to one slot net to at most one.

They net to one refund when a nonzero slot ends at zero, and to nothing otherwise.

A write that clears the slot adds the refund, and a write that sets it again takes it back. -/
theorem sstore_clear_net (h : fork ≥ .istanbul) (original : U256) (writes : List (U256 × Bool)) :
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, _) =>
        let case := sstoreCase fork original current new
        (if case.clears then ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) else 0) -
          if case.unclears then ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int) else 0).sum =
      if original ≠ 0 ∧ (writes.map Prod.fst).getLastD original = 0 then
        ((gasSchedule fork).REFUND_STORAGE_CLEAR : Int)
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

/-- From Glamsterdam, the charges and refunds of a transaction's writes to one slot net out.

Beyond the accesses, they pay the write price once if the last value is not the original.

They give back one refund to clear a slot if a nonzero slot ends at zero.

Each write is a pair: the new value, and whether its access is cold. -/
theorem sstore_net (h : fork ≥ .glamsterdam) (original : U256) (writes : List (U256 × Bool)) :
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, cold) =>
        (sstoreCost fork original current new cold : Int) - sloadCost fork cold -
          sstoreRefund fork original current new).sum =
      (if (writes.map Prod.fst).getLastD original ≠ original then (STORAGE_WRITE : Int) else 0) -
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

/-- From Istanbul to BPO5, the charges and refunds of a transaction's writes to one slot net out.

Beyond a read each, and a surcharge for each cold access, they pay at most one price.

It is the price to set or reset the slot, less a read, if the last value is not the original.

They give back one refund to clear a slot if a nonzero slot ends at zero. -/
theorem sstore_net_of_lt_glamsterdam (h : fork ≥ .istanbul) (hlt : fork < .glamsterdam)
    (original : U256)
    -- Each write is a pair: the new value, and whether its access is cold.
    (writes : List (U256 × Bool)) :
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, cold) =>
        (sstoreCost fork original current new cold : Int) -
          (if cold then (COLD_STORAGE_ACCESS : Int) else 0) - sstoreReadCost fork -
          sstoreRefund fork original current new).sum =
      (if (writes.map Prod.fst).getLastD original ≠ original then
          (if original = 0 then (STORAGE_SET : Int) else sstoreResetCost fork) -
            sstoreReadCost fork
        else 0) -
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

/-- From Glamsterdam, the state gas of a transaction's writes to one slot nets to at most one slot.

Net of the refills, it is the state gas of a new slot when a zero slot ends nonzero, else zero.

A write that fills a zero slot charges it, and a write that clears that slot again refills it. -/
theorem sstore_state_net (h : fork ≥ .glamsterdam) (original : U256)
    (writes : List (U256 × Bool)) :
    (((original :: writes.map Prod.fst).zip writes).map fun (current, new, _) =>
        (sstoreStateGas fork original current new : Int) -
          sstoreStateRefill fork original current new).sum =
      if original = 0 ∧ (writes.map Prod.fst).getLastD original ≠ 0 then
        (STORAGE_SET_STATE_GAS : Int)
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
