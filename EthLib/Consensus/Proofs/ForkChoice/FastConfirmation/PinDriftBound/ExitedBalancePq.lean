module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.Band
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Reserved.Operations

/-!
# Proofs: pending deposits leave alone the balance of an exiting validator from PQ

From Electra, PQ included, `processPendingDeposits` keeps exiting non-withdrawable balances.

Source: [EIP-8530][eip-8530].

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- A pending deposit keeps the balance and validator at `i`, unless its key first finds `i`. -/
private theorem applyPendingDeposit_frame_any {s t : BeaconState preset fork}
    {deposit : PendingDeposit} (altair : .altair ≤ fork)
    (computed : applyPendingDeposit config checks s deposit = .ok t) {i : Nat}
    (inside : i < s.validators.data.size)
    (other : s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) ≠
      some i) :
    t.balances.data[i]? = s.balances.data[i]? ∧ t.validators.data[i]? = s.validators.data[i]? := by
  cases found : s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey)
    with
  | none =>
    refine ⟨DirectSafety.Apriori.Internal.applyPendingDeposit_absent_balances altair found
      computed inside, ?_⟩
    rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · rfl
    · rw [increaseBalance_validators raised]
    · rw [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push_lt inside,
        Array.getElem?_eq_getElem inside]
  | some position =>
    have ne : position ≠ i := fun same => other (same ▸ found)
    simp only [applyPendingDeposit, found, liftAccessor_ok, bind_ok_iff] at computed
    obtain ⟨index, indexOk, computed⟩ := computed
    have indexNat := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp indexOk)).2
    obtain ⟨within, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
    refine ⟨?_, rfl⟩
    simp only [BeaconState.putBalance]
    rw [Array.getElem?_set_ne]
    omega

/-- The status that the pass reads for a deposit is that of the first validator with its key. -/
private theorem depositTargetStatus_of_found_any {s : BeaconState preset fork} {next : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {i : Nat} {status : Bool × Bool}
    (found : s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) = some i)
    (ok : depositTargetStatus s next pubkey = .ok status) :
    ∃ v, s.validators.data[i]? = some v ∧
      status = (decide (v.exitEpoch < FAR_FUTURE_EPOCH), decide (v.withdrawableEpoch < next)) := by
  unfold depositTargetStatus at ok
  rw [found] at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨index, converted, w, read, rfl⟩ := ok
  obtain ⟨_, same⟩ := ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)
  exact ⟨w, same ▸ getValidator_eq_ok_iff.mp read, rfl⟩

/-- A pass keeps the balance and validator at `i` when `v` exits and is not yet withdrawable. -/
private theorem pass_exited_balance (altair : .altair ≤ fork) {i : Nat} {v : Validator}
    (exited : v.exitEpoch.toNat < 2 ^ 64 - 1) {nextEpoch : Epoch}
    (held : nextEpoch.toNat ≤ v.withdrawableEpoch.toNat) {stop : PendingDeposit → Bool}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        deposits = .ok pass →
      s.validators.data[i]? = some v →
      pass.1.state.balances.data[i]? = s.balances.data[i]? ∧
        pass.1.state.validators.data[i]? = some v
  | [], _, _, _, _, _, computed, at_i => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, at_i⟩
  | deposit :: rest, s, processed, count, postponed, pass, computed, at_i => by
    unfold passPendingDeposits at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, at_i⟩
    simp only [bind_ok_iff, pure, Except.pure] at computed
    obtain ⟨⟨exits, withdrawn⟩, statusOk, computed⟩ := computed
    dsimp only at computed
    have inside : i < s.validators.data.size := (Array.getElem?_eq_some_iff.mp at_i).1
    -- A deposit whose key first finds the position reads that it exits and is not withdrawn.
    have target (hit : s.validators.data.findIdx?
        (·.pubkey == depositRegistryKey fork deposit.pubkey) = some i) :
        exits = true ∧ withdrawn = false := by
      obtain ⟨w, wAt, same⟩ := depositTargetStatus_of_found_any hit (liftAccessor_ok.mp statusOk)
      rw [at_i] at wAt
      obtain rfl := Option.some.inj wAt
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ same
      refine ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega)),
        decide_eq_false fun below => ?_⟩
      have := UInt64.lt_iff_toNat_lt.mp below
      omega
    -- A deposit applied there is to another position, so it keeps this one.
    have applied {t : BeaconState preset fork}
        (step : applyPendingDeposit config checks s deposit = .ok t)
        (cond : exits = false ∨ withdrawn = true) :
        t.balances.data[i]? = s.balances.data[i]? ∧ t.validators.data[i]? = some v := by
      obtain ⟨kept, same⟩ := applyPendingDeposit_frame_any altair step inside fun hit => by
        obtain ⟨one, two⟩ := target hit
        rcases cond with c | c <;> simp [one, two] at c
      exact ⟨kept, same.trans at_i⟩
    split at computed
    · rename_i isWithdrawn
      obtain ⟨t, step, next, recurse, ret⟩ := bind_ok_iff.mp computed |>.imp fun _ =>
        And.imp_right bind_ok_iff.mp
      obtain rfl := (Except.ok.inj ret)
      obtain ⟨one, at_t⟩ := applied step (.inr isWithdrawn)
      obtain ⟨two, final⟩ := pass_exited_balance altair exited held recurse at_t
      exact ⟨two.trans one, final⟩
    split at computed
    · obtain ⟨next, recurse, ret⟩ := bind_ok_iff.mp computed
      obtain rfl := (Except.ok.inj ret)
      have final := pass_exited_balance altair exited held recurse at_i
      exact final
    rename_i notExits
    obtain ⟨total, -, rest⟩ := bind_ok_iff.mp computed
    split at rest
    · obtain rfl := (Except.ok.inj rest)
      exact ⟨rfl, at_i⟩
    obtain ⟨t, step, next, recurse, ret⟩ := bind_ok_iff.mp rest |>.imp fun _ =>
      And.imp_right bind_ok_iff.mp
    obtain rfl := (Except.ok.inj ret)
    obtain ⟨one, at_t⟩ := applied step (.inl (by simpa using notExits))
    obtain ⟨two, final⟩ := pass_exited_balance altair exited held recurse at_t
    exact ⟨two.trans one, final⟩

/-- From Electra, PQ included, pending deposits keep an exiting non-withdrawable balance.

This extends `processPendingDeposits_exited_balance` to PQ. -/
theorem processPendingDeposits_exited_balance_of_electra {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    {i : Nat} {v : Validator} (found : state.validators.data[i]? = some v)
    (exited : v.exitEpoch.toNat < 2 ^ 64 - 1)
    (held : (getCurrentEpoch state).toNat < v.withdrawableEpoch.toNat) :
    after.balances.data[i]? = state.balances.data[i]? := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, availableOk,
    finalizedOk, passed, -, balances, -, -⟩ :=
    processPendingDeposits_pass computed
  have next := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [balances]
  exact (pass_exited_balance (Nat.le_trans (by decide) electra) exited (by omega) passed
    found).1

end EthLib.Consensus
