-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Evm.Call.TransientStorageAway
import EthLib.Execution.Proofs.Evm.Call.Reads

/-!
# Vouch writes of one EVM step

A successful [VOUCH][vouch] writes for the account whose storage the code uses.

[vouch]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#vouch
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open State State.TransactionState

/-- A write to one account and key, including a clear when the value is zero. -/
structure VouchWrite where
  account : Address
  key : Bytes32
  value : U256

/-- Search surviving writes from newest to oldest, falling back to the entry value. -/
def latestVouch (a : Address) (k : Bytes32) (entry : U256) : List VouchWrite → U256
  | [] => entry
  | w :: ws => if a = w.account ∧ k = w.key then w.value else latestVouch a k entry ws

/-- Later writes take precedence over the writes of the earlier part of a run. -/
theorem latestVouch_append (a : Address) (k : Bytes32) (entry : U256)
    (later earlier : List VouchWrite) :
    latestVouch a k entry (later ++ earlier) =
      latestVouch a k (latestVouch a k entry earlier) later := by
  induction later with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, latestVouch, ih]

/-- Writes to other accounts or keys leave this slot unchanged. -/
theorem latestVouch_of_miss {a : Address} {k : Bytes32} {ws : List VouchWrite}
    (entry : U256) (miss : ∀ w ∈ ws, a ≠ w.account ∨ k ≠ w.key) :
    latestVouch a k entry ws = entry := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have other := miss w List.mem_cons_self
    rw [latestVouch, ite_eq_right (fun h => other.elim (· h.1) (· h.2))]
    exact ih fun x hx => miss x (List.mem_cons_of_mem _ hx)

/-- A write determines the slot until the next surviving write to the same account and key. -/
theorem latestVouch_of_last {a : Address} {k : Bytes32} {later : List VouchWrite}
    (entry value : U256) (earlier : List VouchWrite)
    (miss : ∀ w ∈ later, a ≠ w.account ∨ k ≠ w.key) :
    latestVouch a k entry (later ++ { account := a, key := k, value } :: earlier) = value := by
  rw [latestVouch_append, latestVouch_of_miss _ miss, latestVouch, ite_eq_left ⟨rfl, rfl⟩]

variable {fork : Fork} {Meter : Type} {f g : Evm fork Meter}

/-- Read the opcode and operands of a step that gives the next frame. -/
def stepVouches (evm : Evm fork Meter) : List VouchWrite :=
  if h : evm.pc < evm.code.size then
    if Op.ofByte fork evm.code[evm.pc] = some .vouch then
      match evm.stack.val with
      | key :: value :: _ =>
        [{ account := evm.message.currentTarget, key := U256.toBeBytes key, value }]
      | _ => []
    else []
  else []

private def KeepsVouches (f g : Evm fork Meter) : Prop :=
  ∀ a k, g.state.getVouchStorage a k = f.state.getVouchStorage a k

private theorem keeps_static (h : StaticStep f g) : KeepsVouches f g := by
  intro a k
  rw [h.tracker.rest]
  rfl

variable [GasMeter Meter]

private theorem keeps_sstore (h : sstoreStep f = .ok g) : KeepsVouches f g := by
  obtain ⟨-, k, _, _, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c : StaticStep f e2 := .of_sameContext ((popWord_sameContext h1).trans
    (popWord_sameContext h2))
  have reads := (staticStep_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)).trans
    (staticStep_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes k))
  rcases h with ⟨_, e5, _, h4, h5, -, write, rfl⟩ | ⟨_, -, rfl⟩
  · have paid : StaticStep e2 e5 :=
      ((reads.trans (staticStep_refillSlotStateGas _ _ _ _)).trans
        (.of_sameContext (chargeGas_sameContext h4))).trans (staticStep_chargeSlotStateGas h5)
    exact fun a k => (getVouchStorage_setStorage (Base.mapError_ok_iff.mp write) a k).trans
      (keeps_static (c.trans paid) a k)
  · exact keeps_static ((c.trans reads).trans (staticStep_exceptionalHalt _ _))

private theorem keeps_ordinary {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (other : op ≠ .vouch) (selected : instruction fork op = some run)
    (h : run f = .ok g) : KeepsVouches f g := by
  apply instruction_cases selected <;> intro hf
  · exact keeps_static (.of_sameContext (stackOnlyStep_sameContext hf h))
  · exact keeps_static (.of_sameContext (controlFlowStep_sameContext hf h))
  · exact keeps_static (.of_sameContext (memoryDataStep_sameContext hf h))
  · exact keeps_static (staticStep_returnOpStep hf h)
  · exact keeps_static (.of_sameContext (environmentStep_sameContext hf h))
  · exact keeps_static (staticStep_accountStep hf h)
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact keeps_static (staticStep_sloadStep h)
    case sstore => subst hf; exact keeps_sstore h
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;> cases hf
    · exact keeps_static (.of_sameContext (tloadStep_sameContext h))
    · obtain ⟨⟨x, _⟩, hx, rest⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨v, tail⟩, hv, -⟩ := Base.bind_ok_iff.mp rest
      have stack : f.stack.val = x :: v :: tail.stack.val := by
        rw [(popWord_eq_ok hx).1, (popWord_eq_ok hv).1]
      intro a k
      simp only [getVouchStorage, tstoreStep_vouchStorage stack h]
    · exact absurd rfl other
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    exact fun _ _ => by rw [hs]
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, paid, -, hp, -, -, ⟨_, done⟩ | ⟨_, rfl⟩⟩ := selfdestructStep_eq_ok h
    · intro a k
      rw [← keeps_static hp a k]
      simp only [getVouchStorage, vouchStorage_finishSelfdestruct done]
    · exact keeps_static (hp.trans (staticStep_exceptionalHalt _ _))
  · by_cases ha : op = .approve
    · subst op
      simp only [frameStep] at hf
      split at hf <;> cases hf
      have eq := rel_approveStep (P := fun s t => t.vouchStorage = s.vouchStorage)
        (fun _ => rfl) (fun ab bc => bc.trans ab)
        (fun h => vouchStorage_modifyState h) (fun h => vouchStorage_modifyState h) h
      intro a k
      simp only [getVouchStorage, eq]
    · exact keeps_static (.of_sameContext (frameStep_sameContext hf ha h))
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨-, word, _, _, _, paid, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
    obtain ⟨_, eq⟩ := selfDelegateState_eq paid.state paid.message.currentTarget
      (toAddressMasked word)
    intro a k
    rw [← keeps_static (.of_sameContext ((popWord_sameContext h1).trans
      ((chargeGas_sameContext h2).trans (chargeGas_sameContext h3)))) a k]
    rw [eq]
    rfl

private def launch : StepResult fork Meter → TransactionState
  | .next evm | .child evm _ _ => evm.state

private theorem vouchStorage_message {op : Op} {r : StepResult fork Meter}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (sel : messageInstruction fork op = some run) (h : run f = .ok r) :
    (launch r).vouchStorage = f.state.vouchStorage := by
  rcases messageInstruction_eq_some sel with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have call := h
    rw [callStep_eq] at call
    obtain ⟨⟨_, _⟩, pop, -⟩ := Base.bind_ok_iff.mp call
    have st := state_callStep pop h
    cases r <;> dsimp only [launch] at st ⊢
    case' next =>
      rcases st with ⟨-, -, hs, -⟩ | ⟨hs, -⟩ | hs <;> rw [hs]
      · rfl
    case' child => rw [st]
    all_goals split <;> rfl
  · obtain ⟨run, sent⟩ := createStepUsing_run h
    rw [← run.sameContext.state]
    rcases state_launchCreate sent with ⟨-, _, rfl, hs⟩ | ⟨-, -, -, _, -, rest⟩
    · simp only [launch, hs]
      rfl
    · cases r <;> dsimp only [launch] at rest ⊢
      · rcases rest with ⟨hs, -⟩ | ⟨-, hi⟩
        · rw [hs]; rfl
        · exact (vouchStorage_modifyState hi).trans rfl
      · exact (vouchStorage_modifyState rest.2).trans rfl

/-- Launching a call or creation preserves all vouches, including those of the caller. -/
theorem vouchStorage_step_child {message : Message fork} {resume}
    (h : step fork f = .ok (.child g message resume)) :
    g.state.vouchStorage = f.state.vouchStorage := by
  rcases step_eq_ok_iff.mp h with ⟨-, he⟩ | ⟨-, _, -, -, ⟨_, _, -, -, he⟩ | ⟨_, -, hm, hr⟩⟩
  · cases he
  · cases he
  · exact vouchStorage_message hm hr

/-- Only a decoded VOUCH can change a vouch in a step to the next frame. -/
theorem getVouchStorage_step_next (h : step fork f = .ok (.next g)) (a : Address) (k : Bytes32) :
    g.state.getVouchStorage a k =
      latestVouch a k (f.state.getVouchStorage a k) (stepVouches f) := by
  rcases step_eq_ok_iff.mp h with ⟨past, he⟩ |
    ⟨within, op, decoded, -, ⟨run, _, sel, ran, he⟩ | ⟨_, -, hm, hr⟩⟩
  · cases he
    simp only [stepVouches, Nat.not_lt.mpr past, ↓reduceDIte, latestVouch]
    rfl
  · cases he
    by_cases hv : op = .vouch
    · subst op
      have active : .hegota ≤ fork := since_le_of_ofByte_eq_some decoded
      simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
        environmentStep, accountStep, storageStep, transientStorageStep, active, HOrElse.hOrElse,
        OrElse.orElse, Option.orElse] at sel
      subst run
      obtain ⟨⟨x, _⟩, hx, rest⟩ := Base.bind_ok_iff.mp ran
      obtain ⟨⟨v, tail⟩, hval, -⟩ := Base.bind_ok_iff.mp rest
      have stack : f.stack.val = x :: v :: tail.stack.val := by
        rw [(popWord_eq_ok hx).1, (popWord_eq_ok hval).1]
      simp only [stepVouches, within, ↓reduceDIte, decoded, ↓reduceIte, stack, latestVouch]
      split
      · rename_i same
        rw [same.1, same.2]
        exact vouchStep_getVouchStorage stack ran
      · rename_i different
        apply vouchStep_getVouchStorage_of_ne stack ran
        by_cases ha : a = f.message.currentTarget
        · exact .inr fun hk => different ⟨ha, hk⟩
        · exact .inl ha
    · rw [keeps_ordinary hv sel ran a k]
      simp [stepVouches, within, decoded, hv, latestVouch]
  · have eq : g.state.vouchStorage = f.state.vouchStorage := vouchStorage_message hm hr
    have hv : op ≠ .vouch := by
      rintro rfl
      cases hm
    simp only [getVouchStorage, eq]
    simp [stepVouches, within, decoded, hv, latestVouch]

end EthLib.Execution.Evm
