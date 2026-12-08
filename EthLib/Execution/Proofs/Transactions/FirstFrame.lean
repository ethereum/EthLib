module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: what a first frame that starts is made of

A creation and a call each have one lemma that inverts a successful preparation of the frame.

Proofs about the first frame start from them instead of the steps of the preparation.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (NEW_ACCOUNT_STATE_GAS)
open EthLib.Execution.State (EMPTY_ACCOUNT TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {chainId : Nat} {message : Message fork}
  {state : TransactionState} {substate : Substate} {auths : List Authorization}
  {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}

/-- A charge that runs only when `c` holds, under an error map, then the rest of the preparation.

A success gives the meter after the charge, stated on the charge itself. -/
private theorem ite_mapError_bind_eq_ok {c : Prop} [Decidable c] {α β ε ε' : Type} {f : ε → ε'}
    {x : Except ε α} {a : α} {k : α → Except ε' β} {r : β}
    (h : (if c then x.mapError f >>= k else pure a >>= k) = .ok r) :
    ∃ b, (if c then x = .ok b else b = a) ∧ k b = .ok r := by
  split at h
  · rename_i hc
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    exact ⟨b, by simpa only [hc, ↓reduceIte] using mapError_ok_iff.mp hb, h⟩
  · rename_i hc
    exact ⟨a, by simp only [hc, ↓reduceIte], h⟩

/-- A creation that starts its first frame reads its address, which holds no code and no nonce.

The frame runs the message with the substate given and no refund. -/
theorem prepareFirstFrame_create_eq_ok (htarget : message.target = none)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- No code and no nonce is at the address, by EIP-684.
    (state.recordAccountRead message.currentTarget).accountDeployable message.currentTarget =
      true ∧
    ∃ meter : Meter,
      -- From Glamsterdam, the meter pays the state gas of an account empty before the transaction.
      (if fork ≥ .glamsterdam ∧ (state.recordAccountRead message.currentTarget).getPreStateAccount
          message.currentTarget = EMPTY_ACCOUNT then
        GasMeter.chargeState (GasMeter.start message.gas message.reservoir)
          NEW_ACCOUNT_STATE_GAS = .ok meter
      else meter = GasMeter.start message.gas message.reservoir) ∧
      first = .ofMeter message (state.recordAccountRead message.currentTarget) substate 0
        meter := by
  unfold prepareFirstFrame at h
  rw [htarget] at h
  dsimp only at h
  split at h
  · rename_i deployable
    obtain ⟨meter, hmeter, h⟩ := ite_mapError_bind_eq_ok h
    cases h
    exact ⟨deployable, meter, hmeter, rfl⟩
  · cases h

/-- A call that starts its first frame applies its authorizations, then reads its recipient.

The frame runs the code of the recipient, or of its delegate when that code names one. -/
theorem prepareFirstFrame_call_eq_ok {target : Address} (htarget : message.target = some target)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    ∃ done : Delegations Meter,
      applyAuthorizations fork chainId state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir) paid auths = .ok done ∧
    ∃ (read : TransactionState) (meter : Meter) (code : ByteArray),
      -- A call that moves ether reads its recipient first.
      read = (if message.value ≠ 0 then done.state.recordAccountRead target else done.state) ∧
      -- From Glamsterdam, a call that moves ether to an account not alive pays its state gas.
      (if fork ≥ .glamsterdam ∧ message.value ≠ 0 ∧ !read.isAccountAlive target then
        GasMeter.chargeState (GasMeter.commit done.meter) NEW_ACCOUNT_STATE_GAS = .ok meter
      else meter = GasMeter.commit done.meter) ∧
      -- The recipient holds `code`.
      (read.recordAccountRead target).getCode
        ((read.recordAccountRead target).getAccount target).codeHash = .ok code ∧
      -- With no delegate, the frame runs `code`, with the accessed addresses and refund of `done`.
      --
      -- A protocol verifier from Hegotá names no delegate.
      ((if fork ≥ .pectra ∧ !isProtocolVerifier fork target then delegatedAddress fork code
          else none) = none ∧
        first = .ofMeter { message with code } (read.recordAccountRead target)
          { substate with accessedAddresses := done.accessed } done.refund meter ∨
      ∃ (delegate : Address) (meter' : Meter) (code' : ByteArray),
        -- From Pectra, `code` can be a delegation indicator that names `delegate`.
        (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then delegatedAddress fork code
          else none) = some delegate ∧
        -- From Glamsterdam, the access to the delegate is paid.
        (if fork ≥ .glamsterdam then
          GasMeter.charge meter (accountAccessCost fork (delegate ∉ done.accessed)) = .ok meter'
        else meter' = meter) ∧
        -- The delegate holds `code'`, which the frame runs with no precompile.
        ((read.recordAccountRead target).recordAccountRead delegate).getCode
          (((read.recordAccountRead target).recordAccountRead delegate).getAccount
            delegate).codeHash = .ok code' ∧
        first = .ofMeter
          { message with code := code', codeAddress := some delegate, disablePrecompiles := true }
          ((read.recordAccountRead target).recordAccountRead delegate)
          { substate with accessedAddresses := done.accessed.insert delegate } done.refund
          meter') := by
  unfold prepareFirstFrame at h
  split at h
  · rename_i hnone
    cases htarget.symm.trans hnone
  rename_i target' htarget'
  obtain rfl : target' = target := Option.some.inj (htarget'.symm.trans htarget)
  dsimp only at h
  obtain ⟨done, hdone, h⟩ := bind_ok_iff.mp h
  obtain ⟨meter, hmeter, h⟩ := ite_mapError_bind_eq_ok h
  obtain ⟨code, hcode, h⟩ := bind_ok_iff.mp h
  refine ⟨done, hdone, _, meter, code, rfl, hmeter, mapError_ok_iff.mp hcode, ?_⟩
  generalize (if fork ≥ .pectra ∧ !isProtocolVerifier fork target' then delegatedAddress fork code
    else none) = delegate at h ⊢
  rcases delegate with _ | delegate
  · cases h
    exact .inl ⟨rfl, rfl⟩
  · dsimp only at h
    obtain ⟨meter', hmeter', h⟩ := ite_mapError_bind_eq_ok h
    obtain ⟨code', hcode', h⟩ := bind_ok_iff.mp h
    cases h
    exact .inr ⟨delegate, meter', code', rfl, hmeter', mapError_ok_iff.mp hcode', rfl⟩

/-- The first frame of a message keeps the transaction of the message. -/
theorem txEnv_prepareFirstFrame
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.message.txEnv = message.txEnv := by
  cases htarget : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    rfl
  | some _ =>
    obtain ⟨_, -, _, _, _, -, -, -, ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ :=
      prepareFirstFrame_call_eq_ok htarget h <;>
    rfl

/-- The first frame of a message runs at the address of the message. -/
theorem currentTarget_prepareFirstFrame
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.message.currentTarget = message.currentTarget := by
  cases htarget : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    rfl
  | some _ =>
    obtain ⟨_, -, _, _, _, -, -, -, ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ :=
      prepareFirstFrame_call_eq_ok htarget h <;>
    rfl

end EthLib.Execution.Transactions
