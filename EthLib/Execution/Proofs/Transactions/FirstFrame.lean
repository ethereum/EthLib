module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: what a first frame that starts is made of

A creation and a call each have a run of the preparation of their first frame.

A run holds the value of each step of that preparation with its fact.

Proofs about the first frame start from them instead of the steps of the preparation.

A creation at an address with code or a nonce fails to start, by EIP-684.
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

/-- A charge that runs only when `c` holds, under an error map, then the rest of the preparation.

Given the meter after the charge, stated on the charge itself, the rest runs from that meter. -/
private theorem ite_mapError_bind_of_ok {c : Prop} [Decidable c] {α β ε ε' : Type} {f : ε → ε'}
    {x : Except ε α} {a b : α} {k : α → Except ε' β} (h : if c then x = .ok b else b = a) :
    (if c then x.mapError f >>= k else pure a >>= k) = k b := by
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte, h]
    rfl
  · rename_i hc
    simp only [hc, ↓reduceIte, h]
    rfl

/-- The fact that the message is a creation and the check of EIP-684, then the meter with its fact.

It takes every input of the step, even those that a creation never reads. -/
structure FirstFrameCreateRun (chainId : Nat) (message : Message fork) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address) where
  /-- The message is a creation. -/
  targetOk : message.target = none
  /-- At every fork, the created address holds no code and no nonce, by EIP-684. -/
  deployable :
    -- The check reads the state after the read of the created address, which EIP-7928 records.
    (state.recordAccountRead message.currentTarget).accountDeployable message.currentTarget = true
  /-- The fresh meter, after the state gas of a new account when that gas is charged. -/
  meter : Meter
  /-- From Glamsterdam, the state gas of a new account is charged from the fresh meter. -/
  meterOk :
    -- It is charged when the account at the created address was empty before the transaction.
    --
    -- Otherwise, and before Glamsterdam, the meter is the fresh meter of the message.
    if fork ≥ .glamsterdam ∧ (state.recordAccountRead message.currentTarget).getPreStateAccount
        message.currentTarget = EMPTY_ACCOUNT then
      GasMeter.chargeState (GasMeter.start message.gas message.reservoir) NEW_ACCOUNT_STATE_GAS =
        .ok meter
    else meter = GasMeter.start message.gas message.reservoir

/-- The first frame of a creation, which runs the message at the created address. -/
abbrev FirstFrameCreateRun.result {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address}
    (run : FirstFrameCreateRun (Meter := Meter) chainId message state substate auths paid) :
    FirstFrame fork Meter :=
  -- The frame starts from the state of the read of the created address, with the meter of the run.
  --
  -- It takes the substate given and no refund.
  .ofMeter message (state.recordAccountRead message.currentTarget) substate 0 run.meter

/-- A creation that starts its first frame gives a run whose result is the frame it returns. -/
theorem prepareFirstFrame_create_steps (htarget : message.target = none)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    ∃ run : FirstFrameCreateRun chainId message state substate auths paid,
      first = run.result := by
  unfold prepareFirstFrame at h
  rw [htarget] at h
  -- The local definitions of the preparation unfold, so the check of EIP-684 is the first step.
  dsimp only at h
  split at h
  · rename_i deployable
    obtain ⟨meter, meterOk, h⟩ := ite_mapError_bind_eq_ok h
    cases h
    exact ⟨⟨htarget, deployable, meter, meterOk⟩, rfl⟩
  · cases h

/-- The first frame of a creation runs at an address with nonce 0, by EIP-684. -/
theorem prepareFirstFrame_create_nonce (htarget : message.target = none)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    (first.state.getAccount first.message.currentTarget).nonce = 0 := by
  obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
  exact State.TransactionState.nonce_eq_zero_of_accountDeployable run.deployable

/-- Given a run, the preparation of the creation succeeds and returns its result. -/
theorem prepareFirstFrame_create_eq_result
    (run : FirstFrameCreateRun (Meter := Meter) chainId message state substate auths paid) :
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok run.result := by
  obtain ⟨htarget, deployable, meter, meterOk⟩ := run
  unfold prepareFirstFrame
  rw [htarget]
  -- The local definitions of the preparation unfold.
  dsimp only
  -- The check of EIP-684 passes.
  simp only [deployable, ↓reduceIte]
  -- The charge of the state gas, if it runs, gives the meter of the run.
  rw [ite_mapError_bind_of_ok meterOk]
  rfl

/-- Only an indicator that names the default account can change at frame entry. -/
theorem firstFrameCode_eq_of_ne_default {code : ByteArray}
    (h : delegatedAddress fork code ≠ some FrameTransactions.DEFAULT_ACCOUNT)
    (framed : Bool) (target : Address) :
    firstFrameCode fork framed target code = code := by
  unfold firstFrameCode
  split
  · rename_i active
    have keyed := active.2.2
    simp only [isKeyedCode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at keyed
    exact (h (keyed.2.symm ▸ delegatedAddress_ecdsaDisabledIndicator keyed.1 _)).elim
  · rfl

/-- Empty code remains empty at frame entry. -/
theorem firstFrameCode_empty (fork : Fork) (framed : Bool) (target : Address) :
    firstFrameCode fork framed target .empty = .empty := by
  unfold firstFrameCode
  split <;> rfl

/-- A nonempty first frame requires a nonempty recipient code before resolution. -/
theorem size_ne_zero_of_firstFrameCode {code : ByteArray} {framed : Bool} {target : Address}
    (h : (firstFrameCode fork framed target code).size ≠ 0) : code.size ≠ 0 := by
  unfold firstFrameCode at h
  split at h
  · exact (h rfl).elim
  · exact h

/-- A creation at an address with code or a nonce fails to start, at every fork, by EIP-684.

The error comes with the state after the read of the created address. -/
theorem prepareFirstFrame_create_of_accountDeployable_eq_false (htarget : message.target = none)
    (hcollision : state.accountDeployable message.currentTarget = false) :
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (.addressCollision message.currentTarget,
        state.recordAccountRead message.currentTarget) := by
  unfold prepareFirstFrame
  rw [htarget]
  -- The local definitions unfold, so the read of the created address and the check come first.
  dsimp only
  -- The read of the created address leaves its account, so the check of EIP-684 fails.
  have hread : (state.recordAccountRead message.currentTarget).accountDeployable
      message.currentTarget = false := hcollision
  simp only [hread, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The fact that the message is a call, then each value that prepares its frame with its fact. -/
structure FirstFrameCallRun (chainId : Nat) (message : Message fork) (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address)
    (target : Address) where
  /-- The message is a call to the recipient. -/
  targetOk : message.target = some target
  /-- What the authorizations leave. -/
  done : Delegations Meter
  /-- At every fork, the authorizations succeed from the state before the call. -/
  doneOk :
    -- From Pectra a set code transaction carries them, by EIP-7702.
    --
    -- Without any, the fold keeps all as it was.
    --
    -- They start from the accessed addresses of the substate.
    --
    -- The meter starts from the gas and the reservoir of the message.
    applyAuthorizations fork chainId state substate.accessedAddresses
      (GasMeter.start message.gas message.reservoir) paid auths = .ok done
  /-- The state after the authorizations, and the read of the recipient if the call moves ether. -/
  read : TransactionState
  /-- At every fork, a call that moves ether reads its recipient after the authorizations. -/
  readOk :
    -- Any other call keeps the state after the authorizations.
    read = if message.value ≠ 0 then done.state.recordAccountRead target else done.state
  /-- The meter after the authorizations are committed and the state gas, if any, is charged. -/
  meter : Meter
  /-- From Glamsterdam, the state gas of a new account is charged from the committed meter. -/
  meterOk :
    -- By EIP-2780, a call that moves ether pays it when its recipient is not alive in that state.
    --
    -- Otherwise, and before Glamsterdam, the meter is the committed meter of the authorizations.
    if fork ≥ .glamsterdam ∧ message.value ≠ 0 ∧ !read.isAccountAlive target then
      GasMeter.chargeState (GasMeter.commit done.meter) NEW_ACCOUNT_STATE_GAS = .ok meter
    else meter = GasMeter.commit done.meter
  /-- The code of the recipient. -/
  code : ByteArray
  /-- At every fork, the read of the code of the recipient succeeds. -/
  codeOk :
    -- It records a read of the recipient after the authorizations, even for a call without value.
    --
    -- It then reads the code that the account of the recipient names.
    (read.recordAccountRead target).getCode
      ((read.recordAccountRead target).getAccount target).codeHash = .ok code
  /-- The delegate that the code of the recipient names, if any. -/
  delegate : Option Address
  /-- After a frame swaps in empty code for native execution, an indicator names its delegate. -/
  delegateOk :
    -- Before Pectra no code names one, and from Hegotá a protocol verifier names none.
    --
    -- A keyed account runs the default code in a frame and follows no delegate there.
    (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
      delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target code)
      else none) = delegate
  /-- The meter after the access to the delegate, unconstrained without a delegate. -/
  charged : Meter
  /-- From Glamsterdam, the access to a named delegate is charged. -/
  chargedOk : ∀ address, delegate = some address →
    -- The charge starts from the meter after the state gas, which follows the authorizations.
    --
    -- By EIP-2780 it is cold unless the delegate is among the accessed addresses after them.
    --
    -- Those are the substate's accessed addresses and each authority whose signature was recovered.
    --
    -- Before Glamsterdam the access is free, so the meter stays the meter after the state gas.
    if fork ≥ .glamsterdam then
      GasMeter.charge meter (accountAccessCost fork (.of address done.accessed)) = .ok charged
    else charged = meter
  /-- The code of the delegate, unconstrained without a delegate. -/
  delegateCode : ByteArray
  /-- From Pectra, the read of the code of a named delegate succeeds. -/
  delegateCodeOk : ∀ address, delegate = some address →
    -- It records the delegate in the state of the read of the code of the recipient, then reads.
    ((read.recordAccountRead target).recordAccountRead address).getCode
      (((read.recordAccountRead target).recordAccountRead address).getAccount address).codeHash =
      .ok delegateCode

/-- The first frame of a call, from the recipient or from its delegate. -/
abbrev FirstFrameCallRun.result {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {target : Address}
    (run : FirstFrameCallRun (Meter := Meter) chainId message state substate auths paid target) :
    FirstFrame fork Meter :=
  match run.delegate with
  | none =>
    -- The first frame takes the code of the recipient, or empty code for native execution.
    --
    -- It takes the accessed addresses and the refund of the authorizations.
    .ofMeter { message with
        code := firstFrameCode fork message.txEnv.frame.isSome target run.code }
      (run.read.recordAccountRead target)
      { substate with accessedAddresses := run.done.accessed } run.done.refund run.meter
  | some address =>
    -- The frame runs the code of the delegate with no precompile, from the meter after its access.
    --
    -- It starts from the state of the read of that code, and the delegate joins the addresses.
    .ofMeter
      { message with
        code := run.delegateCode, codeAddress := some address, disablePrecompiles := true }
      ((run.read.recordAccountRead target).recordAccountRead address)
      { substate with accessedAddresses := run.done.accessed.insert address } run.done.refund
      run.charged

/-- A property holds after the read of the recipient if it holds after the authorizations.

It must also hold after them with a read of the recipient. -/
@[elab_as_elim]
theorem FirstFrameCallRun.read_of {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {target : Address} {P : TransactionState → Prop}
    (run : FirstFrameCallRun (Meter := Meter) chainId message state substate auths paid target)
    (recorded : P (run.done.state.recordAccountRead target)) (kept : P run.done.state) :
    P run.read := by
  rw [run.readOk]
  split
  · exact recorded
  · exact kept

/-- A property holds for the first frame of a run if it holds for each frame the run can start. -/
@[elab_as_elim]
theorem FirstFrameCallRun.result_of {chainId : Nat} {message : Message fork}
    -- The inputs of the preparation, the recipient `target` and a property `P` of a frame.
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {target : Address} {P : FirstFrame fork Meter → Prop}
    -- A run of the preparation of the first frame of a call to `target`.
    (run : FirstFrameCallRun (Meter := Meter) chainId message state substate auths paid target)
    -- When the code of the recipient names no delegate, `P` holds for the frame of that code.
    (recipient : (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
        delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target run.code)
        else none) = none →
      P (.ofMeter { message with
          code := firstFrameCode fork message.txEnv.frame.isSome target run.code }
        (run.read.recordAccountRead target)
        { substate with accessedAddresses := run.done.accessed } run.done.refund run.meter))
    -- When the run and, from Pectra, the code name a delegate, `P` holds for its frame.
    (delegated : ∀ address, run.delegate = some address →
      (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
        delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target run.code)
        else none) = some address →
      P (.ofMeter
        { message with
          code := run.delegateCode, codeAddress := some address, disablePrecompiles := true }
        ((run.read.recordAccountRead target).recordAccountRead address)
        { substate with accessedAddresses := run.done.accessed.insert address } run.done.refund
        run.charged)) :
    -- The property holds for the first frame of the run.
    P run.result := by
  unfold FirstFrameCallRun.result
  -- The fact of the delegate gives what the code of the recipient names.
  cases named : run.delegate with
  | none => exact recipient (run.delegateOk.trans named)
  | some address => exact delegated address named (run.delegateOk.trans named)

/-- A call that starts its first frame gives a run whose result is the frame it returns. -/
theorem prepareFirstFrame_call_steps {target : Address} (htarget : message.target = some target)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    ∃ run : FirstFrameCallRun chainId message state substate auths paid target,
      first = run.result := by
  unfold prepareFirstFrame at h
  split at h
  · rename_i hnone
    cases htarget.symm.trans hnone
  rename_i target' htarget'
  obtain rfl : target' = target := Option.some.inj (htarget'.symm.trans htarget)
  -- The local definitions of the preparation unfold, so each step is one bind.
  dsimp only at h
  obtain ⟨done, doneOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨meter, meterOk, h⟩ := ite_mapError_bind_eq_ok h
  obtain ⟨code, codeOk, h⟩ := bind_ok_iff.mp h
  generalize delegateOk : (if fork ≥ .pectra ∧ !isProtocolVerifier fork target' then
    delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target' code)
    else none) = delegate at h
  rcases delegate with _ | delegate
  · cases h
    -- Without a delegate, the meter and the code of the recipient stand in for those of a delegate.
    exact ⟨⟨htarget, done, doneOk, _, rfl, meter, meterOk, code, mapError_ok_iff.mp codeOk, none,
      delegateOk, meter, nofun, code, nofun⟩, rfl⟩
  · dsimp only at h
    obtain ⟨charged, chargedOk, h⟩ := ite_mapError_bind_eq_ok h
    obtain ⟨delegateCode, delegateCodeOk, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨⟨htarget, done, doneOk, _, rfl, meter, meterOk, code, mapError_ok_iff.mp codeOk,
      some delegate, delegateOk, charged, fun _ named => by cases named; exact chargedOk,
      delegateCode, fun _ named => by cases named; exact mapError_ok_iff.mp delegateCodeOk⟩, rfl⟩

/-- Given a run, the preparation of the call succeeds and returns its result. -/
theorem prepareFirstFrame_call_eq_result {target : Address}
    (run : FirstFrameCallRun (Meter := Meter) chainId message state substate auths paid target) :
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok run.result := by
  obtain ⟨htarget, done, doneOk, read, readOk, meter, meterOk, code, codeOk, delegate, delegateOk,
    charged, chargedOk, delegateCode, delegateCodeOk⟩ := run
  unfold prepareFirstFrame
  split
  · rename_i hnone
    cases htarget.symm.trans hnone
  rename_i target' htarget'
  obtain rfl : target' = target := Option.some.inj (htarget'.symm.trans htarget)
  -- The local definitions of the preparation unfold.
  dsimp only
  -- The authorizations give the delegations of the run, and the read gives its state.
  rw [doneOk, ok_bind, ← readOk]
  -- The charge of the state gas, if it runs, gives the meter of the run.
  rw [ite_mapError_bind_of_ok meterOk]
  -- The code of the recipient names the delegate of the run.
  simp only [TransactionState.getAccountCode]
  rw [codeOk, mapError_ok_bind, delegateOk]
  cases delegate with
  | none => rfl
  | some address =>
    -- The match on the delegate takes its branch.
    dsimp only
    -- The charge of the access, if it runs, gives the meter after the access.
    rw [ite_mapError_bind_of_ok (chargedOk address rfl), delegateCodeOk address rfl,
      mapError_ok_bind]
    rfl

/-- A call that starts its first frame applies its authorizations, then reads its recipient. -/
theorem prepareFirstFrame_call_eq_ok {target : Address}
    -- The message is a call to `target`.
    (htarget : message.target = some target)
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- There are delegations `done`.
    ∃ done : Delegations Meter,
      -- The authorizations apply from a meter started on the gas and reservoir of the message.
      applyAuthorizations fork chainId state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir) paid auths = .ok done ∧
    -- There are a state `read`, a meter `meter` and a code `code`.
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
      -- A protocol verifier or a frame with native execution names no delegate.
      ((if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
          delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target code)
          else none) = none ∧
        -- The frame runs the recipient code or, for native execution, empty code.
        first = .ofMeter { message with
            code := firstFrameCode fork message.txEnv.frame.isSome target code }
          (read.recordAccountRead target)
          { substate with accessedAddresses := done.accessed } done.refund meter ∨
      -- Or there are a delegate, a meter `meter'` and a code `code'`.
      ∃ (delegate : Address) (meter' : Meter) (code' : ByteArray),
        -- After native dispatch the code names this delegate.
        (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
          delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target code)
          else none) = some delegate ∧
        -- From Glamsterdam, the access to the delegate is paid.
        (if fork ≥ .glamsterdam then
          GasMeter.charge meter (accountAccessCost fork (.of delegate done.accessed)) = .ok meter'
        else meter' = meter) ∧
        -- The delegate holds `code'`.
        ((read.recordAccountRead target).recordAccountRead delegate).getCode
          (((read.recordAccountRead target).recordAccountRead delegate).getAccount
            delegate).codeHash = .ok code' ∧
        -- The frame runs `code'` with no precompile, and the delegate joins the accessed addresses.
        first = .ofMeter
          { message with code := code', codeAddress := some delegate, disablePrecompiles := true }
          ((read.recordAccountRead target).recordAccountRead delegate)
          { substate with accessedAddresses := done.accessed.insert delegate } done.refund
          meter') := by
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
  refine ⟨run.done, run.doneOk, run.read, run.meter, run.code, run.readOk, run.meterOk, run.codeOk,
    ?_⟩
  -- The delegate of the run decides which of the two frames the call starts.
  exact run.result_of (fun none => .inl ⟨none, rfl⟩) fun delegate named names =>
    .inr ⟨delegate, run.charged, run.delegateCode, names, run.chargedOk delegate named,
      run.delegateCodeOk delegate named, rfl⟩

/-- The first frame of a message keeps the transaction of the message. -/
theorem txEnv_prepareFirstFrame
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.message.txEnv = message.txEnv := by
  cases htarget : message.target with
  | none =>
    obtain ⟨_, rfl⟩ := prepareFirstFrame_create_steps htarget h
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
    obtain ⟨_, rfl⟩ := prepareFirstFrame_create_steps htarget h
    rfl
  | some _ =>
    obtain ⟨_, -, _, _, _, -, -, -, ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ :=
      prepareFirstFrame_call_eq_ok htarget h <;>
    rfl

/-- A property that the authorizations and the reads of accounts keep holds at the first frame. -/
theorem prepareFirstFrame_state_of {P : TransactionState → Prop}
    -- The property holds of the state before the preparation.
    (start : P state)
    -- The property holds of the state after the authorizations, when they end with `done`.
    (auth : ∀ done : Delegations Meter,
      applyAuthorizations fork chainId state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir) paid auths = .ok done → P done.state)
    -- The property holds of each record of a read of an address, if it holds before the record.
    (read : ∀ s a, P s → P (s.recordAccountRead a))
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The property holds of the state of `first`, for a creation and for a call.
    P first.state := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    -- A creation records a read of the created address.
    exact read _ _ start
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    have vdone := auth _ run.doneOk
    -- The read of the recipient, if the call makes one, only records a read.
    have v1 : P run.read := run.read_of (read _ _ vdone) vdone
    -- The frame starts from the read of its code: of the recipient, or also of the delegate.
    exact run.result_of (fun _ => read _ _ v1) fun _ _ _ => read _ _ (read _ _ v1)

/-- The first frame keeps its message and substate, but for its code fields, gas and accesses. -/
theorem prepareFirstFrame_fields
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The message of `first` is the given one, but for its code fields and the gas of its meter.
    (∃ (code : ByteArray) (codeAddress : Option Address) (disablePrecompiles : Bool),
      first.message = { message with
        gas := GasMeter.gasHeld first.meter, code, codeAddress, disablePrecompiles }) ∧
    -- The substate of `first` has some accessed addresses and is the given one elsewhere.
    (∃ accessed : Std.ExtTreeSet Address,
      first.substate = { substate with accessedAddresses := accessed }) ∧
    -- A creation keeps the whole message but for its gas, and the whole substate.
    (message.target = none →
      first.message = { message with gas := GasMeter.gasHeld first.meter } ∧
        first.substate = substate) := by
  rcases Option.eq_none_or_eq_some message.target with htarget | ⟨target, htarget⟩
  · obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨⟨message.code, message.codeAddress, message.disablePrecompiles, rfl⟩,
      ⟨substate.accessedAddresses, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- With or without a delegate, the frame has these fields.
    exact run.result_of
      (fun _ => ⟨⟨_, message.codeAddress, message.disablePrecompiles, rfl⟩,
        ⟨run.done.accessed, rfl⟩, fun hnone => nomatch htarget.symm.trans hnone⟩)
      fun delegate _ _ => ⟨⟨run.delegateCode, some delegate, true, rfl⟩,
        ⟨run.done.accessed.insert delegate, rfl⟩, fun hnone => nomatch htarget.symm.trans hnone⟩

end EthLib.Execution.Transactions
