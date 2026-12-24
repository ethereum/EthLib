module

public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.Instructions
public import EthLib.Execution.Proofs.Evm.Gas.StateGas

/-!
# Proofs: `Evm.Call.Create`

The theorems below cover the prices, the first checks and the refill of a creation.

They also cover the code that it deploys, the memory that it leaves and the address of a collision.

A run of a successful step of CREATE or CREATE2 names what the step does before its launch.

Every instruction that may send a message keeps the size of memory a multiple of 32.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (MAX_NONCE TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Prices -/

/-- From Glamsterdam, a creation costs 12000 before memory, init code and hash.

It is `CREATE_ACCESS` of EIP-8038 §Parameters. -/
theorem createBaseCost_of_glamsterdam (h : fork ≥ .glamsterdam) : createBaseCost fork = 12000 := by
  simp only [createBaseCost, h, ite_true]
  rfl

/-- Before Glamsterdam, a creation costs 32000 before memory, init code and hash.

It is `G_create` of Yellow Paper Appendix G. -/
theorem createBaseCost_of_lt (h : fork < .glamsterdam) : createBaseCost fork = 32000 := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [createBaseCost, this, ite_false]
  rfl

/-- Before Glamsterdam, a creation pays no state gas. -/
theorem createNewAccountStateGas_of_lt (h : fork < .glamsterdam) (state : TransactionState)
    (address : Address) : createNewAccountStateGas fork state address = 0 := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [createNewAccountStateGas, this, false_and, ite_false]

/-- From Glamsterdam, a creation pays the state gas of a new account exactly at a dead address. -/
theorem createNewAccountStateGas_of_glamsterdam (h : fork ≥ .glamsterdam)
    (state : TransactionState) (address : Address) :
    createNewAccountStateGas fork state address =
      -- A dead new address costs 183600 state gas.
      if state.isAccountAlive address then 0 else NEW_ACCOUNT_STATE_GAS := by
  by_cases alive : state.isAccountAlive address <;>
    simp [createNewAccountStateGas, h, alive]

/-- An address that a creation collides with is alive, so it takes no state gas of a new account.

The refill of a collision, by EIP-8037, is then a refill of 0. -/
theorem createNewAccountStateGas_of_accountDeployable_eq_false {state : TransactionState}
    {address : Address} (h : state.accountDeployable address = false) :
    createNewAccountStateGas fork state address = 0 := by
  have alive : state.isAccountAlive address = true := by
    unfold State.TransactionState.accountDeployable State.TransactionState.getAccount at h
    unfold State.TransactionState.isAccountAlive
    cases hacc : state.getAccountOptional address with
    | none =>
      rw [hacc] at h
      simp [State.EMPTY_ACCOUNT] at h
    | some account =>
      rw [hacc] at h
      simp only [Option.getD_some] at h
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      simp [State.EMPTY_ACCOUNT] at h
  simp only [createNewAccountStateGas, alive, not_true_eq_false, and_false, ite_false]

/-! ## The first checks -/

/-- A creation that fails its first checks runs no message and pushes 0. -/
theorem launchCreate_of_preflight
    -- The frame, the value, the init code, the scheme of the address and the result of the launch.
    {evm : Evm fork Meter} {value : U256} {initCode : ByteArray}
    {scheme : CreateScheme} {result : StepResult fork Meter}
    -- A first check fails: a balance below the value, a maximal nonce or a too deep child.
    (fails : (evm.state.getAccount evm.message.currentTarget).balance < value ∨
      (evm.state.getAccount evm.message.currentTarget).nonce = MAX_NONCE ∨
      evm.message.depth + 1 > STACK_DEPTH_LIMIT)
    -- The launch succeeds with `result`.
    (h : launchCreate evm value initCode scheme = .ok result) :
    -- The frame goes on as a frame `after`.
    ∃ after, result = .next after ∧
      -- Its state only records the read of the sender.
      after.state = evm.state.recordAccountRead evm.message.currentTarget ∧
      -- It keeps its substate, so it accesses no new address.
      after.substate = evm.substate ∧
      -- Its meter is credited with 0 gas and a 0 reservoir, as for a message that never ran.
      after.gas = GasMeter.credit evm.gas 0 0 := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by exact fails))] at h
  cases hs : skipCall (recordAccountRead { evm with returnData := .empty }
      evm.message.currentTarget) 0 0 with
  | error => simp [hs, Functor.map, Except.map] at h
  | ok after =>
    simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
    refine ⟨after, h.symm, ?_⟩
    obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp hs
    cases h2
    obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
    cases h1
    exact ⟨rfl, rfl, rfl⟩

omit [GasMeter Meter] in
/-- Popping the scheme of a creation of kind `kind` takes the words of a scheme of that kind.

It keeps the context of the frame, and its memory. -/
theorem popScheme_eq_ok {kind : CreateKind} {evm after : Evm fork Meter} {scheme : CreateScheme}
    (h : kind.popScheme evm = .ok (scheme, after)) :
    -- The scheme has the kind of the instruction, and its words were on top of the stack.
    (scheme.kind = kind ∧ evm.stack.val = scheme.words ++ after.stack.val) ∧
      -- The frame keeps its context and its memory.
      SameContext evm after ∧ after.memory = evm.memory := by
  cases kind
  · cases h
    exact ⟨⟨rfl, rfl⟩, SameContext.refl _, rfl⟩
  · obtain ⟨⟨word, _⟩, hp, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨hst, hmem, -⟩ := popWord_eq_ok hp
    exact ⟨⟨rfl, hst⟩, popWord_sameContext hp, hmem⟩

/-- Two schemes of one kind that leave the same stack below their words are equal. -/
theorem CreateScheme.eq_of_words {scheme other : CreateScheme} {rest rest' : List U256}
    (sameKind : scheme.kind = other.kind)
    (sameStack : scheme.words ++ rest = other.words ++ rest') :
    scheme = other := by
  cases scheme <;> cases other <;>
    simp_all [CreateScheme.kind, CreateScheme.words]

/-- A creation after payment succeeds only in a frame that is not static.

From Shanghai, its init code must also fit the limit.

It then gives the result of the launch that follows those two checks. -/
theorem genericCreate_eq_ok {evm : Evm fork Meter} {value : U256} {initCode : ByteArray}
    {scheme : CreateScheme} {result : StepResult fork Meter}
    (h : genericCreate evm value initCode scheme = .ok result) :
    ((maxInitCodeSize fork).all (initCode.size ≤ ·)) ∧
      evm.message.isStatic = false ∧
      launchCreate evm value initCode scheme = .ok result :=
  genericCreateUsing_eq_ok h

omit [GasMeter Meter] in
/-- What a successful CREATE or CREATE2 does before its launch: pops, one charge and two checks.

The launch is not a field, since the handler of the step gives its result. -/
structure CreateStepRun (kind : CreateKind) (evm : Evm fork Meter) where
  /-- The value that the creation sends. -/
  value : U256
  /-- The offset of the init code in memory. -/
  memoryStart : U256
  /-- The size of the init code. -/
  size : U256
  /-- How the new address is derived, with the salt of CREATE2. -/
  scheme : CreateScheme
  /-- The scheme is of the kind of the instruction. -/
  kindOk : scheme.kind = kind
  /-- The stack below the operands. -/
  rest : List U256
  /-- At every fork, the stack before the step holds the operands on top of the rest. -/
  stackOk :
    -- The value, the memory start and the size come first, then the salt for CREATE2 only.
    evm.stack.val = value :: memoryStart :: size :: (scheme.words ++ rest)
  /-- The frame after the pops and the charge of the price and the growth of memory. -/
  paid : Evm fork Meter
  /-- At every fork, that frame keeps the context of the frame before the step. -/
  sameContext :
    -- The context is the message, the state, the substate and the code.
    SameContext evm paid
  /-- At every fork, its memory is the memory before the step, grown to cover the init code. -/
  memoryOk :
    -- An init code of size 0 grows nothing.
    paid.memory =
      memoryExtend evm.memory (extendMemory evm.memory.size [(memoryStart, size)]).expandBy
  /-- At every fork, the frame before the step is not static. -/
  dynamicOk :
    -- By EIP-214, a creation fails in a static frame.
    --
    -- From Glamsterdam the step checks it before the pops.
    --
    -- Before Glamsterdam it checks it after the charge and the limit of the init code.
    evm.message.isStatic = false
  /-- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860). -/
  initCodeOk :
    -- The init code is the bytes of the grown memory at the memory start and the size.
    (maxInitCodeSize fork).all ((memoryReadBytes paid.memory memoryStart.toNat size.toNat).size ≤ ·)

/-- With any handler, a successful step of CREATE or CREATE2 gives a run.

The launch from the frame after the charge gives the result of the step.

The launch sends the value, with the init code of the grown memory and the salt of CREATE2 only. -/
theorem createStepUsing_run {α : Type}
    {finish : StepResult fork Meter → Option (Address × Nat) → α} {kind : CreateKind}
    {evm : Evm fork Meter} {r : α} (h : createStepUsing finish kind evm = .ok r) :
    ∃ run : CreateStepRun kind evm,
      launchCreateUsing finish run.paid run.value
        (memoryReadBytes run.paid.memory run.memoryStart.toNat run.size.toNat)
        run.scheme = .ok r := by
  obtain ⟨value, memoryStart, size, scheme, e1, e2, e3, e4, paid, _, h1, h2, h3, h4, h5, h⟩ :=
    createStepUsing_steps h
  obtain ⟨⟨hkind, s4⟩, sc4, m4⟩ := popScheme_eq_ok h4
  obtain ⟨hlim, hstatic, hlaunch⟩ := genericCreateUsing_eq_ok h
  obtain ⟨s1, m1, -⟩ := popWord_eq_ok h1
  obtain ⟨s2, m2, -⟩ := popWord_eq_ok h2
  obtain ⟨s3, m3, -⟩ := popWord_eq_ok h3
  have sc : SameContext evm paid := (((((popWord_sameContext h1).trans
    (popWord_sameContext h2)).trans (popWord_sameContext h3)).trans sc4).trans
    (chargeGasAndMemory_sameContext h5))
  have hm4 : e4.memory = evm.memory := m4.trans (m3.trans (m2.trans m1))
  have hmem : paid.memory =
      memoryExtend evm.memory (extendMemory evm.memory.size [(memoryStart, size)]).expandBy := by
    rw [memory_chargeGasAndMemory h5, hm4]
  refine ⟨⟨value, memoryStart, size, scheme, hkind, e4.stack.val, ?_, paid, sc, hmem,
    sc.message ▸ hstatic, hlim⟩, hlaunch⟩
  rw [s1, s2, s3, s4]

/-- A successful step of CREATE or CREATE2 launches from a frame with the same context. -/
theorem launchCreate_of_createStep
    -- The scheme of the address, the frame, the stack words and the result of the step.
    {scheme : CreateScheme} {evm : Evm fork Meter}
    {value start size : U256} {rest : List U256} {result : StepResult fork Meter}
    -- The stack holds the value, the offset and the size, then the salt for CREATE2.
    (hs : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- The step of the instruction of that scheme succeeds with `result`.
    (h : createStep scheme.kind evm = .ok result) :
    -- Some frame `paid` has the message, the state, the substate and the code of `evm`.
    ∃ paid, SameContext evm paid ∧
      -- The launch from `paid` with the value gives `result`.
      launchCreate paid value
        -- The init code is read from memory after it grows to cover the range.
        (memoryReadBytes
          (memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy)
          start.toNat size.toNat)
        -- The scheme, with the salt of CREATE2.
        scheme = .ok result := by
  obtain ⟨run, hlaunch⟩ := createStepUsing_run h
  have same := run.stackOk.symm.trans hs
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, rfl, same⟩ := same
  -- The run pops the scheme of the stack, of the kind of the step.
  rw [CreateScheme.eq_of_words run.kindOk same, run.memoryOk] at hlaunch
  exact ⟨run.paid, run.sameContext, hlaunch⟩

/-! ## A collision -/

/-- A paid creation whose handler gets a collision names the address that it computes.

That address has code or a nonce in the state of the frame. -/
private theorem launchCreateUsing_collision {evm : Evm fork Meter} {value : U256}
    -- The init code, the scheme of the address, the result, the address and the burned gas.
    {initCode : ByteArray} {scheme : CreateScheme} {result : StepResult fork Meter}
    {address : Address} {burned : Nat}
    -- The launch succeeds and reports a collision at `address`.
    (h : launchCreateUsing Prod.mk evm value initCode scheme =
      .ok (result, some (address, burned))) :
    -- The scheme gives that address from the sender and its nonce.
    scheme.address evm.message.currentTarget
        (evm.state.getAccount evm.message.currentTarget).nonce.toNat initCode = .ok address ∧
      -- That address has code or a nonce.
      evm.state.accountDeployable address = false := by
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · cases hs : skipCall (recordAccountRead { evm with returnData := .empty }
        evm.message.currentTarget) 0 0 <;> simp [hs, Functor.map, Except.map] at h
  obtain ⟨created, hcreated, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, halted⟩
  · obtain ⟨charged, hcharged, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨paid, hpaid, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · simp at h
    rename_i collides
    obtain ⟨pushed, -, h⟩ := Base.bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    -- A record of a read changes no account, so the sender and the new address read the same.
    have unread (tx : TransactionState) (read other : Address) :
        (tx.recordAccountRead read).accountDeployable other = tx.accountDeployable other := rfl
    refine ⟨hcreated, ?_⟩
    have same := (chargeStateGas_sameContext hcharged).trans (chargeGas_sameContext hpaid)
    rw [same.state] at collides
    simpa only [recordAccountRead, state_accessAddress, unread, Bool.not_eq_true] using collides
  · simp at halted

/-- A step of CREATE or CREATE2 that collides names the address that it would create. -/
theorem createStepWithCharges_collision
    -- The kind of the step, the frame, the result, the address and the burned gas.
    {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} {address : Address} {burned : Nat}
    -- The step succeeds and reports a collision at `address` that burns `burned` gas.
    (h : createStepWithCharges kind evm = .ok (result, some (address, burned))) :
    -- A scheme of the kind of the step, and the stack words below it.
    ∃ (value start size : U256) (scheme : CreateScheme) (rest : List U256), scheme.kind = kind ∧
      -- The stack holds the value, the offset and the size, then the salt for CREATE2.
      evm.stack.val = value :: start :: size :: (scheme.words ++ rest) ∧
      -- The current account, its nonce, the salt of CREATE2 and the init code give the address.
      scheme.address evm.message.currentTarget
          (evm.state.getAccount evm.message.currentTarget).nonce.toNat
          -- The init code is read from memory after it grows.
          (memoryReadBytes
            (memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy)
            start.toNat size.toNat) = .ok address ∧
      -- That address has code or a nonce in the state before the step.
      evm.state.accountDeployable address = false := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  obtain ⟨named, deployable⟩ := launchCreateUsing_collision launched
  rw [run.sameContext.message, run.sameContext.state, run.memoryOk] at named
  rw [run.sameContext.state] at deployable
  exact ⟨run.value, run.memoryStart, run.size, run.scheme, run.rest, run.kindOk, run.stackOk, named,
    deployable⟩

/-! ## The refill -/

/-- A creation whose init code fails gives the caller back `newAccount` state gas. -/
theorem resumeCreate_gas_of_error {caller child after : Evm fork Meter} {newAccount : Nat}
    {address : Address} (failed : child.error.isSome)
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.gas = GasMeter.refill (GasMeter.absorb caller.gas child.gas false) newAccount := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  have hn : child.error.isNone = false := by
    cases e : child.error <;> simp_all
  simp only [advance, hn, Bool.false_eq_true, ite_false, refillStateGas, incorporateChild_eq]

/-- A creation whose init code succeeds gives the caller back its gas, and no state gas. -/
theorem resumeCreate_gas_of_success {caller child after : Evm fork Meter} {newAccount : Nat}
    {address : Address} (ok : child.error = none)
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.gas = GasMeter.absorb caller.gas child.gas true := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  simp only [advance, ok, Option.isNone_none, ite_true, incorporateChild_eq]

/-! ## The code -/

/-- From Glamsterdam, the code of `size` bytes raises the net state gas by 1530 a byte. -/
theorem stateGasUsed_chargeCodeDeposit (h : fork ≥ .glamsterdam) {meter after : StateGasMeter}
    {size : Nat} (hc : chargeCodeDeposit fork meter size = .ok after) :
    after.stateGasUsed = meter.stateGasUsed + size * 1530 := by
  simp only [chargeCodeDeposit, h, ite_true] at hc
  obtain ⟨charged, h1, h2⟩ := Base.bind_ok_iff.mp hc
  rw [StateGasMeter.stateGasUsed_chargeState h2]
  simp only [GasMeter.charge, StateGasMeter.charge] at h1
  split at h1
  · cases h1
  · cases h1
    simp only [StateGasMeter.stateGasUsed, CPSB]
    omega

/-- From Glamsterdam, a creation that deploys its code deploys at most 65536 bytes. -/
theorem depositCode_size_le (h : fork ≥ .glamsterdam) {snapshot : TransactionState}
    {evm after : Evm fork Meter} (hd : depositCode fork snapshot evm = .ok after)
    (ok : after.error = none) :
    evm.output.size ≤ 65536 := by
  have hm : maxCodeSize fork = some 65536 := by simp only [maxCodeSize, h, ite_true]
  unfold depositCode at hd
  dsimp only at hd
  split at hd
  · cases hd
    rename_i failed
    simp_all
  split at hd
  · -- A deposit of an indicator needs empty output.
    cases hd
    rcases depositIndicator_eq _ evm _ with ⟨e, -, he⟩ | ⟨hout, -⟩
    · rw [he] at ok
      simp at ok
    · have hz : evm.output.size = 0 := by simpa [ByteArray.isEmpty] using hout
      omega
  split at hd
  · cases hd
    simp at ok
  split at hd
  · cases hd
    simp at ok
  · rename_i _ fits
    simp only [hm, Option.any_some, decide_eq_true_eq, h, true_and, Nat.not_lt] at fits
    exact fits

/-! ## The size of memory -/

/-- The creator keeps its memory once the creation ends. -/
theorem memory_resumeCreate {caller child after : Evm fork Meter} {newAccount : Nat}
    {address : Address} (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.memory = caller.memory := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have hc : (incorporateChild fork caller child).memory = caller.memory := by
    rw [incorporateChild_eq]
  simp only [advance, memory_pushWord h1]
  split <;> exact hc

/-- A creation that has paid keeps the size of memory a multiple of 32.

So does the creator once the creation ends. -/
theorem memoryAligned_launchCreate {evm : Evm fork Meter} {value : U256} {initCode : ByteArray}
    {scheme : CreateScheme} {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : launchCreate evm value initCode scheme = .ok result) : result.MemoryAligned := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    exact hmod
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  refine memoryAligned_keepReads ?_ (fun r hr => ?_) h
  · simp only [recordAccountRead, memory_accessAddress]
    exact hmod
  obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
  obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
  obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
  have m2 : e2.memory = evm.memory := by
    rw [memory_chargeGas h2, memory_chargeStateGas h1]
    exact memory_accessAddress _ _
  split at hr
  · cases hr
    intro child after hresume
    rw [memory_resumeCreate hresume]
    exact m2 ▸ hmod
  · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
    cases hr
    show (advance e3).memory.size % 32 = 0
    rw [show (advance e3).memory = e3.memory from rfl, memory_pushWord h3]
    exact m2 ▸ hmod

/-- A creation keeps the size of memory a multiple of 32, and so does the creator after it.

It grows memory for its init code before the init code runs. -/
theorem memoryAligned_createStep {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : createStep kind evm = .ok result) : result.MemoryAligned := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  -- The memory after the charge, grown from aligned memory, has a size that is a multiple of 32.
  have aligned := run.memoryOk ▸ size_memoryExtend_mod hmod [(run.memoryStart, run.size)]
  exact memoryAligned_launchCreate aligned launched

/-- Each instruction that may send a message keeps the size of memory a multiple of 32.

So does the frame that sends it, once the message ends. -/
theorem memoryAligned_messageInstruction {op : Op}
    {step : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hstep : messageInstruction fork op = some step) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : step evm = .ok result) : result.MemoryAligned := by
  rcases messageInstruction_eq_some hstep with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact memoryAligned_callStep hmod h
  · exact memoryAligned_createStep hmod h

end EthLib.Execution.Evm
