module

public import EthLib.Execution.Proofs.Evm.Call.ChildGas
public import EthLib.Execution.Proofs.Evm.Call.Depth
public import EthLib.Execution.Proofs.Transactions.Observe
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.Validity

/-!
# Proofs: the depth and the gas of every frame of a transaction

A transaction starts its message at depth 0.

So every frame of its run is within the depth limit, and an observer sees no deeper frame.

From Fusaka, the cap of [EIP-7825][eip7825] bounds by `2^24` the gas of each frame, memory included.

From Tangerine Whistle, each level pays at least 100.

It then passes on at most all but one 64th, by [EIP-150][eip150].

So from Fusaka no frame that runs code is deeper than 501.

From Tangerine Whistle, with at most 63,200,327,684 execution gas, no frame is deeper than 1023.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
[eip150]: https://eips.ethereum.org/EIPS/eip-150#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Evm.GasCosts (TX_BASE TX_BASE_COST TX_MAX_GAS_LIMIT)

variable {Meter : Type} [GasMeter Meter] {σ : Type}

/-- The first frame of a message keeps the depth of the message. -/
private theorem depth_prepareFirstFrame {fork : Fork} {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.message.depth = message.depth := by
  obtain ⟨⟨_, _, _, hm⟩, -⟩ := prepareFirstFrame_fields h
  rw [hm]

/-- The first frame of a message holds at most the gas of the message.

The meter must not hold more after a commit. -/
private theorem gas_le_prepareFirstFrame [LawfulGasMeter Meter] {fork : Fork}
    (commit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.message.gas ≤ message.gas := by
  have held := meter_prepareFirstFrame
    (Q := fun a b : Meter => GasMeter.gasHeld b ≤ GasMeter.gasHeld a)
    (fun _ => Nat.le_refl _) (fun hab hbc => Nat.le_trans hbc hab)
    (fun hc => Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc))
    (fun hc => LawfulGasMeter.gasHeld_chargeState hc) commit h
  rw [gas_prepareFirstFrame h]
  exact Nat.le_trans held (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))

/-- An observed run of a transaction with one gas meter keeps an invariant. -/
private theorem runTransactionWith_inv [LawfulGasMeter Meter] {fork : Fork}
    -- The property `P` of the depth and the gas of an observed message.
    (P : Nat → Nat → Prop)
    -- The property still holds at the same depth with less gas.
    (mono : ∀ {depth gas gas'}, gas' ≤ gas → P depth gas → P depth gas')
    -- A commit does not raise the gas that the meter holds.
    (commit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    -- The invariant of the record, and the update of the record at each event.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at a frame with `P` and at most its message gas, memory included.
    (keeps : ∀ evm result s, P evm.message.depth evm.message.gas →
      framePotential evm ≤ evm.message.gas → inv s → inv (f (.step evm result) s))
    -- The end of every message keeps the invariant.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- Each message that such a running frame sends has `P`.
    (closed : ∀ (evm caller : Evm fork Meter) message resume,
      P evm.message.depth evm.message.gas → framePotential evm ≤ evm.message.gas →
      evm.running = true → step fork evm = .ok (.child caller message resume) →
      P message.depth message.gas)
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The message starts at depth 0 with the execution gas of the transaction, which have `P`.
    (holds : P 0 (allocateGas fork tx included.intrinsicGas lifted).execution)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : runTransactionWith Meter (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  refine runTransactionWith_inv_of_firstFrameRuns inv f env block included tx precompiles lifted
    authorize authorizes (fun message _ _ first _ depth gas hp _ _ start h => ?_) start run
  -- The first frame keeps the depth of the message, and holds at most its gas.
  have first_holds : P first.message.depth first.message.gas := by
    rw [depth_prepareFirstFrame hp]
    exact mono (gas_le_prepareFirstFrame commit hp) (by rw [depth, gas]; exact holds)
  rcases h with h | h
  · exact processMessageWith_inv_of (fun m => P m.depth m.gas) inv f keeps ends closed
      first_holds _ _ _ _ start h
  · exact processCreateMessageWith_inv_of (fun m => P m.depth m.gas) inv f keeps ends closed
      first_holds _ _ _ _ start h

/-- A commit does not raise the gas that the meter before Glamsterdam holds. -/
private theorem gasHeld_commit_nat (meter : Nat) :
    GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter :=
  Nat.le_refl _

/-- A commit does not raise the gas that the meter of Glamsterdam holds. -/
private theorem gasHeld_commit_stateGas (meter : StateGasMeter) :
    GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter := by
  simp only [GasMeter.gasHeld, GasMeter.commit, StateGasMeter.gasHeld, StateGasMeter.commit]
  omega

/-- A run of a transaction that succeeds keeps an invariant of the record of its observer. -/
theorem processTransactionWith_inv_of_depth_le {fork : Fork}
    -- The invariant of the record.
    (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- At every meter, a step keeps the invariant at a frame within the depth limit.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) result s,
      evm.message.depth ≤ STACK_DEPTH_LIMIT → inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  refine processTransactionWith_inv_of_firstFrameRuns inv f env block included tx precompiles
    lifted authorize authorizes (fun _ _ _ first _ depth _ hp _ _ start h => ?_) start run
  -- The first frame keeps the depth 0 of the message.
  have holds : first.message.depth ≤ STACK_DEPTH_LIMIT := by
    rw [depth_prepareFirstFrame hp, depth]
    exact Nat.zero_le _
  rcases h with h | h
  · exact processMessageWith_inv_of (fun m => m.depth ≤ STACK_DEPTH_LIMIT) inv f
      (fun evm result s depth _ => keeps evm result s depth) ends
      (fun _ _ _ _ _ _ _ h => depth_le_of_step_eq_child h) holds _ _ _ _ start h
  · exact processCreateMessageWith_inv_of (fun m => m.depth ≤ STACK_DEPTH_LIMIT) inv f
      (fun evm result s depth _ => keeps evm result s depth) ends
      (fun _ _ _ _ _ _ _ h => depth_le_of_step_eq_child h) holds _ _ _ _ start h

/-! ## The gas of the frames at every fork -/

/-- At every fork, a run of a transaction keeps an invariant of frames that hold at most `G` gas.

A running frame gives the message it sends less gas than it holds.

So no frame holds more than the message of the transaction, memory included.

Before Tangerine Whistle a call passes on all the gas it asks for, and the bound still holds. -/
theorem processTransactionWith_inv_of_gas_le {fork : Fork}
    -- The bound `G` on the execution gas, and the invariant of the record.
    {G : Nat} (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at a frame whose gas plus the price of its memory is at most `G`.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, framePotential evm ≤ G → inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction gives its message at most `G` gas, without any reservoir of state gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  -- A message has at most `G` gas, at every depth.
  let P : Nat → Nat → Prop := fun _ gas => gas ≤ G
  -- A running frame gives the message it sends less gas than it holds, which is at most `G`.
  have closed : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
      (evm caller : Evm fork Meter) message resume,
        P evm.message.depth evm.message.gas → framePotential evm ≤ evm.message.gas →
        evm.running = true → step fork evm = .ok (.child caller message resume) →
        P message.depth message.gas :=
    fun evm _ _ _ hp held running h => Nat.le_of_lt (Nat.lt_of_lt_of_le
      (step_decreases fork running h).1
      (Nat.le_trans (gasHeld_le_framePotential evm) (Nat.le_trans held hp)))
  -- Each fork runs the transaction with one meter, and the observer keeps the invariant at it.
  refine processTransactionWith_inv_of_runTransactionWith inv f env block included tx precompiles
    lifted authorize (fun start run => ?_) (fun start run => ?_) start run
  · exact runTransactionWith_inv P (fun hle h => Nat.le_trans hle h) gasHeld_commit_nat inv f
      (fun evm result s hp held => keeps evm result s (Nat.le_trans held hp)) ends closed
      env block included tx precompiles lifted authorize authorizes gas start run
  · exact runTransactionWith_inv P (fun hle h => Nat.le_trans hle h) gasHeld_commit_stateGas inv
      f (fun evm result s hp held => keeps evm result s (Nat.le_trans held hp)) ends closed
      env block included tx precompiles lifted authorize authorizes gas start run

/-! ## The gas and the depth of the frames from Tangerine Whistle -/

/-- The most gas that a frame at depth `d` can hold, when the first frame holds at most `G`.

From Tangerine Whistle, each level pays at least 100.

It then passes on at most all but one 64th of the rest. -/
def gasAtDepth (G : Nat) : Nat → Nat
  | 0 => G
  | d + 1 => maxMessageCallGas (gasAtDepth G d - 100)

/-- All but one 64th keeps the order. -/
private theorem maxMessageCallGas_mono {a b : Nat} (h : a ≤ b) :
    maxMessageCallGas a ≤ maxMessageCallGas b := by
  unfold maxMessageCallGas
  have : a / 64 ≤ b / 64 := Nat.div_le_div_right h
  omega

/-- The bound shrinks from one level to the next. -/
private theorem gasAtDepth_succ_le (G d : Nat) : gasAtDepth G (d + 1) ≤ gasAtDepth G d := by
  show maxMessageCallGas (gasAtDepth G d - 100) ≤ gasAtDepth G d
  unfold maxMessageCallGas
  omega

/-- The bound shrinks with the depth. -/
theorem gasAtDepth_anti (G : Nat) {d d' : Nat} (h : d ≤ d') : gasAtDepth G d' ≤ gasAtDepth G d := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (gasAtDepth_succ_le G _) ih

/-- The gas bound at each depth grows with the gas of the first frame. -/
theorem gasAtDepth_mono {G G' : Nat} (h : G ≤ G') (d : Nat) : gasAtDepth G d ≤ gasAtDepth G' d := by
  induction d with
  | zero => exact h
  | succ d ih => exact maxMessageCallGas_mono (Nat.sub_le_sub_right ih 100)

/-- Levels add up: `a + b` levels from `G` are `b` levels from the bound after `a`. -/
private theorem gasAtDepth_add (G a b : Nat) :
    gasAtDepth G (a + b) = gasAtDepth (gasAtDepth G a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show maxMessageCallGas (gasAtDepth G (a + b) - 100) =
      maxMessageCallGas (gasAtDepth (gasAtDepth G a) b - 100)
    rw [ih]

/-- With `2^24` gas, a frame at depth 501 holds less than 100 gas, too little for a call. -/
theorem gasAtDepth_txMax_lt : gasAtDepth TX_MAX_GAS_LIMIT 501 < 100 := by
  -- The bound every 25 levels, then one more level from 117 gas.
  have e1 : gasAtDepth TX_MAX_GAS_LIMIT 25 = 11315037 := by decide
  have e2 : gasAtDepth TX_MAX_GAS_LIMIT 50 = 7630522 := by
    rw [gasAtDepth_add _ 25 25, e1]
    decide
  have e3 : gasAtDepth TX_MAX_GAS_LIMIT 75 = 5145134 := by
    rw [gasAtDepth_add _ 50 25, e2]
    decide
  have e4 : gasAtDepth TX_MAX_GAS_LIMIT 100 = 3468612 := by
    rw [gasAtDepth_add _ 75 25, e3]
    decide
  have e5 : gasAtDepth TX_MAX_GAS_LIMIT 125 = 2337712 := by
    rw [gasAtDepth_add _ 100 25, e4]
    decide
  have e6 : gasAtDepth TX_MAX_GAS_LIMIT 150 = 1574867 := by
    rw [gasAtDepth_add _ 125 25, e5]
    decide
  have e7 : gasAtDepth TX_MAX_GAS_LIMIT 175 = 1060289 := by
    rw [gasAtDepth_add _ 150 25, e6]
    decide
  have e8 : gasAtDepth TX_MAX_GAS_LIMIT 200 = 713179 := by
    rw [gasAtDepth_add _ 175 25, e7]
    decide
  have e9 : gasAtDepth TX_MAX_GAS_LIMIT 225 = 479035 := by
    rw [gasAtDepth_add _ 200 25, e8]
    decide
  have e10 : gasAtDepth TX_MAX_GAS_LIMIT 250 = 321094 := by
    rw [gasAtDepth_add _ 225 25, e9]
    decide
  have e11 : gasAtDepth TX_MAX_GAS_LIMIT 275 = 214554 := by
    rw [gasAtDepth_add _ 250 25, e10]
    decide
  have e12 : gasAtDepth TX_MAX_GAS_LIMIT 300 = 142688 := by
    rw [gasAtDepth_add _ 275 25, e11]
    decide
  have e13 : gasAtDepth TX_MAX_GAS_LIMIT 325 = 94209 := by
    rw [gasAtDepth_add _ 300 25, e12]
    decide
  have e14 : gasAtDepth TX_MAX_GAS_LIMIT 350 = 61510 := by
    rw [gasAtDepth_add _ 325 25, e13]
    decide
  have e15 : gasAtDepth TX_MAX_GAS_LIMIT 375 = 39451 := by
    rw [gasAtDepth_add _ 350 25, e14]
    decide
  have e16 : gasAtDepth TX_MAX_GAS_LIMIT 400 = 24573 := by
    rw [gasAtDepth_add _ 375 25, e15]
    decide
  have e17 : gasAtDepth TX_MAX_GAS_LIMIT 425 = 14535 := by
    rw [gasAtDepth_add _ 400 25, e16]
    decide
  have e18 : gasAtDepth TX_MAX_GAS_LIMIT 450 = 7763 := by
    rw [gasAtDepth_add _ 425 25, e17]
    decide
  have e19 : gasAtDepth TX_MAX_GAS_LIMIT 475 = 3197 := by
    rw [gasAtDepth_add _ 450 25, e18]
    decide
  have e20 : gasAtDepth TX_MAX_GAS_LIMIT 500 = 117 := by
    rw [gasAtDepth_add _ 475 25, e19]
    decide
  rw [gasAtDepth_add _ 500 1, e20]
  decide

/-- From Tangerine Whistle, a run of a transaction keeps an invariant given a gas bound by depth. -/
theorem processTransactionWith_inv_of_gasAtDepth {fork : Fork}
    -- The fork is Tangerine Whistle or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- The bound `G` on the execution gas, and the invariant of the record.
    {G : Nat} (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at a frame within the gas bound of its depth, memory included.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, framePotential evm ≤ gasAtDepth G evm.message.depth →
      -- The step may also use that the depth is 0, or that the bound one level up is at least 100.
      (evm.message.depth = 0 ∨ 100 ≤ gasAtDepth G (evm.message.depth - 1)) →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction gives its message at most `G` execution gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  -- A message at depth `d` has at most `gasAtDepth G d` gas, and its sender held at least 100.
  let P : Nat → Nat → Prop := fun depth gas =>
    gas ≤ gasAtDepth G depth ∧ (depth = 0 ∨ 100 ≤ gasAtDepth G (depth - 1))
  have mono : ∀ {depth gas gas'}, gas' ≤ gas → P depth gas → P depth gas' :=
    fun hle h => ⟨Nat.le_trans hle h.1, h.2⟩
  have holds : P 0 (allocateGas fork tx included.intrinsicGas lifted).execution :=
    ⟨gas, Or.inl rfl⟩
  -- Each message that a frame with the property sends has it, at either meter.
  have closed : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter],
      (∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
        amount ≤ GasMeter.gasLeft meter) →
      ∀ (evm caller : Evm fork Meter) message resume,
        P evm.message.depth evm.message.gas → framePotential evm ≤ evm.message.gas →
        evm.running = true → step fork evm = .ok (.child caller message resume) →
        P message.depth message.gas := by
    intro Meter _ _ charge evm caller message resume hp held _ h
    obtain ⟨hundred, hgas⟩ := gas_le_of_step_eq_child hfork charge h
    have hframe := Nat.le_trans (gasHeld_le_framePotential evm) (Nat.le_trans held hp.1)
    rw [depth_of_step_eq_child h]
    refine ⟨Nat.le_trans hgas (maxMessageCallGas_mono (Nat.sub_le_sub_right hframe 100)), ?_⟩
    exact Or.inr (by simpa using Nat.le_trans hundred hframe)
  -- Each fork runs the transaction with one meter, and the observer keeps the invariant at it.
  refine processTransactionWith_inv_of_runTransactionWith inv f env block included tx precompiles
    lifted authorize (fun start run => ?_) (fun start run => ?_) start run
  · exact runTransactionWith_inv P mono gasHeld_commit_nat inv f
      (fun evm result s hp held => keeps evm result s (Nat.le_trans held hp.1) hp.2) ends
      (closed charge_le_gasLeft_nat) env block included tx precompiles lifted authorize authorizes
      holds start run
  · exact runTransactionWith_inv P mono gasHeld_commit_stateGas inv f
      (fun evm result s hp held => keeps evm result s (Nat.le_trans held hp.1) hp.2) ends
      (closed charge_le_gasLeft_stateGas) env block included tx precompiles lifted authorize
      authorizes holds start run

/-- From Fusaka, a valid transaction gives its message at most `2^24` gas less its base cost.

The cap of `2^24` is that of [EIP-7825][eip7825].

The base cost is 21000 before Glamsterdam and 12000 from Glamsterdam.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification -/
theorem allocateGas_execution_le_of_valid {fork : Fork} (hfork : .fusaka ≤ fork)
    {sender : Address} {tx : Transaction} {intrinsic : Nat}
    -- The transaction passes validation with intrinsic gas `intrinsic`.
    (valid : validateTransaction fork sender tx = .ok intrinsic) :
    -- The execution gas is at most `2^24` less the base cost of the fork.
    (allocateGas fork tx intrinsic).execution ≤
      TX_MAX_GAS_LIMIT - if fork < .glamsterdam then TX_BASE else TX_BASE_COST := by
  obtain ⟨rfl, -, -, -, cap, -⟩ := validateTransaction_eq_ok_iff.mp valid
  -- The intrinsic gas is at least the base cost.
  by_cases hlt : fork < .glamsterdam
  · -- Up to BPO5 the gas limit is at most `2^24`.
    simp only [hlt, ↓reduceIte]
    rw [allocateGas_of_lt hlt]
    exact Nat.le_trans (Nat.sub_le_sub_right (cap hfork hlt) _)
      (Nat.sub_le_sub_left (TX_BASE_le_intrinsicGas hlt sender tx) _)
  · -- From Glamsterdam the execution gas is at most `2^24` less the intrinsic gas.
    simp only [hlt, ↓reduceIte]
    exact Nat.le_trans (allocateGas_execution_le (Nat.le_of_not_lt hlt) tx _)
      (Nat.sub_le_sub_left (TX_BASE_COST_le_intrinsicGas fork sender tx) _)

/-- From Fusaka, a valid transaction gives its message at most `2^24` execution gas.

From Fusaka to BPO5 its gas limit is at most `2^24`, as [EIP-7825][eip7825] asks.

From Glamsterdam, the execution gas is capped at `2^24`, as no rule is lifted.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification -/
theorem allocateGas_execution_le_txMax {fork : Fork} (hfork : .fusaka ≤ fork) {sender : Address}
    {tx : Transaction} {intrinsic : Nat}
    (valid : validateTransaction fork sender tx = .ok intrinsic) :
    (allocateGas fork tx intrinsic).execution ≤ TX_MAX_GAS_LIMIT :=
  Nat.le_trans (allocateGas_execution_le_of_valid hfork valid) (Nat.sub_le _ _)

/-- From Fusaka, a run of a transaction keeps an invariant needed only at depth at most 501. -/
theorem processTransactionWith_inv_of_fusaka {fork : Fork}
    -- The fork is Fusaka or later.
    (hfork : .fusaka ≤ fork)
    -- The invariant of the record.
    (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at depth at most 501 with at most `2^24` gas, memory included.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 501 → framePotential evm ≤ TX_MAX_GAS_LIMIT →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The message gets at most `2^24` gas, as in a valid transaction; a simulation can give more.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ TX_MAX_GAS_LIMIT)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  -- No frame holds more than `2^24` gas with its memory, so the depth check at 1024 never fires.
  refine processTransactionWith_inv_of_gasAtDepth (Nat.le_trans (by decide) hfork) inv f
    (fun evm result s held above => keeps evm result s ?_ ?_) ends env block included tx
    precompiles lifted authorize authorizes gas start run
  · -- A frame below depth 501 has a level above it that held less than 100.
    refine Nat.le_of_not_lt fun deep => ?_
    rcases above with h | h
    · omega
    · have := gasAtDepth_anti TX_MAX_GAS_LIMIT (show 501 ≤ evm.message.depth - 1 by omega)
      have := gasAtDepth_txMax_lt
      omega
  · exact Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _))

/-- With 30,000,000 gas, a frame at depth 537 can hold 109 gas, and one at depth 538 only 9. -/
theorem gasAtDepth_thirtyMillion :
    gasAtDepth 30000000 537 = 109 ∧ gasAtDepth 30000000 538 = 9 := by
  decide +kernel

/-- With 60,000,000 gas, a frame at depth 581 can hold 109 gas, and one at depth 582 only 9. -/
theorem gasAtDepth_sixtyMillion :
    gasAtDepth 60000000 581 = 109 ∧ gasAtDepth 60000000 582 = 9 := by
  decide +kernel

/-- From Tangerine Whistle, a run keeps an invariant needed only at depth at most `D`.

This holds when the message gets at most `G₀` execution gas, with less than 100 at depth `D`.

That is too little to call, so no frame goes deeper.

With 30,000,000 gas `D` is 538 (`gasAtDepth_thirtyMillion`).

With 60,000,000 gas it is 582 (`gasAtDepth_sixtyMillion`). -/
theorem processTransactionWith_inv_of_gasAtDepth_lt {fork : Fork}
    -- The fork is Tangerine Whistle or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- The bound `G` on the execution gas, at most `G₀`, and the invariant of the record.
    {G G₀ D : Nat} (small : G ≤ G₀) (inv : σ → Prop)
    -- With `G₀` gas, a frame at depth `D` holds less than 100 gas.
    (low : gasAtDepth G₀ D < 100)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at depth at most `D` with at most `G` gas, memory included.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ D → framePotential evm ≤ G →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction gives its message at most `G` execution gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  refine processTransactionWith_inv_of_gasAtDepth hfork inv f
    (fun evm result s held above => keeps evm result s ?_ ?_) ends env block included tx
    precompiles lifted authorize authorizes gas start run
  · -- A frame deeper than `D` has a level above it whose bound is below 100, too little to call.
    refine Nat.le_of_not_lt fun deep => ?_
    rcases above with h | h
    · omega
    · have := gasAtDepth_anti G (show D ≤ evm.message.depth - 1 by omega)
      have := gasAtDepth_mono small D
      omega
  · exact Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _))

/-- From Tangerine Whistle, a run keeps an invariant needed only at depth at most 1023.

This holds when the message gets at most 63,200,327,684 execution gas.

With the rule of [EIP-150][eip150], that is the most gas with a bound below 100 at depth 1023.

So the depth check of a call or a creation, at 1024, never fires in that run.

[eip150]: https://eips.ethereum.org/EIPS/eip-150#specification -/
theorem processTransactionWith_inv_of_tangerineWhistle_depth {fork : Fork}
    -- The fork is Tangerine Whistle or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- The bound `G` on the execution gas, at most 63,200,327,684, and the invariant of the record.
    {G : Nat} (small : G ≤ 63200327684) (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at depth at most 1023 with at most `G` gas, memory included.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 1023 → framePotential evm ≤ G →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction gives its message at most `G` execution gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 :=
  -- With 63,200,327,684 gas, a frame at depth 1023 holds less than 100 gas.
  processTransactionWith_inv_of_gasAtDepth_lt hfork small inv (by decide +kernel) f keeps ends
    env block included tx precompiles lifted authorize authorizes gas start run

end EthLib.Execution.Transactions
