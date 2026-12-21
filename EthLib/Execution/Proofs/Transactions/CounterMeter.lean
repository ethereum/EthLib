module

public import EthLib.Execution.Proofs.Evm.Call.CounterMeter
public import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: up to BPO5, a transaction runs alike under both gas meters

Up to BPO5, a transaction runs under one counter, and its message has no reservoir.

The state gas meter of [EIP-8037][eip8037] then runs it to the same output.

So at every fork, a transaction runs as it runs under the state gas meter.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork}

/-! ## The authorizations -/

/-- The delegations `done`, with the meter that `f` maps their meter to. -/
def Delegations.mapMeter {Meter Meter' : Type} (f : Meter → Meter') (done : Delegations Meter) :
    Delegations Meter' :=
  { state := done.state, accessed := done.accessed, refund := done.refund, meter := f done.meter,
    paidWrites := done.paidWrites, delegated := done.delegated }

/-- Up to BPO5, an authorization never reads its meter, so it commutes with a map of the meter. -/
theorem applyAuthorization_mapMeter {Meter Meter' : Type} [GasMeter Meter] [GasMeter Meter']
    -- The fork is at most BPO5.
    (hfork : fork < .glamsterdam)
    -- The map of the meter, the chain, the delegations so far and the next authorization.
    (f : Meter → Meter') (chainId : Nat) (done : Delegations Meter) (auth : Authorization) :
    -- The authorization from the mapped delegations is the mapped authorization.
    applyAuthorization fork chainId (done.mapMeter f) auth =
      Delegations.mapMeter f <$> applyAuthorization fork chainId done auth := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hfork
  unfold applyAuthorization payAuthorization
  simp only [hpre, ↓reduceIte, Delegations.mapMeter]
  split
  · split
    · rename_i authority _
      cases authorityAccepts (done.state.recordAccountRead authority) authority auth with
      | error e => rfl
      | ok accepts =>
        cases accepts
        · rfl
        · simp only [Except.mapError, bind, Except.bind, ↓reduceIte, pure, Except.pure]
          cases delegate fork (done.state.recordAccountRead authority) authority auth <;> rfl
    · rfl
  · rfl

/-- Up to BPO5, the authorizations never read their meter, so they commute with a map of it. -/
theorem applyAuthorizations_mapMeter {Meter Meter' : Type} [GasMeter Meter] [GasMeter Meter']
    -- The fork is at most BPO5.
    (hfork : fork < .glamsterdam)
    -- The map of the meter and the chain.
    (f : Meter → Meter') (chainId : Nat)
    -- The state, the accessed addresses, the meter and the paid writes that the list starts from.
    (state : State.TransactionState) (accessed : Std.ExtTreeSet Address) (meter : Meter)
    (paid : Std.ExtTreeSet Address)
    -- The authorizations of the transaction.
    (auths : List Authorization) :
    -- The authorizations from the mapped meter are the mapped authorizations.
    applyAuthorizations fork chainId state accessed (f meter) paid auths =
      Delegations.mapMeter f <$>
        applyAuthorizations fork chainId state accessed meter paid auths := by
  unfold applyAuthorizations
  show auths.foldlM _ (Delegations.mapMeter f ⟨state, accessed, 0, meter, paid, ∅⟩) = _
  generalize (⟨state, accessed, 0, meter, paid, ∅⟩ : Delegations Meter) = done
  induction auths generalizing done with
  | nil => rfl
  | cons auth rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons, applyAuthorization_mapMeter hfork]
    cases applyAuthorization fork chainId done auth with
    | error e => rfl
    | ok next => exact ih next

/-! ## The first frame and the message -/

/-- The first frame `first`, with the state gas meter of its counter and no reservoir. -/
def FirstFrame.toStateGasMeter (first : FirstFrame fork Nat) : FirstFrame fork StateGasMeter :=
  { message := first.message, state := first.state, substate := first.substate,
    refund := first.refund, meter := StateGasMeter.start first.meter 0, held := first.held }

variable {chainId : Nat} {message : Message fork} {state : State.TransactionState}
  {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}

/-- Up to BPO5, a message with no reservoir prepares the same first frame under both meters.

Under the state gas meter, the frame holds the gas left of the counter and no reservoir. -/
theorem prepareFirstFrame_stateGasMeter_of_lt_glamsterdam
    -- The fork is at most BPO5.
    (hfork : fork < .glamsterdam)
    -- The message has no reservoir.
    (hreservoir : message.reservoir = 0) :
    -- The frame under the state gas meter is the frame under one counter, converted.
    prepareFirstFrame (Meter := StateGasMeter) chainId message state substate auths paid =
      FirstFrame.toStateGasMeter <$>
        prepareFirstFrame (Meter := Nat) chainId message state substate auths paid := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hfork
  unfold prepareFirstFrame
  simp only [hpre, false_and, ↓reduceIte, hreservoir]
  split
  -- A creation starts the fresh meter of the message, which holds the same gas under both meters.
  · split <;> rfl
  -- A call first applies its authorizations, which never read the meter.
  · rw [show (GasMeter.start message.gas 0 : StateGasMeter) =
      StateGasMeter.start (GasMeter.start (Meter := Nat) message.gas 0) 0 from rfl,
      applyAuthorizations_mapMeter hfork (fun n => StateGasMeter.start n 0)]
    simp only [bind_map_left, map_bind, pure_bind]
    refine congrArg _ (funext fun done => ?_)
    refine congrArg _ (funext fun code => ?_)
    split
    · simp only [map_bind]
      refine congrArg _ (funext fun code' => ?_)
      rfl
    · rfl

/-- Up to BPO5, a message with no reservoir gives the same output under both meters. -/
theorem processMessageCall_stateGasMeter_of_lt_glamsterdam
    -- The fork is at most BPO5.
    (hfork : fork < .glamsterdam)
    -- The message has no reservoir.
    (hreservoir : message.reservoir = 0) :
    -- The output under the state gas meter is the output under one counter.
    processMessageCall (Meter := StateGasMeter) chainId message state substate auths paid =
      processMessageCall (Meter := Nat) chainId message state substate auths paid := by
  rw [processMessageCall_unfold, processMessageCall_unfold,
    prepareFirstFrame_stateGasMeter_of_lt_glamsterdam hfork hreservoir]
  cases prepareFirstFrame (Meter := Nat) chainId message state substate auths paid with
  | error e => rfl
  | ok first =>
    simp only [Functor.map, Except.map]
    -- The first frame runs alike under both meters, and its output reads no meter.
    split
    · have hrun := processCreateMessage_stateGasMeter_of_lt_glamsterdam hfork first.message
        first.state first.substate first.meter first.held
      dsimp only [FirstFrame.toStateGasMeter]
      rw [hrun, bind_map_left]
      rfl
    · have hrun := processMessage_stateGasMeter_of_lt_glamsterdam hfork first.message first.state
        first.substate first.meter first.held
      dsimp only [FirstFrame.toStateGasMeter]
      rw [hrun, bind_map_left]
      rfl

/-! ## The transaction -/

/-- Up to BPO5, a transaction runs to the same output under both meters. -/
theorem runTransaction_stateGasMeter_of_lt_glamsterdam
    -- The fork is at most BPO5.
    (hfork : fork < .glamsterdam)
    -- The block, the transaction, its precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules) :
    -- The run under the state gas meter is the run under one counter.
    runTransaction StateGasMeter env block included tx precompiles lifted =
      runTransaction Nat env block included tx precompiles lifted := by
  -- Up to BPO5, the message of a transaction has no reservoir.
  have hreservoir : (allocateGas fork tx included.intrinsicGas lifted).reservoir = 0 := by
    have hpre : ¬Fork.glamsterdam ≤ fork := Nat.not_le_of_lt hfork
    simp only [allocateGas, hpre, GE.ge, ↓reduceIte]
  rw [runTransaction_unfold, runTransaction_unfold]
  simp (disch := exact hreservoir) only [processMessageCall_stateGasMeter_of_lt_glamsterdam hfork]

/-- At every fork, a transaction runs as it runs under the state gas meter. -/
theorem processTransaction_eq_runTransaction_stateGasMeter
    -- The block, the transaction, its precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules) :
    -- The transaction runs as under the state gas meter.
    processTransaction env block included tx precompiles lifted =
      runTransaction StateGasMeter env block included tx precompiles lifted := by
  by_cases hfork : fork < .glamsterdam
  -- Up to BPO5, the transaction runs under one counter, which runs as the state gas meter.
  · have hpre : ¬Fork.glamsterdam ≤ fork := Nat.not_le_of_lt hfork
    simp only [processTransaction_unfold, hpre, GE.ge, ↓reduceIte,
      runTransaction_stateGasMeter_of_lt_glamsterdam hfork]
  -- From Glamsterdam, the transaction runs under the state gas meter.
  · have hpost : Fork.glamsterdam ≤ fork := Nat.le_of_not_lt hfork
    simp only [processTransaction_unfold, hpost, GE.ge, ↓reduceIte]

end EthLib.Execution.Transactions
