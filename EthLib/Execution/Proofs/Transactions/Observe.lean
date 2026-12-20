module

public import EthLib.Execution.Proofs.Evm.Call.Observe
public import EthLib.Execution.Proofs.Evm.Call.ObserveMap
public import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: the observed run of a transaction

An observer that only records each step in a state leaves the run of a transaction as it is.

Once that state is dropped, the observed run is the run with no observer.

The same holds of the message of the transaction, and of its run at the meter of its fork.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

variable {Meter : Type} [GasMeter Meter] {σ : Type}

omit [GasMeter Meter] in
/-- Dropping the state after a lifted result binds that result to the rest, state dropped. -/
private theorem fst_liftExcept_bind {α β : Type} (x : Except EvmError α)
    (f : α → StateT σ (Except EvmError) β) (s : σ) :
    Prod.fst <$> (liftExcept x >>= f) s = x >>= fun a => Prod.fst <$> f a s := by
  cases x <;> rfl

omit [GasMeter Meter] in
/-- Dropping the state of a bind, when both parts drop to plain runs, gives the plain bind. -/
private theorem fst_bind_of {α β : Type} {m : StateT σ (Except EvmError) α}
    {f : α → StateT σ (Except EvmError) β} {m' : Except EvmError α} {g : α → Except EvmError β}
    (hm : ∀ s, Prod.fst <$> m s = m') (hf : ∀ a s, Prod.fst <$> f a s = g a) (s : σ) :
    Prod.fst <$> (m >>= f) s = m' >>= g := by
  rw [← hm s]
  show Prod.fst <$> (m s >>= fun p => f p.1 p.2) = _
  cases m s with
  | error e => rfl
  | ok p => exact hf p.1 p.2

omit [GasMeter Meter] in
/-- Dropping the state after a change of the state drops that change. -/
private theorem fst_modify_bind {β : Type} (f : σ → σ) (k : Unit → StateT σ (Except EvmError) β)
    (s : σ) : Prod.fst <$> (modify f >>= k) s = Prod.fst <$> k () (f s) := rfl

/-- An observed message of a transaction, with its state dropped, is the run with no observer. -/
theorem processMessageCallWith_modify [LawfulGasMeter Meter] {fork : Fork}
    -- The observer only changes its state, by `record`, at each event of the run.
    (record : RunEvent fork Meter → σ → σ)
    -- It also changes its state, by `authorize`, when it learns the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- Take the chain id, the message, its states, the authorizations and the paid first writes.
    (chainId : Nat)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (auths : List Authorization) (paidWrites : Std.ExtTreeSet Address) (s : σ) :
    -- The observed message from the state `s`, with its state dropped, is the message unobserved.
    Prod.fst <$> processMessageCallWith (Meter := Meter) (M := StateT σ (Except EvmError))
        (fun event => modify (record event)) chainId message state substate auths
        paidWrites (fun refund => modify (authorize refund)) s =
      processMessageCall (Meter := Meter) chainId message state substate auths paidWrites := by
  rw [processMessageCallWith, processMessageCall_unfold]
  rcases prepareFirstFrame (Meter := Meter) chainId message state substate auths paidWrites
    with ⟨e, read⟩ | first
  · by_cases aborts : e.aborts <;> simp [aborts] <;> rfl
  · dsimp only
    rw [fst_modify_bind]
    cases message.target with
    | none =>
      refine fst_bind_of (fun s => processCreateMessageWith_modify record _ _ _ _ _ s) ?_ _
      rintro ⟨evm, used⟩ s
      rfl
    | some target =>
      refine fst_bind_of (fun s => processMessageWith_modify record _ _ _ _ _ s) ?_ _
      rintro ⟨evm, used⟩ s
      rfl

/-- An observed run of a transaction, with its state dropped, is the run with no observer. -/
theorem runTransactionWith_modify [LawfulGasMeter Meter] {fork : Fork}
    -- The observer only changes its state, by `record`, at each event of the run.
    (record : RunEvent fork Meter → σ → σ)
    -- It also changes its state, by `authorize`, when it learns the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) (s : σ) :
    -- The observed run from the state `s`, with its state dropped, is the run unobserved.
    Prod.fst <$> runTransactionWith Meter (M := StateT σ (Except EvmError))
        (fun event => modify (record event)) env block included tx precompiles
        lifted (fun refund => modify (authorize refund)) s =
      runTransaction Meter env block included tx precompiles lifted := by
  rw [runTransactionWith, runTransaction_unfold]
  simp only [fst_liftExcept_bind]
  refine congrArg _ (funext fun target => ?_)
  refine congrArg _ (funext fun state => ?_)
  refine congrArg _ (funext fun message => ?_)
  refine fst_bind_of (fun s => processMessageCallWith_modify record authorize _ _ _ _ _ _ s) ?_ s
  intro output s
  simp only [fst_liftExcept_bind]
  refine congrArg _ (funext fun ⟨state, gasUsed⟩ => ?_)
  rfl

/-- An observed run at the fork of a transaction, state dropped, is the run with no observer. -/
theorem processTransactionWith_modify {fork : Fork}
    -- The observer only changes its state, by `record`, at each event of the run, at each meter.
    (record : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- It also changes its state, by `authorize`, when it learns the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) (s : σ) :
    -- The observed run from the state `s`, with its state dropped, is the run unobserved.
    Prod.fst <$> processTransactionWith (M := StateT σ (Except EvmError))
        (fun event => modify (record event)) env block included tx precompiles
        lifted (fun refund => modify (authorize refund)) s =
      processTransaction env block included tx precompiles lifted := by
  rw [processTransactionWith, withForkMeter, processTransaction_unfold]
  split
  · exact runTransactionWith_modify record authorize env block included tx precompiles lifted s
  · exact runTransactionWith_modify record authorize env block included tx precompiles lifted s

omit [GasMeter Meter] in
/-- Mapping the state of a bind, when both parts map to the second runs, gives the second bind. -/
private theorem map_bind_of {τ α β : Type} (h : σ → τ) {m : StateT σ (Except EvmError) α}
    {f : α → StateT σ (Except EvmError) β} {m' : StateT τ (Except EvmError) α}
    {g : α → StateT τ (Except EvmError) β} (hm : ∀ s, Prod.map id h <$> m s = m' (h s))
    (hf : ∀ a s, Prod.map id h <$> f a s = g a (h s)) (s : σ) :
    Prod.map id h <$> (m >>= f) s = (m' >>= g) (h s) := by
  show Prod.map id h <$> (m s >>= fun p => f p.1 p.2) = m' (h s) >>= fun p => g p.1 p.2
  rw [← hm s]
  cases m s with
  | error e => rfl
  | ok p => exact hf p.1 p.2

omit [GasMeter Meter] in
/-- Mapping the state of a lifted result gives the lifted result. -/
private theorem map_liftExcept {τ α : Type} (h : σ → τ) (x : Except EvmError α) (s : σ) :
    Prod.map id h <$> (liftExcept x : StateT σ (Except EvmError) α) s =
      (liftExcept x : StateT τ (Except EvmError) α) (h s) := by
  cases x <;> rfl

omit [GasMeter Meter] in
/-- Mapping the state of a change of the state gives the change that the map sends it to. -/
private theorem map_modify {τ : Type} (h : σ → τ) {f : σ → σ} {g : τ → τ}
    (hfg : ∀ s, h (f s) = g (h s)) (s : σ) :
    Prod.map id h <$> (modify f : StateT σ (Except EvmError) Unit) s =
      (modify g : StateT τ (Except EvmError) Unit) (h s) := by
  show Except.ok ((), h (f s)) = Except.ok ((), g (h s))
  rw [hfg]

/-- An observed message of a transaction, with its state mapped, is the mapped run. -/
theorem processMessageCallWith_map [LawfulGasMeter Meter] {fork : Fork} {τ : Type} (h : σ → τ)
    -- `f` and `g` record each event of the run, for the first and second observer.
    (f : RunEvent fork Meter → σ → σ)
    (g : RunEvent fork Meter → τ → τ)
    -- The map sends each record of the first observer to the record of the second.
    (hfg : ∀ event s, h (f event s) = g event (h s))
    -- `fa` and `ga` record the refund of the authorizations, for each observer.
    (fa : Nat → σ → σ) (ga : Nat → τ → τ)
    -- The map sends each record of a refund by the first observer to the record of the second.
    (hag : ∀ refund s, h (fa refund s) = ga refund (h s))
    -- Take the chain id, the message, its states, the authorizations and the paid first writes.
    (chainId : Nat) (message : Message fork) (state : TransactionState) (substate : Substate)
    (auths : List Authorization) (paidWrites : Std.ExtTreeSet Address) (s : σ) :
    -- The first observed message from `s`, state mapped by `h`, is the second one from `h s`.
    Prod.map id h <$> processMessageCallWith (Meter := Meter) (M := StateT σ (Except EvmError))
        (fun event => modify (f event)) chainId message state substate auths
        paidWrites (fun refund => modify (fa refund)) s =
      processMessageCallWith (Meter := Meter) (M := StateT τ (Except EvmError))
        (fun event => modify (g event)) chainId message state substate auths
        paidWrites (fun refund => modify (ga refund)) (h s) := by
  rw [processMessageCallWith, processMessageCallWith]
  rcases prepareFirstFrame (Meter := Meter) chainId message state substate auths paidWrites
    with ⟨e, read⟩ | first
  · by_cases aborts : e.aborts <;> simp [aborts] <;> rfl
  · refine map_bind_of h (map_modify h (hag first.refund)) (fun _ s => ?_) s
    cases message.target with
    | none =>
      refine map_bind_of h (fun s => processCreateMessageWith_map h f g hfg _ _ _ _ _ s) ?_ s
      rintro ⟨evm, used⟩ s
      rfl
    | some target =>
      refine map_bind_of h (fun s => processMessageWith_map h f g hfg _ _ _ _ _ s) ?_ s
      rintro ⟨evm, used⟩ s
      rfl

/-- An observed run of a transaction, with its state mapped, is the mapped run. -/
theorem runTransactionWith_map [LawfulGasMeter Meter] {fork : Fork} {τ : Type} (h : σ → τ)
    -- `f` and `g` record each event of the run, for the first and second observer.
    (f : RunEvent fork Meter → σ → σ)
    (g : RunEvent fork Meter → τ → τ)
    -- The map sends each record of the first observer to the record of the second.
    (hfg : ∀ event s, h (f event s) = g event (h s))
    -- `fa` and `ga` record the refund of the authorizations, for each observer.
    (fa : Nat → σ → σ) (ga : Nat → τ → τ)
    -- The map sends each record of a refund by the first observer to the record of the second.
    (hag : ∀ refund s, h (fa refund s) = ga refund (h s))
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) (s : σ) :
    -- The first observed run from `s`, state mapped by `h`, is the second one from `h s`.
    Prod.map id h <$> runTransactionWith Meter (M := StateT σ (Except EvmError))
        (fun event => modify (f event)) env block included tx precompiles lifted
        (fun refund => modify (fa refund)) s =
      runTransactionWith Meter (M := StateT τ (Except EvmError))
        (fun event => modify (g event)) env block included tx precompiles lifted
        (fun refund => modify (ga refund)) (h s) := by
  rw [runTransactionWith, runTransactionWith]
  refine map_bind_of h (map_liftExcept h _) (fun target s => ?_) s
  refine map_bind_of h (map_liftExcept h _) (fun state s => ?_) s
  refine map_bind_of h (map_liftExcept h _) (fun message s => ?_) s
  refine map_bind_of h (fun s => processMessageCallWith_map h f g hfg fa ga hag _ _ _ _ _ _ s)
    (fun output s => ?_) s
  refine map_bind_of h (map_liftExcept h _) (fun ⟨state, gasUsed⟩ s => ?_) s
  refine map_bind_of h (map_liftExcept h _) (fun state s => ?_) s
  rfl

/-- An observed run at the fork of a transaction, with its state mapped, is the mapped run. -/
theorem processTransactionWith_map {fork : Fork} {τ : Type} (h : σ → τ)
    -- `f` and `g` record each event of the run at each meter, for the first and second observer.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    (g : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → τ → τ)
    -- At each meter, the map sends each record of the first observer to the record of the second.
    (hfg : ∀ {Meter : Type} [GasMeter Meter] (event : RunEvent fork Meter) s,
      h (f event s) = g event (h s))
    -- `fa` and `ga` record the refund of the authorizations, for each observer.
    (fa : Nat → σ → σ) (ga : Nat → τ → τ)
    -- The map sends each record of a refund by the first observer to the record of the second.
    (hag : ∀ refund s, h (fa refund s) = ga refund (h s))
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) (s : σ) :
    -- The first observed run from `s`, state mapped by `h`, is the second one from `h s`.
    Prod.map id h <$> processTransactionWith (M := StateT σ (Except EvmError))
        (fun event => modify (f event)) env block included tx precompiles lifted
        (fun refund => modify (fa refund)) s =
      processTransactionWith (M := StateT τ (Except EvmError))
        (fun event => modify (g event)) env block included tx precompiles lifted
        (fun refund => modify (ga refund)) (h s) := by
  rw [processTransactionWith, processTransactionWith, withForkMeter, withForkMeter]
  split
  · exact runTransactionWith_map h f g hfg fa ga hag env block included tx precompiles lifted s
  · exact runTransactionWith_map h f g hfg fa ga hag env block included tx precompiles lifted s

end EthLib.Execution.Transactions
