module

public import EthLib.Execution.Proofs.Evm.Call.AccessesRun
public import EthLib.Execution.Proofs.Evm.Call.ReachedRun
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.RefundStack

/-!
# Proofs: the initial addresses and storage keys stay warm through a transaction

From Berlin, every reached frame keeps the addresses and storage keys warm at the start.

In a successful run this covers every frame that takes a step.

Each waiting caller also keeps the access list warm.

Sources:

- [EIP-2929, Specification][eip2929]: the price of a cold and of a warm access, and the revert.
- [EIP-2930, Specification][eip2930]: the access list starts accessed.
- [EIP-3651, Specification][eip3651]: the beneficiary starts warm from Shapella.

[eip2929]: https://eips.ethereum.org/EIPS/eip-2929#specification
[eip2930]: https://eips.ethereum.org/EIPS/eip-2930#specification
[eip3651]: https://eips.ethereum.org/EIPS/eip-3651#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The first frame of a transaction keeps every access of the substate it is given.

The authorities and a delegate only join the accessed addresses. -/
theorem accessesLe_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    substate.AccessesLe first.substate := by
  cases htarget : message.target with
  -- A creation keeps the substate.
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact .refl _
  -- A call takes the accessed addresses after the authorizations, with its delegate if any.
  | some _ =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    have grow : ∀ address, address ∈ substate.accessedAddresses → address ∈ run.done.accessed :=
      fun _ mem => mem_accessed_foldlM_applyAuthorization run.doneOk mem
    -- The frame takes those addresses, with the delegate if there is one.
    exact run.result_of (fun _ => ⟨grow, fun _ _ mem => mem⟩)
      fun _ _ _ =>
        ⟨fun a mem => Std.ExtTreeSet.mem_insert.mpr (.inr (grow a mem)), fun _ _ mem => mem⟩

/-- Every frame that the message of a transaction reaches holds every access of a substate.

That substate is the one that its first frame is prepared from.

The message runs from that frame, as a call or as a creation. -/
theorem accessesLe_of_runReaches {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {start : BurnStart fork Meter} {reached : Evm fork Meter}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    (reach : RunReaches fork Meter start reached) :
    substate.AccessesLe reached.substate := by
  refine (accessesLe_prepareFirstFrame prepared).trans ?_
  rcases starts with rfl | rfl <;> exact reach.accessesLe

/-- Every address warm at the start stays warm in each reached frame of a call or creation.

From Berlin this includes the sender, recipient or created address and active precompiles.

From Shapella it also includes the beneficiary. -/
theorem accessAddress_fst_of_mem_startAccessedAddresses {chainId : Nat}
    {message : Message fork} {state : State.TransactionState}
    {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {start : BurnStart fork Meter} {reached : Evm fork Meter} {address : Address}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    (reach : RunReaches fork Meter start reached)
    (mem : address ∈ startAccessedAddresses fork coinbase sender target tx) :
    (accessAddress reached address).1 = false :=
  accessAddress_fst_of_mem ((accessesLe_of_runReaches prepared starts reach).addresses _ mem)

omit [GasMeter Meter] in
/-- A storage key that the access list names is warm in a frame that holds the starting accesses. -/
private theorem accessStorageKey_fst_of_accessesLe {coinbase sender target : Address}
    {tx : Transaction} {evm : Evm fork Meter} {access : Access} {key : Bytes32}
    (le : (startSubstate fork coinbase sender target tx).AccessesLe evm.substate)
    (listed : access ∈ tx.accesses) (slot : key ∈ access.slots) :
    (accessStorageKey evm access.account key).1 = false := by
  by_cases hfork : .berlin ≤ fork
  · -- From Berlin the key starts accessed, and the frame keeps it.
    refine accessStorageKey_fst_of_mem (le.storageKeys _ _ ?_)
    exact (mem_startAccessedStorageKeys hfork).mpr ⟨access, listed, rfl, slot⟩
  · -- Before Berlin no access is cold.
    rw [accessStorageKey_of_lt_berlin (Nat.lt_of_not_le hfork)]

omit [GasMeter Meter] in
/-- An address that the access list names is warm in a frame that holds the starting accesses. -/
private theorem accessAddress_fst_of_accessesLe {coinbase sender target : Address}
    {tx : Transaction} {evm : Evm fork Meter} {access : Access}
    (le : (startSubstate fork coinbase sender target tx).AccessesLe evm.substate)
    (listed : access ∈ tx.accesses) : (accessAddress evm access.account).1 = false := by
  by_cases hfork : .berlin ≤ fork
  · -- From Berlin the address starts accessed, and the frame keeps it.
    exact accessAddress_fst_of_mem (le.addresses _ (access_mem_startAccessedAddresses hfork listed))
  · -- Before Berlin no access is cold.
    rw [accessAddress_of_lt_berlin (Nat.lt_of_not_le hfork)]

/-- A storage key that the access list names is warm in every frame of the transaction's message.

So SLOAD and SSTORE price an access to it there as warm, at any depth and after any revert. -/
theorem accessStorageKey_fst_of_mem_accesses {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {start : BurnStart fork Meter} {reached : Evm fork Meter} {access : Access} {key : Bytes32}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    (reach : RunReaches fork Meter start reached) (listed : access ∈ tx.accesses)
    (slot : key ∈ access.slots) :
    (accessStorageKey reached access.account key).1 = false :=
  accessStorageKey_fst_of_accessesLe (accessesLe_of_runReaches prepared starts reach) listed slot

/-- An address that the access list names is warm in every frame of the transaction's message.

So the instructions that read another account price an access to it there as warm. -/
theorem accessAddress_fst_of_mem_accesses {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {start : BurnStart fork Meter} {reached : Evm fork Meter} {access : Access}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    (reach : RunReaches fork Meter start reached) (listed : access ∈ tx.accesses) :
    (accessAddress reached access.account).1 = false :=
  accessAddress_fst_of_accessesLe (accessesLe_of_runReaches prepared starts reach) listed

/-- In the frame, each address and each storage key that the transaction lists is warm. -/
def AccessListWarm (tx : Transaction) (evm : Evm fork Meter) : Prop :=
  ∀ access ∈ tx.accesses, (accessAddress evm access.account).1 = false ∧
    ∀ key ∈ access.slots, (accessStorageKey evm access.account key).1 = false

/-- The access list is warm in every frame that a run of the first frame of a transaction reaches.

That holds at every fork, since no access is cold before Berlin. -/
theorem accessListWarm_of_runReaches {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {start : BurnStart fork Meter} {reached : Evm fork Meter}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    (reach : RunReaches fork Meter start reached) : AccessListWarm tx reached :=
  fun _ listed => ⟨accessAddress_fst_of_mem_accesses prepared starts reach listed,
    fun _ slot => accessStorageKey_fst_of_mem_accesses prepared starts reach listed slot⟩

/-- The access list is warm in each caller that waits in a run of the first frame of a transaction.

The run starts as a call or as a creation. -/
theorem accessListWarm_caller_of_runStack {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {start : BurnStart fork Meter} {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    (stack : RunStack fork Meter start callers reached) :
    ∀ caller ∈ callers, AccessListWarm tx caller := by
  intro caller mem
  -- The run starts from the substate of the first frame, which holds the starting accesses.
  have same : first.substate = start.substate := by rcases starts with rfl | rfl <;> rfl
  have le := accessesLe_prepareFirstFrame prepared
  rw [same] at le
  have held := le.trans (stack.accessesLe_caller caller mem)
  exact fun _ listed => ⟨accessAddress_fst_of_accessesLe held listed,
    fun _ slot => accessStorageKey_fst_of_accessesLe held listed slot⟩

variable [LawfulGasMeter Meter] {σ : Type}

/-- When the call of the first frame of a transaction succeeds, its access list is warm.

It is warm in every frame that the observed run steps.

So a record keeps an invariant when it keeps it at each frame where the access list is warm. -/
theorem processMessageWith_inv_of_accessListWarm {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, AccessListWarm tx evm → inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s)) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ first.message.gas } × σ}
    (run : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) first.message first.state first.substate first.meter
      first.held s = .ok r) :
    inv r.2 :=
  processMessageWith_inv_of_reaches inv f
    (fun _ _ _ reach => keeps _ _ _ (accessListWarm_of_runReaches prepared (.inl rfl) reach))
    ends first.held start run

/-- When the creation of the first frame of a transaction succeeds, its access list is warm.

It is warm in every frame that the observed run steps.

So a record keeps an invariant when it keeps it at each frame where the access list is warm. -/
theorem processCreateMessageWith_inv_of_accessListWarm {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, AccessListWarm tx evm → inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s)) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ first.message.gas } × σ}
    (run : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) first.message first.state first.substate first.meter
      first.held s = .ok r) :
    inv r.2 :=
  processCreateMessageWith_inv_of_reaches inv f
    (fun _ _ _ reach => keeps _ _ _ (accessListWarm_of_runReaches prepared (.inr rfl) reach))
    ends first.held start run

/-- When a transaction runs without an error, its access list is warm in every frame it steps.

That holds at every meter; a call that reverts or halts runs without an error.

So a record keeps an invariant that it keeps at each warm frame and at the end of each message.

It must also keep it at any refund of the authorizations.

From Hegotá the transaction fails, so this says nothing there. -/
theorem processTransactionWith_inv_of_accessListWarm (inv : σ → Prop)
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    (keeps : ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) result s,
      AccessListWarm tx evm → inv s → inv (f (.step evm result) s))
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    (authorize : Nat → σ → σ) (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    inv r.2 :=
  processTransactionWith_inv_of_firstFrameRuns inv f env block included tx precompiles lifted
    authorize authorizes (fun _ _ _ _ _ _ prepared _ _ start h => h.elim
      (processMessageWith_inv_of_accessListWarm prepared inv f keeps ends start)
      (processCreateMessageWith_inv_of_accessListWarm prepared inv f keeps ends start)) start run

/-- Each observed step of a successful transaction keeps the initial addresses warm.

The target is the recipient or the address derived from the sender before its nonce increases.

This covers a call that reverts and the caller that resumes after it. -/
theorem processTransactionWith_inv_of_startAddressesWarm (inv : σ → Prop)
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    (keeps : ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) result s target,
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce tx = .ok target →
      (∀ a ∈ startAccessedAddresses fork env.coinbase included.sender target tx,
        (accessAddress evm a).1 = false) → inv s → inv (f (.step evm result) s))
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    (authorize : Nat → σ → σ) (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    inv r.2 := by
  -- Both meters use the same starting set, computed before the authorizations.
  refine processTransactionWith_inv_of_runTransactionWith inv f env block included tx
    precompiles lifted authorize ?_ ?_ start run
  all_goals
    intro s r hs h
    refine runTransactionWith_inv_of_firstFrameRuns_target inv f env block included tx
      precompiles lifted authorize authorizes ?_ hs h
    intro message state target first ht _ _ prepared _ _ initial runs
    -- Every step is reached from this first frame, even after a nested call reverts.
    rcases runs with call | create
    · exact processMessageWith_inv_of_reaches inv f
        (fun _ _ _ reach => keeps _ _ _ target ht fun _ mem =>
          accessAddress_fst_of_mem_startAccessedAddresses prepared (.inl rfl) reach mem)
        ends first.held initial call
    · exact processCreateMessageWith_inv_of_reaches inv f
        (fun _ _ _ reach => keeps _ _ _ target ht fun _ mem =>
          accessAddress_fst_of_mem_startAccessedAddresses prepared (.inr rfl) reach mem)
        ends first.held initial create

end EthLib.Execution.Transactions
