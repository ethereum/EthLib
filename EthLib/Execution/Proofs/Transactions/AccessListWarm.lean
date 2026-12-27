module

public import EthLib.Execution.Proofs.Evm.Call.AccessesRun
public import EthLib.Execution.Proofs.Evm.Call.ReachedRun
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.RefundStack

/-!
# Proofs: the initial addresses and storage keys stay warm through a transaction

From Berlin, the addresses and storage keys warm at the start stay warm in every reached frame.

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

/-- Every frame that the message of a transaction reaches holds every access of its substate. -/
theorem accessesLe_of_runReaches {chainId : Nat} {message : Message fork}
    -- The state, the substate and the authorizations of the transaction.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    -- The accounts whose first write is paid, and the first frame.
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The start of the run, and a frame that it reaches.
    {start : BurnStart fork Meter} {reached : Evm fork Meter}
    -- The first frame is prepared from `substate`.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The run starts from the first frame, as a call or as a creation.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The run reaches the frame `reached`.
    (reach : RunReaches fork Meter start reached) :
    -- The reached frame holds every address and storage key that `substate` accessed.
    substate.AccessesLe reached.substate := by
  refine (accessesLe_prepareFirstFrame prepared).trans ?_
  rcases starts with rfl | rfl <;> exact reach.accessesLe

/-- Every address warm on entry stays accessed and warm in every reached frame. -/
theorem mem_accessedAddresses_and_warm_of_warmAtFirstFrame
    -- The message, the starting state and the authorizations.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- The first frame and a frame reached from it.
    {first : FirstFrame fork Meter} {start : BurnStart fork Meter} {reached : Evm fork Meter}
    -- The first frame starts after successful preparation.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The run starts with the call or creation of that frame.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The frame can be a nested call or a caller that resumes after a revert.
    (reach : RunReaches fork Meter start reached)
    -- The address starts warm or joins during preparation.
    {address : Address} (mem : WarmAtFirstFrame fork chainId message.txEnv message.target state
      substate.accessedAddresses (GasMeter.start message.gas message.reservoir : Meter)
      paid auths address) :
    -- The frame still holds the address and prices its access as warm.
    address ∈ reached.substate.accessedAddresses ∧ (accessAddress reached address).1 = .warm := by
  have entry := (mem_accessedAddresses_prepareFirstFrame_iff prepared).mpr mem
  have held : first.substate.AccessesLe reached.substate := by
    rcases starts with rfl | rfl <;> exact reach.accessesLe
  have here := held.addresses _ entry
  exact ⟨here, accessAddress_fst_of_mem here⟩

/-- Every address warm at the start stays warm in each reached frame of a call or creation. -/
theorem accessAddress_fst_of_mem_startAccessedAddresses {chainId : Nat}
    -- The message and the state of the transaction.
    {message : Message fork} {state : State.TransactionState}
    -- The beneficiary (warm from Shapella), the sender, the target and the transaction.
    {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The start of the run, a frame that it reaches, and an address.
    {start : BurnStart fork Meter} {reached : Evm fork Meter} {address : Address}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- The run starts from the first frame, as a call or as a creation.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The run reaches the frame `reached`.
    (reach : RunReaches fork Meter start reached)
    -- The address starts warm: from Berlin the sender, the target, the precompiles and listed ones.
    (mem : address ∈ startAccessedAddresses fork coinbase sender target tx) :
    -- An access to the address in the reached frame is warm.
    (accessAddress reached address).1 = .warm :=
  accessAddress_fst_of_mem ((accessesLe_of_runReaches prepared starts reach).addresses _ mem)

omit [GasMeter Meter] in
/-- A storage key that the access list names is warm in a frame that holds the starting accesses. -/
private theorem accessStorageKey_fst_of_accessesLe {coinbase sender target : Address}
    {tx : Transaction} {evm : Evm fork Meter} {access : Access} {key : Bytes32}
    (le : (startSubstate fork coinbase sender target tx).AccessesLe evm.substate)
    (listed : access ∈ tx.accesses) (slot : key ∈ access.slots) :
    (accessStorageKey evm access.account key).1 = .warm := by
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
    (listed : access ∈ tx.accesses) : (accessAddress evm access.account).1 = .warm := by
  by_cases hfork : .berlin ≤ fork
  · -- From Berlin the address starts accessed, and the frame keeps it.
    exact accessAddress_fst_of_mem (le.addresses _ (access_mem_startAccessedAddresses hfork listed))
  · -- Before Berlin no access is cold.
    rw [accessAddress_of_lt_berlin (Nat.lt_of_not_le hfork)]

/-- A storage key that the access list names is warm in every frame of the transaction's message. -/
theorem accessStorageKey_fst_of_mem_accesses {chainId : Nat} {message : Message fork}
    -- The state, the beneficiary, the sender, the target and the transaction.
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The start of the run, a frame that it reaches, an access list entry and a storage key.
    {start : BurnStart fork Meter} {reached : Evm fork Meter} {access : Access} {key : Bytes32}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- The run starts from the first frame, as a call or as a creation.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The run reaches the frame `reached`.
    (reach : RunReaches fork Meter start reached)
    -- The entry is in the access list of the transaction.
    (listed : access ∈ tx.accesses)
    -- The entry names the storage key.
    (slot : key ∈ access.slots) :
    -- An access to that key of the entry's account is warm there, at any depth, after any revert.
    (accessStorageKey reached access.account key).1 = .warm :=
  accessStorageKey_fst_of_accessesLe (accessesLe_of_runReaches prepared starts reach) listed slot

/-- An address that the access list names is warm in every frame of the transaction's message. -/
theorem accessAddress_fst_of_mem_accesses {chainId : Nat} {message : Message fork}
    -- The state, the beneficiary, the sender, the target and the transaction.
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The start of the run, a frame that it reaches, and an access list entry.
    {start : BurnStart fork Meter} {reached : Evm fork Meter} {access : Access}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- The run starts from the first frame, as a call or as a creation.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The run reaches the frame `reached`.
    (reach : RunReaches fork Meter start reached)
    -- The entry is in the access list of the transaction.
    (listed : access ∈ tx.accesses) :
    -- An access to the entry's address is warm there, so instructions that read it price it warm.
    (accessAddress reached access.account).1 = .warm :=
  accessAddress_fst_of_accessesLe (accessesLe_of_runReaches prepared starts reach) listed

/-- In the frame, each address and each storage key that the transaction lists is warm. -/
def AccessListWarm (tx : Transaction) (evm : Evm fork Meter) : Prop :=
  ∀ access ∈ tx.accesses, (accessAddress evm access.account).1 = .warm ∧
    ∀ key ∈ access.slots, (accessStorageKey evm access.account key).1 = .warm

/-- The access list is warm in every frame that a run from a transaction's first frame reaches. -/
theorem accessListWarm_of_runReaches {chainId : Nat} {message : Message fork}
    -- The state, the beneficiary, the sender, the target and the transaction.
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The start of the run, and a frame that it reaches.
    {start : BurnStart fork Meter} {reached : Evm fork Meter}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- The run starts from the first frame, as a call or as a creation.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The run reaches the frame `reached`.
    (reach : RunReaches fork Meter start reached) :
    -- At every fork, each listed address and storage key is warm there; none is cold before Berlin.
    AccessListWarm tx reached :=
  fun _ listed => ⟨accessAddress_fst_of_mem_accesses prepared starts reach listed,
    fun _ slot => accessStorageKey_fst_of_mem_accesses prepared starts reach listed slot⟩

/-- The access list is warm in each caller waiting in a run from a transaction's first frame. -/
theorem accessListWarm_caller_of_runStack {chainId : Nat} {message : Message fork}
    -- The state, the beneficiary, the sender, the target and the transaction.
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The start of the run, the waiting callers, and a frame that it reaches.
    {start : BurnStart fork Meter} {callers : List (Evm fork Meter)} {reached : Evm fork Meter}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- The run starts from the first frame, as a call or as a creation.
    (starts : start = .call first.message first.state first.substate first.meter ∨
      start = .create first.message first.state first.substate first.meter)
    -- The run reaches the frame `reached`, with `callers` waiting for their messages.
    (stack : RunStack fork Meter start callers reached) :
    -- Each listed address and storage key is warm in each waiting caller.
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

/-- A first-frame call that succeeds keeps an invariant that steps keep while the list is warm. -/
theorem processMessageWith_inv_of_accessListWarm {chainId : Nat} {message : Message fork}
    -- The state, the beneficiary, the sender, the target and the transaction.
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- An invariant of the record, and how the record takes in each event of the run.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- Each step keeps the invariant at a frame where the access list is warm.
    (keeps : ∀ evm result s, AccessListWarm tx evm → inv s → inv (f (.step evm result) s))
    -- The end of each message keeps the invariant.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- The record `s` at the start satisfies the invariant.
    {s : σ} (start : inv s)
    -- The result: a frame with at most the gas of the message, and the final record.
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ first.message.gas } × σ}
    -- The observed call of the first frame succeeds with `r`.
    (run : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) first.message first.state first.substate first.meter
      first.held s = .ok r) :
    -- The final record satisfies the invariant.
    inv r.2 :=
  processMessageWith_inv_of_reaches inv f
    (fun _ _ _ reach => keeps _ _ _ (accessListWarm_of_runReaches prepared (.inl rfl) reach))
    ends first.held start run

/-- A successful first-frame creation keeps an invariant that steps keep while the list is warm. -/
theorem processCreateMessageWith_inv_of_accessListWarm {chainId : Nat} {message : Message fork}
    -- The state, the beneficiary, the sender, the target and the transaction.
    {state : State.TransactionState} {coinbase sender target : Address} {tx : Transaction}
    -- The authorizations, the accounts whose first write is paid, and the first frame.
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The first frame is prepared from the starting substate of the transaction.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok first)
    -- An invariant of the record, and how the record takes in each event of the run.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- Each step keeps the invariant at a frame where the access list is warm.
    (keeps : ∀ evm result s, AccessListWarm tx evm → inv s → inv (f (.step evm result) s))
    -- The end of each message keeps the invariant.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- The record `s` at the start satisfies the invariant.
    {s : σ} (start : inv s)
    -- The result: a frame with at most the gas of the message, and the final record.
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ first.message.gas } × σ}
    -- The observed creation of the first frame succeeds with `r`.
    (run : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) first.message first.state first.substate first.meter
      first.held s = .ok r) :
    -- The final record satisfies the invariant.
    inv r.2 :=
  processCreateMessageWith_inv_of_reaches inv f
    (fun _ _ _ reach => keeps _ _ _ (accessListWarm_of_runReaches prepared (.inr rfl) reach))
    ends first.held start run

/-- A transaction without an error keeps an invariant that steps keep while its list is warm. -/
theorem processTransactionWith_inv_of_accessListWarm (inv : σ → Prop)
    -- How the record takes in each event of the run, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- The block environment, the block state, and what the checks of the transaction gave.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    -- The transaction, where each precompile runs, and the rules that a simulation lifts.
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- At every meter, each step keeps the invariant at a frame where the access list is warm.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) result s,
      AccessListWarm tx evm → inv s → inv (f (.step evm result) s))
    -- At every meter, the end of each message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- How the record takes in the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- Each refund of the authorizations keeps the invariant.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The record `s` at the start satisfies the invariant.
    {s : σ} (start : inv s)
    -- The output of the transaction and the final record.
    {r : TransactionOutput × σ}
    -- The transaction runs with no error, as when a call reverts or halts.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record satisfies the invariant.
    inv r.2 :=
  processTransactionWith_inv_of_firstFrameRuns inv f env block included tx precompiles lifted
    authorize authorizes (fun _ _ _ _ _ _ _ prepared _ _ start h => h.elim
      (processMessageWith_inv_of_accessListWarm prepared inv f keeps ends start)
      (processCreateMessageWith_inv_of_accessListWarm prepared inv f keeps ends start)) start run

/-- A record keeps an invariant when each step keeps it while the initial addresses are warm. -/
theorem processTransactionWith_inv_of_startAddressesWarm (inv : σ → Prop)
    -- How the record takes in each event of the run, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- The block environment, the block state, and what the checks of the transaction gave.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    -- The transaction, where each precompile runs, and the rules that a simulation lifts.
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- At every meter, a step keeps the invariant at a frame where the start addresses are warm.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) result s target,
      -- The target comes from the sender's nonce before the transaction increments it.
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat
          tx = .ok target →
      -- If the start addresses are warm at that frame, the step keeps the invariant.
      (∀ a ∈ startAccessedAddresses fork env.coinbase included.sender target tx,
        (accessAddress evm a).1 = .warm) → inv s → inv (f (.step evm result) s))
    -- At every meter, the end of each message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- How the record takes in the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- Each refund of the authorizations keeps the invariant.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The record `s` at the start satisfies the invariant.
    {s : σ} (start : inv s)
    -- The output of the transaction and the final record.
    {r : TransactionOutput × σ}
    -- The transaction runs with no error, as when a call reverts or halts.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record satisfies the invariant.
    inv r.2 :=
  -- Every step is reached from the first frame, even after a nested call reverts.
  processTransactionWith_inv_of_firstFrameRuns inv f env block included tx precompiles lifted
    authorize authorizes (fun _ _ target _ ht _ _ prepared _ _ start h => h.elim
      (processMessageWith_inv_of_reaches inv f (fun _ _ _ reach => keeps _ _ _ target ht
        fun _ mem => accessAddress_fst_of_mem_startAccessedAddresses prepared (.inl rfl) reach mem)
        ends _ start)
      (processCreateMessageWith_inv_of_reaches inv f (fun _ _ _ reach => keeps _ _ _ target ht
        fun _ mem => accessAddress_fst_of_mem_startAccessedAddresses prepared (.inr rfl) reach mem)
        ends _ start)) start run

/-- A record keeps an invariant that each step keeps with the addresses warm on entry. -/
theorem processTransactionWith_inv_of_warmAtFirstFrame (inv : σ → Prop)
    -- How the record takes in each event of the run, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- The block environment, the block state, and what the checks of the transaction gave.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    -- The transaction, where each precompile runs, and the rules that a simulation lifts.
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- At every meter, a step keeps the invariant at a frame where those addresses are warm.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) result s target bought,
      -- The sender's nonce before the purchase of gas determines a creation address.
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat
          tx = .ok target →
      -- The authorizations start from the state after the purchase.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx lifted = .ok bought →
      -- Every starting address, recovered authority and resolved delegate stays warm.
      (∀ a, WarmAtFirstFrame fork env.chainId.toNat
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles
          precompilesOverDelegations := lifted.precompilesOverDelegations } tx.to bought
        (startAccessedAddresses fork env.coinbase included.sender target tx)
        (GasMeter.start (allocateGas fork tx included.intrinsicGas lifted).execution
          (allocateGas fork tx included.intrinsicGas lifted).reservoir : Meter)
        (paidWrites included.sender target tx) tx.authorizations a →
        a ∈ evm.substate.accessedAddresses ∧ (accessAddress evm a).1 = .warm) →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of each message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- How the record takes in the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- Each refund of the authorizations keeps the invariant.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The record `s` at the start satisfies the invariant.
    {s : σ} (start : inv s)
    -- The output of the transaction and the final record.
    {r : TransactionOutput × σ}
    -- The transaction runs with no error, as when a call reverts or halts.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record satisfies the invariant.
    inv r.2 := by
  -- At each meter, the first frame uses the recipient, the bought state and the reservoir.
  have each : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {s : σ}
      {r : TransactionOutput × σ}, inv s →
      runTransactionWith Meter (M := StateT σ (Except EvmError)) (fun event => modify (f event))
        env block included tx precompiles lifted (fun refund => modify (authorize refund)) s =
          .ok r → inv r.2 := by
    intro Meter _ _ s r start run
    refine runTransactionWith_inv_of_firstFrameInputs inv f env block included tx precompiles
      lifted authorize authorizes ?_ start run
    intro message state target first ht bought recipient _ gas reservoir txEnv prepared s r initial
      runs
    -- Every step is reached from the first frame, even after a nested call reverts.
    have step : ∀ (evm : Evm fork Meter) result s (entry : BurnStart fork Meter),
        (entry = .call first.message first.state first.substate first.meter ∨
          entry = .create first.message first.state first.substate first.meter) →
        RunReaches fork Meter entry evm → inv s → inv (f (.step evm result) s) := by
      intro evm result s entry starts reach
      refine keeps evm result s target state ht bought fun a mem => ?_
      rw [← recipient, ← gas, ← reservoir, ← txEnv] at mem
      exact mem_accessedAddresses_and_warm_of_warmAtFirstFrame prepared starts reach mem
    exact runs.elim
      (processMessageWith_inv_of_reaches inv f (fun _ _ _ => step _ _ _ _ (.inl rfl))
        ends first.held initial)
      (processCreateMessageWith_inv_of_reaches inv f (fun _ _ _ => step _ _ _ _ (.inr rfl))
        ends first.held initial)
  exact processTransactionWith_inv_of_runTransactionWith inv f env block included tx precompiles
    lifted authorize each each start run

end EthLib.Execution.Transactions
