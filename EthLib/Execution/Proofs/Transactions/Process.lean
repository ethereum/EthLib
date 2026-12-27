module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Base.Proofs.Address
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Proofs.Transactions.Settlement
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: the start of a transaction, its gas used, and its first frame

The theorems say what a transaction starts with and what its first frame is.

They also give the gas that its run uses and the gas that it adds to its block.

They also say which state errors the first frame and the deletions at the end can give.

They lift an invariant of each run of the first frame to the whole transaction.

Sources:

- [EIP-3529][e3529]: the cap of a fifth on the refund, from London.
- [EIP-7623][e7623]: the call data floor of the gas used, from Pectra.
- [EIP-7778][e7778]: the block counts the gas used before the refund, from Glamsterdam.
- [EIP-8037][e8037]: the meter of state gas, and the state gas that the block counts.

[e3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
[e7623]: https://eips.ethereum.org/EIPS/eip-7623#specification
[e7778]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7778.md#specification
[e8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#integration-with-eip-7778
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {coinbase sender target : Address} {tx : Transaction}

/-- An address of the sender, the target or the precompiles is in the start set. -/
theorem mem_startAccessedAddresses_of_mem {address : Address} (h : .berlin ≤ fork)
    (mem : address ∈ (((∅ : Std.ExtTreeSet Address).insert sender).insert target).insertMany
      (precompileAddresses fork)) :
    address ∈ startAccessedAddresses fork coinbase sender target tx := by
  simp only [startAccessedAddresses, startAccessedAddressesOf, h, ↓reduceIte]
  split <;> simp only [Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.mem_insertMany_list] <;>
    simp_all

/-- From Berlin, a transaction starts with its sender accessed. -/
theorem sender_mem_startAccessedAddresses (h : .berlin ≤ fork) :
    sender ∈ startAccessedAddresses fork coinbase sender target tx :=
  mem_startAccessedAddresses_of_mem h (by simp)

/-- From Berlin, a transaction starts with its recipient, or the address it creates, accessed. -/
theorem target_mem_startAccessedAddresses (h : .berlin ≤ fork) :
    target ∈ startAccessedAddresses fork coinbase sender target tx :=
  mem_startAccessedAddresses_of_mem h (by simp)

/-- An address that some fork adds a precompile at is among the addresses of the table. -/
theorem mem_ADDRESSES_of_addedAt {address : Nat} {added : Fork}
    (h : Precompiles.addedAt address = some added) : address ∈ Precompiles.ADDRESSES := by
  unfold Precompiles.addedAt at h
  split at h <;> simp_all [Precompiles.ADDRESSES]

/-- Each precompile address is among the addresses of the table. -/
theorem mem_ADDRESSES_of_isPrecompile {address : Nat}
    (h : Precompiles.isPrecompile fork address) : address ∈ Precompiles.ADDRESSES := by
  unfold Precompiles.isPrecompile at h
  split at h
  · exact mem_ADDRESSES_of_addedAt (by assumption)
  · simp at h

/-- An address is a precompile address of a fork exactly when the fork has a precompile there. -/
theorem mem_precompileAddresses_iff {address : Address} :
    -- The address is one of the precompile addresses of the fork.
    address ∈ precompileAddresses fork ↔
      -- The fork has a precompile at the number of the address.
      Precompiles.isPrecompile fork address.toU256.toNat = true := by
  constructor
  · intro mem
    obtain ⟨number, hnumber, rfl⟩ := List.mem_map.1 mem
    obtain ⟨hmem, hprecompile⟩ := List.mem_filter.1 hnumber
    -- Every number of the table is below `2^160`, so masking it to an address keeps it.
    have small : ∀ n ∈ Precompiles.ADDRESSES, n < 2 ^ 160 := by decide +kernel
    have := small number hmem
    rw [toNat_toU256_toAddressMasked, BitVec.toNat_ofNat]
    rwa [Nat.mod_eq_of_lt (by omega : number < 2 ^ 256), Nat.mod_eq_of_lt this]
  · intro precompile
    refine List.mem_map.2 ⟨address.toU256.toNat, List.mem_filter.2 ⟨?_, precompile⟩, ?_⟩
    · exact mem_ADDRESSES_of_isPrecompile precompile
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toAddressMasked_toU256]

/-- From Berlin, a transaction starts with every precompile of its fork accessed. -/
theorem precompile_mem_startAccessedAddresses {address : Address} (h : .berlin ≤ fork)
    -- The fork has a precompile at the number of the address.
    (precompile : Precompiles.isPrecompile fork address.toU256.toNat = true) :
    address ∈ startAccessedAddresses fork coinbase sender target tx := by
  refine mem_startAccessedAddresses_of_mem h ?_
  simp only [Std.ExtTreeSet.mem_insertMany_list, List.contains_iff_mem]
  exact .inr (mem_precompileAddresses_iff.2 precompile)

/-- From Berlin, a transaction starts with each address of its access list accessed. -/
theorem access_mem_startAccessedAddresses {access : Access} (h : .berlin ≤ fork)
    (mem : access ∈ tx.accesses) :
    access.account ∈ startAccessedAddresses fork coinbase sender target tx := by
  simp only [startAccessedAddresses, startAccessedAddressesOf, h, ↓reduceIte]
  have : access.account ∈ tx.accesses.map (·.account) := List.mem_map_of_mem mem
  split <;> simp only [Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.mem_insertMany_list,
    List.contains_iff_mem] <;> simp_all

/-- From Shapella, a transaction starts with the beneficiary of its block accessed.

[EIP-3651](https://eips.ethereum.org/EIPS/eip-3651#specification) adds it. -/
theorem coinbase_mem_startAccessedAddresses (h : .shapella ≤ fork) :
    coinbase ∈ startAccessedAddresses fork coinbase sender target tx := by
  have berlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) h
  simp only [startAccessedAddresses, startAccessedAddressesOf, berlin, h, ↓reduceIte]
  exact Std.ExtTreeSet.mem_insert_self

/-- Before Berlin, a transaction starts with no access, since no access counts. -/
theorem startAccessedAddresses_of_lt_berlin (h : fork < .berlin) :
    startAccessedAddresses fork coinbase sender target tx = ∅ := by
  have berlin : ¬Fork.berlin ≤ fork := Nat.not_le_of_lt h
  simp only [startAccessedAddresses, startAccessedAddressesOf, berlin, ↓reduceIte]

/-- A fold of access entries into storage keys keeps the keys it starts from and adds each slot. -/
private theorem mem_getD_foldl_accesses {address : Address} {key : Bytes32}
    (accesses : List Access) (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    key ∈ (accesses.foldl (fun keys access => keys.insert access.account
        ((keys.getD access.account ∅).insertMany access.slots)) keys).getD address ∅ ↔
      key ∈ keys.getD address ∅ ∨
        ∃ access ∈ accesses, access.account = address ∧ key ∈ access.slots := by
  induction accesses generalizing keys with
  | nil => simp
  | cons access rest ih =>
    rw [List.foldl_cons, ih]
    by_cases h : access.account = address
    · subst h
      simp only [Std.ExtTreeMap.getD_insert_self, Std.ExtTreeSet.mem_insertMany_list,
        List.contains_iff_mem, List.mem_cons, exists_eq_or_imp, true_and]
      exact or_assoc
    · simp [Std.ExtTreeMap.getD_insert, h]

/-- From Berlin, a transaction starts with a slot accessed exactly when its access list lists it.

Some entry must name the address of the slot and list the slot.

When two entries name one address, the slots of both count. -/
theorem mem_startAccessedStorageKeys {address : Address} {key : Bytes32} (h : .berlin ≤ fork) :
    key ∈ (startAccessedStorageKeys fork tx).getD address ∅ ↔
      ∃ access ∈ tx.accesses, access.account = address ∧ key ∈ access.slots := by
  simp only [startAccessedStorageKeys, h, ↓reduceIte, mem_getD_foldl_accesses]
  simp

/-- Before Berlin, a transaction starts with no storage key accessed, since no access counts. -/
theorem startAccessedStorageKeys_of_lt_berlin (h : fork < .berlin) :
    startAccessedStorageKeys fork tx = ∅ := by
  have berlin : ¬Fork.berlin ≤ fork := Nat.not_le_of_lt h
  simp only [startAccessedStorageKeys, berlin, ↓reduceIte]

/-- At Glamsterdam, a transaction runs with the meter of EIP-8037.

That holds for every map of precompiles and every choice of lifted rules. -/
theorem processTransaction_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {precompiles : Address → Option Address}
    {lifted : LiftedRules} (h : .glamsterdam ≤ fork) :
    processTransaction env block included tx precompiles lifted =
      runTransaction StateGasMeter env block included tx precompiles lifted := by
  simp only [processTransaction_unfold, h, ↓reduceIte, GE.ge]

/-! ## The first frame -/

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {chainId : Nat}
  {message : Message fork} {state : State.TransactionState} {substate : Substate}
  {auths : List Authorization} {paid : Std.ExtTreeSet Address}

/-- An address that starts warm, or that a call warms by [EIP-7702][behavior].

A delegate joins by [its rule for transaction origination][origination].

[behavior]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[origination]: https://eips.ethereum.org/EIPS/eip-7702#transaction-origination -/
def WarmAtFirstFrame (fork : Fork) (chainId : Nat) (txEnv : TransactionEnvironment fork)
    (recipient : Option Address) (state : State.TransactionState)
    (accessed : Std.ExtTreeSet Address) (meter : Meter) (paid : Std.ExtTreeSet Address)
    (auths : List Authorization) (address : Address) : Prop :=
  -- Every starting address stays; a creation adds nothing else.
  address ∈ accessed ∨ ∃ target, recipient = some target ∧
    -- A call counts only when the fold of its tuples ends without error.
    ∃ done, applyAuthorizations fork chainId state accessed meter paid auths = .ok done ∧
      -- Step 4 of EIP-7702 warms the authority even if step 5 or 6 then skips the tuple.
      ((∃ auth ∈ auths, authorizationInScope chainId auth = true ∧
          recoverAuthority auth = some address) ∨
        -- Only the code of the recipient after all tuples decides which delegate joins.
        --
        -- A code names a delegate only from Pectra, and a simulation may run a precompile instead.
        ∃ code, done.state.getAccountCode target = .ok code ∧
          delegateOf txEnv target code = some address)

omit [LawfulGasMeter Meter] in
/-- The first frame holds exactly the addresses warm on entry. -/
theorem mem_accessedAddresses_prepareFirstFrame_iff {first : FirstFrame fork Meter}
    -- Preparation succeeds with this first frame.
    (prepared : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) {address : Address} :
    -- Membership means the starting set, a recovered authority in scope or the resolved delegate.
    address ∈ first.substate.accessedAddresses ↔
      WarmAtFirstFrame fork chainId message.txEnv message.target state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir : Meter) paid auths address := by
  cases target : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps target prepared
    simp only [WarmAtFirstFrame, reduceCtorEq, false_and, exists_false, or_false]
    rfl
  | some recipient =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps target prepared
    -- Recording the reads keeps the recipient's code after the authorizations.
    have code : run.done.state.getAccountCode recipient = .ok run.code := by
      have read := run.codeOk
      rw [run.readOk] at read
      split at read <;> exact read
    -- Substitute the unique fold result and the code read from it.
    simp only [WarmAtFirstFrame, Option.some.injEq, exists_eq_left', run.doneOk,
      Except.ok.injEq, code]
    have fold := mem_accessed_foldlM_applyAuthorization_iff (address := address) run.doneOk
    refine run.result_of ?_ ?_
    · intro direct
      simp only [direct, reduceCtorEq, or_false]
      exact fold
    · intro delegate _ named
      change address ∈ run.done.accessed.insert delegate ↔ _
      rw [Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq, fold, named, Option.some.injEq,
        or_comm, or_assoc]

/-- A message whose first frame fails to start halts with the state from before it.

So a transaction keeps the higher nonce and the fee of its sender, which come before its message.

The halt keeps only the reads of the preparation, from the state `read`.

No execution gas is left, the reservoir comes back whole, and no state gas is used. -/
theorem processMessageCall_of_halt {e : EvmError} {read : State.TransactionState}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read))
    (halts : e.aborts = false) :
    processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok (.ofHalt (state.withReadsOf read) message.reservoir e) := by
  simp only [processMessageCall_unfold, h, halts, Bool.false_eq_true, ↓reduceIte]

/-- A creation at an address with code or a nonce halts before its frame, at every fork.

That is the collision of EIP-684.

The state stays as before, with the read of the created address.

No execution gas is left, the reservoir comes back whole, and no state gas is used. -/
theorem processMessageCall_create_of_accountDeployable_eq_false
    (htarget : message.target = none)
    (hcollision : state.accountDeployable message.currentTarget = false) :
    processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok (.ofHalt (state.recordAccountRead message.currentTarget) message.reservoir
        (.addressCollision message.currentTarget)) :=
  -- The halt keeps the reads of the preparation, which are the reads of the state with its read.
  processMessageCall_of_halt
    (prepareFirstFrame_create_of_accountDeployable_eq_false htarget hcollision) rfl

/-- A message call that succeeds halts at its preparation or runs its first frame. -/
theorem processMessageCall_ok_cases {output : CallOutput}
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- Either the preparation fails with an error that does not abort, and the call halts.
    (∃ (e : EvmError) (read : State.TransactionState),
      prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
        .error (e, read) ∧ e.aborts = false ∧
      -- The halt keeps the state with the reads of the preparation.
      output = .ofHalt (state.withReadsOf read) message.reservoir e) ∨
    -- Or the preparation gives the first frame `first`.
    ∃ first, prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
        .ok first ∧
      -- A creation runs `first` to a frame `evm`, with no refund.
      ((message.target = none ∧ ∃ evm used,
        processCreateMessage fork first.message first.state first.substate first.meter first.held =
          .ok ⟨evm, used⟩ ∧ output = .ofFrame evm 0 evm.substate.touchedAccounts) ∨
      -- A call to `target` runs `first` to a frame `evm`, with the refund of the authorizations.
      ∃ target, message.target = some target ∧ ∃ evm used,
        processMessage fork first.message first.state first.substate first.meter first.held =
          .ok ⟨evm, used⟩ ∧
        -- From Spurious Dragon and before Paris, an existing empty recipient counts as touched.
        output = .ofFrame evm first.refund
          (if fork ≥ .spuriousDragon ∧ fork < .paris ∧ evm.state.accountExistsAndIsEmpty target
            then evm.substate.touchedAccounts.insert target
            else evm.substate.touchedAccounts)) := by
  rw [processMessageCall_unfold] at h
  split at h
  · rename_i e read hprep
    split at h
    · cases h
    · cases h
      exact .inl ⟨e, read, hprep, Bool.eq_false_iff.mpr ‹_›, rfl⟩
  · rename_i first hprep
    refine .inr ⟨first, hprep, ?_⟩
    split at h
    · rename_i hnone
      obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact .inl ⟨hnone, evm, used, hrun, rfl⟩
    · rename_i target hsome
      obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact .inr ⟨target, hsome, evm, used, hrun, rfl⟩

/-- A message call that fails aborts at its preparation or fails in its first frame. -/
theorem processMessageCall_error_cases {e : EvmError}
    -- The message call fails with `e`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .error e) :
    -- Either the preparation fails with `e`, which aborts, with the state `read` of its reads.
    (∃ read : State.TransactionState,
      prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
        .error (e, read) ∧ e.aborts = true) ∨
    -- Or the preparation gives the first frame `first`.
    ∃ first, prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
        .ok first ∧
      -- A creation fails with `e` when it runs `first`.
      ((message.target = none ∧
        processCreateMessage fork first.message first.state first.substate first.meter first.held =
          .error e) ∨
      -- A call to `target` fails with `e` when it runs `first`.
      ∃ target, message.target = some target ∧
        processMessage fork first.message first.state first.substate first.meter first.held =
          .error e) := by
  rw [processMessageCall_unfold] at h
  split at h
  · rename_i e' read hprep
    split at h
    · rename_i aborts
      cases h
      exact .inl ⟨read, hprep, aborts⟩
    · cases h
  · rename_i first hprep
    refine .inr ⟨first, hprep, ?_⟩
    split at h
    · rename_i hnone
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact .inl ⟨hnone, h⟩
      · cases h
    · rename_i target hsome
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact .inr ⟨target, hsome, h⟩
      · cases h

omit [LawfulGasMeter Meter] in
/-- The first frame of a call that moves no ether, after its authorizations end with `done`. -/
theorem prepareFirstFrame_of_applyAuthorizations {target : Address} {c : ByteArray}
    {done : Delegations Meter}
    -- The message is a call to `target`.
    (htarget : message.target = some target)
    -- The message moves no ether.
    (hvalue : message.value = 0)
    -- The authorizations, from the fresh meter of the message, end with `done`.
    (hdone : applyAuthorizations fork chainId state substate.accessedAddresses
      (GasMeter.start message.gas message.reservoir) paid auths = .ok done)
    -- The recipient `target` holds the code `c` in the state of `done`.
    (hcode : done.state.getCode (done.state.getAccount target).codeHash = .ok c)
    -- From Pectra, `c` must not be a delegation indicator.
    (hdelegate : fork ≥ .pectra → delegatedAddress c = none) :
    -- The first frame of the message starts, and it is the frame below.
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      -- The frame runs `c` with the gas that its meter holds.
      .ok (.ofMeter { message with code := c }
        -- Its state is the state of `done` with the read of the recipient.
        (done.state.recordAccountRead target)
        -- Its accessed addresses and its refund are those of `done`.
        { substate with accessedAddresses := done.accessed } done.refund
        -- The meter of the frame is the meter of `done`, committed.
        (GasMeter.commit done.meter)) := by
  have hcode' : (done.state.recordAccountRead target).getCode
      ((done.state.recordAccountRead target).getAccount target).codeHash = .ok c := hcode
  have hnone : delegateOf message.txEnv target c = none := by
    unfold delegateOf
    split
    · rename_i h
      exact hdelegate h.1
    · rfl
  -- A call that moves no ether keeps the state of `done`, pays no state gas and names no delegate.
  --
  -- With no delegate, the meter and the code of the recipient stand in for those of a delegate.
  exact prepareFirstFrame_call_eq_result
    { targetOk := htarget, done, doneOk := hdone, read := done.state, readOk := by simp [hvalue],
      meter := GasMeter.commit done.meter, meterOk := by simp [hvalue], code := c,
      codeOk := hcode', delegate := none, delegateOk := hnone,
      charged := GasMeter.commit done.meter, chargedOk := nofun, delegateCode := c,
      delegateCodeOk := nofun }

omit [LawfulGasMeter Meter] in
/-- Up to BPO5, a call whose authorizations succeed has the first frame of the call without them.

That call starts from the state and the accesses that the authorizations leave.

The frame then takes the refund of the authorizations.

So when one of the two calls fails, the other fails with the same error and state. -/
theorem prepareFirstFrame_eq_of_applyAuthorizations_of_lt_glamsterdam
    {target : Address} {done : Delegations Meter}
    -- The fork comes before Glamsterdam.
    (hfork : fork < .glamsterdam)
    -- The message is a call to `target`.
    (htarget : message.target = some target)
    -- The authorizations, from the fresh meter of the message, end with `done`.
    (hdone : applyAuthorizations fork chainId state substate.accessedAddresses
      (GasMeter.start message.gas message.reservoir) paid auths = .ok done) :
    -- The first frame of the call with its authorizations is the frame below.
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      -- The frame then takes the refund of `done`.
      (fun first => { first with refund := done.refund }) <$>
        -- It is the frame of the call with no authorizations, from the state of `done`.
        prepareFirstFrame (Meter := Meter) chainId message done.state
          -- Its accessed addresses are those of `done`.
          { substate with accessedAddresses := done.accessed } [] paid := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hfork
  -- Up to BPO5, the authorizations leave the meter as it was.
  have hmeter : done.meter = GasMeter.start message.gas message.reservoir :=
    meter_foldlM_applyAuthorization_of_lt_glamsterdam hfork hdone
  unfold prepareFirstFrame
  simp only [htarget, hpre, false_and, ↓reduceIte]
  rw [hdone, ok_bind]
  simp only [applyAuthorizations, List.foldlM_nil, pure_bind, map_bind, hmeter]
  refine congrArg _ (funext fun code => ?_)
  split
  · rw [map_bind]
    rfl
  · rfl

omit [LawfulGasMeter Meter] in
/-- When the authorizations of a call fail, its first frame fails with the same error and state. -/
theorem prepareFirstFrame_of_applyAuthorizations_error {target : Address}
    {e : EvmError × State.TransactionState} (htarget : message.target = some target)
    (hdone : applyAuthorizations fork chainId state substate.accessedAddresses
      (GasMeter.start (Meter := Meter) message.gas message.reservoir) paid auths = .error e) :
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .error e := by
  simp only [prepareFirstFrame, htarget, hdone, bind, Except.bind]

omit [LawfulGasMeter Meter] in
/-- Up to BPO5, the first frame of a call fails only with an error that aborts the whole run.

That error comes from a missing code.

So up to BPO5, a call in a transaction that runs to its end starts its first frame. -/
theorem aborts_of_prepareFirstFrame_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    {target : Address} {e : EvmError} {read : State.TransactionState}
    (htarget : message.target = some target)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read)) :
    e.aborts = true := by
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hfork
  -- A missing code comes out as an error of the state.
  have hstate : ∀ {α : Type} {x : Except State.StateError α} {s : State.TransactionState},
      x.mapError (fun e => (EvmError.state e, s)) = .error (e, read) → e.aborts = true := by
    intro α x s hx
    cases x with
    | error e' =>
      simp only [Except.mapError, Except.error.injEq, Prod.mk.injEq] at hx
      rw [← hx.1]
      rfl
    | ok _ => cases hx
  unfold prepareFirstFrame at h
  rw [htarget] at h
  dsimp only at h
  rcases bind_eq_error h with hauth | ⟨done, -, h⟩
  · exact aborts_of_foldlM_applyAuthorization_of_lt_glamsterdam hfork hauth
  simp only [hpre, false_and, ↓reduceIte] at h
  rcases bind_eq_error h with hcharge | ⟨meter, -, h⟩
  · cases hcharge
  rcases bind_eq_error h with hcode | ⟨code, -, h⟩
  · exact hstate hcode
  split at h
  · rcases bind_eq_error h with hcharge | ⟨meter', -, h⟩
    · cases hcharge
    rcases bind_eq_error h with hcode | ⟨code', -, h⟩
    · exact hstate hcode
    · cases h
  · cases h

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A step that runs only when `c` holds, under an error map, then the rest: one of them fails. -/
private theorem ite_mapError_bind_eq_error {c : Prop} [Decidable c] {α β ε ε' : Type}
    {f : ε → ε'} {x : Except ε α} {a : α} {k : α → Except ε' β} {err : ε'}
    (h : (if c then x.mapError f >>= k else pure a >>= k) = .error err) :
    (c ∧ x.mapError f = .error err) ∨ ∃ b, k b = .error err := by
  split at h
  · rename_i hc
    rcases bind_eq_error h with hx | ⟨b, -, hk⟩
    · exact .inl ⟨hc, hx⟩
    · exact .inr ⟨b, hk⟩
  · exact .inr ⟨a, h⟩

/-- The first frame of a call fails only out of gas from Glamsterdam, or when a code is missing.

Its charges are those of [EIP-2780][eip2780], with the state gas of [EIP-8037][eip8037].

[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#runtime-gas-costs
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification -/
theorem prepareFirstFrame_call_error {target : Address} {e : EvmError}
    {read : State.TransactionState}
    -- The message is a call to `target`.
    (htarget : message.target = some target)
    -- The preparation of its first frame fails with `e`, with the state `read` of its reads.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read)) :
    -- Either the fork is Glamsterdam or later and the gas ran out.
    (.glamsterdam ≤ fork ∧ e = .outOfGas) ∨
      -- Or the code at some hash is missing from the state.
      ∃ codeHash, e = .state (.missingCode codeHash) := by
  -- From Glamsterdam, the frame and its authorizations pay, and a charge fails only out of gas.
  have charged : ∀ {x : Except EvmError Meter} {s : State.TransactionState},
      (∀ {e'}, x = .error e' → e' = .outOfGas) → x.mapError (·, s) = .error (e, read) →
      e = .outOfGas := by
    intro x s hcharge hx
    obtain ⟨e', he', heq⟩ := mapError_eq_error hx
    cases heq
    exact hcharge he'
  -- A read of a code fails only when the code at its hash is missing.
  have missing : ∀ {tx s : State.TransactionState} {address : Address},
      (tx.getAccountCode address).mapError (fun e => (EvmError.state e, s)) = .error (e, read) →
      ∃ codeHash, e = .state (.missingCode codeHash) := by
    intro tx s address hx
    obtain ⟨stateError, hcode, heq⟩ := mapError_eq_error hx
    cases heq
    exact ⟨_, by rw [State.TransactionState.error_getCode hcode]⟩
  unfold prepareFirstFrame at h
  rw [htarget] at h
  dsimp only at h
  -- The authorizations fail out of gas from Glamsterdam, or on a missing code.
  rcases bind_eq_error h with hauth | ⟨done, -, h⟩
  · exact foldlM_applyAuthorization_error hauth
  -- From Glamsterdam, a new account's state gas, when the call moves ether to an account not alive.
  rcases ite_mapError_bind_eq_error h with ⟨hcond, hcharge⟩ | ⟨meter, h⟩
  · exact .inl ⟨hcond.1, charged LawfulGasMeter.chargeState_error hcharge⟩
  -- The code of the recipient.
  rcases bind_eq_error h with hcode | ⟨code, -, h⟩
  · exact .inr (missing hcode)
  split at h
  · -- From Glamsterdam, the access to the delegate.
    rcases ite_mapError_bind_eq_error h with ⟨hfork, hcharge⟩ | ⟨meter', h⟩
    · exact .inl ⟨hfork, charged LawfulGasMeter.charge_error hcharge⟩
    -- The code of the delegate.
    rcases bind_eq_error h with hcode | ⟨code', -, h⟩
    · exact .inr (missing hcode)
    · cases h
  · cases h

/-- The first frame of a creation fails only on a collision, or out of gas from Glamsterdam.

The collision is that of [EIP-684][eip684], and the charge that of [EIP-2780][eip2780].

[eip684]: https://eips.ethereum.org/EIPS/eip-684#specification
[eip2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#account-creation-and-access-charges -/
theorem prepareFirstFrame_create_error {e : EvmError} {read : State.TransactionState}
    -- The message is a creation.
    (htarget : message.target = none)
    -- The preparation of its first frame fails with `e`, with the state `read` of its reads.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .error (e, read)) :
    -- Either the created address has code or a nonce.
    e = .addressCollision message.currentTarget ∨
      -- Or the fork is Glamsterdam or later and the gas ran out.
      (.glamsterdam ≤ fork ∧ e = .outOfGas) := by
  unfold prepareFirstFrame at h
  rw [htarget] at h
  dsimp only at h
  split at h
  · -- From Glamsterdam, a new account's state gas, at an address empty before the transaction.
    --
    -- The meter's charges fail only out of gas.
    rcases ite_mapError_bind_eq_error h with ⟨hcond, hcharge⟩ | ⟨meter, h⟩
    · obtain ⟨e', he', heq⟩ := mapError_eq_error hcharge
      cases heq
      exact .inr ⟨hcond.1, LawfulGasMeter.chargeState_error he'⟩
    · cases h
  · -- The collision of EIP-684.
    cases h
    exact .inl rfl

omit [LawfulGasMeter Meter] in
/-- The first frame of a call that moves no ether and applies no authorization. -/
theorem prepareFirstFrame_of_value_eq_zero {target : Address} {c : ByteArray}
    -- The message is a call to `target`.
    (htarget : message.target = some target)
    -- The message moves no ether.
    (hvalue : message.value = 0)
    -- The recipient `target` holds the code `c`.
    (hcode : state.getCode (state.getAccount target).codeHash = .ok c)
    -- From Pectra, `c` is no delegation indicator.
    (hdelegate : fork ≥ .pectra → delegatedAddress c = none) :
    -- With no authorization, the first frame of the message starts, and it is the frame below.
    prepareFirstFrame (Meter := Meter) chainId message state substate [] paid =
      -- The frame runs `c` with the gas that its meter holds.
      .ok (.ofMeter { message with code := c }
        -- Its state records the read of the recipient.
        (state.recordAccountRead target)
        -- Its substate is the one given, and it has no refund.
        substate 0
        -- Its meter is the fresh meter of the message, committed.
        (GasMeter.commit (GasMeter.start message.gas message.reservoir : Meter))) :=
  prepareFirstFrame_of_applyAuthorizations (done := ⟨state, substate.accessedAddresses, 0,
    GasMeter.start message.gas message.reservoir, paid, ∅⟩) htarget hvalue rfl hcode hdelegate

/-- When the preparation succeeds, a call reports the error and output of its first frame. -/
theorem processMessageCall_error_output
    -- The first frame of the call.
    {first : FirstFrame fork Meter}
    -- The recipient makes this a call.
    (hto : message.target = some target)
    -- The preparation of the call gives that frame.
    (hfirst : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    -- The error and output of the transaction call are those of its first message.
    (processMessageCall (Meter := Meter) chainId message state substate auths paid).map
        (fun out => (out.error, out.output)) =
      -- Both come from the frame that ends the message, even on a revert.
      (processMessage fork first.message first.state first.substate first.meter first.held).map
        (fun ended => (ended.val.error, ended.val.output)) := by
  rw [processMessageCall_unfold, hfirst, hto]
  dsimp only
  cases processMessage fork first.message first.state first.substate first.meter first.held with
  | error _ => rfl
  | ok ended =>
    cases he : ended.val.error <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, CallOutput.ofFrame, he]

/-- A halt before the first frame leaves no execution gas, the whole reservoir and no state gas. -/
theorem ofHalt_gas (state : State.TransactionState) (reservoir : Nat) (e : EvmError) :
    (CallOutput.ofHalt state reservoir e).gasLeft = 0 ∧
      (CallOutput.ofHalt state reservoir e).reservoir = reservoir ∧
      (CallOutput.ofHalt state reservoir e).stateGasUsed = 0 ∧
      (CallOutput.ofHalt state reservoir e).state = state :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Up to BPO5, a transaction runs with one counter of the gas left.

That holds for every map of precompiles and every choice of lifted rules. -/
theorem processTransaction_of_lt_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {precompiles : Address → Option Address}
    {lifted : LiftedRules} (h : fork < .glamsterdam) :
    processTransaction env block included tx precompiles lifted =
      runTransaction Nat env block included tx precompiles lifted := by
  have hpre : ¬Fork.glamsterdam ≤ fork := Nat.not_le_of_lt h
  simp only [processTransaction_unfold, hpre, ↓reduceIte, GE.ge]

/-! ## The meter of the first frame -/

section Meter

variable {Q : Meter → Meter → Prop} (refl : ∀ meter, Q meter meter)
  (trans : ∀ {a b c}, Q a b → Q b c → Q a c)
  (charge : ∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
    Q meter after)
  (chargeState : ∀ {meter after : Meter} {amount : Nat},
    GasMeter.chargeState meter amount = .ok after → Q meter after)

include refl trans charge chargeState

omit [LawfulGasMeter Meter] in
/-- The first frame of a message starts with a meter related to the fresh meter of the message.

The relation must hold of each charge and of a commit. -/
theorem meter_prepareFirstFrame (commit : ∀ meter : Meter, Q meter (GasMeter.commit meter))
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    Q (GasMeter.start message.gas message.reservoir) first.meter := by
  cases htarget : message.target with
  | none =>
    -- A creation pays at most the state gas of a new account.
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    have hmeter := run.meterOk
    -- The frame of the run starts with the meter of the run.
    show Q _ run.meter
    split at hmeter
    · exact chargeState hmeter
    · rw [hmeter]
      exact refl _
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- The authorizations charge the meter, which is then committed.
    have hdone :=
      trans (meter_applyAuthorizations refl trans charge chargeState run.doneOk) (commit _)
    -- A call that moves ether can pay the state gas of a new account.
    have hcharged : Q (GasMeter.start message.gas message.reservoir) run.meter := by
      have hmeter := run.meterOk
      split at hmeter
      · exact trans hdone (chargeState hmeter)
      · rw [hmeter]
        exact hdone
    -- The frame starts with that meter, or with the meter after the access to a delegate.
    refine run.result_of (fun _ => hcharged) fun delegate named _ => ?_
    -- The access to a delegate can be charged.
    have hmeter' := run.chargedOk delegate named
    split at hmeter'
    · exact trans hcharged (charge hmeter')
    · rw [hmeter']
      exact hcharged

omit [LawfulGasMeter Meter] refl trans charge chargeState in
/-- The message of the first frame holds exactly the gas that its meter holds. -/
theorem gas_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.message.gas = GasMeter.gasHeld first.meter := by
  obtain ⟨⟨_, _, _, hm⟩, -⟩ := prepareFirstFrame_fields h
  rw [hm]

omit [LawfulGasMeter Meter] refl trans charge chargeState in
/-- The state of the first frame has read the address that the message runs at.

A creation reads the address it creates, and a call reads its recipient.

This holds when the recipient of a call is the address that its message runs at. -/
theorem currentRead_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    message.currentTarget ∈ first.state.accountReads := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact Std.ExtTreeSet.mem_insert_self
  | some target =>
    obtain rfl := recipient target htarget
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- With or without a delegate, the frame starts from a state that has read the recipient.
    refine run.result_of (fun _ => ?_) fun _ _ _ => ?_ <;>
    simp [FirstFrame.ofMeter, State.TransactionState.recordAccountRead, Std.ExtTreeSet.mem_insert]

end Meter

/-! ## The gas used -/

/-- The message of a transaction starts at depth 0. -/
theorem depth_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} {message : Message fork}
    (h : transactionMessage env txEnv sender target gas tx = .ok message) :
    message.depth = 0 := by
  cases transactionMessage_eq.symm.trans h
  rfl

/-- The message of a transaction holds the gas it is given. -/
theorem gas_transactionMessage {env : BlockEnvironment fork} {txEnv : TransactionEnvironment fork}
    {sender target : Address} {gas : Nat} {tx : Transaction} {message : Message fork}
    (h : transactionMessage env txEnv sender target gas tx = .ok message) :
    message.gas = gas := by
  cases transactionMessage_eq.symm.trans h
  rfl

/-- The message of a transaction carries the transaction environment it is given. -/
theorem txEnv_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} {message : Message fork}
    -- The transaction gives the message `message`.
    (h : transactionMessage env txEnv sender target gas tx = .ok message) :
    -- Its transaction environment is `txEnv`.
    message.txEnv = txEnv := by
  cases transactionMessage_eq.symm.trans h
  rfl

/-- The message of a transaction keeps its recipient, and runs at the address it is given. -/
theorem target_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} {message : Message fork}
    (h : transactionMessage env txEnv sender target gas tx = .ok message) :
    message.target = tx.to ∧ message.currentTarget = target := by
  cases transactionMessage_eq.symm.trans h
  exact ⟨rfl, rfl⟩

/-- If a transaction calls an account, its message runs at the recipient. -/
theorem recipient_of_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {nonce gas : Nat} {message : Message fork}
    (htarget : messageTarget sender nonce tx = .ok target)
    (hmessage : transactionMessage env txEnv sender target gas tx = .ok message) :
    ∀ t, message.target = some t → t = message.currentTarget := by
  intro t ht
  obtain ⟨hto, hcur⟩ := target_transactionMessage hmessage
  rw [hto] at ht
  rw [hcur]
  unfold messageTarget at htarget
  rw [ht] at htarget
  exact Except.ok.inj htarget

/-- The message of a transaction comes from its sender. -/
theorem caller_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} {message : Message fork}
    (h : transactionMessage env txEnv sender target gas tx = .ok message) :
    message.caller = sender := by
  cases transactionMessage_eq.symm.trans h
  rfl

/-- The message of a transaction that creates runs the code of no account. -/
theorem codeAddress_transactionMessage {env : BlockEnvironment fork}
    {txEnv : TransactionEnvironment fork} {sender target : Address} {gas : Nat}
    {tx : Transaction} {message : Message fork}
    (h : transactionMessage env txEnv sender target gas tx = .ok message)
    (create : message.target = none) : message.codeAddress = none := by
  cases transactionMessage_eq.symm.trans h
  exact create

/-- With one counter of gas, a message given no reservoir hands back none. -/
private theorem processMessageCall_reservoir {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Nat) chainId { message with reservoir := 0 } state substate
      auths paid = .ok output) :
    output.reservoir = 0 := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · split at h
    · obtain ⟨⟨evm, _⟩, -, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact reservoir_ofFrame _ _ _
    · obtain ⟨⟨evm, _⟩, -, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact reservoir_ofFrame _ _ _

/-- The steps of a run of a transaction, in order, with the values that they give. -/
def TransactionRun (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (out : TransactionOutput) (target : Address)
    (bought : State.TransactionState) (message : Message fork) (output : CallOutput)
    (settled : State.TransactionState) : Prop :=
  -- The gas past the intrinsic gas splits into the execution gas and the reservoir of `message`.
  let gas := allocateGas fork tx included.intrinsicGas
  -- The message goes to `target`.
  messageTarget included.sender
      ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
    -- The sender buys the gas, which gives the state `bought`.
    buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
    transactionMessage env
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
          precompilesOverDelegations := false }
        included.sender target gas.execution tx = .ok message ∧
    -- The message call gives `output`.
    processMessageCall (Meter := Meter) env.chainId.toNat
        { message with reservoir := gas.reservoir } bought
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx) = .ok output ∧
    -- The block counts the gas of the transaction.
    --
    -- The gas left of the run is the execution gas left plus the reservoir left.
    out.blockGas =
      transactionBlockGas fork included.sender tx (output.gasLeft + output.reservoir)
        output.refund output.stateGasUsed ∧
    -- The gas is then settled on the state that the message leaves.
    --
    -- That gives the state `settled`.
    settleGas env output.state included.sender tx (output.gasLeft + output.reservoir)
        output.refund = .ok (settled, out.gasUsed) ∧
    -- Then the accounts to delete and the empty touched accounts are deleted.
    deleteAccounts fork settled output = .ok out.state

/-- A transaction runs to `out` exactly when each step of its run succeeds and builds `out`.

It holds with any lawful gas meter, any precompiles and any lifted rules. -/
theorem runTransaction_eq_ok_iff {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {precompiles : Address → Option Address} {lifted : LiftedRules}
    {out : TransactionOutput} :
    -- The run of the transaction gives `out`.
    runTransaction Meter env block included tx precompiles lifted = .ok out ↔
      -- Exactly when each step of the run succeeds, with the values below.
      ∃ target bought message output settled used final,
        -- The message goes to `target`, from the nonce of the sender before the transaction.
        messageTarget included.sender
            ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
          .ok target ∧
        -- The sender buys the gas, which gives the state `bought`.
        buyGas env (State.TransactionState.ofBlock block) included.sender tx lifted =
          .ok bought ∧
        -- The message of the transaction gets the execution gas of the allocation.
        transactionMessage env
            { origin := included.sender, gasPrice := included.gasPrice,
              blobVersionedHashes := fun _ => tx.blobHashes, precompiles
              precompilesOverDelegations := lifted.precompilesOverDelegations }
            included.sender target (allocateGas fork tx included.intrinsicGas lifted).execution tx =
          .ok message ∧
        -- The message call, with the reservoir of the allocation, gives `output`.
        processMessageCall (Meter := Meter) env.chainId.toNat
            { message with
              reservoir := (allocateGas fork tx included.intrinsicGas lifted).reservoir }
            bought (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
            (paidWrites included.sender target tx) =
          .ok output ∧
        -- The settlement, with the gas left and the reservoir left, gives `settled` and `used`.
        settleGas env output.state included.sender tx (output.gasLeft + output.reservoir)
            output.refund lifted =
          .ok (settled, used) ∧
        -- The deletions give the state `final`.
        deleteAccounts fork settled output = .ok final ∧
        -- The output holds `final`, `used`, and the logs, error and returned data of `output`.
        --
        -- Its gas counts come from the gas left, the reservoir left and the refund of `output`.
        out =
          { state := final
            gasUsed := used
            blockGas := transactionBlockGas fork included.sender tx
              (output.gasLeft + output.reservoir) output.refund output.stateGasUsed
            logs := output.logs
            simulatedLogs := output.simulatedLogs
            error := output.error
            messageOutput := output.output
            gasBeforeRefund := gasUsed fork included.sender tx (output.gasLeft + output.reservoir) 0
            refund := refundOf fork (tx.gas.toNat - (output.gasLeft + output.reservoir))
              output.refund } := by
  rw [runTransaction_unfold]
  constructor
  · intro h
    obtain ⟨target, hTarget, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨bought, hBought, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨message, hMessage, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨output, hOutput, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨settled, used⟩, hSettle, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨final, hFinal, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ⟨target, bought, message, output, settled, used, final, hTarget,
      Base.mapError_ok_iff.mp hBought, hMessage, hOutput, Base.mapError_ok_iff.mp hSettle,
      Base.mapError_ok_iff.mp hFinal, rfl⟩
  · rintro ⟨target, bought, message, output, settled, used, final, hTarget, hBought, hMessage,
      hOutput, hSettle, hFinal, rfl⟩
    simp only [hTarget, hBought, hMessage, hOutput, hSettle, hFinal, Except.mapError, bind,
      Except.bind, pure, Except.pure]

/-- A transaction that runs takes each step of the run, in order, with any gas meter. -/
theorem runTransaction_eq_ok {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out) :
    ∃ target bought message output settled,
      TransactionRun Meter env block included tx out target bought message output settled := by
  obtain ⟨target, bought, message, output, settled, used, final, hTarget, hBought, hMessage,
    hOutput, hSettle, hFinal, rfl⟩ := runTransaction_eq_ok_iff.mp h
  exact ⟨target, bought, message, output, settled, hTarget, hBought, hMessage, hOutput, rfl,
    hSettle, hFinal⟩

/-- Two runs of a transaction to the same output take the same steps, with the same values. -/
theorem TransactionRun.unique {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    -- Take the values that each of the two runs takes at its steps.
    {target target' : Address}
    {bought bought' : State.TransactionState} {message message' : Message fork}
    {output output' : CallOutput} {settled settled' : State.TransactionState}
    -- The first run takes its steps to `out`, with the unprimed values.
    (h : TransactionRun Meter env block included tx out target bought message output settled)
    -- The second run takes its steps to `out`, with the primed values.
    (h' : TransactionRun Meter env block included tx out target' bought' message' output'
      settled') :
    -- The two runs send the message to the same target.
    target' = target ∧
      -- They have the same state after the sender buys the gas.
      bought' = bought ∧
      -- They run the same message.
      message' = message ∧
      -- The message call gives the same output.
      output' = output ∧
      -- They have the same state after the gas is settled.
      settled' = settled := by
  obtain ⟨t, b, m, o, -, s, -⟩ := h
  obtain ⟨t', b', m', o', -, s', -⟩ := h'
  have ht : target' = target := by
    rw [t] at t'
    exact (Except.ok.inj t').symm
  subst ht
  have hb : bought' = bought := by
    rw [b] at b'
    exact (Except.ok.inj b').symm
  subst hb
  have hm : message' = message := by
    rw [m] at m'
    exact (Except.ok.inj m').symm
  subst hm
  have ho : output' = output := by
    rw [o] at o'
    exact (Except.ok.inj o').symm
  subst ho
  rw [s] at s'
  exact ⟨rfl, rfl, rfl, rfl, (Prod.mk.inj (Except.ok.inj s')).1.symm⟩

/-- Up to BPO5, a transaction that runs takes each step of the run, in order. -/
private theorem processTransaction_eq_ok_of_lt {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput} {follow : Bool}
    -- The fork is before Glamsterdam.
    (hlt : fork < .glamsterdam)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx some
      { precompilesOverDelegations := follow } = .ok out) :
    -- There are a target, a state `bought`, a message, a call output and a state `settled`.
    ∃ target bought message output settled,
      -- The message goes to the recipient, or to the address that the creation makes.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The message gets the gas limit minus the intrinsic gas.
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
            precompilesOverDelegations := follow }
          included.sender target (tx.gas.toNat - included.intrinsicGas) tx = .ok message ∧
      -- The message call, with no reservoir and on the state `bought`, gives `output`.
      processMessageCall (Meter := Nat) env.chainId.toNat { message with reservoir := 0 } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- With no reservoir, the block counts the gas with the gas left of the message alone.
      out.blockGas =
        transactionBlockGas fork included.sender tx output.gasLeft output.refund
          output.stateGasUsed ∧
      -- The gas is settled with that gas left, which gives the state `settled` and the gas used.
      settleGas env output.state included.sender tx output.gasLeft output.refund =
        .ok (settled, out.gasUsed) ∧
      -- Then the accounts to delete and the empty touched accounts are deleted.
      deleteAccounts fork settled output = .ok out.state := by
  rw [processTransaction_of_lt_glamsterdam hlt] at h
  obtain ⟨target, bought, message, output, settled, used, final, hTarget, hBought, hMessage,
      hOutput, hSettle, hDeleted, rfl⟩ := runTransaction_eq_ok_iff.mp h
  -- The flag reaches the message alone; the gas rules are those of no lifted rule.
  have hA : allocateGas fork tx included.intrinsicGas { precompilesOverDelegations := follow } =
      allocateGas fork tx included.intrinsicGas := rfl
  rw [hA] at hMessage hOutput
  simp only [allocateGas_of_lt hlt] at hMessage hOutput
  have hRes := processMessageCall_reservoir hOutput
  rw [hRes, Nat.add_zero] at hSettle
  refine ⟨target, bought, message, output, settled, hTarget, hBought, hMessage, hOutput, ?_,
    hSettle, hDeleted⟩
  dsimp only
  rw [hRes, Nat.add_zero]

/-- Before London, the gas used of a transaction that runs follows from its message. -/
theorem processTransaction_gasUsed_of_lt_london {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The fork is before London.
    (hlt : fork < .london)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- There are a target, a state `bought`, a message and a call output.
    ∃ target bought message output,
      -- The message goes to the recipient, or to the address that the creation makes.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The message gets the gas limit minus the intrinsic gas.
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
            precompilesOverDelegations := false }
          included.sender target (tx.gas.toNat - included.intrinsicGas) tx = .ok message ∧
      -- The message call runs on the state after the sender buys the gas.
      processMessageCall (Meter := Nat) env.chainId.toNat { message with reservoir := 0 } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- The gas used is the gas limit minus the gas left and the refund.
      out.gasUsed = tx.gas.toNat - output.gasLeft -
        -- The refund is the refund counter of the message, at most half of the gas used before it.
        min ((tx.gas.toNat - output.gasLeft) / 2) output.refund ∧
      -- The block counts that gas used, no state gas, and the blob gas of the transaction.
      out.blockGas = ⟨out.gasUsed, 0, calculateTotalBlobGas tx⟩ := by
  have hGlam : fork < .glamsterdam := Nat.lt_trans hlt (by decide)
  obtain ⟨target, bought, message, output, _, hTarget, hBought, hMessage, hOutput, hBlock,
      hSettle, -⟩ :=
    processTransaction_eq_ok_of_lt hGlam h
  have hLondon : ¬fork ≥ .london := Nat.not_le_of_lt hlt
  have hPectra : ¬fork ≥ .pectra :=
    Nat.not_le_of_lt (Nat.lt_trans hlt (by decide))
  have hUsed : out.gasUsed = gasUsed fork included.sender tx output.gasLeft output.refund :=
    settleGas_gasUsed hSettle
  refine ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, ?_, ?_⟩
  · simpa only [gasUsed, gasRefund_eq_min, maxRefundQuotient,
      hLondon, hPectra, ↓reduceIte] using hUsed
  · rw [hBlock, transactionBlockGas_of_lt hGlam, hUsed]

/-- From London to Dencun, the gas used of a transaction that runs follows from its message. -/
theorem processTransaction_gasUsed_of_london_of_lt_pectra {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The fork is London or later.
    (hLondon : .london ≤ fork)
    -- The fork is before Pectra.
    (hlt : fork < .pectra)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- There are a target, a state `bought`, a message and a call output.
    ∃ target bought message output,
      -- The message goes to the recipient, or to the address that the creation makes.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The message gets the gas limit minus the intrinsic gas.
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
            precompilesOverDelegations := false }
          included.sender target (tx.gas.toNat - included.intrinsicGas) tx = .ok message ∧
      -- The message call runs on the state after the sender buys the gas.
      processMessageCall (Meter := Nat) env.chainId.toNat { message with reservoir := 0 } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- By EIP-3529 (specification), the gas used is the gas limit less the gas left and refund.
      out.gasUsed = tx.gas.toNat - output.gasLeft -
        -- The refund is the refund counter, at most a fifth of the gas used before it.
        min ((tx.gas.toNat - output.gasLeft) / 5) output.refund ∧
      -- The block counts that gas used, no state gas, and the blob gas of the transaction.
      out.blockGas = ⟨out.gasUsed, 0, calculateTotalBlobGas tx⟩ := by
  have hGlam : fork < .glamsterdam := Nat.lt_trans hlt (by decide)
  obtain ⟨target, bought, message, output, _, hTarget, hBought, hMessage, hOutput, hBlock,
      hSettle, -⟩ :=
    processTransaction_eq_ok_of_lt hGlam h
  have hPectra : ¬fork ≥ .pectra := Nat.not_le_of_lt hlt
  have hUsed : out.gasUsed = gasUsed fork included.sender tx output.gasLeft output.refund :=
    settleGas_gasUsed hSettle
  refine ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, ?_, ?_⟩
  · simpa only [gasUsed, gasRefund_eq_min, maxRefundQuotient,
      hLondon, hPectra, ↓reduceIte, GE.ge] using hUsed
  · rw [hBlock, transactionBlockGas_of_lt hGlam, hUsed]

/-- From Pectra to BPO5, the gas used of a transaction that runs follows from its message. -/
theorem processTransaction_gasUsed {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    -- The fork is Pectra or later.
    (hPectra : .pectra ≤ fork)
    -- The fork is before Glamsterdam.
    (hlt : fork < .glamsterdam)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out) :
    -- There are a target, a state `bought`, a message and a call output.
    ∃ target bought message output,
      -- The message goes to the recipient, or to the address that the creation makes.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The message gets the gas limit minus the intrinsic gas.
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
            precompilesOverDelegations := false }
          included.sender target (tx.gas.toNat - included.intrinsicGas) tx = .ok message ∧
      -- The message call runs on the state after the sender buys the gas.
      processMessageCall (Meter := Nat) env.chainId.toNat { message with reservoir := 0 } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- By EIP-3529 (specification), the gas used is the gas limit less the gas left and refund.
      out.gasUsed = max (tx.gas.toNat - output.gasLeft -
          -- The refund is the refund counter, at most a fifth of the gas used before it.
          min ((tx.gas.toNat - output.gasLeft) / 5) output.refund)
        -- By EIP-7623 (specification), it is the call data floor instead, when that is larger.
        (calldataFloor fork included.sender tx) ∧
      -- The block counts that gas used, no state gas, and the blob gas of the transaction.
      out.blockGas = ⟨out.gasUsed, 0, calculateTotalBlobGas tx⟩ := by
  obtain ⟨target, bought, message, output, _, hTarget, hBought, hMessage, hOutput, hBlock,
      hSettle, -⟩ :=
    processTransaction_eq_ok_of_lt hlt h
  have hLondon : fork ≥ .london := Nat.le_trans (by decide) hPectra
  have hUsed : out.gasUsed = gasUsed fork included.sender tx output.gasLeft output.refund :=
    settleGas_gasUsed hSettle
  refine ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, ?_, ?_⟩
  · simpa only [gasUsed, gasRefund_eq_min, maxRefundQuotient,
      hLondon, hPectra, ↓reduceIte] using hUsed
  · rw [hBlock, transactionBlockGas_of_lt hlt, hUsed]

/-- At Glamsterdam, the gas used and the block gas of a run follow from its message. -/
theorem processTransaction_gasUsed_of_glamsterdam {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput} {follow : Bool}
    -- The fork is Glamsterdam or later.
    (hGlam : .glamsterdam ≤ fork)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx some
      { precompilesOverDelegations := follow } = .ok out) :
    -- By EIP-8037 (reservoir model), gas past the intrinsic gas goes to execution and reservoir.
    let gas := allocateGas fork tx included.intrinsicGas
    -- There are a target, a state `bought`, a message and a call output.
    ∃ target bought message output,
      -- The message goes to the recipient, or to the address that the creation makes.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok target ∧
      -- The sender buys the gas, which gives the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The message gets the execution gas.
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
            precompilesOverDelegations := follow }
          included.sender target gas.execution tx = .ok message ∧
      -- The message call runs with the reservoir, on the state after the sender buys the gas.
      processMessageCall (Meter := StateGasMeter) env.chainId.toNat
          { message with reservoir := gas.reservoir } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- The gas left of the run is the execution gas left plus the reservoir left.
      let gasLeft := output.gasLeft + output.reservoir
      -- The gas used is the gas limit minus that gas left and the refund.
      out.gasUsed = max (tx.gas.toNat - gasLeft -
          -- The refund is the refund counter, at most a fifth of the gas used before it.
          min ((tx.gas.toNat - gasLeft) / 5) output.refund)
        -- It is the call data floor instead, when that floor is larger.
        (calldataFloor fork included.sender tx) ∧
      -- By EIP-8037 (EIP-7778 integration), the block counts the execution, state and blob gas.
      out.blockGas =
        -- By EIP-7778 (specification), execution gas is gas used before the refund less state gas.
        ⟨max (tx.gas.toNat - gasLeft - output.stateGasUsed.toNat)
            -- That execution gas is never below the call data floor.
            (calldataFloor fork included.sender tx),
          -- It counts the state gas used, or 0 when negative, a case that the EIP leaves open.
          output.stateGasUsed.toNat,
          -- The block also counts the blob gas of the transaction.
          calculateTotalBlobGas tx⟩ := by
  obtain ⟨target, bought, message, output, _, _, _, hTarget, hBought, hMessage, hOutput,
      hSettle, -, rfl⟩ :=
    runTransaction_eq_ok_iff.mp (by rwa [processTransaction_of_glamsterdam hGlam] at h)
  have hLondon : fork ≥ .london := Nat.le_trans (by decide) hGlam
  have hPectra : fork ≥ .pectra := Nat.le_trans (by decide) hGlam
  refine ⟨target, bought, message, output, hTarget, hBought, hMessage, hOutput, ?_, ?_⟩
  · simp only [settleGas_gasUsed hSettle, gasUsed, gasRefund_eq_min,
      maxRefundQuotient, hLondon, hPectra, ↓reduceIte, GE.ge]
  · simp only [transactionBlockGas, hGlam, ↓reduceIte, GE.ge]

/-! ## The counts of the block -/

/-- A transaction that runs adds its own blob gas to the blob gas of its block, at every fork. -/
theorem processTransaction_blockGas_blob {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) :
    out.blockGas.blob = calculateTotalBlobGas tx := by
  rw [processTransaction_unfold] at h
  have hBlock : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter],
      runTransaction Meter env block included tx = .ok out →
        out.blockGas.blob = calculateTotalBlobGas tx := by
    intro Meter _ _ hRun
    obtain ⟨_, _, _, _, _, -, -, -, -, hGas, -⟩ := runTransaction_eq_ok hRun
    rw [hGas, transactionBlockGas]
    split <;> rfl
  split at h
  · exact hBlock h
  · exact hBlock h

/-- Up to BPO5, a transaction that runs adds at most its gas limit to the gas of its block.

The gas limit is assumed to cover the least gas, as the validity check ensures. -/
theorem processTransaction_blockGas_execution_le_of_lt {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput} {follow : Bool}
    (hlt : fork < .glamsterdam) (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    (h : processTransaction env block included tx some
      { precompilesOverDelegations := follow } = .ok out) :
    out.blockGas.execution ≤ tx.gas.toNat := by
  obtain ⟨_, _, _, output, _, -, -, -, -, hBlock, -, -⟩ := processTransaction_eq_ok_of_lt hlt h
  rw [hBlock, transactionBlockGas_of_lt hlt]
  exact gasUsed_le_gas hMin _ _

/-- Up to BPO5, a transaction that runs adds its gas used, after the refund, to its block. -/
theorem processTransaction_blockGas_execution_of_lt {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (hlt : fork < .glamsterdam) (h : processTransaction env block included tx = .ok out) :
    out.blockGas.execution = out.gasUsed := by
  obtain ⟨_, _, _, output, _, -, -, -, -, hBlock, hSettle, -⟩ :=
    processTransaction_eq_ok_of_lt hlt h
  rw [hBlock, transactionBlockGas_of_lt hlt, settleGas_gasUsed hSettle]

/-- Up to BPO5, a transaction that runs adds no state gas to its block. -/
theorem processTransaction_blockGas_state_of_lt {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput} {follow : Bool}
    (hlt : fork < .glamsterdam) (h : processTransaction env block included tx some
      { precompilesOverDelegations := follow } = .ok out) :
    out.blockGas.state = 0 := by
  obtain ⟨_, _, _, output, _, -, -, -, -, hBlock, -, -⟩ := processTransaction_eq_ok_of_lt hlt h
  rw [hBlock, transactionBlockGas_of_lt hlt]

/-- A transaction that runs uses at most the execution gas plus the state gas it adds to its block.

It holds at every fork. -/
theorem processTransaction_gasUsed_le_add {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) :
    out.gasUsed ≤ out.blockGas.execution + out.blockGas.state := by
  by_cases hGlam : .glamsterdam ≤ fork
  · obtain ⟨_, _, _, output, _, -, -, -, -, hBlock, hSettle, -⟩ := runTransaction_eq_ok
      (by rwa [processTransaction_of_glamsterdam hGlam] at h)
    have hSub := gasUsed_sub_le_transactionBlockGas hGlam included.sender tx
      (output.gasLeft + output.reservoir) output.refund output.stateGasUsed
    have hState := transactionBlockGas_state hGlam included.sender tx
      (output.gasLeft + output.reservoir) output.refund output.stateGasUsed
    rw [hBlock, settleGas_gasUsed hSettle]
    omega
  · have hExecution := processTransaction_blockGas_execution_of_lt (Nat.lt_of_not_le hGlam) h
    have hState := processTransaction_blockGas_state_of_lt (Nat.lt_of_not_le hGlam) h
    omega

/-- A transaction that runs uses at most its gas limit.

The gas limit must cover the least gas. -/
theorem processTransaction_gasUsed_le_gas {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    (h : processTransaction env block included tx = .ok out) :
    out.gasUsed ≤ tx.gas.toNat := by
  -- The settlement counts the gas used, whichever meter the run takes.
  have hUsed : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter],
      runTransaction Meter env block included tx = .ok out → out.gasUsed ≤ tx.gas.toNat := by
    intro Meter _ _ hRun
    obtain ⟨_, _, _, _, _, -, -, -, -, -, hSettle, -⟩ := runTransaction_eq_ok hRun
    rw [settleGas_gasUsed hSettle]
    exact gasUsed_le_gas hMin _ _
  rw [processTransaction_unfold] at h
  split at h
  · exact hUsed h
  · exact hUsed h

/-- A refund never raises the gas used: the gas used is at most the gas used with no refund. -/
theorem gasUsed_le_gasUsed_zero (fork : Fork) (sender : Address) (tx : Transaction)
    (gasLeft refundCounter : Nat) :
    gasUsed fork sender tx gasLeft refundCounter ≤ gasUsed fork sender tx gasLeft 0 := by
  simp only [gasUsed, gasRefund_eq_min, Nat.min_zero, Nat.sub_zero]
  split
  · exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · exact Nat.sub_le _ _

/-- A transaction that runs used at most the gas that it used before its refund.

That holds for every map of the precompiles and every lifted rule of a simulation. -/
theorem runTransaction_gasUsed_le {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput} {precompiles : Address → Option Address}
    {lifted : LiftedRules}
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    out.gasUsed ≤ out.gasBeforeRefund := by
  rw [runTransaction_unfold] at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨output, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hSettle, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have hUsed : used = gasUsed fork included.sender tx (output.gasLeft + output.reservoir)
      output.refund := by
    obtain ⟨-, -, -, rfl⟩ := settleGas_eq_ok_iff.mp (Base.mapError_ok_iff.mp hSettle)
    rfl
  rw [hUsed]
  exact gasUsed_le_gasUsed_zero _ _ _ _ _

/-! ## Failures of the state outside the frames -/

/-- The deletions at the end of a transaction never fail. -/
theorem deleteAccounts_ne_error (state : State.TransactionState) (output : CallOutput)
    (e : State.StateError) : deleteAccounts fork state output ≠ .error e := by
  intro h
  unfold deleteAccounts at h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at h
    refine foldlM_ne_error_of_step (fun _ _ h => ?_) _ _ h
    split at h
    · cases State.TransactionState.modifyState_eq_error.mp h
    · cases h
  · cases h

/-- A run that fails with a state error fails at the gas purchase, in its call or at settlement. -/
theorem runTransaction_state_error_cases {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {e : State.StateError}
    -- Take the precompile of each code address, and the rules that a simulation lifts.
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- The run fails with `.state e`.
    (h : runTransaction Meter env block included tx precompiles lifted = .error (.state e)) :
    -- Either the purchase of gas from the block state fails with `e`.
    buyGas env (State.TransactionState.ofBlock block) included.sender tx lifted = .error e ∨
    -- Or there are a target, a state `bought` and a message.
    ∃ (target : Address) (bought : State.TransactionState) (message : Message fork),
      -- The target selection succeeds, since it fails only with an encoding error.
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
          .ok target ∧
      -- The purchase of gas succeeds with the state `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx lifted = .ok bought ∧
      -- The message, built with the execution gas of the allocation, is `message`.
      transactionMessage env
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles
          precompilesOverDelegations := lifted.precompilesOverDelegations }
        included.sender target (allocateGas fork tx included.intrinsicGas lifted).execution tx =
          .ok message ∧
      -- Either the call, with the reservoir that the allocation gives, fails with `.state e`.
      (processMessageCall (Meter := Meter) env.chainId.toNat
          { message with
            reservoir := (allocateGas fork tx included.intrinsicGas lifted).reservoir }
          bought (startSubstate fork env.coinbase included.sender target tx)
          tx.authorizations (paidWrites included.sender target tx) = .error (.state e) ∨
        -- Or there is a call output.
        ∃ output,
          -- The same call succeeds with `output`.
          processMessageCall (Meter := Meter) env.chainId.toNat
            { message with
              reservoir := (allocateGas fork tx included.intrinsicGas lifted).reservoir }
            bought (startSubstate fork env.coinbase included.sender target tx)
            tx.authorizations (paidWrites included.sender target tx) = .ok output ∧
          -- The settlement of gas fails with `e`.
          settleGas env output.state included.sender tx (output.gasLeft + output.reservoir)
            output.refund lifted = .error e) := by
  rw [runTransaction_unfold] at h
  rcases Base.bind_eq_error h with h | ⟨target, htarget, h⟩
  · unfold messageTarget at h
    split at h
    · cases h
    · obtain ⟨e', -, he⟩ := Base.mapError_eq_error h
      cases he
  rcases Base.bind_eq_error h with h | ⟨bought, hbought, h⟩
  · obtain ⟨e', he, hee⟩ := Base.mapError_eq_error h
    cases hee
    exact .inl he
  refine .inr ⟨target, bought, ?_⟩
  rcases Base.bind_eq_error h with h | ⟨message, hmsg, h⟩
  · rw [transactionMessage_eq] at h
    cases h
  refine ⟨message, htarget, Base.mapError_ok_iff.mp hbought, hmsg, ?_⟩
  rcases Base.bind_eq_error h with h | ⟨output, houtput, h⟩
  · exact .inl h
  refine .inr ⟨output, houtput, ?_⟩
  rcases Base.bind_eq_error h with h | ⟨⟨settled, used⟩, -, h⟩
  · obtain ⟨e', he, hee⟩ := Base.mapError_eq_error h
    cases hee
    exact he
  rcases Base.bind_eq_error h with h | ⟨deleted, -, h⟩
  · obtain ⟨e', he, hee⟩ := Base.mapError_eq_error h
    cases hee
    exact absurd he (deleteAccounts_ne_error _ _ _)
  · cases h

section FirstFrame

variable {e : State.StateError} (ne : ∀ c, e ≠ .missingCode c)
include ne

/-- The first frame of a message fails with a state error only for a missing code. -/
theorem prepareFirstFrame_ne_state (read : State.TransactionState) :
    prepareFirstFrame (Meter := Meter) chainId message state substate auths paid ≠
      .error (.state e, read) := by
  intro h
  cases htarget : message.target with
  -- A creation fails on a collision or out of gas, neither of which is a state error.
  | none => rcases prepareFirstFrame_create_error htarget h with h | ⟨-, h⟩ <;> cases h
  -- A call fails out of gas, or on a missing code.
  | some target =>
    rcases prepareFirstFrame_call_error htarget h with ⟨-, h⟩ | ⟨codeHash, h⟩
    · cases h
    · cases h
      exact ne codeHash rfl

end FirstFrame

/-! ## An invariant of each run of the first frame holds for the transaction -/

section FirstFrameRun

variable {σ : Type}

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A lifted result that leads to a successful run is a success, and the rest runs from it. -/
private theorem liftExcept_bind_eq_ok {α β : Type} {x : Except EvmError α}
    {g : α → StateT σ (Except EvmError) β} {s : σ} {r : β × σ}
    (h : (liftExcept x >>= g) s = .ok r) : ∃ a, x = .ok a ∧ g a s = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The observed run of the first frame, as a call or as a creation, ends with `r`. -/
def FirstFrameRuns (f : RunEvent fork Meter → σ → σ)
    (first : FirstFrame fork Meter) (s : σ)
    (r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ first.message.gas } × σ) : Prop :=
  processMessageWith (M := StateT σ (Except EvmError)) fork (fun event => modify (f event))
      first.message first.state first.substate first.meter first.held s = .ok r ∨
    processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) first.message first.state first.substate first.meter
      first.held s = .ok r

/-- An observed run of a transaction keeps an invariant when its run at each meter does. -/
theorem processTransactionWith_inv_of_runTransactionWith (inv : σ → Prop)
    -- The observer changes its state, by `f`, at each event of the run, at each meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The observer changes its state, by `authorize`, when it learns the refund.
    (authorize : Nat → σ → σ)
    -- The run whose meter counts one number of gas, used before Glamsterdam, keeps the invariant.
    (nat : ∀ {s : σ} {r : TransactionOutput × σ}, inv s →
      runTransactionWith Nat (M := StateT σ (Except EvmError)) (fun event => modify (f event))
        env block included tx precompiles lifted (fun refund => modify (authorize refund)) s =
          .ok r → inv r.2)
    -- The run whose meter also counts state gas, used from Glamsterdam, keeps the invariant.
    (stateGas : ∀ {s : σ} {r : TransactionOutput × σ}, inv s →
      runTransactionWith StateGasMeter (M := StateT σ (Except EvmError))
        (fun event => modify (f event)) env block included tx precompiles lifted
        (fun refund => modify (authorize refund)) s = .ok r → inv r.2)
    -- The state `s` satisfies the invariant.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run from `s` gives `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The state after the run satisfies the invariant.
    inv r.2 := by
  rw [processTransactionWith, withForkMeter] at run
  -- Each fork runs the transaction with one meter.
  by_cases glamsterdam : fork ≥ .glamsterdam
  · rw [ite_eq_left glamsterdam] at run
    exact stateGas start run
  · rw [ite_eq_right glamsterdam] at run
    exact nat start run

/-- An observed message keeps an invariant when each run of a first frame prepared from it does. -/
theorem processMessageCallWith_inv_of_firstFrameRuns
    -- `inv` is the invariant, and `f` changes the state at each event of the run.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- The observer changes its state, by `authorize`, when it learns the refund.
    (authorize : Nat → σ → σ)
    -- The record of the refund of the authorizations keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- Take the chain id, the message, its states, the authorizations and the paid first writes.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    -- Each observed run of a first frame prepared from the message keeps the invariant.
    (runs : ∀ first, prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first → ∀ {s r}, inv s → FirstFrameRuns f first s r → inv r.2)
    -- The state `s` satisfies the invariant.
    {s : σ} (start : inv s) {r : CallOutput × σ}
    -- The observed message from `s` gives `r`.
    (run : processMessageCallWith (Meter := Meter) (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) chainId message state substate auths paid
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The state after the message satisfies the invariant.
    inv r.2 := by
  rw [processMessageCallWith] at run
  rcases hp : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · rw [hp] at run
    by_cases aborts : e.aborts <;>
      simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        bind, Except.bind, Except.pure] at run
    subst run
    exact start
  · rw [hp] at run
    dsimp only at run
    -- The refund of the authorizations keeps the invariant.
    obtain ⟨⟨_, s⟩, hs, run⟩ := Base.stateT_bind_eq_ok run
    cases hs
    replace start := authorizes first.refund _ start
    cases ht : message.target <;> simp only [ht] at run
    · obtain ⟨⟨⟨evm, used⟩, s'⟩, hrun, rest⟩ := Base.stateT_bind_eq_ok run
      cases rest
      exact runs first hp start (Or.inr hrun)
    · obtain ⟨⟨⟨evm, used⟩, s'⟩, hrun, rest⟩ := Base.stateT_bind_eq_ok run
      cases rest
      exact runs first hp start (Or.inl hrun)

/-- An observed run keeps an invariant that each run of its first frame keeps.

Each such run may use the recipient, the state after the purchase of gas and the reservoir. -/
theorem runTransactionWith_inv_of_firstFrameInputs
    -- `inv` is the invariant, and `f` changes the state at each event of the run.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The observer changes its state, by `authorize`, when it learns the refund.
    (authorize : Nat → σ → σ)
    -- The record of the refund of the authorizations keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- Each observed run of a first frame prepared from the message keeps the invariant.
    (runs : ∀ (message : Message fork) state target first,
      -- `target` is the recipient, or the address from the nonce of the sender before the run.
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
          .ok target →
      -- Preparation sees the state after the sender buys gas and increments its nonce.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx lifted = .ok state →
      -- The message targets the recipient of the transaction, or none for a creation.
      message.target = tx.to →
      -- The message starts at depth 0.
      message.depth = 0 →
      -- It holds the execution gas of the transaction.
      message.gas = (allocateGas fork tx included.intrinsicGas lifted).execution →
      -- It holds the reservoir of state gas of the transaction, 0 before Glamsterdam.
      message.reservoir = (allocateGas fork tx included.intrinsicGas lifted).reservoir →
      -- It carries the transaction environment of the run.
      message.txEnv =
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles
          precompilesOverDelegations := lifted.precompilesOverDelegations } →
      -- The first frame comes from the starting substate and the authorizations of the transaction.
      prepareFirstFrame (Meter := Meter) env.chainId.toNat message state
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx) = .ok first →
      -- Each observed run of that frame from a state with the invariant ends in one with it.
      ∀ {s r}, inv s → FirstFrameRuns f first s r → inv r.2)
    -- The state `s` satisfies the invariant.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run from `s` gives `r`.
    (run : runTransactionWith Meter (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The state after the run satisfies the invariant.
    inv r.2 := by
  rw [runTransactionWith] at run
  obtain ⟨target, ht, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨state, bought, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨message, hm, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨⟨output, s'⟩, hcall, run⟩ := Base.stateT_bind_eq_ok run
  have back : inv s' := processMessageCallWith_inv_of_firstFrameRuns inv f authorize authorizes
    (runs _ state target · ht (Base.mapError_ok_iff.mp bought)
      (by simp only [(target_transactionMessage hm).1])
      (by simp only [depth_transactionMessage hm])
      (by simp only [gas_transactionMessage hm]) rfl
      (by simp only [txEnv_transactionMessage hm])) start hcall
  obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
  cases run
  exact back

/-- An observed run with one gas meter keeps an invariant that each run of its first frame keeps. -/
theorem runTransactionWith_inv_of_firstFrameRuns
    -- `inv` is the invariant, and `f` changes the state at each event of the run.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The observer changes its state, by `authorize`, when it learns the refund.
    (authorize : Nat → σ → σ)
    -- The record of the refund of the authorizations keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- Each observed run of a first frame prepared from the message keeps the invariant.
    (runs : ∀ (message : Message fork) state target first,
      -- `target` is the recipient, or the address from the nonce of the sender before the run.
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
          .ok target →
      -- The message starts at depth 0.
      message.depth = 0 →
      -- It holds the execution gas of the transaction.
      message.gas = (allocateGas fork tx included.intrinsicGas lifted).execution →
      -- The first frame comes from the starting substate and the authorizations of the transaction.
      prepareFirstFrame (Meter := Meter) env.chainId.toNat message state
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx) = .ok first →
      -- Each observed run of that frame from a state with the invariant ends in one with it.
      ∀ {s r}, inv s → FirstFrameRuns f first s r → inv r.2)
    -- The state `s` satisfies the invariant.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run from `s` gives `r`.
    (run : runTransactionWith Meter (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The state after the run satisfies the invariant.
    inv r.2 :=
  runTransactionWith_inv_of_firstFrameInputs inv f env block included tx precompiles lifted
    authorize authorizes (fun message state target first ht _ _ depth gas _ _ =>
      runs message state target first ht depth gas) start run

/-- An observed run at every meter keeps an invariant that each run of its first frame keeps. -/
theorem processTransactionWith_inv_of_firstFrameRuns (inv : σ → Prop)
    -- The observer changes its state, by `f`, at each event of the run, at each meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : State.BlockState) (included : Included)
    (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The observer changes its state, by `authorize`, when it learns the refund.
    (authorize : Nat → σ → σ)
    -- The record of the refund of the authorizations keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- At each meter, each observed run of a first frame prepared from the message keeps it.
    (runs : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (message : Message fork)
      state target (first : FirstFrame fork Meter),
      -- `target` is the recipient, or the address from the nonce of the sender before the run.
      messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
          .ok target →
      -- The message starts at depth 0.
      message.depth = 0 →
      -- It holds the execution gas of the transaction.
      message.gas = (allocateGas fork tx included.intrinsicGas lifted).execution →
      -- The first frame comes from the starting substate and the authorizations of the transaction.
      prepareFirstFrame (Meter := Meter) env.chainId.toNat message state
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx) = .ok first →
      -- Each observed run of that frame from a state with the invariant ends in one with it.
      ∀ {s r}, inv s → FirstFrameRuns f first s r → inv r.2)
    -- The state `s` satisfies the invariant.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run from `s` gives `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The state after the run satisfies the invariant.
    inv r.2 :=
  processTransactionWith_inv_of_runTransactionWith inv f env block included tx precompiles lifted
    authorize
    (fun start run => runTransactionWith_inv_of_firstFrameRuns inv f env block included tx
      precompiles lifted authorize authorizes runs start run)
    (fun start run => runTransactionWith_inv_of_firstFrameRuns inv f env block included tx
      precompiles lifted authorize authorizes runs start run) start run

end FirstFrameRun

end EthLib.Execution.Transactions
