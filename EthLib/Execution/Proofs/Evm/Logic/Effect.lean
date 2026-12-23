module

public import EthLib.Execution.Proofs.Evm.Logic.Slots
public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Logic.Call

/-!
# Proofs: the effect of a message on storage and accounts

A frame that knows a few slots of storage can send a message, and go on knowing them.

The effect of a message names the slots that it may touch, from the frame that sends it.

It also names the addresses whose balances it may move.

It also names the addresses whose accounts it may remake, by a creation or a change of a nonce.

Outside those slots and addresses, the frame that ends the message agrees with the frame before it.

A message that fails touches no slot, moves no balance and remakes no account.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address Bytes32 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-! ## Families of codes that call each other -/

/-- A runner that meets two assumptions meets both at once. -/
theorem Meets.and {Meter : Type} [GasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    {A B : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (ha : Meets A runChild) (hb : Meets B runChild) :
    Meets (fun caller message child => A caller message child ∧ B caller message child)
      runChild :=
  ⟨fun caller message lt child ran => ⟨ha.ok caller message lt child ran,
    hb.ok caller message lt child ran⟩, ha.aborts⟩

/-- A message with code `code` runs as a specification of that code says. -/
def RunsFrom (code : ByteArray) (G : Message fork → TransactionState → Substate → Prop)
    (Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop)
    (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  -- The message has a target and runs no precompile.
  --
  -- It may move a value.
  message.code = code → message.target.isSome → precompileAddress fork message = none →
    -- From Hegotá, the code address is no protocol verifier, which runs no code, by EIP-8141.
    message.codeAddress.filter (isProtocolVerifier fork) = none →
    -- `G` holds of it and of its caller.
    G message caller.state caller.substate.child →
    -- Then the frame that ends it is a stopped frame of `Q`.
    ∃ stopped, Q message caller.state caller.substate.child stopped ∧
      -- That frame is the one that the callee stopped in, after the rollback of a failure.
      child = rollbackOnError caller.state stopped

/-- Each code of a family runs as its specification says, on each message with that code. -/
def RunsAll {ι : Type} (code : ι → ByteArray)
    (G : ι → Message fork → TransactionState → Substate → Prop)
    (Q : ι → Message fork → TransactionState → Substate → Evm fork Nat → Prop)
    (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  ∀ i, RunsFrom (code i) (G i) (Q i) caller message child

/-- The runner of the interpreter meets the specifications of a family of codes. -/
theorem meets_runsAll {ι : Type} {code : ι → ByteArray}
    -- The condition of each code of the family.
    {G : ι → Message fork → TransactionState → Substate → Prop}
    -- The postcondition of each code of the family.
    {Q : ι → Message fork → TransactionState → Substate → Evm fork Nat → Prop}
    -- An assumption on the frames that end messages.
    {B : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The runner of the interpreter must meet `B` for every bound on the gas of messages.
    (hB : ∀ bound, Meets B (processRunner fork bound))
    -- Each specification holds of every message with its code, from the frame it starts.
    (hspec : ∀ i message state substate entry entrySubstate, message.code = code i →
      -- The condition of the code holds of the message, `state` and `substate`.
      G i message state substate →
      -- The message starts from `entry`, after the move of its value if it has one.
      Entered fork message state substate entry entrySubstate →
      -- A triple holds if each code runs as specified; a code may call another, itself or a caller.
      SpecUnder fork (fun caller message child => RunsAll code G Q caller message child ∧
          -- The frames that end messages also meet `B`.
          B caller message child)
        -- Its precondition is the start of the code, with an empty stack, memory and return data.
        (At (code i) message 0 [] .empty message.gas entry entrySubstate .empty)
        -- Its postcondition is the one of the code.
        (Q i message state substate))
    -- A bound on the gas of messages.
    (bound : Nat) :
    -- Under that bound, the runner meets both the specifications of the family and `B`.
    Meets (fun caller message child => RunsAll code G Q caller message child ∧
      B caller message child) (processRunner fork bound) := by
  -- The proof is an induction on that bound, since each message has less gas than the bound.
  induction bound using Nat.strongRecOn with
  | _ bound ih =>
  refine ⟨fun caller message lt child ran => ⟨fun i hcode htarget noPrecompile plain hg => ?_,
    (hB bound).ok caller message lt child ran⟩, (meets_process fork bound).aborts⟩
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht] at ran
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · obtain ⟨moved, hmoved⟩ := moveEther_of_processMessage_eq_ok transfers ran
    rcases (hspec i message caller.state caller.substate.child _ _ hcode hg
        (.inr ⟨transfers, hmoved, rfl⟩)).runFrame
        (ih message.gas lt) (at_startFrame hcode _ _) (Nat.le_refl _) with
      ⟨stopped, hrun, hq⟩ | ⟨e, hrun, -⟩
    · have h := processMessage_map_val_value (state := caller.state) transfers hmoved
        plain noPrecompile hrun
      rw [ran] at h
      exact ⟨stopped, hq, Except.ok.inj h⟩
    · have h := processMessage_map_val_value (state := caller.state) transfers hmoved
        plain noPrecompile hrun
      rw [ran] at h
      cases h
  · rcases (hspec i message caller.state caller.substate.child _ _ hcode hg
        (.inl ⟨transfers, rfl, rfl⟩)).runFrame
        (ih message.gas lt) (at_startFrame hcode _ _) (Nat.le_refl _) with
      ⟨stopped, hrun, hq⟩ | ⟨e, hrun, -⟩
    · have h := processMessage_map_val (state := caller.state) transfers plain noPrecompile hrun
      rw [ran] at h
      exact ⟨stopped, hq, Except.ok.inj h⟩
    · have h := processMessage_map_val (state := caller.state) transfers plain noPrecompile hrun
      rw [ran] at h
      cases h

/-- A message to an account that exists starts from the state of its caller. -/
theorem startState_of_isSome {message : Message fork} {state : TransactionState}
    (h : (state.getAccountOptional message.currentTarget).isSome = true) :
    startState fork message state = state := by
  have hex : state.accountExists message.currentTarget = true := by
    simpa [TransactionState.accountExists] using h
  unfold startState TransactionState.touchAccount
  simp [hex]

/-! ## The effect of a message -/

/-- What a frame knows of one account: its address, its nonce, its balance and its code. -/
structure AccountFact where
  /-- The address of the account. -/
  address : Address
  /-- The nonce of the account. -/
  nonce : UInt64
  /-- The balance of the account. -/
  balance : U256
  /-- The code of the account. -/
  code : ByteArray

/-- The state has the account of a fact, with its nonce, its balance and its code. -/
def AccountFact.Holds (fact : AccountFact) (state : TransactionState) : Prop :=
  (state.getAccountOptional fact.address).isSome = true ∧
    (state.getAccount fact.address).nonce = fact.nonce ∧
    (state.getAccount fact.address).balance = fact.balance ∧
    state.getCode (state.getAccount fact.address).codeHash = .ok fact.code

/-- What a message may change in storage and in accounts, and what it gives when it succeeds. -/
structure Change where
  /-- The slots that the message may touch. -/
  touched : List (Address × U256)
  /-- The addresses whose balances the message may move. -/
  moved : List Address
  /-- The addresses whose accounts the message may create, delete or change in every way. -/
  remade : List Address
  /-- The facts of slots that the message gives when it succeeds. -/
  after : List SlotFact
  /-- The balances that the message gives when it succeeds, each with its address. -/
  funds : List (Address × U256)
  /-- The facts of accounts that the message gives when it succeeds. -/
  accounts : List AccountFact
  /-- The refund that the message adds when it succeeds. -/
  gain : Int

/-- The effect of a message on storage, from the state and substate before it to those after it.

`ok` says whether the message ended with no error.

Outside the touched slots and the moved and remade addresses of the change, the state agrees.

A message that succeeds gives the facts of slots, the balances and the accounts of the change. -/
structure Effect (change : Change) (state : TransactionState) (substate : Substate) (ok : Bool)
    (state' : TransactionState) (substate' : Substate) : Prop where
  /-- Outside the touched slots and the moved and remade addresses, the state agrees with the old.

  There every word reads as before, and every slot is warm exactly when it was.

  The words before the transaction and the block stay too.

  Every account not remade still exists exactly when it did, with its nonce and its code. -/
  agrees : Agrees (if ok then change.touched else []) (if ok then change.moved else [])
    -- A message that fails touches no slot, moves no balance and remakes no account.
    (if ok then change.remade else []) state substate.accessedStorageKeys state'
    substate'.accessedStorageKeys
  /-- A message that succeeds gives the facts of the change. -/
  holds : ok = true → ∀ fact ∈ change.after, fact.Holds state' substate'
  /-- A message that succeeds gives the balances of the change. -/
  funds : ok = true → ∀ fund ∈ change.funds, (state'.getAccount fund.1).balance = fund.2
  /-- A message that succeeds gives the facts of accounts of the change. -/
  accounts : ok = true → ∀ fact ∈ change.accounts, fact.Holds state'
  /-- A message that succeeds adds the refund of the change to the refund counter. -/
  refund : substate'.refundCounter = substate.refundCounter + if ok then change.gain else 0

/-- The assumption that the frame that ends a message has an effect, as its caller takes it in. -/
def Effects (change : Change) (caller child : Evm fork Nat) : Prop :=
  Effect change caller.state caller.substate child.error.isNone
    (incorporateChild fork caller child).state (incorporateChild fork caller child).substate

/-- A callee whose stopped frame agrees with its caller's state outside a change has its effect. -/
theorem effects_rollbackOnError {change : Change} {caller stopped : Evm fork Nat}
    -- The stopped frame agrees with the caller outside the slots and addresses of the change.
    (hagree : Agrees change.touched change.moved change.remade caller.state
      caller.substate.accessedStorageKeys stopped.state stopped.substate.accessedStorageKeys)
    -- On success, the stopped frame gives the facts of slots of the change.
    (hholds : stopped.error = none →
      ∀ fact ∈ change.after, fact.Holds stopped.state stopped.substate)
    -- On success, the stopped frame gives the balances of the change.
    (hfunds : stopped.error = none →
      ∀ fund ∈ change.funds, (stopped.state.getAccount fund.1).balance = fund.2)
    -- On success, the stopped frame gives the facts of accounts of the change.
    (haccounts : stopped.error = none → ∀ fact ∈ change.accounts, fact.Holds stopped.state)
    -- On success, the refund counter of the stopped frame is the refund of the change.
    (hrefund : stopped.error = none → stopped.substate.refundCounter = change.gain) :
    -- The stopped frame, rolled back on a failure, has the effect of the change on the caller.
    Effects change caller (rollbackOnError caller.state stopped) := by
  unfold Effects
  cases herr : stopped.error with
  | none =>
    rw [rollbackOnError_of_error_eq_none herr]
    simp only [incorporateChild_eq, herr, Option.isNone_none, ite_true]
    exact ⟨hagree, fun _ => hholds herr, fun _ => hfunds herr, fun _ => haccounts herr,
      by simp [hrefund herr]⟩
  -- On a failure the rollback gives back the state of the caller, so nothing is touched.
  | some e =>
    have hrb : rollbackOnError caller.state stopped =
        { stopped with
          state := stopped.state.restoreTxState caller.state
          gas := if stopped.error = some .revert then GasMeter.rollback stopped.gas
            else stopped.gas } := by
      simp [rollbackOnError, herr]
    rw [hrb]
    simp only [incorporateChild_eq, herr, Option.isNone_some, Bool.false_eq_true, ite_false]
    have hblockState : stopped.state.blockState = caller.state.blockState := hagree.blockState
    refine ⟨⟨fun address key _ => TransactionState.getStorage_restoreTxState hblockState address
      key,
      fun _ _ _ => .rfl, hagree.original,
      fun address _ _ => TransactionState.getAccountOptional_restoreTxState hblockState address,
      fun address _ => by rw [TransactionState.getAccountOptional_restoreTxState hblockState
        address],
      fun address _ => by
        rw [TransactionState.getCode_restoreTxState hblockState, TransactionState.getAccount,
          TransactionState.getAccountOptional_restoreTxState hblockState address]
        rfl,
      hblockState⟩,
      fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim,
      fun h => (Bool.false_ne_true h).elim, by simp⟩

/-! ## Moving ether -/

/-- A change of one account that keeps it alive changes only that account, and every code stays. -/
theorem agrees_modifyState {tx tx' : TransactionState} {address : Address}
    -- The change of the account, and the account that it gives.
    {f : State.Account → Except State.StateError State.Account} {account : State.Account}
    -- The accessed keys of storage, the same before and after.
    (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    -- The change gives `account` from the account at `address` in `tx`.
    (hf : f (tx.getAccount address) = .ok account)
    -- The new account is not empty: its nonce is not 0, or it has a code, or its balance is not 0.
    (hlive : ¬(account.nonce = 0 ∧ account.codeHash = State.EMPTY_CODE_HASH ∧ account.balance = 0))
    -- The change of the account at `address` in `tx` gives the state `tx'`.
    (h : tx.modifyState fork address f = .ok tx') :
    -- The state `tx'` agrees with `tx` outside the account at `address`, with the same keys.
    Agrees [] [] [address] tx keys tx' keys ∧
      -- The account at `address` in `tx'` is `account`.
      tx'.getAccountOptional address = some account ∧
      -- Every code stays, under each hash.
      ∀ hash, tx'.getCode hash = tx.getCode hash := by
  obtain ⟨account', hf', rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  rw [hf, Except.ok.injEq] at hf'
  subst hf'
  have hempty : ((tx.recordAccountRead address).setAccount address
      (some account)).accountExistsAndIsEmpty address = false := by
    simp only [TransactionState.accountExistsAndIsEmpty,
      TransactionState.getAccountOptional_setAccount_self]
    simpa [and_assoc] using hlive
  simp only [hempty, Bool.and_false, Bool.false_eq_true, ite_false]
  have hne : ∀ other, other ∉ [address] → other ≠ address := fun other hm => by simpa using hm
  have hset : ∀ other, other ∉ [address] →
      ((tx.recordAccountRead address).setAccount address (some account)).getAccountOptional
        other = tx.getAccountOptional other := fun other hm =>
    TransactionState.getAccountOptional_setAccount_of_ne _ _ (hne other hm)
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ _ => .rfl, rfl, fun other _ hm => hset other hm,
    fun other hm => by rw [hset other hm], fun other hm => by
      rw [TransactionState.getAccount, hset other hm]
      rfl,
    rfl⟩, TransactionState.getAccountOptional_setAccount_self .., fun _ => rfl⟩

/-- A change that keeps an account alive, with its nonce and its code, changes only that account. -/
private theorem agrees_modifyState_shape {tx tx' : TransactionState} {address : Address}
    -- The change of the account, and the account that it gives.
    {f : State.Account → Except State.StateError State.Account} {account : State.Account}
    -- The accessed keys of storage, the same before and after.
    (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    -- The change gives `account` from the account at `address` in `tx`.
    (hf : f (tx.getAccount address) = .ok account)
    -- The account at `address` exists in `tx`.
    (hex : (tx.getAccountOptional address).isSome = true)
    -- The new account has the nonce and the code hash of the old one.
    (hshape : nonceAndCode account = nonceAndCode (tx.getAccount address))
    -- The new account is not empty: its nonce is not 0, or it has a code, or its balance is not 0.
    (hlive : ¬(account.nonce = 0 ∧ account.codeHash = State.EMPTY_CODE_HASH ∧ account.balance = 0))
    -- The change of the account at `address` in `tx` gives the state `tx'`.
    (h : tx.modifyState fork address f = .ok tx') :
    -- The state `tx'` agrees with `tx` but for the balance of `address`, with the same keys.
    Agrees [] [address] [] tx keys tx' keys ∧
      -- The account at `address` in `tx'` is `account`.
      tx'.getAccount address = account := by
  obtain ⟨h1, hself, hcode⟩ := agrees_modifyState keys hf hlive h
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hex
  have hget : tx.getAccount address = old := by simp [TransactionState.getAccount, hold]
  have hshape' : nonceAndCode account = nonceAndCode old := hget ▸ hshape
  have hhash : account.codeHash = old.codeHash := congrArg Prod.snd hshape'
  refine ⟨⟨h1.storage, h1.warm, h1.original, fun other hm _ => h1.account other (by simp) hm,
    fun other _ => ?_, fun other _ => ?_, h1.blockState⟩, by simp [TransactionState.getAccount,
      hself]⟩
  · by_cases ho : other = address
    · subst ho
      rw [hself, hold]
      simp [hshape']
    · exact h1.shape other (by simpa using ho)
  · by_cases ho : other = address
    · subst ho
      simp only [TransactionState.getAccount, hself, hold, Option.getD_some, hhash]
      exact hcode _
    · exact h1.code other (by simpa using ho)

/-- A move of a value that is not 0 between two accounts changes only their balances. -/
theorem agrees_moveEther {state moved : TransactionState} {sender recipient : Address}
    -- The amount, and the accessed keys of storage, which stay the same.
    {amount : U256} (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    -- The move of `amount` from `sender` to `recipient` in `state` gives the state `moved`.
    (h : state.moveEther fork sender recipient amount = .ok moved)
    -- The sender and the recipient differ.
    (hne : sender ≠ recipient)
    -- The amount is not 0.
    (hamount : amount ≠ 0)
    -- The sender has a nonce that is not 0 or a code that is not empty.
    (hsender : (state.getAccount sender).nonce ≠ 0 ∨
      (state.getAccount sender).codeHash ≠ State.EMPTY_CODE_HASH)
    -- The account of the recipient exists in `state`.
    (hrecipient : (state.getAccountOptional recipient).isSome = true) :
    -- Every word, warm slot, code and other account stays, and so do the two nonces and codes.
    Agrees [] [sender, recipient] [] state keys moved keys := by
  unfold TransactionState.moveEther at h
  rcases TransactionState.modifyState_debit fork state sender amount with
    ⟨-, hmid⟩ | ⟨hfunds, mid, hmid, -, -⟩
  · simp [hmid, bind, Except.bind] at h
  simp only [hmid, bind, Except.bind] at h
  have hexS : (state.getAccountOptional sender).isSome = true := by
    cases hs : state.getAccountOptional sender
    · simp [TransactionState.getAccount, hs, State.EMPTY_ACCOUNT] at hsender
    · rfl
  obtain ⟨h1, -⟩ := agrees_modifyState_shape (account :=
      { state.getAccount sender with balance := (state.getAccount sender).balance - amount })
    keys (by simp [State.Account.debit, hfunds]) hexS rfl
    (fun ⟨hn, hc, _⟩ => hsender.elim (fun h => h hn) fun h => h hc) hmid
  have hexR : (mid.getAccountOptional recipient).isSome = true := by
    rw [h1.account recipient (by simpa using Ne.symm hne) (List.not_mem_nil)]
    exact hrecipient
  obtain ⟨account, hf, -, -⟩ := TransactionState.modifyState_eq_ok h
  unfold State.Account.credit at hf
  split at hf
  · rename_i hfit
    rw [Except.ok.injEq] at hf
    subst hf
    have hpos : 0 < amount.toNat := by
      rcases Nat.eq_zero_or_pos amount.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hamount
      · exact h0
    obtain ⟨h2, -⟩ := agrees_modifyState_shape (account :=
        { mid.getAccount recipient with balance := (mid.getAccount recipient).balance + amount })
      keys (by simp [State.Account.credit, hfit]) hexR rfl
      (fun ⟨_, _, hb⟩ => by
        have := congrArg BitVec.toNat hb
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit] at this
        simp at this
        omega) h
    exact (h1.trans h2).mono (fun _ hs => by simp at hs) (fun address hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hm.symm) fun _ hr => by simp at hr
  · cases hf

/-! ## A call from a frame that knows slots -/

variable {code : ByteArray} {message : Message fork} {pc : Nat} {size : Nat}
  {facts : List (Nat × ByteArray)} {gas : Nat} {slots : List SlotFact} {refund : Int}
  {base : TransactionState} {accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
  {returnData : ByteArray}

/-- The facts of slots outside a list of touched slots. -/
def keptFacts (touched : List (Address × U256)) (slots : List SlotFact) : List SlotFact :=
  slots.filter fun fact => fact.slot ∉ touched

/-- A fact whose slot is not touched names a slot outside the touched ones. -/
theorem untouched_of_not_mem {touched : List (Address × U256)} {fact : SlotFact}
    (h : fact.slot ∉ touched) :
    Untouched touched fact.address (U256.toBeBytes fact.key) := by
  intro slot hs
  by_cases ha : slot.1 = fact.address
  · refine .inr fun hk => h ?_
    have : slot = fact.slot := by
      obtain ⟨a, k⟩ := slot
      simp only at ha hk
      simp [SlotFact.slot, ha, U256.toBeBytes_inj hk]
    rw [← this]
    exact hs
  · exact .inl ha

/-- A fact outside the touched slots holds after a state that agrees outside them. -/
theorem SlotFact.Holds.of_agrees {touched : List (Address × U256)} {moved remade : List Address}
    {fact : SlotFact} {state state' : TransactionState} {substate substate' : Substate}
    (hold : fact.Holds state substate)
    (h : Agrees touched moved remade state substate.accessedStorageKeys state'
      substate'.accessedStorageKeys)
    (hu : Untouched touched fact.address (U256.toBeBytes fact.key)) :
    fact.Holds state' substate' :=
  ⟨by rw [h.original]; exact hold.1, by rw [h.storage _ _ hu]; exact hold.2.1,
    by rw [← hold.2.2]; exact AccessKind.of_congr (h.warm _ _ hu)⟩

/-- The price of a call that sends `value` and grows no memory, from Berlin.

The value may be 0.

It pays the access to the address, and `extra` for the value. -/
abbrev callCost (fork : Fork) (value asked : U256) (gas extra : Nat) (access : AccessKind) : Nat :=
  (messageCallGas fork value asked.toNat gas 0 (callBaseCost fork access + extra)).cost

/-- The gas that a call that sends `value` and grows no memory passes on, from Berlin.

It counts the stipend when the value is not 0. -/
abbrev callGas (fork : Fork) (value asked : U256) (gas extra : Nat) (access : AccessKind) : Nat :=
  (messageCallGas fork value asked.toNat gas 0 (callBaseCost fork access + extra)).subCall

/-- The message that a call of the kind `kind`, with no value of its own, sends from a frame. -/
def CallMessage (kind : CallKind) (message : Message fork) (to : Address) (code data : ByteArray)
    (gas : Nat) (msg : Message fork) : Prop :=
  -- The message has the gas `gas`.
  msg.gas = gas ∧
    -- DELEGATECALL keeps the sender of the current message, and the others send from its account.
    msg.caller = (if kind = .delegatecall then message.caller else message.currentTarget) ∧
    -- CALL and STATICCALL run the code on `to`.
    --
    -- CALLCODE and DELEGATECALL run it on the current account.
    msg.currentTarget = (if kind = .call ∨ kind = .staticcall then to
      else message.currentTarget) ∧
    msg.target = some (if kind = .call ∨ kind = .staticcall then to
      else message.currentTarget) ∧
    -- It runs the code `code` of the address `to`, with the data `data`.
    msg.codeAddress = some to ∧ msg.code = code ∧ msg.calldata = data ∧
    -- DELEGATECALL keeps the value of the current message, and the others send no value.
    msg.value = (if kind = .delegatecall then message.value else 0) ∧
    -- The message is one deeper than the frame, and static for STATICCALL or when the frame is.
    msg.depth = message.depth + 1 ∧ msg.isStatic = (kind == .staticcall || message.isStatic)

/-- A frame of the call, after the message, with a flag, a gas, its facts, its refund and a base.

The call succeeded, or it failed and `sure` is false. -/
def AfterCall (code : ByteArray) (message : Message fork) (pc : Nat) (rest : List U256)
    (size : Nat) (facts : List (Nat × ByteArray)) (outputStart outputSize : U256)
    (returned : ByteArray) (failed : ByteArray → Prop) (gas : Nat) (value asked : U256)
    (extra : Nat) (slots : List SlotFact) (refund : Int)
    (base : TransactionState) (accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (change : Change) (sure : Bool) (evm : Evm fork Nat) : Prop :=
  -- The frame gets back the gas that the callee leaves, at most the gas it passed on.
  ∃ access left base' accessed', left ≤ callGas fork value asked gas extra access ∧
    -- The new base agrees with the old one outside the touched slots and the slots of the facts.
    --
    -- It also agrees on each account outside both the moved and the remade addresses.
    Agrees (change.touched ++ slots.map SlotFact.slot) change.moved change.remade base accessed
      base' accessed' ∧
    -- On success the new base holds the balances and the facts of accounts of the change.
    (((∀ fund ∈ change.funds, (base'.getAccount fund.1).balance = fund.2) ∧
      (∀ fact ∈ change.accounts, fact.Holds base') ∧
      -- The frame then pushes 1.
      Stored code message (pc + 1) (1 :: rest) size
        -- On success memory holds the start of `returned` at the start of the output range.
        --
        -- It holds as many bytes as both `returned` and the range hold.
        ((outputStart.toNat, returned.extract 0 (min outputSize.toNat returned.size)) ::
          -- Memory keeps the facts apart from the output range.
          facts.filter (Apart outputStart.toNat outputSize.toNat))
        (gas - callCost fork value asked gas extra access + left)
        -- The frame knows the facts of the effect and of the slots that it does not touch.
        --
        -- It adds the refund of the effect.
        (change.after ++ keptFacts change.touched slots) (refund + change.gain) base' accessed'
        -- On success the return data is `returned`.
        returned evm) ∨
      -- Or, only when `sure` is false, the call fails.
      --
      -- The frame then pushes 0, and its return data is some output that `failed` holds of.
      --
      -- Such an output is one that the assumption allows for a failure, such as a revert.
      sure = false ∧ ∃ out, failed out ∧ Stored code message (pc + 1) (0 :: rest) size
        -- Either way, memory keeps the facts apart from the output range.
        (facts.filter (Apart outputStart.toNat outputSize.toNat))
        -- The frame keeps its facts of slots and its refund counter.
        (gas - callCost fork value asked gas extra access + left) slots refund base' accessed' out
        evm)

/-- A call whose ranges lie in memory, with an input range of a fact, grows no memory. -/
private theorem extendMemory_call {memory data : ByteArray}
    {inputStart inputSize outputStart outputSize : U256} (hsize : memory.size = size)
    (hold : Holds memory inputStart.toNat data) (hlen : data.size = inputSize.toNat)
    (houtput : outputStart.toNat + outputSize.toNat ≤ size) :
    extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)] = ⟨0, 0⟩ :=
  extendMemory_eq_zero _ _ fun p hp => by
    refine .inr (ceil32_le (ceil32_mod _) (Nat.le_trans ?_ (le_ceil32 _)))
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [← hlen]
      exact hold.1
    · rw [List.mem_singleton.mp hp, hsize]
      exact houtput

/-- The frame of a call, once it has recorded its accesses, keeps the facts of its slots. -/
private theorem stored_recordAccountRead {evm caller : Evm fork Nat} {address : Address}
    -- The frame `evm` holds the facts of the slots.
    (hslots : ∀ fact ∈ slots, fact.Holds evm.state evm.substate)
    -- Outside the slots of the facts, `evm` agrees with the base state and the base keys.
    (hagree : Agrees (slots.map SlotFact.slot) [] [] base accessed evm.state
      evm.substate.accessedStorageKeys)
    -- The state of `caller` is that of `evm` after reads of `address` and the current account.
    (hcs : caller.state =
      (evm.state.recordAccountRead address).recordAccountRead message.currentTarget)
    -- The substate of `caller` is that of `evm`, with `address` among the accessed addresses.
    (hcss : caller.substate = { evm.substate with
      accessedAddresses := evm.substate.accessedAddresses.insert address }) :
    -- The frame `caller` holds the facts of the slots.
    (∀ fact ∈ slots, fact.Holds caller.state caller.substate) ∧
      -- Outside the slots of the facts, `caller` agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys := by
  rw [hcs, hcss]
  exact ⟨hslots, ⟨hagree.storage, hagree.warm, hagree.original, hagree.account, hagree.shape,
    hagree.code, hagree.blockState⟩⟩

/-- The frame after a call, from the frame that the call resumes with the effect of its callee. -/
private theorem afterCall_of_at {evm caller child final : Evm fork Nat} {rest : List U256}
    -- The output range, the value, the gas asked, and the output on success.
    {outputStart outputSize value asked : U256} {returned : ByteArray}
    -- The failed outputs, the extra price, the access, the change, and whether success is sure.
    {failed : ByteArray → Prop} {extra : Nat} {access : AccessKind} {change : Change} {sure : Bool}
    -- The memory of `evm` has the size `size`.
    (hsize : evm.memory.size = size)
    -- The size is a multiple of 32.
    (hmod : size % 32 = 0)
    -- The memory of `evm` holds the facts.
    (hall : HoldsAll evm.memory facts)
    -- The refund counter of `evm` is `refund`.
    (hrefund : evm.substate.refundCounter = refund)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The frame `caller` holds the facts of the slots.
    (hslots : ∀ fact ∈ slots, fact.Holds caller.state caller.substate)
    -- Outside the slots of the facts, `caller` agrees with the base state and the base keys.
    (hagree : Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
      caller.substate.accessedStorageKeys)
    -- The frame `caller` has the refund counter of `evm`.
    (hcss : caller.substate.refundCounter = evm.substate.refundCounter)
    -- The callee left `child`, with at most the gas that the call passes on.
    (hle : child.gas ≤ callGas fork value asked gas extra access)
    -- The frame `child` has the effect of the change, as `caller` takes it in.
    (heff : Effects change caller child)
    -- When `sure` is true, `child` ends with no error.
    (hsure : sure = true → child.error = none)
    -- When `child` ends with no error, its output is `returned`.
    (hout : child.error = none → child.output = returned)
    -- When `child` ends with an error, `failed` holds of its output.
    (hfail : child.error ≠ none → failed child.output)
    -- The frame `final` is at `pc + 1`, with 1 pushed on success and 0 on a failure.
    (hat : At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
      -- Its memory is that of `evm`, with the start of the output of `child` in the output range.
      (memoryWrite evm.memory outputStart.toNat
        (child.output.extract 0 (min outputSize.toNat child.output.size)))
      -- Its gas is the gas less the price of the call, plus the gas that `child` left.
      (gas - callCost fork value asked gas extra access + child.gas)
      -- Its state and substate are those of `caller` once it takes in `child`.
      (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
      -- Its return data is the output of `child`.
      child.output final) :
    -- The frame `final` is a frame after the call, with the facts, the refund and the base.
    AfterCall code message pc rest size facts outputStart outputSize returned failed gas value
      asked extra slots refund base accessed change sure final := by
  have hfit : outputStart.toNat +
      (child.output.extract 0 (min outputSize.toNat child.output.size)).size ≤
        evm.memory.size := by
    rw [hsize]
    simp only [ByteArray.size_extract]
    omega
  have hk : Known code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest) size
      ((outputStart.toNat, child.output.extract 0 (min outputSize.toNat child.output.size)) ::
        facts.filter (Apart outputStart.toNat outputSize.toNat))
      (gas - callCost fork value asked gas extra access + child.gas)
      (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
      child.output final := by
    have hm := hat.2.2.2.2.2.1
    refine ⟨by rw [hm]; exact hat, by rw [hm, size_memoryWrite hfit, hsize], hmod, ?_⟩
    rw [hm]
    refine fun fact hfact => holdsAll_memoryWrite hfit hall fact ?_
    rcases List.mem_cons.mp hfact with rfl | hfact
    · exact List.mem_cons_self ..
    · obtain ⟨hmem, hapart⟩ := List.mem_filter.mp hfact
      refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hmem, ?_⟩)
      simp only [Apart, Bool.or_eq_true, decide_eq_true_eq, ByteArray.size_extract] at hapart ⊢
      omega
  have hagree' := hagree.trans heff.agrees
  refine ⟨access, child.gas, (incorporateChild fork caller child).state,
    (incorporateChild fork caller child).substate.accessedStorageKeys, hle, ?_, ?_⟩
  · cases hok : child.error.isNone
    · simp only [hok] at hagree'
      exact hagree'.mono (fun slot hs => List.mem_append_right _ (by simpa using hs))
        (fun address hm => by simp at hm) fun address hm => by simp at hm
    · simp only [hok, ite_true] at hagree'
      exact hagree'.mono (fun _ hs => hs) (fun address hm => by simpa using hm)
        fun address hm => by simpa using hm
  · cases hok : child.error.isNone
    · simp only [hok, Bool.false_eq_true, ite_false] at hk
      have hsome : child.error ≠ none := fun h => by simp [h] at hok
      refine .inr ⟨?_, child.output, hfail hsome,
        stored_of_known (hk.mono fun fact hfact => List.mem_cons_of_mem _ hfact)
        ?_ ?_ (Agrees.refl _ _ _ _ _)⟩
      · cases sure
        · rfl
        · simp [hsure rfl] at hok
      · intro fact hfact
        exact (hslots fact hfact).of_agrees (touched := [])
          (by simpa [hok] using heff.agrees) fun _ hs => by cases hs
      · rw [heff.refund, hok, hcss]
        simp [hrefund]
    · have hnone : child.error = none := Option.isNone_iff_eq_none.mp hok
      rw [hout hnone] at hk
      refine .inl ⟨heff.funds hok, heff.accounts hok,
        stored_of_known (by simpa [hok] using hk) ?_ ?_ (Agrees.refl _ _ _ _ _)⟩
      · intro fact hfact
        rcases List.mem_append.mp hfact with hfact | hfact
        · exact heff.holds hok fact hfact
        · obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hfact
          exact (hslots fact hmem).of_agrees (by simpa [hok] using heff.agrees)
            (untouched_of_not_mem (by simpa using hnot))
      · rw [heff.refund, hok, hcss]
        simp [hrefund]

/-- From Berlin, a call that sends no value of its own from a frame of slots. -/
theorem callKind_stored
    -- The fork is Berlin or later, and the call has the kind `kind`.
    (hfork : .berlin ≤ fork) {kind : CallKind}
    -- The byte, its opcode, and the assumption on the frames that end messages.
    {byte : UInt8} {op : Op} {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands of the call, and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The input, the output on success, the code of `to`, the failed outputs and the change.
    {data returned calleeCode : ByteArray} {failed : ByteArray → Prop} {change : Change}
    -- Whether the assumption says that the callee ends with no error.
    {sure : Bool}
    -- The counter `pc` lies within the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at `pc`.
    (hbyte : code[pc] = byte)
    -- At the fork, the byte is the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode has no instruction that gives the next frame.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- The opcode runs the call of the kind `kind`, which sends a message.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The input range starts at a fact of memory, with the bytes `data`.
    (hinput : (inputStart.toNat, data) ∈ facts)
    -- The input range has the size of `data`.
    (hlen : data.size = inputSize.toNat)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The callee runs the code of `to`, which the base state holds.
    (hcode : base.getCode (base.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the message plus one is at most the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is at least the base price of a call to a cold address.
    (hgas : callBaseCost fork .cold ≤ gas)
    -- The assumption `callee` says what each frame that ends such a message from the frame does.
    (heffect : ∀ caller msg child access, callee caller msg child →
      -- The message is the one that the call sends, with the gas that the call passes on.
      CallMessage kind message (toAddressMasked to) calleeCode data
        (callGas fork 0 asked gas 0 access) msg →
      -- The caller holds the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- Outside the slots of the facts, the caller agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- Then the frame that ends the message has the effect of the change on the caller.
      Effects change caller child ∧
        -- When `sure` is true, that frame ends with no error.
        (sure = true → child.error = none) ∧
        -- When that frame ends with no error, its output is `returned`.
        (child.error = none → child.output = returned) ∧
        -- When that frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output))
    -- A pure frame runs only an admitted opcode, and calls only an allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = true →
      op.pureAdmitted = true ∧ pureCallee fork (toAddressMasked to) = true) :
    -- A triple holds under the assumption `callee`.
    HoareUnder fork callee
      -- The precondition is a frame of slots at `pc`, with a value of 0 for CALL and CALLCODE.
      (Stored code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest)) size facts gas
        slots refund base accessed returnData)
      -- The postcondition is a frame after the call, which pushes 1 on success and 0 on a failure.
      (AfterCall code message pc rest size facts outputStart outputSize returned failed gas 0
        asked 0 slots refund base accessed change sure) := by
  intro bound runChild meets evm ⟨⟨hat, hsize, hmod, hall⟩, hslots, hrefund, hagree⟩ within
  have hold := hall _ hinput
  have hext := extendMemory_call hsize hold hlen houtput
  have hcode' : evm.state.getCode (evm.state.getAccount (toAddressMasked to)).codeHash =
      .ok calleeCode := by
    rw [hagree.code _ List.not_mem_nil]
    exact hcode
  have hcall := callKindWith (callee := callee) (asked := asked) (inputStart := inputStart)
    (inputSize := inputSize) (outputStart := outputStart) (outputSize := outputSize)
    (rest := rest) (memory := evm.memory) (gas := gas) (state := evm.state)
    (substate := evm.substate) (returnData := returnData) hfork hlt hbyte decoded hnone hrun
    hcode' hdel hdepth rfl
    (by rw [hext]; exact Nat.le_trans (callBaseCost_le_cold fork _) hgas)
    hpure
  rw [hext] at hcall
  obtain ⟨final, hreach, hq | aborted⟩ := hcall bound runChild meets evm hat within
  · refine ⟨final, hreach, .inl ?_⟩
    obtain ⟨caller, msg, child, hc, hle, hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv,
      hmdep, hmst, hat'⟩ := hq
    have hdata : msg.calldata = data := by
      rw [hmd, memoryExtend_zero, ← hlen, hold.2]
    obtain ⟨hpre_slots, hpre_agree⟩ := stored_recordAccountRead hslots hagree hcs hcss
    obtain ⟨heff, hsure, hout, hfail⟩ := heffect caller msg child
      (AccessKind.of (toAddressMasked to) evm.substate.accessedAddresses) hc
      ⟨hmg, hmc, hmt, hmtg, hmca, hmcode, hdata, hmv, hmdep, hmst⟩ hpre_slots hpre_agree
    rw [memoryExtend_zero] at hat'
    exact afterCall_of_at hsize hmod hall hrefund houtput hpre_slots hpre_agree
      (by rw [hcss]) (le_of_le_of_eq hle hmg) heff hsure hout hfail hat'
  · exact ⟨final, hreach, .inr aborted⟩

/-- From Berlin, CALL with no value from a frame that knows slots. -/
theorem call_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands of the call, and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The input, the output on success, the code of `to`, the failed outputs and the change.
    {data returned calleeCode : ByteArray} {failed : ByteArray → Prop} {change : Change}
    -- Whether the assumption says that the callee ends with no error.
    {sure : Bool}
    -- The counter `pc` lies within the code.
    (hlt : pc < code.size)
    -- The code holds CALL at `pc`.
    (hbyte : code[pc] = 0xf1)
    -- The input range starts at a fact of memory, with the bytes `data`.
    (hinput : (inputStart.toNat, data) ∈ facts)
    -- The input range has the size of `data`.
    (hlen : data.size = inputSize.toNat)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The callee runs the code of `to`, which the base state holds.
    (hcode : base.getCode (base.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the message plus one is at most the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is at least the base price of a call to a cold address.
    (hgas : callBaseCost fork .cold ≤ gas)
    -- The assumption `callee` says what each frame that ends such a message from the frame does.
    (heffect : ∀ caller msg child access, callee caller msg child →
      -- The message of CALL runs the code of `to` on `to`, from the current account.
      CallMessage .call message (toAddressMasked to) calleeCode data
        (callGas fork 0 asked gas 0 access) msg →
      -- The caller holds the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- Outside the slots of the facts, the caller agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- Then the frame that ends the message has the effect of the change on the caller.
      Effects change caller child ∧ (sure = true → child.error = none) ∧
        -- When that frame ends with no error, its output is `returned`.
        (child.error = none → child.output = returned) ∧
        -- When that frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output))
    (hpure : message.txEnv.pure = false) :
    -- A triple holds under the assumption `callee`.
    HoareUnder fork callee
      -- The precondition is a frame of slots at `pc`, with the operands of the call, of value 0.
      (Stored code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest) size
        facts gas slots refund base accessed returnData)
      -- The postcondition is a frame after the call, which pushes 1 on success and 0 on a failure.
      (AfterCall code message pc rest size facts outputStart outputSize returned failed gas 0
        asked 0 slots refund base accessed change sure) :=
  callKind_stored (kind := .call) hfork hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hinput hlen houtput hcode hdel hdepth hgas heffect
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- From Berlin, STATICCALL from a frame that knows slots. -/
theorem staticcall_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands of the call, and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The input, the output on success, the code of `to`, the failed outputs and the change.
    {data returned calleeCode : ByteArray} {failed : ByteArray → Prop} {change : Change}
    -- Whether the assumption says that the callee ends with no error.
    {sure : Bool}
    -- The counter `pc` lies within the code.
    (hlt : pc < code.size)
    -- The code holds STATICCALL at `pc`.
    (hbyte : code[pc] = 0xfa)
    -- The input range starts at a fact of memory, with the bytes `data`.
    (hinput : (inputStart.toNat, data) ∈ facts)
    -- The input range has the size of `data`.
    (hlen : data.size = inputSize.toNat)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The callee runs the code of `to`, which the base state holds.
    (hcode : base.getCode (base.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the message plus one is at most the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is at least the base price of a call to a cold address.
    (hgas : callBaseCost fork .cold ≤ gas)
    -- The assumption `callee` says what each frame that ends such a message from the frame does.
    (heffect : ∀ caller msg child access, callee caller msg child →
      -- The static message of STATICCALL runs the code of `to` on `to`, from the current account.
      CallMessage .staticcall message (toAddressMasked to) calleeCode data
        (callGas fork 0 asked gas 0 access) msg →
      -- The caller holds the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- Outside the slots of the facts, the caller agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- Then the frame that ends the message has the effect of the change on the caller.
      Effects change caller child ∧ (sure = true → child.error = none) ∧
        -- When that frame ends with no error, its output is `returned`.
        (child.error = none → child.output = returned) ∧
        -- When that frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output))
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : message.txEnv.pure = true → pureCallee fork (toAddressMasked to) = true) :
    -- A triple holds under the assumption `callee`.
    HoareUnder fork callee
      -- The precondition is a frame of slots at `pc`, with the operands of the call.
      (Stored code message pc
        (asked :: to :: inputStart :: inputSize :: outputStart :: outputSize :: rest) size facts gas
        slots refund base accessed returnData)
      -- The postcondition is a frame after the call, which pushes 1 on success and 0 on a failure.
      (AfterCall code message pc rest size facts outputStart outputSize returned failed gas 0
        asked 0 slots refund base accessed change sure) :=
  callKind_stored (kind := .staticcall) hfork hlt hbyte
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_staticcall
    (messageInstruction_staticcall (Nat.le_trans (by decide) hfork)) hinput hlen houtput hcode hdel
    hdepth hgas heffect fun h => ⟨rfl, hpure h⟩

/-- From Berlin, DELEGATECALL from a frame that knows slots. -/
theorem delegatecall_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands of the call, and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The input, the output on success, the code of `to`, the failed outputs and the change.
    {data returned calleeCode : ByteArray} {failed : ByteArray → Prop} {change : Change}
    -- Whether the assumption says that the callee ends with no error.
    {sure : Bool}
    -- The counter `pc` lies within the code.
    (hlt : pc < code.size)
    -- The code holds DELEGATECALL at `pc`.
    (hbyte : code[pc] = 0xf4)
    -- The input range starts at a fact of memory, with the bytes `data`.
    (hinput : (inputStart.toNat, data) ∈ facts)
    -- The input range has the size of `data`.
    (hlen : data.size = inputSize.toNat)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The callee runs the code of `to`, which the base state holds.
    (hcode : base.getCode (base.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the message plus one is at most the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is at least the base price of a call to a cold address.
    (hgas : callBaseCost fork .cold ≤ gas)
    -- The assumption `callee` says what each frame that ends such a message from the frame does.
    (heffect : ∀ caller msg child access, callee caller msg child →
      -- DELEGATECALL runs the code of `to` on the current account, keeping the sender and value.
      CallMessage .delegatecall message (toAddressMasked to) calleeCode data
        (callGas fork 0 asked gas 0 access) msg →
      -- The caller holds the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- Outside the slots of the facts, the caller agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- Then the frame that ends the message has the effect of the change on the caller.
      Effects change caller child ∧ (sure = true → child.error = none) ∧
        -- When that frame ends with no error, its output is `returned`.
        (child.error = none → child.output = returned) ∧
        -- When that frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output))
    (hpure : message.txEnv.pure = false) :
    -- A triple holds under the assumption `callee`.
    HoareUnder fork callee
      -- The precondition is a frame of slots at `pc`, with the operands of the call.
      (Stored code message pc
        (asked :: to :: inputStart :: inputSize :: outputStart :: outputSize :: rest) size facts gas
        slots refund base accessed returnData)
      -- The postcondition is a frame after the call, which pushes 1 on success and 0 on a failure.
      (AfterCall code message pc rest size facts outputStart outputSize returned failed gas 0
        asked 0 slots refund base accessed change sure) :=
  callKind_stored (kind := .delegatecall) hfork hlt hbyte
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_delegatecall
    (messageInstruction_delegatecall (Nat.le_trans (by decide) hfork)) hinput hlen houtput hcode
    hdel hdepth hgas heffect (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- From Berlin, CALLCODE with no value from a frame that knows slots. -/
theorem callcode_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands of the call, and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The input, the output on success, the code of `to`, the failed outputs and the change.
    {data returned calleeCode : ByteArray} {failed : ByteArray → Prop} {change : Change}
    -- Whether the assumption says that the callee ends with no error.
    {sure : Bool}
    -- The counter `pc` lies within the code.
    (hlt : pc < code.size)
    -- The code holds CALLCODE at `pc`.
    (hbyte : code[pc] = 0xf2)
    -- The input range starts at a fact of memory, with the bytes `data`.
    (hinput : (inputStart.toNat, data) ∈ facts)
    -- The input range has the size of `data`.
    (hlen : data.size = inputSize.toNat)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The callee runs the code of `to`, which the base state holds.
    (hcode : base.getCode (base.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the message plus one is at most the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is at least the base price of a call to a cold address.
    (hgas : callBaseCost fork .cold ≤ gas)
    -- The assumption `callee` says what each frame that ends such a message from the frame does.
    (heffect : ∀ caller msg child access, callee caller msg child →
      -- The message of CALLCODE runs the code of `to` on and from the current account.
      CallMessage .callcode message (toAddressMasked to) calleeCode data
        (callGas fork 0 asked gas 0 access) msg →
      -- The caller holds the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- Outside the slots of the facts, the caller agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- Then the frame that ends the message has the effect of the change on the caller.
      Effects change caller child ∧ (sure = true → child.error = none) ∧
        -- When that frame ends with no error, its output is `returned`.
        (child.error = none → child.output = returned) ∧
        -- When that frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output))
    (hpure : message.txEnv.pure = false) :
    -- A triple holds under the assumption `callee`.
    HoareUnder fork callee
      -- The precondition is a frame of slots at `pc`, with the operands of the call, of value 0.
      (Stored code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest) size
        facts gas slots refund base accessed returnData)
      -- The postcondition is a frame after the call, which pushes 1 on success and 0 on a failure.
      (AfterCall code message pc rest size facts outputStart outputSize returned failed gas 0
        asked 0 slots refund base accessed change sure) :=
  callKind_stored (kind := .callcode) hfork hlt hbyte
    (ofByte_of_decode (op := .callcode) rfl (Fork.frontier_le _)) instruction_callcode
    messageInstruction_callcode hinput hlen houtput hcode hdel hdepth hgas heffect
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- The message that CALL with a value sends from a frame, to the code of an address.

It runs the code `code` of the address `to` on `to`, with the data `data` and the gas `gas`.

It sends from the current account, carries the value `value`, and moves it.

The message is one deeper than the frame, and not static. -/
def ValueMessage (message : Message fork) (to : Address) (code data : ByteArray) (value : U256)
    (gas : Nat) (msg : Message fork) : Prop :=
  msg.gas = gas ∧ msg.caller = message.currentTarget ∧ msg.currentTarget = to ∧
    msg.target = some to ∧ msg.codeAddress = some to ∧ msg.code = code ∧ msg.calldata = data ∧
    msg.value = value ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
    msg.isStatic = false

/-- From Berlin, CALL with a value `v`, not 0, from a frame that knows slots. -/
theorem callValue_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands of the call, and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- The input, the output on success, the code of `to`, the failed outputs and the change.
    {data returned calleeCode : ByteArray} {failed : ByteArray → Prop} {change : Change}
    -- Whether the assumption says that the callee ends with no error.
    {sure : Bool}
    -- The counter `pc` lies within the code.
    (hlt : pc < code.size)
    -- The code holds CALL at `pc`.
    (hbyte : code[pc] = 0xf1)
    -- The value `v` is not 0.
    (hv : v ≠ 0)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds at least `v` in the base state.
    (hbal : v ≤ (base.getAccount message.currentTarget).balance)
    -- The input range starts at a fact of memory, with the bytes `data`.
    (hinput : (inputStart.toNat, data) ∈ facts)
    -- The input range has the size of `data`.
    (hlen : data.size = inputSize.toNat)
    -- The output range lies within memory.
    (houtput : outputStart.toNat + outputSize.toNat ≤ size)
    -- The callee runs the code of `to`, which the base state holds.
    (hcode : base.getCode (base.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the message plus one is at most the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers a cold access, `v`, and a new account if `to` is dead in the base state.
    (hgas : callBaseCost fork .cold +
      (callNewAccountGas fork base (toAddressMasked to) v + callValueCost fork v) ≤ gas)
    -- The assumption `callee` says what each frame that ends such a message from the frame does.
    (heffect : ∀ caller msg child access, callee caller msg child →
      -- The message of CALL carries and moves `v`, with the gas that the call passes on.
      ValueMessage message (toAddressMasked to) calleeCode data v
        (callGas fork v asked gas
          (callNewAccountGas fork base (toAddressMasked to) v + callValueCost fork v) access) msg →
      -- The caller holds the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- Outside the slots of the facts, the caller agrees with the base state and the base keys.
      Agrees (slots.map SlotFact.slot) [] [] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- Then the frame that ends the message has the effect of the change on the caller.
      Effects change caller child ∧
        -- When `sure` is true, that frame ends with no error.
        (sure = true → child.error = none) ∧
        -- When that frame ends with no error, its output is `returned`.
        (child.error = none → child.output = returned) ∧
        -- When that frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output))
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- A triple holds under the assumption `callee`.
    HoareUnder fork callee
      -- The precondition is a frame of slots at `pc`, with the operands of the call, of value `v`.
      (Stored code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest) size
        facts gas slots refund base accessed returnData)
      -- The frame after the call pushes 1 or 0, and gets back at most the gas it passed on.
      (AfterCall code message pc rest size facts outputStart outputSize returned failed gas v asked
        (callNewAccountGas fork base (toAddressMasked to) v + callValueCost fork v) slots refund
        base accessed change sure) := by
  intro bound runChild meets evm ⟨⟨hat, hsize, hmod, hall⟩, hslots, hrefund, hagree⟩ within
  have hold := hall _ hinput
  have hext := extendMemory_call hsize hold hlen houtput
  have hacc : ∀ address, evm.state.getAccountOptional address = base.getAccountOptional address :=
    fun address => hagree.account address List.not_mem_nil List.not_mem_nil
  have hcode' : evm.state.getCode (evm.state.getAccount (toAddressMasked to)).codeHash =
      .ok calleeCode := by
    rw [hagree.code _ List.not_mem_nil]
    exact hcode
  have hbal' : v ≤ (evm.state.getAccount message.currentTarget).balance := by
    rw [TransactionState.getAccount, hacc]
    exact hbal
  have hnew : callNewAccountGas fork evm.state (toAddressMasked to) v =
      callNewAccountGas fork base (toAddressMasked to) v := by
    unfold callNewAccountGas callNewAccountCost callNewAccountStateGas
      TransactionState.isAccountAlive TransactionState.accountExists
    rw [hacc]
  have hcall := callValue (callee := callee) (asked := asked) (inputStart := inputStart)
    (inputSize := inputSize) (outputStart := outputStart) (outputSize := outputSize)
    (rest := rest) (memory := evm.memory) (gas := gas) (state := evm.state)
    (substate := evm.substate) (returnData := returnData) hfork hlt hbyte hv hstatic hbal'
    hcode' hdel hdepth rfl
    (by
      rw [hext, hnew]
      have := callBaseCost_le_cold fork
        (AccessKind.of (toAddressMasked to) evm.substate.accessedAddresses)
      dsimp only
      omega) hpure
  rw [hext, hnew, Nat.add_assoc] at hcall
  obtain ⟨final, hreach, hq | aborted⟩ := hcall bound runChild meets evm hat within
  · refine ⟨final, hreach, .inl ?_⟩
    obtain ⟨caller, msg, child, hc, hle, hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv,
      hmtr, hmdep, hmst, -, -, -, hat'⟩ := hq
    have hdata : msg.calldata = data := by
      rw [hmd, memoryExtend_zero, ← hlen, hold.2]
    obtain ⟨hpre_slots, hpre_agree⟩ := stored_recordAccountRead hslots hagree hcs hcss
    obtain ⟨heff, hsure, hout, hfail⟩ := heffect caller msg child
      (AccessKind.of (toAddressMasked to) evm.substate.accessedAddresses) hc
      ⟨hmg, hmc, hmt, hmtg, hmca, hmcode, hdata, hmv, hmtr, hmdep, hmst⟩ hpre_slots hpre_agree
    rw [memoryExtend_zero] at hat'
    exact afterCall_of_at hsize hmod hall hrefund houtput hpre_slots hpre_agree
      (by rw [hcss]) (le_of_le_of_eq hle hmg) heff hsure hout hfail hat'
  · exact ⟨final, hreach, .inr aborted⟩

end EthLib.Execution.Evm.Logic
