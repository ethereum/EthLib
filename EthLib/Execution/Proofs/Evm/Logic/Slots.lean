module

public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Copy
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: frames that know a few slots of storage

A specification often cares about a few slots of storage, not about the rest.

A fact of a slot gives its account, its key, its word before the transaction, and its word now.

It also says whether the slot is warm.

A frame of this kind knows ranges of memory, the facts of some slots, and the refund counter.

It agrees with a base state and a base set of accessed keys at every slot that no fact names.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address Bytes32 Hash32)
open EthLib.Execution.State (TransactionState Account)
open GasCosts

variable {fork : Fork}

/-- What a frame knows of one slot of storage. -/
structure SlotFact where
  /-- The account of the slot. -/
  address : Address
  /-- The key of the slot. -/
  key : U256
  /-- The word of the slot before the transaction. -/
  original : U256
  /-- The word of the slot now. -/
  current : U256
  /-- Whether the slot is warm: the transaction has accessed it, by EIP-2929. -/
  warm : Bool

/-- The account and the key of the slot of a fact. -/
def SlotFact.slot (fact : SlotFact) : Address × U256 := (fact.address, fact.key)

/-- The state and the substate agree with a fact of a slot. -/
def SlotFact.Holds (fact : SlotFact) (state : TransactionState) (substate : Substate) : Prop :=
  state.getStorageOriginal fact.address (U256.toBeBytes fact.key) = fact.original ∧
    state.getStorage fact.address (U256.toBeBytes fact.key) = fact.current ∧
    decide (U256.toBeBytes fact.key ∈ substate.accessedStorageKeys.getD fact.address ∅) =
      fact.warm

/-- No slot of the list is the slot at `key` of `address`. -/
def Untouched (touched : List (Address × U256)) (address : Address) (key : Bytes32) : Prop :=
  ∀ slot ∈ touched, slot.1 ≠ address ∨ U256.toBeBytes slot.2 ≠ key

/-- The nonce and the code hash of an account, which are all of it but its balance. -/
def nonceAndCode (account : Account) : UInt64 × Hash32 := (account.nonce, account.codeHash)

/-- A state and its accessed keys agree with a base state and base keys outside some slots.

The accounts of `moved` may differ in their balances.

Those of `remade` may differ in every way. -/
structure Agrees (touched : List (Address × U256)) (moved remade : List Address)
    (base : TransactionState) (accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (state : TransactionState) (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    Prop where
  /-- Each word outside the slots of `touched` reads as in the base state. -/
  storage : ∀ address key, Untouched touched address key →
    state.getStorage address key = base.getStorage address key
  /-- Each slot outside the slots is warm exactly when the base keys hold it. -/
  warm : ∀ address key, Untouched touched address key →
    (key ∈ keys.getD address ∅ ↔ key ∈ accessed.getD address ∅)
  /-- The words before the transaction are those of the base state. -/
  original : state.getStorageOriginal = base.getStorageOriginal
  /-- The accounts outside the moved and the remade addresses are those of the base state. -/
  account : ∀ address, address ∉ moved → address ∉ remade →
    state.getAccountOptional address = base.getAccountOptional address
  /-- Outside the remade addresses, an account has the nonce and the code hash of the base.

  Or it is missing in both, so it exists exactly when it does in the base. -/
  shape : ∀ address, address ∉ remade → (state.getAccountOptional address).map nonceAndCode =
    (base.getAccountOptional address).map nonceAndCode
  /-- Outside the remade addresses, an account has the code of the base state. -/
  code : ∀ address, address ∉ remade → state.getCode (state.getAccount address).codeHash =
    base.getCode (base.getAccount address).codeHash
  /-- The block is that of the base state. -/
  blockState : state.blockState = base.blockState

namespace Agrees

variable {touched touched' : List (Address × U256)} {moved moved' remade remade' : List Address}
  {base state state' : TransactionState}
  {accessed keys keys' : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}

/-- A state agrees with itself outside every list of slots and of addresses. -/
theorem refl (touched : List (Address × U256)) (moved remade : List Address)
    (state : TransactionState) (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    Agrees touched moved remade state keys state keys :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => .rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    rfl⟩

/-- Agreement holds outside lists that contain the first ones. -/
theorem mono (h : Agrees touched moved remade base accessed state keys)
    (sub : ∀ slot ∈ touched, slot ∈ touched') (subMoved : ∀ address ∈ moved, address ∈ moved')
    (subRemade : ∀ address ∈ remade, address ∈ remade') :
    Agrees touched' moved' remade' base accessed state keys :=
  ⟨fun address key hu => h.storage address key fun slot hs => hu slot (sub slot hs),
    fun address key hu => h.warm address key fun slot hs => hu slot (sub slot hs),
    h.original,
    fun address hm hr => h.account address (fun hm' => hm (subMoved address hm'))
      fun hr' => hr (subRemade address hr'),
    fun address hr => h.shape address fun hr' => hr (subRemade address hr'),
    fun address hr => h.code address fun hr' => hr (subRemade address hr'), h.blockState⟩

/-- Agreement composes, outside both lists of slots and both lists of addresses of each kind. -/
theorem trans (h : Agrees touched moved remade base accessed state keys)
    (h' : Agrees touched' moved' remade' state keys state' keys') :
    Agrees (touched' ++ touched) (moved' ++ moved) (remade' ++ remade) base accessed state'
      keys' := by
  have left : ∀ {address key}, Untouched (touched' ++ touched) address key →
      Untouched touched' address key := fun hu slot hs => hu slot (List.mem_append_left _ hs)
  have right : ∀ {address key}, Untouched (touched' ++ touched) address key →
      Untouched touched address key := fun hu slot hs => hu slot (List.mem_append_right _ hs)
  exact ⟨fun address key hu => (h'.storage address key (left hu)).trans
      (h.storage address key (right hu)),
    fun address key hu => (h'.warm address key (left hu)).trans (h.warm address key (right hu)),
    h'.original.trans h.original,
    fun address hm hr => (h'.account address (fun hm' => hm (List.mem_append_left _ hm'))
        fun hr' => hr (List.mem_append_left _ hr')).trans
      (h.account address (fun hm' => hm (List.mem_append_right _ hm'))
        fun hr' => hr (List.mem_append_right _ hr')),
    fun address hr => (h'.shape address fun hr' => hr (List.mem_append_left _ hr')).trans
      (h.shape address fun hr' => hr (List.mem_append_right _ hr')),
    fun address hr => (h'.code address fun hr' => hr (List.mem_append_left _ hr')).trans
      (h.code address fun hr' => hr (List.mem_append_right _ hr')),
    h'.blockState.trans h.blockState⟩

/-- Outside the remade addresses, an account exists exactly when it does in the base state. -/
theorem isSome (h : Agrees touched moved remade base accessed state keys) {address : Address}
    (hr : address ∉ remade) :
    (state.getAccountOptional address).isSome = (base.getAccountOptional address).isSome := by
  have := congrArg Option.isSome (h.shape address hr)
  simpa using this

/-- Outside the remade addresses, an account has the code hash of the base state. -/
theorem codeHash (h : Agrees touched moved remade base accessed state keys) {address : Address}
    (hr : address ∉ remade) :
    (state.getAccount address).codeHash = (base.getAccount address).codeHash := by
  have := h.shape address hr
  unfold TransactionState.getAccount
  cases hs : state.getAccountOptional address <;> cases hb : base.getAccountOptional address <;>
    simp_all [nonceAndCode]

/-- Outside the moved and the remade addresses, an account is that of the base state. -/
theorem getAccount (h : Agrees touched moved remade base accessed state keys) {address : Address}
    (hm : address ∉ moved) (hr : address ∉ remade) :
    state.getAccount address = base.getAccount address := by
  rw [TransactionState.getAccount, h.account address hm hr, TransactionState.getAccount]

end Agrees

/-- A frame that knows ranges of memory, the facts of some slots and the refund counter.

Outside the slots of the facts, it agrees with the base state `base` and the keys `accessed`.

It says nothing of the logs, the accessed addresses and the other fields of the substate. -/
def Stored (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256)
    (size : Nat) (facts : List (Nat × ByteArray)) (gas : Nat) (slots : List SlotFact)
    (refund : Int) (base : TransactionState)
    (accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) (returnData : ByteArray)
    (evm : Evm fork Nat) : Prop :=
  Known code message pc stack size facts gas evm.state evm.substate returnData evm ∧
    (∀ fact ∈ slots, fact.Holds evm.state evm.substate) ∧
    evm.substate.refundCounter = refund ∧
    -- It also has the base's words before the transaction, and its accounts, codes and block.
    Agrees (slots.map SlotFact.slot) [] [] base accessed evm.state
      evm.substate.accessedStorageKeys

variable {code : ByteArray} {message : Message fork} {pc pc' : Nat} {stack stack' : List U256}
  {size size' : Nat} {facts facts' : List (Nat × ByteArray)} {gas gas' : Nat}
  {slots : List SlotFact} {refund : Int} {base : TransactionState}
  {accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)} {returnData returnData' : ByteArray}

/-- A frame that is known, with the facts of its slots, the refund counter and the agreement. -/
theorem stored_of_known {evm : Evm fork Nat} {state : TransactionState} {substate : Substate}
    (h : Known code message pc stack size facts gas state substate returnData evm)
    (hslots : ∀ fact ∈ slots, fact.Holds state substate)
    (hrefund : substate.refundCounter = refund)
    (hagree : Agrees (slots.map SlotFact.slot) [] [] base accessed state
      substate.accessedStorageKeys) :
    Stored code message pc stack size facts gas slots refund base accessed returnData evm := by
  have hs : evm.state = state := h.1.2.2.2.2.2.2.2.2.2.2.1
  have hss : evm.substate = substate := h.1.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨by rw [hs, hss]; exact h, by rw [hs, hss]; exact hslots, by rw [hss]; exact hrefund,
    by rw [hs, hss]; exact hagree⟩

/-- A rule that keeps the state and the substate, for every state and substate, keeps every fact. -/
theorem Stored.of_known
    (h : ∀ state substate, Hoare fork
      (Known code message pc stack size facts gas state substate returnData)
      (Known code message pc' stack' size' facts' gas' state substate returnData')) :
    Hoare fork (Stored code message pc stack size facts gas slots refund base accessed returnData)
      (Stored code message pc' stack' size' facts' gas' slots refund base accessed
        returnData') := by
  rintro evm ⟨hk, hslots, hrefund, hagree⟩
  obtain ⟨after, hreach, hk'⟩ := h evm.state evm.substate evm hk
  exact ⟨after, hreach, stored_of_known hk' hslots hrefund hagree⟩

/-- A rule that keeps memory, the state and the substate, for every one, keeps every fact. -/
theorem Stored.of_at
    (h : ∀ memory state substate, Hoare fork
      (At code message pc stack memory gas state substate returnData)
      (At code message pc' stack' memory gas' state substate returnData')) :
    Hoare fork (Stored code message pc stack size facts gas slots refund base accessed returnData)
      (Stored code message pc' stack' size facts gas' slots refund base accessed returnData') :=
  Stored.of_known fun state substate => Known.of_at fun memory => h memory state substate

/-- After the access of a slot of an address, a slot is accessed when it was, or is that one. -/
theorem mem_getD_insert (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (address other : Address) (key slot : Bytes32) :
    slot ∈ (keys.insert address ((keys.getD address ∅).insert key)).getD other ∅ ↔
      (other = address ∧ slot = key) ∨ slot ∈ keys.getD other ∅ := by
  by_cases h : other = address
  · subst h
    simp only [Std.ExtTreeMap.getD_insert_self, Std.ExtTreeSet.mem_insert, true_and]
    constructor
    · rintro (h | h)
      · exact .inl (by simp_all)
      · exact .inr h
    · rintro (rfl | h)
      · exact .inl (by simp)
      · exact .inr h
  · simp [Std.ExtTreeMap.getD_insert, h, Ne.symm h]

/-- The facts of the slots after an access to one slot, whose fact becomes `fact'`.

The facts of the other slots stay. -/
def touch (fact' : SlotFact) (slots : List SlotFact) : List SlotFact :=
  fact' :: slots.filter fun fact => fact.slot ≠ fact'.slot

/-- Two facts of different slots name different accounts or different bytes of keys. -/
theorem SlotFact.ne_of_slot_ne {fact fact' : SlotFact} (h : fact.slot ≠ fact'.slot) :
    fact.address ≠ fact'.address ∨ U256.toBeBytes fact.key ≠ U256.toBeBytes fact'.key := by
  by_cases ha : fact.address = fact'.address
  · refine .inr fun hk => h ?_
    simp [SlotFact.slot, ha, U256.toBeBytes_inj hk]
  · exact .inl ha

/-- After an access to the slot of `fact'`, the facts of the slots hold of the new state.

The new fact holds, and each fact of another slot that held before still holds. -/
theorem holds_touch {fact' : SlotFact} {state state' : TransactionState}
    {substate substate' : Substate} (hslots : ∀ fact ∈ slots, fact.Holds state substate)
    (hnew : fact'.Holds state' substate')
    (hother : ∀ fact ∈ slots, fact.slot ≠ fact'.slot → fact.Holds state substate →
      fact.Holds state' substate') :
    ∀ fact ∈ touch fact' slots, fact.Holds state' substate' := by
  intro fact hfact
  rcases List.mem_cons.mp hfact with rfl | hfact
  · exact hnew
  · obtain ⟨hmem, hne⟩ := List.mem_filter.mp hfact
    exact hother fact hmem (by simpa using hne) (hslots fact hmem)

/-- A slot outside the slots of the facts after an access is outside those before it.

It is not the slot of the access either. -/
theorem untouched_of_touch {fact' : SlotFact} {address : Address} {key : Bytes32}
    (h : Untouched ((touch fact' slots).map SlotFact.slot) address key) :
    (fact'.address ≠ address ∨ U256.toBeBytes fact'.key ≠ key) ∧
      Untouched (slots.map SlotFact.slot) address key := by
  have hhead := h fact'.slot (List.mem_map_of_mem (List.mem_cons_self ..))
  refine ⟨hhead, fun slot hs => ?_⟩
  obtain ⟨fact, hfact, rfl⟩ := List.mem_map.mp hs
  by_cases heq : fact.slot = fact'.slot
  · rw [heq]
    exact hhead
  · exact h fact.slot (List.mem_map_of_mem
      (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hfact, by simpa using heq⟩)))

/-- After an access that changes only the slot of `fact'`, the state still agrees with the base. -/
theorem Agrees.touch {fact' : SlotFact} {moved remade : List Address}
    -- Take the states before and after the access, and their accessed keys.
    {state state' : TransactionState} {keys keys' : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    -- Before the access, the state agrees with the base outside the slots of the facts.
    (h : Agrees (slots.map SlotFact.slot) moved remade base accessed state keys)
    -- Each word outside the slot of `fact'` reads the same in `state'` as in `state`.
    (hread : ∀ address key, fact'.address ≠ address ∨ U256.toBeBytes fact'.key ≠ key →
      state'.getStorage address key = state.getStorage address key)
    -- Each other slot is warm in `keys'` exactly when it is warm in `keys`.
    (hwarm : ∀ address key, fact'.address ≠ address ∨ U256.toBeBytes fact'.key ≠ key →
      (key ∈ keys'.getD address ∅ ↔ key ∈ keys.getD address ∅))
    -- The words before the transaction stay.
    (horiginal : state'.getStorageOriginal = state.getStorageOriginal)
    -- Every account stays.
    (haccount : ∀ address, state'.getAccountOptional address = state.getAccountOptional address)
    -- The code of every hash stays.
    (hcode : ∀ hash, state'.getCode hash = state.getCode hash)
    -- The block stays.
    (hblockState : state'.blockState = state.blockState) :
    -- After the access, the state agrees with the base outside the slots of the new facts.
    Agrees ((touch fact' slots).map SlotFact.slot) moved remade base accessed state' keys' :=
  ⟨fun address key hu => by
      obtain ⟨hhead, hrest⟩ := untouched_of_touch hu
      rw [hread address key hhead]
      exact h.storage address key hrest,
    fun address key hu => by
      obtain ⟨hhead, hrest⟩ := untouched_of_touch hu
      exact (hwarm address key hhead).trans (h.warm address key hrest),
    horiginal.trans h.original,
    fun address hm hr => (haccount address).trans (h.account address hm hr),
    fun address hr => by rw [haccount]; exact h.shape address hr,
    fun address hr => by
      rw [TransactionState.getAccount, haccount, hcode]
      exact h.code address hr,
    hblockState.trans h.blockState⟩

/-- From Berlin, SLOAD of the key of a fact of the account of the frame pushes its word now. -/
theorem sload_stored
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork) {fact : SlotFact} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte there is SLOAD.
    (hbyte : code[pc] = 0x54)
    -- The fact is one of the facts of the frame.
    (hfact : fact ∈ slots)
    -- The fact names a slot of the account of the frame.
    (haddress : fact.address = message.currentTarget)
    -- The frame has 100 gas for a warm slot, or 2100 for a cold one, by EIP-2929.
    (hgas : (if fact.warm then 100 else 2100) ≤ gas)
    -- A pure frame halts on SLOAD, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- From a frame with the key of the fact on top of its stack, the run reaches a later frame.
    Hoare fork (Stored code message pc (fact.key :: rest) size facts gas slots refund base accessed
        returnData)
      -- That frame is one byte on, with the word now of the slot in place of the key.
      (Stored code message (pc + 1) (fact.current :: rest) size facts
        -- It pays the price of the access, and the slot is now warm.
        (gas - if fact.warm then 100 else 2100) (touch { fact with warm := true } slots) refund
        base accessed returnData) := by
  rintro evm ⟨⟨hat, hsize, hmod, hall⟩, hslots, hrefund, hagree⟩
  obtain ⟨ho, hc, hw⟩ := hslots fact hfact
  rw [haddress] at ho hc hw
  have hprice : (if (!fact.warm) = true then 2100 else 100) = if fact.warm then 100 else 2100 := by
    cases fact.warm <;> rfl
  have hcold : decide (U256.toBeBytes fact.key ∉
      evm.substate.accessedStorageKeys.getD message.currentTarget ∅) = !fact.warm := by
    rw [← hw]
    simp
  obtain ⟨after, hreach, hat'⟩ :=
    sload hfork hlt hbyte hcold (by rw [hprice]; exact hgas) hpure evm hat
  rw [hc, hprice] at hat'
  have hm := hat'.2.2.2.2.2.1
  refine ⟨after, hreach, stored_of_known
    (state := evm.state.recordStorageRead message.currentTarget (U256.toBeBytes fact.key))
    (substate := { evm.substate with
      accessedStorageKeys := evm.substate.accessedStorageKeys.insert message.currentTarget
        ((evm.substate.accessedStorageKeys.getD message.currentTarget ∅).insert
          (U256.toBeBytes fact.key)) })
    ⟨by rw [hm]; exact hat', by rw [hm]; exact hsize, hmod, by rw [hm]; exact hall⟩
    (holds_touch hslots ⟨by rw [haddress]; exact ho, by rw [haddress]; exact hc,
        by simp [haddress]⟩
      fun other _ hne hold => ⟨hold.1, hold.2.1, by
          rw [← hold.2.2]
          refine decide_eq_decide.mpr
            (mem_insert_getD_of_ne evm.substate (Or.imp Ne.symm Ne.symm ?_))
          rcases SlotFact.ne_of_slot_ne hne with h | h
          · exact .inl (by rw [← haddress]; exact Ne.symm h)
          · exact .inr (Ne.symm h)⟩) hrefund
    (hagree.touch (fun _ _ _ => rfl)
      (fun _ _ h => mem_insert_getD_of_ne evm.substate
        ((by rw [← haddress]; exact h : _ ∨ _).imp Ne.symm Ne.symm)) rfl (fun _ => rfl)
      (fun _ => rfl) rfl)⟩

/-- From Berlin to before Glamsterdam, SSTORE to the key of a fact of the account writes it. -/
theorem sstore_stored
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam.
    (hglam : fork < .glamsterdam) {fact : SlotFact} {new : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte there is SSTORE.
    (hbyte : code[pc] = 0x55)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- The fact is one of the facts of the frame.
    (hfact : fact ∈ slots)
    -- The fact names a slot of the account of the frame.
    (haddress : fact.address = message.currentTarget)
    -- The account of the frame exists in the base state.
    (hbase : (base.getAccountOptional message.currentTarget).isSome = true)
    -- The frame holds more than the stipend of 2300 gas, by EIP-2200.
    (hstipend : CALL_STIPEND < gas)
    -- The frame has the price of the write by EIP-2200 and EIP-2929, from the facts of the slot.
    (hgas : sstoreCost fork fact.original fact.current new (!fact.warm) ≤ gas) :
    -- From a frame with the key of the fact and the word `new` on its stack, the run goes on.
    Hoare fork
      (Stored code message pc (fact.key :: new :: rest) size facts gas slots refund base accessed
        returnData)
      -- It reaches the frame one byte on, with both words popped.
      (Stored code message (pc + 1) rest size facts
        -- It pays the price of the write.
        (gas - sstoreCost fork fact.original fact.current new (!fact.warm))
        -- The slot now holds `new` and is warm, and the facts of the other slots stay.
        (touch { fact with current := new, warm := true } slots)
        -- It adds the refund of the write, from the same facts, to the refund counter.
        (refund + sstoreRefund fork fact.original fact.current new) base accessed returnData) := by
  rintro evm ⟨⟨hat, hsize, hmod, hall⟩, hslots, hrefund, hagree⟩
  obtain ⟨ho, hc, hw⟩ := hslots fact hfact
  rw [haddress] at ho hc hw
  have hcold : decide (U256.toBeBytes fact.key ∉
      evm.substate.accessedStorageKeys.getD message.currentTarget ∅) = !fact.warm := by
    rw [← hw]
    simp
  have hacc : (evm.state.getAccountOptional message.currentTarget).isSome = true := by
    rw [hagree.isSome (List.not_mem_nil)]; exact hbase
  obtain ⟨state', hnew, hothers, horig, haccount, hcode, hblockState, hrule⟩ := sstore_of_account
    hfork hlt hbyte hstatic (.inl hglam) hcold hstipend
    (by rw [sstoreTotalCost_of_lt hglam, ho, hc]; exact hgas) hacc
  rw [sstoreTotalCost_of_lt hglam] at hrule
  obtain ⟨after, hreach, hat'⟩ := hrule evm hat
  rw [ho, hc] at hat'
  have hm := hat'.2.2.2.2.2.1
  refine ⟨after, hreach, stored_of_known (state := state')
    (substate := { evm.substate with
      accessedStorageKeys := evm.substate.accessedStorageKeys.insert message.currentTarget
        ((evm.substate.accessedStorageKeys.getD message.currentTarget ∅).insert
          (U256.toBeBytes fact.key))
      refundCounter := evm.substate.refundCounter +
        sstoreRefund fork fact.original fact.current new })
    ⟨by rw [hm]; exact hat', by rw [hm]; exact hsize, hmod, by rw [hm]; exact hall⟩
    (holds_touch hslots ⟨by rw [haddress, horig]; exact ho, by rw [haddress]; exact hnew,
        by simp [haddress]⟩
      fun other _ hne hold => by
        have hne' : message.currentTarget ≠ other.address ∨
            U256.toBeBytes fact.key ≠ U256.toBeBytes other.key := by
          rcases SlotFact.ne_of_slot_ne hne with h | h
          · exact .inl (by rw [← haddress]; exact Ne.symm h)
          · exact .inr (Ne.symm h)
        refine ⟨by rw [horig]; exact hold.1, ?_, ?_⟩
        · rw [hothers _ _ (hne'.imp Ne.symm Ne.symm)]
          exact hold.2.1
        · rw [← hold.2.2]
          exact decide_eq_decide.mpr
            (mem_insert_getD_of_ne evm.substate (hne'.imp Ne.symm Ne.symm)))
    (by rw [← hrefund])
    (hagree.touch (fun address key h => hothers address key (by
        rw [← haddress]; exact h.imp Ne.symm Ne.symm))
      (fun _ _ h => mem_insert_getD_of_ne evm.substate
        ((by rw [← haddress]; exact h : _ ∨ _).imp Ne.symm Ne.symm))
      horig haccount hcode hblockState)⟩

/-- From Byzantium, RETURNDATASIZE pushes the size of the return data, for 2 gas.

The frame keeps the return data and every fact. -/
theorem returndatasize_stored (hfork : .byzantium ≤ fork) (hlt : pc < code.size)
    (hbyte : code[pc] = 0x3d) (hgas : 2 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (Stored code message pc stack size facts gas slots refund base accessed returnData)
      (Stored code message (pc + 1) (BitVec.ofNat 256 returnData.size :: stack) size facts
        (gas - 2) slots refund base accessed returnData) :=
  Stored.of_at fun _ _ _ => returndatasize hfork hlt hbyte hgas hstack

/-- From Byzantium, RETURNDATACOPY of a range of the return data writes a fact of memory. -/
theorem returndatacopy_stored
    -- The fork is Byzantium or later, which has RETURNDATACOPY.
    (hfork : .byzantium ≤ fork) {start offset length : U256} {rest : List U256}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte there is RETURNDATACOPY.
    (hbyte : code[pc] = 0x3e)
    -- The length of the range is not zero.
    (hz : length ≠ 0)
    -- The range ends within the return data.
    (fit : offset.toNat + length.toNat ≤ returnData.size)
    -- The frame has 3 gas, 3 gas a word, and the price of the growth of memory from its size.
    (hgas : 3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost ≤ gas) :
    -- From a frame with the start, the offset and the length on its stack, the run goes on.
    Hoare fork
      (Stored code message pc (start :: offset :: length :: rest) size facts gas slots refund base
        accessed returnData)
      -- It reaches the frame one byte on, with the three words popped and memory grown.
      (Stored code message (pc + 1) rest (size + (extendMemory size [(start, length)]).expandBy)
        -- Memory holds the range of the return data at the start.
        ((start.toNat, memoryReadBytes returnData offset.toNat length.toNat) ::
          -- The facts of memory apart from the written range stay.
          facts.filter (Apart start.toNat length.toNat))
        -- It pays the price.
        (gas - (3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost))
        -- The facts of the slots, the refund counter and the return data stay.
        slots refund base accessed returnData) :=
  Stored.of_known fun _ _ => returndatacopy_known hfork hlt hbyte hz fit hgas

/-- A halted frame with its error, output and gas, and the facts of its slots.

It also holds the refund counter, and agrees with the base outside the slots of its facts. -/
def StoppedStored (reverted : Bool) (output : ByteArray) (gas : Nat) (slots : List SlotFact)
    (refund : Int) (base : TransactionState)
    (accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) (evm : Evm fork Nat) : Prop :=
  evm.running = false ∧ evm.error = (if reverted then some .revert else none) ∧
    evm.output = output ∧ evm.gas = gas ∧
    (∀ fact ∈ slots, fact.Holds evm.state evm.substate) ∧
    evm.substate.refundCounter = refund ∧
    Agrees (slots.map SlotFact.slot) [] [] base accessed evm.state
      evm.substate.accessedStorageKeys

/-- A rule that halts and keeps the state and the substate, for every one, keeps every fact. -/
theorem StoppedStored.of_known {reverted : Bool} {output : ByteArray}
    (h : ∀ state substate, Spec fork
      (Known code message pc stack size facts gas state substate returnData)
      (Halted reverted output gas' state substate)) :
    Spec fork (Stored code message pc stack size facts gas slots refund base accessed returnData)
      (StoppedStored reverted output gas' slots refund base accessed) := by
  rintro evm ⟨hk, hslots, hrefund, hagree⟩
  obtain ⟨after, hreach, -, hrun, herr, hout, hg, hs, hss⟩ := h evm.state evm.substate evm hk
  exact ⟨after, hreach, hrun, hrun, herr, hout, hg, by rw [hs, hss]; exact hslots,
    by rw [hss]; exact hrefund, by rw [hs, hss]; exact hagree⟩

/-- STOP stops the frame with no error and an empty output, at no price, and keeps every fact. -/
theorem stop_stored (hlt : pc < code.size) (hbyte : code[pc] = 0x00) :
    Spec fork (Stored code message pc stack size facts gas slots refund base accessed returnData)
      (StoppedStored false .empty gas slots refund base accessed) :=
  StoppedStored.of_known fun _ _ evm hk => stop hlt hbyte evm hk.1

end EthLib.Execution.Evm.Logic
