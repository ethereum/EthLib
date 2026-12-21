module

public import EthLib.Execution.Proofs.Evm.Logic.Effect
public import EthLib.Execution.Proofs.Evm.Logic.Create

/-!
# Proofs: creations from frames that know slots

A frame that knows a few slots of storage can create an account, and go on knowing them.

The rules here hold from Berlin to the fork before Glamsterdam, with one counter of gas.

Out of scope: a creation that runs no message or runs in a static frame.

Sources: EIP-150, EIP-684, EIP-1014, EIP-2929 and EIP-3860.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.State (MAX_NONCE TransactionState)
open GasCosts

variable {fork : Fork}

/-- The nonce of an account that has the nonce and the code hash of an account that exists. -/
theorem nonce_of_shape {state state' : TransactionState} {address : Address}
    {account : State.Account}
    (h : (state'.getAccountOptional address).map nonceAndCode =
      (state.getAccountOptional address).map nonceAndCode)
    (hsome : state.getAccountOptional address = some account) :
    (state'.getAccount address).nonce = account.nonce := by
  rw [hsome] at h
  cases hs : state'.getAccountOptional address with
  | none => simp [hs] at h
  | some account' =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, nonceAndCode, Prod.mk.injEq] at h
    simp [TransactionState.getAccount, hs, h.1]

/-- The message that a creation sends from a frame, to run the init code `init` at `address`.

It sends from the current account with the value `value` and the gas `gas`.

It has no target and no data, and it is one deeper than the frame and not static. -/
def CreateMessage (message : Message fork) (address : Address) (init : ByteArray) (value : U256)
    (gas : Nat) (msg : Message fork) : Prop :=
  msg.gas = gas ∧ msg.caller = message.currentTarget ∧ msg.target = none ∧
    msg.currentTarget = address ∧ msg.codeAddress = none ∧ msg.code = init ∧
    msg.calldata = .empty ∧ msg.value = value ∧ msg.depth = message.depth + 1 ∧
    msg.isStatic = false

/-- A frame of a creation that paid `cost`, after its message, with a gas, its facts and a base.

The creator had the nonce `nonce` in the old base.

Memory keeps every fact. -/
def AfterCreate (code : ByteArray) (message : Message fork) (pc : Nat) (rest : List U256)
    (size : Nat) (facts : List (Nat × ByteArray)) (gas cost : Nat) (address : Address)
    (failed : ByteArray → Prop) (nonce : UInt64) (slots : List SlotFact) (refund : Int)
    (base : TransactionState) (accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (change : Change) (sure : Bool) (evm : Evm fork Nat) : Prop :=
  ∃ left base' accessed', left ≤ createMessageGas fork (gas - cost) ∧
    -- Either way, the new base agrees with the old one outside the touched slots and the facts.
    --
    -- It also agrees outside the addresses that the change moves or remakes, and the creator.
    Agrees (change.touched ++ slots.map SlotFact.slot) change.moved
      (change.remade ++ [message.currentTarget]) base accessed base' accessed' ∧
    -- The creation succeeded.
    --
    -- The new base then holds the balances and the accounts of the change.
    (((∀ fund ∈ change.funds, (base'.getAccount fund.1).balance = fund.2) ∧
      (∀ fact ∈ change.accounts, fact.Holds base') ∧
      -- The new base gives the creator the grown nonce, unless the change remakes the creator.
      (message.currentTarget ∉ change.remade →
        (base'.getAccount message.currentTarget).nonce = nonce + 1) ∧
      -- The frame pushes `address`, knows the facts of the change, and adds its refund.
      --
      -- The return data is then empty.
      Stored code message (pc + 1) (address.toU256 :: rest) size facts
        (gas - cost - createMessageGas fork (gas - cost) + left)
        (change.after ++ keptFacts change.touched slots) (refund + change.gain) base' accessed'
        .empty evm) ∨
      -- Or the creation failed, and `sure` is false.
      --
      -- The new base then gives the creator the grown nonce.
      sure = false ∧ (base'.getAccount message.currentTarget).nonce = nonce + 1 ∧
        -- The frame pushes 0 and keeps its facts of slots and its refund counter.
        --
        -- The return data is then some output that `failed` holds of, such as a revert.
        ∃ out, failed out ∧ Stored code message (pc + 1) (0 :: rest) size facts
          (gas - cost - createMessageGas fork (gas - cost) + left) slots refund base' accessed'
          out evm)

variable {code : ByteArray} {message : Message fork} {pc : Nat} {size : Nat}
  {facts : List (Nat × ByteArray)} {gas : Nat} {slots : List SlotFact} {refund : Int}
  {base : TransactionState} {accessed : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
  {returnData : ByteArray} {failed : ByteArray → Prop}

/-- Once the nonce of the creator grows, the state agrees with the old one outside the creator. -/
private theorem agrees_incrementNonce {state caller : TransactionState} {address : Address}
    -- Take the accessed keys, the same before and after.
    (keys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    -- After reads of the creator and of the new address, the nonce of the creator grows.
    (hinc : ((state.recordAccountRead message.currentTarget).recordAccountRead
      address).incrementNonce fork message.currentTarget = .ok caller)
    -- The nonce of the creator is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE) :
    -- The state agrees with the one before outside the creator, as the reads change nothing seen.
    Agrees [] [] [message.currentTarget] state keys caller keys ∧
      -- The creator has its account from before, with the grown nonce.
      caller.getAccountOptional message.currentTarget =
        some { state.getAccount message.currentTarget with
          nonce := (state.getAccount message.currentTarget).nonce + 1 } := by
  have hread : Agrees [] [] [] state keys
      ((state.recordAccountRead message.currentTarget).recordAccountRead address) keys :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => .rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      rfl⟩
  obtain ⟨h, hself, -⟩ := agrees_modifyState keys (account :=
      { state.getAccount message.currentTarget with
        nonce := (state.getAccount message.currentTarget).nonce + 1 })
    rfl (fun ⟨hn, _⟩ => State.nonce_add_one_ne_zero guard hn) hinc
  exact ⟨(hread.trans h).mono (fun _ hs => by simp at hs) (fun _ hm => by simp at hm)
    fun _ hm => by simpa using hm, hself⟩

/-- The frame after a creation, from the frame that it resumes with the effect of its callee. -/
private theorem afterCreate_of_at {evm caller child final : Evm fork Nat} {rest : List U256}
    -- Take the price, the new address, the change and whether it surely succeeds.
    {cost : Nat} {address : Address} {change : Change} {sure : Bool}
    -- The memory of the frame `evm` before the creation has the size `size`.
    (hsize : evm.memory.size = size)
    -- That size is a multiple of 32.
    (hmod : size % 32 = 0)
    -- That memory holds every fact.
    (hall : HoldsAll evm.memory facts)
    -- The refund counter of `evm` is `refund`.
    (hrefund : evm.substate.refundCounter = refund)
    -- The facts of the slots hold in the caller.
    (hslots : ∀ fact ∈ slots, fact.Holds caller.state caller.substate)
    -- The caller agrees with the base outside the slots and the creator.
    (hagree : Agrees (slots.map SlotFact.slot) [] [message.currentTarget] base accessed
      caller.state caller.substate.accessedStorageKeys)
    -- The creator has in the caller its account of the base, with the grown nonce.
    (hself : caller.state.getAccountOptional message.currentTarget =
      some { base.getAccount message.currentTarget with
        nonce := (base.getAccount message.currentTarget).nonce + 1 })
    -- The caller has the refund counter of `evm`.
    (hcss : caller.substate.refundCounter = evm.substate.refundCounter)
    -- The frame that ends the message holds at most the gas passed on.
    (hle : child.gas ≤ createMessageGas fork (gas - cost))
    -- That frame has the effect of the change, as its caller takes it in.
    (heff : Effects change caller child)
    -- When `sure` is true, it ends with no error.
    (hsure : sure = true → child.error = none)
    -- When it ends with an error, `failed` holds of its output.
    (hfail : child.error ≠ none → failed child.output)
    -- The frame `final` is at `pc + 1`, with the address or 0 pushed and that frame taken in.
    (hat : At code message (pc + 1)
      ((if child.error.isNone then address.toU256 else 0) :: rest) evm.memory
      (gas - cost - createMessageGas fork (gas - cost) + child.gas)
      (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
      (if child.error.isNone then .empty else child.output) final) :
    -- The frame `final` is a frame of the creation after its message.
    AfterCreate code message pc rest size facts gas cost address failed
      (base.getAccount message.currentTarget).nonce slots refund base accessed change sure
      final := by
  have hm := hat.2.2.2.2.2.1
  have hk : Known code message (pc + 1)
      ((if child.error.isNone then address.toU256 else 0) :: rest) size facts
      (gas - cost - createMessageGas fork (gas - cost) + child.gas)
      (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
      (if child.error.isNone then .empty else child.output) final :=
    ⟨by rw [hm]; exact hat, by rw [hm, hsize], hmod, by rw [hm]; exact hall⟩
  have hagree' := hagree.trans heff.agrees
  have hnonce : message.currentTarget ∉ (if child.error.isNone then change.remade else []) →
      ((incorporateChild fork caller child).state.getAccount message.currentTarget).nonce =
        (base.getAccount message.currentTarget).nonce + 1 :=
    fun hr => nonce_of_shape (heff.agrees.shape _ hr) hself
  refine ⟨child.gas, (incorporateChild fork caller child).state,
    (incorporateChild fork caller child).substate.accessedStorageKeys, hle, ?_, ?_⟩
  · cases hok : child.error.isNone
    · simp only [hok, Bool.false_eq_true, ite_false] at hagree'
      exact hagree'.mono (fun slot hs => List.mem_append_right _ (by simpa using hs))
        (fun address hm => by simp at hm) fun address hm => by simp_all
    · simp only [hok, ite_true] at hagree'
      exact hagree'.mono (fun _ hs => hs) (fun address hm => by simpa using hm)
        fun address hm => hm
  · cases hok : child.error.isNone
    · simp only [hok, Bool.false_eq_true, ite_false] at hk hnonce
      have hsome : child.error ≠ none := fun h => by simp [h] at hok
      refine .inr ⟨?_, hnonce List.not_mem_nil, child.output, hfail hsome,
        stored_of_known hk ?_ ?_ (Agrees.refl _ _ _ _ _)⟩
      · cases sure
        · rfl
        · simp [hsure rfl] at hok
      · intro fact hfact
        exact (hslots fact hfact).of_agrees (touched := [])
          (by simpa [hok] using heff.agrees) fun _ hs => by cases hs
      · rw [heff.refund, hok, hcss]
        simp [hrefund]
    · simp only [hok, ite_true] at hk hnonce
      refine .inl ⟨heff.funds hok, heff.accounts hok, hnonce,
        stored_of_known hk ?_ ?_ (Agrees.refl _ _ _ _ _)⟩
      · intro fact hfact
        rcases List.mem_append.mp hfact with hfact | hfact
        · exact heff.holds hok fact hfact
        · obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hfact
          exact (hslots fact hmem).of_agrees (by simpa [hok] using heff.agrees)
            (untouched_of_not_mem (by simpa using hnot))
      · rw [heff.refund, hok, hcss]
        simp [hrefund]

/-- From Berlin to before Glamsterdam, CREATE, or CREATE2 with a salt, from a frame of slots. -/
theorem createKind_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam.
    (hglam : fork < .glamsterdam)
    -- Take the scheme of the new address, the byte at `pc` and its opcode.
    {scheme : CreateScheme} {byte : UInt8} {op : Op}
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the operands, the rest of the stack, the init code and the new address.
    {value start len : U256} {rest : List U256} {init : ByteArray} {address : Address}
    -- Take the change that the message makes, and whether it surely succeeds.
    {change : Change} {sure : Bool}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is `byte`.
    (hbyte : code[pc] = byte)
    -- That byte decodes to `op` at this fork.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode has no instruction that sends no message.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- The opcode runs the creation, which sends a message.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep scheme.kind))
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code is the bytes of a fact of memory, so the creation grows no memory.
    (hinput : (start.toNat, init) ∈ facts)
    -- The init code has the size on the stack.
    (hlen : init.size = len.toNat)
    -- From Shapella, the init code is at most the greatest size, by EIP-3860.
    (hinit : .shapella ≤ fork → len.toNat ≤ maxInitCodeSize fork)
    -- The account of the frame holds the value in the base state.
    (hbal : value ≤ (base.getAccount message.currentTarget).balance)
    -- Its nonce in the base state is not the greatest, so it grows by one whatever happens.
    (hnonce : (base.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives from the base state.
    (haddr : scheme.address message.currentTarget
      (base.getAccount message.currentTarget).nonce.toNat
      init = .ok address)
    -- The new address holds no code and a nonce of 0 in the base state, as EIP-684 asks.
    (hdeploy : base.accountDeployable address = true)
    -- The frame needs the price of the creation, whose base is 32000 before Glamsterdam.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas per word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost len.toNat) +
        -- From Shapella, the price adds 2 gas per word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost len.toNat else 0) ≤ gas)
    -- The init code is arbitrary, so each frame that ends the message has an assumed effect.
    (heffect : ∀ caller msg child, callee caller msg child →
      -- The creation passes on all but one 64th of the gas left, by EIP-150.
      CreateMessage message address init value (createMessageGas fork (gas -
        (createBaseCost fork +
          (scheme.kind.hashCost len.toNat) +
          (if fork ≥ .shapella then initCodeCost len.toNat else 0)))) msg →
      -- The assumption may use the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- It may use the agreement of the creator with the base.
      Agrees (slots.map SlotFact.slot) [] [message.currentTarget] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- It may also use the account of the creator, which is that of the base with the grown nonce.
      caller.state.getAccountOptional message.currentTarget =
        some { base.getAccount message.currentTarget with
          nonce := (base.getAccount message.currentTarget).nonce + 1 } →
      -- Such a frame has the effect of the change, which may remake accounts and give facts.
      Effects change caller child ∧
        -- When `sure` is true, such a frame ends with no error.
        (sure = true → child.error = none) ∧
        -- When such a frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output)) :
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- It starts from a frame of slots whose stack holds value, start, size, CREATE2 salt, rest.
      (Stored code message pc (value :: start :: len :: (scheme.words ++ rest))
        size facts gas slots refund base accessed returnData)
      -- It reaches a frame of the creation after its message, with the gas the callee leaves.
      (AfterCreate code message pc rest size facts gas
        (createBaseCost fork +
          (scheme.kind.hashCost len.toNat) +
          (if fork ≥ .shapella then initCodeCost len.toNat else 0))
        address failed (base.getAccount message.currentTarget).nonce slots refund base accessed
        change sure) := by
  intro bound runChild meets evm ⟨⟨hat, hsize, hmod, hall⟩, hslots, hrefund, hagree⟩ within
  have hold := hall _ hinput
  have hext : extendMemory evm.memory.size [(start, len)] = ⟨0, 0⟩ :=
    extendMemory_eq_zero _ _ fun p hp => by
      rw [List.mem_singleton.mp hp]
      refine .inr (ceil32_le (ceil32_mod _) (Nat.le_trans ?_ (le_ceil32 _)))
      rw [← hlen]
      exact hold.1
  have hread : memoryReadBytes (memoryExtend evm.memory
      (extendMemory evm.memory.size [(start, len)]).expandBy) start.toNat len.toNat = init := by
    rw [hext, memoryExtend_zero, ← hlen, hold.2]
  have hget : ∀ a, evm.state.getAccount a = base.getAccount a :=
    fun a => hagree.getAccount List.not_mem_nil List.not_mem_nil
  have hdeploy' : evm.state.accountDeployable address = true := by
    rw [TransactionState.accountDeployable_eq_true_iff] at hdeploy ⊢
    exact ⟨hget address ▸ hdeploy.1, hget address ▸ hdeploy.2⟩
  have hcreate := createKindWith (callee := callee) (scheme := scheme) (value := value)
    (start := start) (size := len) (rest := rest) (address := address)
    (memory := evm.memory) (gas := gas) (state := evm.state) (substate := evm.substate)
    (returnData := returnData) hfork hglam hlt hbyte decoded hnone hrun hstatic hinit
    (by rw [hget]; exact hbal)
    (by rw [hget]; exact hnonce) hdepth (by rw [hread, hget]; exact haddr) hdeploy'
    (by rw [hext]; exact hgas)
  rw [hread, hext, memoryExtend_zero] at hcreate
  dsimp only [Nat.add_zero] at hcreate
  obtain ⟨final, hreach, hq | aborted⟩ := hcreate bound runChild meets evm hat within
  · refine ⟨final, hreach, .inl ?_⟩
    obtain ⟨caller, msg, child, hc, hle, hinc, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv,
      hmdep, hmst, hat'⟩ := hq
    obtain ⟨hstate, hself⟩ := agrees_incrementNonce evm.substate.accessedStorageKeys hinc
      (by rw [hget]; exact hnonce)
    rw [hget] at hself
    have hsame : Agrees [] [] [message.currentTarget] evm.state
        evm.substate.accessedStorageKeys caller.state caller.substate.accessedStorageKeys := by
      rw [hcss]
      exact hstate
    have hpre_agree : Agrees (slots.map SlotFact.slot) [] [message.currentTarget] base accessed
        caller.state caller.substate.accessedStorageKeys :=
      (hagree.trans hsame).mono (fun _ hs => by simpa using hs) (fun _ hm => by simp at hm)
        fun _ hm => by simpa using hm
    have hpre_slots : ∀ fact ∈ slots, fact.Holds caller.state caller.substate :=
      fun fact hfact => (hslots fact hfact).of_agrees hsame fun _ hs => by cases hs
    obtain ⟨heff, hsure, hfail⟩ := heffect caller msg child hc
      ⟨hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv, hmdep, hmst⟩ hpre_slots hpre_agree hself
    exact afterCreate_of_at hsize hmod hall hrefund hpre_slots hpre_agree hself
      (by rw [hcss]) (le_of_le_of_eq hle hmg) heff hsure hfail hat'
  · exact ⟨final, hreach, .inr aborted⟩

/-- From Berlin to before Glamsterdam, CREATE of the init code in a fact, from a frame of slots. -/
theorem create_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam.
    (hglam : fork < .glamsterdam)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the operands, the rest of the stack, the init code and the new address.
    {value start len : U256} {rest : List U256} {init : ByteArray} {address : Address}
    -- Take the change that the message makes, and whether it surely succeeds.
    {change : Change} {sure : Bool}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CREATE.
    (hbyte : code[pc] = 0xf0)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code is the bytes of a fact of memory, so the creation grows no memory.
    (hinput : (start.toNat, init) ∈ facts)
    -- The init code has the size on the stack.
    (hlen : init.size = len.toNat)
    -- From Shapella, the init code is at most the greatest size, by EIP-3860.
    (hinit : .shapella ≤ fork → len.toNat ≤ maxInitCodeSize fork)
    -- The account of the frame holds the value in the base state.
    (hbal : value ≤ (base.getAccount message.currentTarget).balance)
    -- Its nonce in the base state is not the greatest, so it grows by one whatever happens.
    (hnonce : (base.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives from the creator and its nonce.
    (haddr : CreateScheme.create.address message.currentTarget
      (base.getAccount message.currentTarget).nonce.toNat
      init = .ok address)
    -- The new address holds no code and a nonce of 0 in the base state, as EIP-684 asks.
    (hdeploy : base.accountDeployable address = true)
    -- The frame has the price of the creation, with the price of init code from Shapella.
    (hgas : createBaseCost fork + (if fork ≥ .shapella then initCodeCost len.toNat else 0) ≤ gas)
    -- The init code is arbitrary, so each frame that ends the message has an assumed effect.
    (heffect : ∀ caller msg child, callee caller msg child →
      -- The creation passes on all but one 64th of the gas left, by EIP-150.
      CreateMessage message address init value (createMessageGas fork (gas -
        (createBaseCost fork + (if fork ≥ .shapella then initCodeCost len.toNat else 0)))) msg →
      -- The assumption may use the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- It may use the agreement of the creator with the base.
      Agrees (slots.map SlotFact.slot) [] [message.currentTarget] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- It may also use the account of the creator, which is that of the base with the grown nonce.
      caller.state.getAccountOptional message.currentTarget =
        some { base.getAccount message.currentTarget with
          nonce := (base.getAccount message.currentTarget).nonce + 1 } →
      -- Such a frame has the effect of the change, which may remake accounts and give facts.
      Effects change caller child ∧
        -- When `sure` is true, such a frame ends with no error.
        (sure = true → child.error = none) ∧
        -- When such a frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output)) :
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- It starts from a frame of slots whose stack holds value, start and size of the init code.
      (Stored code message pc (value :: start :: len :: rest) size facts gas slots refund base
        accessed returnData)
      -- It reaches a frame of the creation after its message, with the gas the callee leaves.
      (AfterCreate code message pc rest size facts gas
        (createBaseCost fork + (if fork ≥ .shapella then initCodeCost len.toNat else 0))
        address failed (base.getAccount message.currentTarget).nonce slots refund base accessed
        change sure) :=
  createKind_stored (scheme := .create) hfork hglam hlt hbyte
    (ofByte_of_decode (op := .create) rfl (Fork.frontier_le _)) instruction_create
    messageInstruction_create hstatic hinput hlen hinit hbal hnonce hdepth haddr hdeploy hgas
    heffect

/-- From Berlin to before Glamsterdam, CREATE2 with the salt `salt`, from a frame of slots. -/
theorem create2_stored
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam.
    (hglam : fork < .glamsterdam)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the operands, the rest of the stack, the init code and the new address.
    {value start len salt : U256} {rest : List U256} {init : ByteArray} {address : Address}
    -- Take the change that the message makes, and whether it surely succeeds.
    {change : Change} {sure : Bool}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CREATE2.
    (hbyte : code[pc] = 0xf5)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code is the bytes of a fact of memory, so the creation grows no memory.
    (hinput : (start.toNat, init) ∈ facts)
    -- The init code has the size on the stack.
    (hlen : init.size = len.toNat)
    -- From Shapella, the init code is at most the greatest size, by EIP-3860.
    (hinit : .shapella ≤ fork → len.toNat ≤ maxInitCodeSize fork)
    -- The account of the frame holds the value in the base state.
    (hbal : value ≤ (base.getAccount message.currentTarget).balance)
    -- Its nonce in the base state is not the greatest, so it grows by one whatever happens.
    (hnonce : (base.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives from the creator, salt and code.
    (haddr : (CreateScheme.create2 salt).address message.currentTarget
      (base.getAccount message.currentTarget).nonce.toNat
      init = .ok address)
    -- The new address holds no code and a nonce of 0 in the base state, as EIP-684 asks.
    (hdeploy : base.accountDeployable address = true)
    -- The frame has the price of the creation and of the hash of the init code, by EIP-1014.
    (hgas : createBaseCost fork + OPCODE_KECCAK256_PER_WORD * wordCount len.toNat +
        -- From Shapella, the price adds 2 gas per word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost len.toNat else 0) ≤ gas)
    -- The init code is arbitrary, so each frame that ends the message has an assumed effect.
    (heffect : ∀ caller msg child, callee caller msg child →
      -- The creation passes on all but one 64th of the gas left, by EIP-150.
      CreateMessage message address init value (createMessageGas fork (gas -
        (createBaseCost fork + OPCODE_KECCAK256_PER_WORD * wordCount len.toNat +
          (if fork ≥ .shapella then initCodeCost len.toNat else 0)))) msg →
      -- The assumption may use the facts of the slots.
      (∀ fact ∈ slots, fact.Holds caller.state caller.substate) →
      -- It may use the agreement of the creator with the base.
      Agrees (slots.map SlotFact.slot) [] [message.currentTarget] base accessed caller.state
        caller.substate.accessedStorageKeys →
      -- It may also use the account of the creator, which is that of the base with the grown nonce.
      caller.state.getAccountOptional message.currentTarget =
        some { base.getAccount message.currentTarget with
          nonce := (base.getAccount message.currentTarget).nonce + 1 } →
      -- Such a frame has the effect of the change, which may remake accounts and give facts.
      Effects change caller child ∧
        -- When `sure` is true, such a frame ends with no error.
        (sure = true → child.error = none) ∧
        -- When such a frame ends with an error, `failed` holds of its output.
        (child.error ≠ none → failed child.output)) :
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- It starts from a frame of slots whose stack holds value, start, size of the code, salt.
      (Stored code message pc (value :: start :: len :: salt :: rest) size facts gas slots refund
        base accessed returnData)
      -- It reaches a frame of the creation after its message, with the gas the callee leaves.
      (AfterCreate code message pc rest size facts gas
        (createBaseCost fork + OPCODE_KECCAK256_PER_WORD * wordCount len.toNat +
          (if fork ≥ .shapella then initCodeCost len.toNat else 0))
        address failed (base.getAccount message.currentTarget).nonce slots refund base accessed
        change sure) :=
  createKind_stored (scheme := .create2 salt) hfork hglam hlt hbyte
    (ofByte_of_decode (op := .create2) rfl (Nat.le_trans (by decide) hfork)) instruction_create2
    (messageInstruction_create2 (Nat.le_trans (by decide) hfork)) hstatic hinput hlen hinit hbal
    hnonce hdepth haddr hdeploy hgas heffect

end EthLib.Execution.Evm.Logic
