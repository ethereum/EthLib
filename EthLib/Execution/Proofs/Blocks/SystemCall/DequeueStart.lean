module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# Proofs: the start of the system call of a request contract

The codes of EIP-7002, EIP-7251 and EIP-8282 start their system call with the same steps.

Their bytes differ in the maximum, the jump destination and the width of its PUSH.

They read the tail and the head of the queue, and take at most the maximum of requests.

One theorem proves the system call for every code that holds these bytes and the caller check.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.RequestQueue

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract

/-- The 14 bytes before the PUSH of the jump destination, first byte highest, 0 at the maximum. -/
def DEQUEUE_START_NUMBER : Nat := 0x5b60035460025480820380600011

/-- The 7 bytes after the PUSH of the jump destination, the first byte highest, 0 at the maximum. -/
def DEQUEUE_JUMP_NUMBER : Nat := 0x575060005b5f5b

/-- A code holds the start of the system call from the offset `o`, for at most `max` requests.

The PUSH at `o + 14` gives the jump destination in `w` bytes, and the start has `22 + w` bytes. -/
structure DequeueStartCode (code : ByteArray) (o w max : Nat) : Prop where
  -- The bytes lie inside the code, the PUSH has 1 to 32 bytes, and the maximum fits in one byte.
  size_le : o + 22 + w ≤ code.size
  width_pos : 0 < w
  width_le : w ≤ 32
  max_lt : max < 256
  -- The jump destination fits in a word.
  dest_lt : o + 15 + w + 4 < 2 ^ 256
  -- The 14 bytes before the PUSH of the jump destination, except the maximum.
  before : ∀ i (h : o + i < code.size), i < 14 → i ≠ 12 →
    code[o + i] = NatCode.natByte DEQUEUE_START_NUMBER 14 i
  -- The opcode of the PUSH of the jump destination, of `w` bytes.
  pushOp : code[o + 14]'(by omega) = UInt8.ofNat (0x5f + w)
  -- The 7 bytes after the PUSH of the jump destination, except the maximum.
  after : ∀ i (h : o + 15 + w + i < code.size), i < 7 → i ≠ 3 →
    code[o + 15 + w + i] = NatCode.natByte DEQUEUE_JUMP_NUMBER 7 i
  -- The slots 3 and 2, the maximum twice, and the jump destination `o + 19 + w`.
  push1 : pushData code (o + 1) 1 = BitVec.ofNat 256 3
  push4 : pushData code (o + 4) 1 = BitVec.ofNat 256 2
  pushMax : pushData code (o + 11) 1 = BitVec.ofNat 256 max
  pushDest : pushData code (o + 14) w = BitVec.ofNat 256 (o + 15 + w + 4)
  pushMax' : pushData code (o + 15 + w + 2) 1 = BitVec.ofNat 256 max
  -- The byte at `o + 19 + w` is a valid jump destination.
  dest : isValidJumpDest (validJumpDestinations code) (o + 15 + w + 4) = true

namespace DequeueStartCode

/-- A code stored as a number holds the bytes before the PUSH, except the maximum, by a check. -/
theorem before_ofNat {n len o : Nat}
    (hcheck : holdsExcept n len o DEQUEUE_START_NUMBER 14 [12] = true) :
    ∀ i (h : o + i < (NatCode.ofNat n len).size), i < 14 → i ≠ 12 →
      (NatCode.ofNat n len)[o + i] = NatCode.natByte DEQUEUE_START_NUMBER 14 i :=
  fun _ h hi h1 => getElem_of_holdsExcept hcheck h hi (by simp; omega)

/-- A code stored as a number holds the bytes after the PUSH, except the maximum, by a check. -/
theorem after_ofNat {n len p : Nat}
    (hcheck : holdsExcept n len p DEQUEUE_JUMP_NUMBER 7 [3] = true) :
    ∀ i (h : p + i < (NatCode.ofNat n len).size), i < 7 → i ≠ 3 →
      (NatCode.ofNat n len)[p + i] = NatCode.natByte DEQUEUE_JUMP_NUMBER 7 i :=
  fun _ h hi h1 => getElem_of_holdsExcept hcheck h hi (by simp; omega)

end DequeueStartCode

namespace QueueContract

variable (c : QueueContract) {fork : Fork} {message : Message fork} {gas : Nat}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}

set_option hygiene false in
/-- Runs one step of the bytes before the PUSH of the jump destination, from `hstart`. -/
local macro "start_step" : tactic => `(tactic| evm_step [hstart.before, hl', hstart.push1,
  hstart.push4, hstart.pushMax, ne_eq, Nat.reduceEqDiff, not_false_eq_true, DEQUEUE_START_NUMBER,
  Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte before the PUSH of the jump destination, from `hstart`. -/
local macro "start_code" : tactic => `(tactic| evm_code [hstart.before, hl', ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, DEQUEUE_START_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Runs one step of the bytes from the JUMPI, from the facts of those bytes. -/
local macro "jump_step" : tactic => `(tactic| evm_step [ht0, hp0, ht, hl₂, hp, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, DEQUEUE_JUMP_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Proves a fact about a byte from the JUMPI, from the facts of those bytes. -/
local macro "jump_code" : tactic => `(tactic| evm_code [ht0, hp0, ht, hl₂, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, DEQUEUE_JUMP_NUMBER, Nat.add_assoc])

/-- The start records the tail and the head before the loop, for any result of the loop. -/
private theorem spec_dequeue_then {system wsys wstart rest : Nat}
    -- The caller check jumps to `system` for the system address, with a PUSH of `wsys` bytes.
    (hsys : SystemJumpCode c.code wsys system)
    -- The start at `system` reaches the loop head, with a PUSH of `wstart` bytes.
    (hstart : DequeueStartCode c.code system wstart c.maxPerBlock)
    -- The postcondition of the code after the two loads.
    {Q : Evm fork Nat → Prop}
    -- The rest of the code meets it from each state at the loop head.
    (hrest : ∀ (ss : Substate) (g : Nat) (r : U256 → U256),
      -- The storage of the contract reads as `r`, which the two loads keep.
      storageOf state message.currentTarget = r →
      -- The gas covers the budget of the remaining code.
      rest * storageGasScale fork ≤ g →
      -- The loop starts with both reads and the number of requests to take.
      Spec fork (At c.code message (system + 21 + wstart) [BitVec.ofNat 256 0,
          BitVec.ofNat 256 (numDequeued c.maxPerBlock r), r 2, r 3] .empty g
          ((state.recordStorageRead message.currentTarget (U256.toBeBytes 3)
            ).recordStorageRead message.currentTarget (U256.toBeBytes 2)) ss returnData) Q)
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The counters of the queue meet its bounds.
    (hbounded : Bounded (storageOf state message.currentTarget))
    -- The frame has 5,000 gas more than the rest of the call needs, scaled from Glamsterdam.
    (hgas : (rest + 5000) * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At c.code message 0 [] .empty gas state substate returnData) fun evm =>
      -- The stopped frame holds the read of the tail.
      U256.toBeBytes 3 ∈ evm.state.storageReads.getD message.currentTarget ∅ ∧
      -- It also holds the read of the head.
      U256.toBeBytes 2 ∈ evm.state.storageReads.getD message.currentTarget ∅ ∧
      -- It meets the postcondition.
      Q evm := by
  have hscale := one_le_storageGasScale fork
  -- The gas of the rest of the call as one number, so that each bound on gas is linear.
  have hgas' : rest * storageGasScale fork + 5000 ≤ gas := by
    rw [Nat.add_mul] at hgas
    have := Nat.mul_le_mul_left 5000 hscale
    omega
  generalize rest * storageGasScale fork = R at hgas' hrest
  clear hgas
  have hw0 := hstart.width_pos
  have hw32 := hstart.width_le
  have hl : ∀ i, i < 25 → i < c.code.size := fun _ h => by have := hsys.size_le; omega
  have hs0 := hsys.width_pos
  have hs32 := hsys.width_le
  have hj24 : 24 + wsys < c.code.size := by have := hsys.size_le; omega
  have hsl := hsys.system_lt
  have hmax := hstart.max_lt
  have hdl := hstart.dest_lt
  have hl' : ∀ i, i < 15 → system + i < c.code.size := fun _ h => by
    have := hstart.size_le
    omega
  generalize hr : storageOf state message.currentTarget = r
  have hb' := hbounded
  rw [hr] at hb'
  obtain ⟨hht, _⟩ := hb'
  -- The caller check, from byte 0 to the PUSH of `wsys` bytes at byte 23.
  evm_step [hl, hsys.byte0, hsys.byte1, hsys.byte22, hsys.push1]
  evm_step [hl, hsys.byte0, hsys.byte1, hsys.byte22, hsys.push1]
  evm_step [hl, hsys.byte0, hsys.byte1, hsys.byte22, hsys.push1]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  -- The PUSH of `wsys` bytes gives `system`.
  have hpush := push (fork := fork) (message := message) (memory := .empty) (state := state)
    (substate := substate) (returnData := returnData) (stack := [1]) (gas := gas - 8)
    (n := ⟨wsys, by omega⟩) (by simp only; omega) (hl 23 (by decide))
    (by rw [hsys.byte23]; simp only [UInt8.ofNat_add]; rfl) (decode_push _ (by simp only; omega))
    hsys.push23 (by omega) (by simp [STACK_LIMIT])
  refine Triple.seq hpush ?_
  simp only [show 23 + (1 + wsys) = 24 + wsys by omega]
  -- The caller is the system address, so the JUMPI at byte `24 + wsys` lands at `system`.
  have hsw : (BitVec.ofNat 256 system).toNat = system := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj := jumpi_taken (fork := fork) (message := message) (memory := .empty) (state := state)
    (substate := substate) (returnData := returnData) (rest := [])
    (destination := BitVec.ofNat 256 system) (condition := 1) (gas := gas - 8 - 3)
    hj24 hsys.jumpi (by omega) (by decide) (by rw [hsw]; exact hsys.dest_system)
  rw [hsw] at hj
  refine Triple.seq hj ?_
  change Spec fork (At c.code message (system + 0) _ _ _ _ _ _) _
  -- The start reads the tail and the head of the queue.
  start_step
  start_step
  refine sload_then_read (Nat.le_trans (by decide) hfork) (by start_code) (by start_code)
    (by omega) fun g₁ ss₁ hg₁ _ => ?_
  start_step
  refine sload_then_read (Nat.le_trans (by decide) hfork) (by start_code) (by start_code)
    (by omega) fun g₂ ss₂ hg₂ _ => ?_
  simp only [storageOf_recordStorageRead, hr]
  have hsubv : sub (r 3#256) (r 2#256) = BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat) := by
    show sub (r 3) (r 2) = _
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (r 2).isLt
    rw [Nat.mod_eq_of_lt (by omega : (r 3).toNat - (r 2).toNat < 2 ^ 256)]
    rw [show 2 ^ 256 - (r 2).toNat + (r 3).toNat =
      ((r 3).toNat - (r 2).toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  -- The start takes the number of requests in the queue, or the maximum if it is smaller.
  start_step
  start_step
  start_step
  rw [hsubv]
  start_step
  start_step
  start_step
  -- The PUSH of `wstart` bytes gives the jump destination `system + 19 + wstart`.
  refine Triple.seq (push (n := ⟨wstart, by omega⟩) (by simp only; omega) (hl' 14 (by omega))
    (by rw [hstart.pushOp]; simp only [UInt8.ofNat_add]; rfl) (decode_push _ (by simp only; omega))
    hstart.pushDest (by omega) (by simp [STACK_LIMIT])) ?_
  simp only [show system + 14 + (1 + wstart) = system + 15 + wstart + 0 by omega]
  have hrest' := hrest
  rw [show system + 21 + wstart = system + 15 + wstart + 6 by omega] at hrest'
  have hl₂ : ∀ i, i < 7 → system + 15 + wstart + i < c.code.size := fun _ h => by
    have := hstart.size_le
    omega
  have ht := hstart.after
  have hp := hstart.pushMax'
  have hd := hstart.dest
  have hdw : (BitVec.ofNat 256 (system + 15 + wstart + 4)).toNat = system + 15 + wstart + 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdl]
  generalize system + 15 + wstart = p at ht hp hl₂ hd hdw hrest' ⊢
  -- The rule for the bytes at `p + i` does not rewrite the JUMPI at `p`, so state its byte apart.
  have ht0 : ∀ h : p < c.code.size, c.code[p] = NatCode.natByte DEQUEUE_JUMP_NUMBER 7 0 :=
    fun h => ht 0 h (by decide) (by decide)
  have hp0 : p < c.code.size := hl₂ 0 (by decide)
  have hd256 : (r 3).toNat - (r 2).toNat < 2 ^ 256 := by omega
  have hm256 : c.maxPerBlock < 2 ^ 256 := by omega
  by_cases hd' : (r 3).toNat - (r 2).toNat < c.maxPerBlock
  · -- Fewer requests than the maximum: the JUMPI lands at `system + 19 + wstart`.
    have hz : greaterThan (BitVec.ofNat 256 c.maxPerBlock)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) ≠ 0 := by
      have hlt : (BitVec.ofNat 256 c.maxPerBlock).toNat >
          (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256, Nat.mod_eq_of_lt hm256]
        omega
      rw [greaterThan, ite_eq_left hlt]
      decide
    have hn : numDequeued c.maxPerBlock r = (r 3).toNat - (r 2).toNat :=
      Nat.min_eq_left (by omega)
    refine Triple.seq (jumpi_taken hp0 (by jump_code) (by omega) hz
      (by rw [hdw]; exact hd)) ?_
    rw [hdw]
    jump_step
    jump_step
    rw [← hn]
    exact hrest' ss₂ _ r hr (by omega)
  · -- At least the maximum: the code takes the maximum.
    have hz : greaterThan (BitVec.ofNat 256 c.maxPerBlock)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) = 0 := by
      rw [greaterThan, ite_eq_right_iff]
      intro h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256, Nat.mod_eq_of_lt hm256] at h
      omega
    have hn : numDequeued c.maxPerBlock r = c.maxPerBlock := Nat.min_eq_right (by omega)
    iterate 5 jump_step
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued c.maxPerBlock r),
      r 2, r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact hrest' ss₂ _ r hr (by omega)

/-- A call from the system address takes requests from the queue, from the start of the code. -/
theorem spec_dequeue {system wsys wstart rest : Nat}
    -- The caller check jumps to `system` for the system address, with a PUSH of `wsys` bytes.
    (hsys : SystemJumpCode c.code wsys system)
    -- The start at `system` reaches the loop head, with a PUSH of `wstart` bytes.
    (hstart : DequeueStartCode c.code system wstart c.maxPerBlock)
    -- From the loop head at `system + 21 + wstart`, the code ends the call.
    (hrest : ∀ (S : TransactionState) (ss : Substate) (g : Nat) (r : U256 → U256),
      -- The account of the contract exists.
      (S.getAccountOptional message.currentTarget).isSome = true →
      -- The storage of the contract reads as `r`.
      storageOf S message.currentTarget = r →
      -- The counters of the queue meet its bounds.
      Bounded r →
      -- The gas `g` is at least `rest`, scaled from Glamsterdam.
      rest * storageGasScale fork ≤ g →
      -- The loop starts with 0, the count to take, the head and the tail on the stack.
      Spec fork (At c.code message (system + 21 + wstart) [BitVec.ofNat 256 0,
          BitVec.ofNat 256 (numDequeued c.maxPerBlock r), r 2, r 3] .empty g S ss returnData)
        -- The frame stops with no error.
        fun evm => evm.error = none ∧
          -- It returns the records of the requests it takes.
          evm.output = taken c.record r (numDequeued c.maxPerBlock r) ∧
          -- The state holds the storage after the call with its input, and keeps the rest.
          WritesStorage message.currentTarget (c.after message.calldata r) S evm.state)
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The counters of the queue meet its bounds.
    (hbounded : Bounded (storageOf state message.currentTarget))
    -- The frame has 5,000 gas more than the rest of the call needs, scaled from Glamsterdam.
    (hgas : (rest + 5000) * storageGasScale fork ≤ gas) :
    -- From Glamsterdam, this one-counter frame is a model for the proof, not the meter of EIP-8037.
    Spec fork (At c.code message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- It returns the records of the requests it takes.
      evm.output = dequeued c.maxPerBlock c.record (storageOf state message.currentTarget) ∧
      -- The state holds the storage after the call with its input, and keeps the rest.
      WritesStorage message.currentTarget
        (c.after message.calldata (storageOf state message.currentTarget)) state evm.state := by
  refine Spec.consequence (c.spec_dequeue_then (rest := rest) hsys hstart
    (Q := fun evm => evm.error = none ∧
      evm.output = dequeued c.maxPerBlock c.record (storageOf state message.currentTarget) ∧
      WritesStorage message.currentTarget
        (c.after message.calldata (storageOf state message.currentTarget)) state evm.state)
    ?_ hfork hcaller hbounded hgas) (fun _ h => h) (fun _ h => h.2.2)
  rintro ss g _ rfl hg
  -- The two reads leave the storage, accounts and code of the initial state intact.
  let loaded := (state.recordStorageRead message.currentTarget (U256.toBeBytes 3)
    ).recordStorageRead message.currentTarget (U256.toBeBytes 2)
  refine Spec.consequence (hrest loaded ss g _ hacc rfl hbounded hg) (fun _ h => h) ?_
  exact fun _ ⟨ok, output, writes⟩ => ⟨ok, output, WritesStorage.trans (WritesStorage.trans
    (WritesStorage.recordStorageRead message.currentTarget state message.currentTarget
      (U256.toBeBytes 3))
    (WritesStorage.recordStorageRead message.currentTarget _ message.currentTarget
      (U256.toBeBytes 2))) writes⟩

/-- A queue that loads the excess and count after the loop records all four metadata reads. -/
theorem systemCall_reads_metadata
    -- The block, the data and the result of the system call.
    {env : BlockEnvironment fork} {block : State.BlockState} {data : ByteArray}
    {out : SystemCallOutput} {system wsys wstart rest : Nat}
    -- The caller check jumps to the start of the dequeue.
    (hsys : SystemJumpCode c.code wsys system)
    -- The code there loads the tail and head.
    (hstart : DequeueStartCode c.code system wstart c.maxPerBlock)
    -- The remaining code runs to completion with both other reads.
    (hrest : ∀ (message : Message fork) (S : TransactionState) (ss : Substate) (g : Nat)
      (r : U256 → U256),
      -- The frame may write to the contract and its account exists.
      message.isStatic = false → (S.getAccountOptional message.currentTarget).isSome = true →
      -- The storage meets the bounds and the gas covers the remaining code.
      storageOf S message.currentTarget = r → Bounded r → rest * storageGasScale fork ≤ g →
      -- The loop starts with both pointers and the number of requests to take.
      Spec fork (At c.code message (system + 21 + wstart) [BitVec.ofNat 256 0,
          BitVec.ofNat 256 (numDequeued c.maxPerBlock r), r 2, r 3] .empty g S ss .empty)
        -- The frame stops without an error.
        fun evm => evm.error = none ∧
          -- The state records the read of the excess.
          U256.toBeBytes 0 ∈ evm.state.storageReads.getD message.currentTarget ∅ ∧
          -- The state records the read of the count.
          U256.toBeBytes 1 ∈ evm.state.storageReads.getD message.currentTarget ∅)
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The budget includes the 5,000 gas for the start of the call.
    (hbudget : (rest + 5000) * storageGasScale fork ≤ SYSTEM_TRANSACTION_GAS)
    -- The contract holds its specified code.
    (hcode : (TransactionState.ofBlock block).getAccountCode c.entry.address = .ok c.code)
    -- Its counters meet the bounds of the queue.
    (hbounded : Bounded (storageOf (.ofBlock block) c.entry.address))
    -- The system call gives this result.
    (ran : systemCall env block c.entry.address data = .ok out) :
    -- The tracker records the read of each slot from 0 through 3.
    ∀ slot : U256, slot < 4 →
      U256.toBeBytes slot ∈ out.postState.storageReads.getD c.entry.address ∅ := by
  -- Carry the four reads from the frame to the call with the gas meter of its fork.
  have spec := systemCall_of_spec (env := env) (data := data)
    (Q := fun _ post _ => ∀ slot : U256, slot < 4 →
      U256.toBeBytes slot ∈ post.storageReads.getD c.entry.address ∅)
    (Nat.le_trans (by decide) hfork) (fun _ => c.supported) hcode c.size_ne_zero c.addedAt
    c.delegatedAddress_eq_none fun msg S ss caller target static _ _ gas acc initial => by
      have bounds : Bounded (storageOf S msg.currentTarget) := by
        rw [target, initial]
        exact hbounded
      refine Spec.consequence (c.spec_dequeue_then (rest := rest) hsys hstart
        (Q := fun evm => evm.error = none ∧
          U256.toBeBytes 0 ∈ evm.state.storageReads.getD msg.currentTarget ∅ ∧
          U256.toBeBytes 1 ∈ evm.state.storageReads.getD msg.currentTarget ∅)
        ?_ hfork caller bounds (gas ▸ hbudget)) (fun _ h => h) ?_
      · rintro ss' g _ rfl hg
        refine hrest msg _ ss' g _ static ?_ rfl bounds hg
        change (S.getAccountOptional msg.currentTarget).isSome = true
        rw [target]
        exact acc
      · -- Match the four slots to their loads in execution order.
        rintro evm ⟨tail, head, ok, excess, count⟩
        refine ⟨ok, ?_⟩
        intro slot small
        rw [← target]
        change slot.toNat < 4 at small
        have cases : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by
          simp only [← BitVec.toNat_inj]
          change slot.toNat = 0 ∨ slot.toNat = 1 ∨ slot.toNat = 2 ∨ slot.toNat = 3
          omega
        rcases cases with rfl | rfl | rfl | rfl
        · exact excess
        · exact count
        · exact head
        · exact tail
  obtain ⟨result, call, _, reads⟩ := spec
  cases Except.ok.inj (call.symm.trans ran)
  exact reads

end QueueContract

end EthLib.Execution.Blocks.RequestQueue
