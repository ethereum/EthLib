module

public import EthLib.Base.Proofs.Fork
public import EthLib.Cryptography.Kzg.VersionedHash
public import EthLib.Execution.Evm.Instructions.EnvironmentData
public import EthLib.Execution.Proofs.Evm.Step
public import EthLib.Execution.Proofs.Fees.BlobBaseFee
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.U256

/-!
# Proofs: `Evm.Instructions.EnvironmentData`

This file covers the instructions that read the frame.

Among them are BLOCKHASH, BLOBHASH, CHAINID, BLOBBASEFEE and SLOTNUM.

None of them changes the message, the state, the substate or memory of the frame.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork Hash32 U256)
open EthLib.Execution.Fees.BlobBaseFee
  (blobBaseFeeOverflowExcess blobSchedule getBaseFeePerBlobGas
    getBaseFeePerBlobGas_blobSchedule_lt_iff)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- An instruction that reads the frame, on a stack with room: pay, then push the value. -/
theorem readFrame_of_length_lt {cost : Nat} {value : Evm fork Meter → U256}
    {evm : Evm fork Meter} (room : evm.stack.val.length < STACK_LIMIT) :
    readFrame cost value evm = (GasMeter.charge evm.gas cost).map fun gas =>
      { evm with
        gas
        stack := ⟨value { evm with gas } :: evm.stack.val, room⟩
        pc := evm.pc + 1 } := by
  have full : ¬(evm.stack.val.length = STACK_LIMIT) := by omega
  simp only [readFrame, chargeGas, pushWord, advance, Stack.push]
  rcases hc : GasMeter.charge evm.gas cost with _ | _ <;>
    simp [bind, Except.bind, pure, Except.pure, Except.map, full]

/-- An instruction that reads the frame, on a full stack: pay, then fail on the push. -/
theorem readFrame_of_length_eq {cost : Nat} {value : Evm fork Meter → U256}
    {evm : Evm fork Meter} (full : evm.stack.val.length = STACK_LIMIT) :
    readFrame cost value evm =
      (GasMeter.charge evm.gas cost).bind fun _ => .error .stackOverflow := by
  simp only [readFrame, chargeGas, pushWord, Stack.push]
  rcases hc : GasMeter.charge evm.gas cost with _ | _ <;>
    simp [bind, Except.bind, pure, Except.pure, full]

/-- An instruction that reads a number below `2^256` reads it as a word. -/
theorem readNumber_of_lt {cost : Nat} {value : Evm fork Meter → Nat} {evm : Evm fork Meter}
    (h : value evm < 2 ^ 256) :
    readNumber cost value evm = readFrame cost (fun _ => BitVec.ofNat 256 (value evm)) evm := by
  simp only [readNumber, h, ↓reduceIte]

/-- A hash is unknown exactly when its block is in the window and the list has no entry for it.

That entry is the one that BLOCKHASH reads, which gives 0 when it is missing. -/
theorem hashKnown_eq_false_iff {hashes : List Hash32} {current n : Nat} :
    hashKnown hashes current n = false ↔
      (n < current ∧ current ≤ n + 256) ∧ hashes.reverse[current - n - 1]? = none := by
  unfold hashKnown
  by_cases h1 : n < current <;> by_cases h2 : current ≤ n + 256 <;>
    simp [h1, h2]

/-- BLOCKHASH on a block number: pay, then put the hash of that block in its place. -/
theorem blockhashStep_cons {evm : Evm fork Meter} {number : U256} {rest : List U256}
    (h : evm.stack.val = number :: rest) :
    blockhashStep evm = (GasMeter.charge evm.gas OPCODE_BLOCKHASH).map fun gas =>
      { evm with
        stack := ⟨blockHash evm.message.blockEnv.blockHashes evm.message.blockEnv.number
            number.toNat :: rest, length_cons_le (dropped := [number]) h (by simp)⟩,
        gas, pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨number :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := number) (dropped := [number]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [blockhashStep, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas OPCODE_BLOCKHASH with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- BLOBHASH on an index, from Dencun: pay, then put the versioned hash of that index in place. -/
theorem blobhashStep_cons (hfork : .dencun ≤ fork) {evm : Evm fork Meter} {index : U256}
    {rest : List U256} (h : evm.stack.val = index :: rest) :
    blobhashStep hfork evm = (GasMeter.charge evm.gas OPCODE_BLOBHASH).map fun gas =>
      { evm with
        stack := ⟨blobHash (evm.message.txEnv.blobVersionedHashes hfork) index :: rest,
          length_cons_le (dropped := [index]) h (by simp)⟩,
        gas, pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨index :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := index) (dropped := [index]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [blobhashStep, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas OPCODE_BLOBHASH with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- A block out of the 256 blocks before the current one has hash 0. -/
theorem blockHash_of_not_mem {hashes : List Hash32} {current n : Nat}
    (h : ¬(n < current ∧ current ≤ n + 256)) : blockHash hashes current n = 0 := by
  simp [blockHash, h]

/-- The block before the current one has the last hash of the list, the parent's. -/
theorem blockHash_parent {hashes : List Hash32} {current : Nat} (pos : 0 < current)
    (nonempty : hashes ≠ []) :
    blockHash hashes current (current - 1) = U256.fromBeBytes (hashes.getLast nonempty) := by
  have hlen : 0 < hashes.reverse.length := by simpa using List.length_pos_iff.mpr nonempty
  simp only [blockHash, show current - 1 < current ∧ current ≤ current - 1 + 256 by omega,
    and_self, ite_true, show current - (current - 1) - 1 = 0 by omega,
    List.getElem?_eq_getElem hlen, List.getElem_zero, List.head_reverse]

/-- A list too short to reach block `n` gives 0, never the hash of another block. -/
theorem blockHash_of_length_lt {hashes : List Hash32} {current n : Nat}
    (h : hashes.length < current - n) : blockHash hashes current n = 0 := by
  unfold blockHash
  split
  · rw [List.getElem?_eq_none (by simp; omega)]
  · rfl

/-- A blob index past the end of the list has hash 0. -/
theorem blobHash_of_le {hashes : List Cryptography.Kzg.VersionedHash} {index : U256}
    (h : hashes.length ≤ index.toNat) :
    blobHash hashes index = 0 := by
  simp [blobHash, List.getElem?_eq_none h]

/-- A blob index within the list has the hash at that index, read big-endian. -/
theorem blobHash_of_lt {hashes : List Cryptography.Kzg.VersionedHash} {index : U256}
    (h : index.toNat < hashes.length) :
    blobHash hashes index = U256.fromBeBytes hashes[index.toNat].bytes := by
  simp [blobHash, List.getElem?_eq_getElem h]

/-- If every hash starts with the KZG version byte, a blob index has hash 0 exactly when out of range.

A valid blob transaction has such hashes, so a contract can count its blobs from the zero word.

Sources: "Opcode to get versioned hashes" and "Execution layer validation" of [EIP-4844][eip4844].

[eip4844]: https://eips.ethereum.org/EIPS/eip-4844#opcode-to-get-versioned-hashes -/
theorem blobHash_eq_zero_iff {hashes : List Cryptography.Kzg.VersionedHash} {index : U256}
    -- Every hash starts with the KZG version byte `0x01`, as EIP-4844 validation requires.
    (versions : ∀ hash ∈ hashes, hash.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG) :
    -- The word is zero exactly when the index is at or past the end of the list.
    blobHash hashes index = 0 ↔ hashes.length ≤ index.toNat := by
  refine ⟨fun zero => Nat.le_of_not_lt fun inRange => ?_, blobHash_of_le⟩
  -- An in-range hash reads back as its own bytes, whose first byte is `0x01`, not 0.
  have firstByte := congrArg (fun word => (U256.toBeBytes word)[0]) zero
  rw [blobHash_of_lt inRange, U256.toBeBytes_fromBeBytes, versions _ (List.getElem_mem inRange)]
    at firstByte
  simp [U256.toBeBytes, Base.ByteOrder.getElem_toBE, Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG]
    at firstByte

/-- An opcode of the environment has an instruction exactly from the fork that adds it.

No other opcode has one. -/
theorem isSome_environmentStep {op : Op} :
    (environmentStep (Meter := Meter) fork op).isSome ↔
      op ∈ [.address, .origin, .caller, .callvalue, .gasprice, .blockhash, .coinbase, .timestamp,
        .number, .prevrandao, .gaslimit, .chainid, .basefee, .blobhash, .blobbasefee,
        .slotnum] ∧
      op.since ≤ fork := by
  cases op <;> simp [environmentStep, Op.since, Fork.frontier_le]
  split <;> simp_all

/-- CHAINID, from Istanbul, on a stack with room: pay the base price, push the chain id. -/
theorem environmentStep_chainid
    -- The fork is Istanbul or later.
    (h : .istanbul ≤ fork)
    {evm : Evm fork Meter}
    -- The stack holds fewer words than its limit.
    (room : evm.stack.val.length < STACK_LIMIT) :
    -- The table of the environment has a step for CHAINID.
    ∃ step, environmentStep fork .chainid = some step ∧
      -- It charges the base price, 2 gas as EIP-1344 gives, and on success gives the frame below.
      step evm = (GasMeter.charge evm.gas GasCosts.BASE).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The gas left is what remains after the charge.
          gas
          -- The chain id of the block is pushed on the stack.
          stack := ⟨BitVec.ofNat 256 evm.message.blockEnv.chainId.toNat :: evm.stack.val, room⟩
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } :=
  ⟨readFrame GasCosts.OPCODE_CHAINID fun evm =>
      BitVec.ofNat 256 evm.message.blockEnv.chainId.toNat,
    by simp [environmentStep, h], readFrame_of_length_lt room⟩

/-- SLOTNUM, from Glamsterdam, on a stack with room: pay the base price, push the slot. -/
theorem environmentStep_slotnum
    -- The fork is Glamsterdam or later.
    (h : .glamsterdam ≤ fork)
    {evm : Evm fork Meter}
    -- The stack holds fewer words than its limit.
    (room : evm.stack.val.length < STACK_LIMIT) :
    -- The table of the environment has a step for SLOTNUM.
    ∃ step, environmentStep fork .slotnum = some step ∧
      -- It charges the base price, 2 gas as EIP-7843 gives, and on success gives the frame below.
      step evm = (GasMeter.charge evm.gas GasCosts.BASE).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The gas left is what remains after the charge.
          gas
          -- The slot number of the block is pushed on the stack.
          stack := ⟨BitVec.ofNat 256 (evm.message.blockEnv.slotNumber h).toNat :: evm.stack.val,
            room⟩
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } :=
  ⟨readFrame GasCosts.OPCODE_SLOTNUM fun evm =>
      BitVec.ofNat 256 (evm.message.blockEnv.slotNumber h).toNat,
    by simp [environmentStep, h], readFrame_of_length_lt room⟩

/-- BLOBBASEFEE, from Dencun, on a stack with room: pay the base price, push the blob base fee. -/
theorem environmentStep_blobbasefee
    -- The fork is Dencun or later.
    (h : .dencun ≤ fork)
    {evm : Evm fork Meter}
    -- The stack holds fewer words than its limit.
    (room : evm.stack.val.length < STACK_LIMIT)
    -- The blob base fee is less than `2^256`, so that a word holds it.
    (fits : evm.message.blockEnv.blobBaseFee h < 2 ^ 256) :
    -- The table of the environment has a step for BLOBBASEFEE.
    ∃ step, environmentStep fork .blobbasefee = some step ∧
      -- It charges the base price, 2 gas as EIP-7516 gives, and on success gives the frame below.
      step evm = (GasMeter.charge evm.gas GasCosts.BASE).map fun gas =>
        -- Every other field of the frame stays.
        { evm with
          -- The gas left is what remains after the charge.
          gas
          -- The blob base fee of the block is pushed on the stack.
          stack := ⟨BitVec.ofNat 256 (evm.message.blockEnv.blobBaseFee h) :: evm.stack.val, room⟩
          -- The program counter moves to the next opcode.
          pc := evm.pc + 1 } := by
  refine ⟨readNumber GasCosts.OPCODE_BLOBBASEFEE fun evm => evm.message.blockEnv.blobBaseFee h,
    by simp [environmentStep, h], ?_⟩
  unfold readNumber
  rw [ite_eq_left fits]
  exact readFrame_of_length_lt room

/-- BLOBBASEFEE, from Dencun, at a blob base fee of `2^256` or more: pay the base price, abort.

No word holds the fee, so the execution aborts with that fee, once the price is paid. -/
theorem environmentStep_blobbasefee_of_le (h : .dencun ≤ fork) {evm : Evm fork Meter}
    (big : 2 ^ 256 ≤ evm.message.blockEnv.blobBaseFee h) :
    ∃ step, environmentStep fork .blobbasefee = some step ∧
      step evm = (GasMeter.charge evm.gas GasCosts.BASE).bind fun _ =>
        .error (.wordOverflow (evm.message.blockEnv.blobBaseFee h)) := by
  refine ⟨readNumber GasCosts.OPCODE_BLOBBASEFEE fun evm => evm.message.blockEnv.blobBaseFee h,
    by simp [environmentStep, h], ?_⟩
  unfold readNumber
  rw [ite_eq_right (Nat.not_lt.mpr big)]
  simp only [chargeGas, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  rw [show GasCosts.OPCODE_BLOBBASEFEE = GasCosts.BASE from rfl]
  cases GasMeter.charge evm.gas GasCosts.BASE <;> rfl

/-- Below the threshold of its mainnet blob schedule, the word that BLOBBASEFEE pushes is the fee.

The block sets no blob price of its own and has the mainnet blob schedule of its fork.

Then the fee is below `2^256`, so the word is the base fee per blob gas of EIP-4844. -/
theorem toNat_blobBaseFee_of_lt (h : .dencun ≤ fork) {env : BlockEnvironment fork}
    (hPrice : env.blobGasPrice = none)
    (hBlobSchedule : env.blobSchedule h = blobSchedule fork h)
    (hExcess : (env.excessBlobGas h).toNat < blobBaseFeeOverflowExcess fork h) :
    (BitVec.ofNat 256 (env.blobBaseFee h)).toNat =
      getBaseFeePerBlobGas (blobSchedule fork h) (env.excessBlobGas h).toNat := by
  have hfee : env.blobBaseFee h =
      getBaseFeePerBlobGas (blobSchedule fork h) (env.excessBlobGas h).toNat := by
    simp [BlockEnvironment.blobBaseFee, hPrice, hBlobSchedule]
  -- Below the threshold the fee is below `2^256`, so reducing it modulo `2^256` keeps it.
  rw [hfee, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((getBaseFeePerBlobGas_blobSchedule_lt_iff h _).mpr hExcess)

/-- Before Glamsterdam, SLOTNUM has no instruction. -/
theorem environmentStep_slotnum_of_lt (h : fork < .glamsterdam) :
    environmentStep (Meter := Meter) fork .slotnum = none := by
  have hNot : ¬ .glamsterdam ≤ fork := fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hle)
  simp [environmentStep, hNot]

namespace ContextRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- BLOCKHASH keeps the relation. -/
theorem blockhashStep_keeps (rules : ContextRules R) {evm after : Evm fork Meter}
    (h : blockhashStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.charge h2) (rules.pushWord_keeps h3)))

/-- BLOBHASH, at a fork from Dencun on, keeps the relation. -/
theorem blobhashStep_keeps (rules : ContextRules R) {hf : .dencun ≤ fork}
    {evm after : Evm fork Meter} (h : blobhashStep hf evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.charge h2) (rules.pushWord_keeps h3)))

/-- Each instruction that reads the environment keeps the relation. -/
theorem environmentStep_keeps (rules : ContextRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : environmentStep fork op = some f) (h : f evm = .ok after) : R evm after := by
  cases op <;> simp only [environmentStep, reduceCtorEq] at hf <;> (try split at hf) <;> cases hf
  all_goals first
    | exact rules.blockhashStep_keeps h
    | exact rules.blobhashStep_keeps h
    | exact rules.readFrame_keeps h
    | exact rules.readNumber_keeps h

end ContextRules

/-- Each instruction of the environment keeps the message, the state, the substate and the code. -/
theorem environmentStep_sameContext {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : environmentStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : SameContext evm after :=
  ContextRules.sameContext.environmentStep_keeps hstep h

/-- Each instruction of the environment keeps memory. -/
theorem memory_environmentStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : environmentStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory :=
  ContextRules.sameMemory.environmentStep_keeps hstep h

end EthLib.Execution.Evm
