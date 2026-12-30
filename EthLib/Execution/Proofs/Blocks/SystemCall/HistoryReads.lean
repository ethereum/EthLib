module

public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage

/-!
# Proofs: what the history storage contract of EIP-2935 returns after a run of writes

Each write stores the hash of a block at the slot of that block's number, modulo 8191.

From Glamsterdam, a read returns the hash of each of the last 8191 numbers that the run wrote.

The run of writes is a hypothesis.

The system call of each block makes one such write, and the theorems assume no other.

Source: [EIP-2935][eip-2935-contract].

[eip-2935-contract]: https://eips.ethereum.org/EIPS/eip-2935#block-hash-history-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base (Address Fork Hash32 U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks.SystemContract

variable {fork : Fork}

/-! ## The write of a hash -/

/-- The 32 input bytes give the hash as a big-endian word. -/
theorem inputWord_hash (hash : Hash32) :
    inputWord ⟨hash.toArray⟩ = U256.fromBeBytes hash := by
  have h := loadWord_wordBytes (U256.fromBeBytes hash)
  rw [wordBytes, U256.toBeBytes_fromBeBytes] at h
  exact h

/-- From Pectra, a system call with a hash as its data makes one write of a run. -/
theorem systemCall_set_hash
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The environment of the block and the state of the block before the call.
    {env : BlockEnvironment fork}
    {block : BlockState}
    -- The account at the history storage address must hold the code of EIP-2935.
    (hcode : (TransactionState.ofBlock block).getAccountCode HISTORY_STORAGE_ADDRESS = .ok CODE)
    -- The hash that the call passes as its data.
    (hash : Hash32)
    -- The block number is at least 1.
    (hnumber : 1 ≤ env.number)
    -- The block number is less than `2^256`.
    (hbound : env.number < 2 ^ 256) :
    -- The system call to the contract with the hash as its data succeeds with a result `out`.
    ∃ out, systemCall env block HISTORY_STORAGE_ADDRESS ⟨hash.toArray⟩ = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- The call returns no data.
      out.returnData = .empty ∧
      -- The contract keeps its code.
      (TransactionState.ofBlock out.block).getAccountCode HISTORY_STORAGE_ADDRESS = .ok CODE ∧
      -- The slot of the parent number holds the word of the hash, and every other slot is kept.
      ∀ s, storageOf (.ofBlock out.block) HISTORY_STORAGE_ADDRESS s =
        if s = slot (env.number - 1) then U256.fromBeBytes hash
        else storageOf (.ofBlock block) HISTORY_STORAGE_ADDRESS s := by
  obtain ⟨out, hrun, herr, houtput, hwrites⟩ :=
    systemCall_set (data := ⟨hash.toArray⟩) hfork hcode hnumber hbound
  refine ⟨out, hrun, herr, houtput, ?_, fun s => ?_⟩
  · have ha : out.postState.getAccount HISTORY_STORAGE_ADDRESS =
        (TransactionState.ofBlock block).getAccount HISTORY_STORAGE_ADDRESS := by
      unfold TransactionState.getAccount
      rw [hwrites.2.2.1]
    unfold TransactionState.getAccountCode SystemCallOutput.block
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    change out.postState.incorporateTxIntoBlock.getCode
      (out.postState.getAccount HISTORY_STORAGE_ADDRESS).codeHash = _
    rw [TransactionState.getCode_incorporateTxIntoBlock, ha, hwrites.2.2.2]
    exact hcode
  · unfold storageOf SystemCallOutput.block
    change out.postState.incorporateTxIntoBlock.getStorage HISTORY_STORAGE_ADDRESS
      (U256.toBeBytes s) = _
    rw [TransactionState.getStorage_incorporateTxIntoBlock]
    refine (hwrites.1 s).trans ?_
    rw [setHash, inputWord_hash]
    rfl

/-! ## Slots -/

/-- Two distinct numbers less than 8191 apart have distinct slots. -/
theorem slot_ne_of_lt {height parent : Nat}
    (hlt : height < parent) (hwindow : parent < height + HISTORY_SERVE_WINDOW) :
    slot height ≠ slot parent := by
  intro heq
  have h := congrArg BitVec.toNat heq
  have hmod (n : Nat) : (slot n).toNat = n % 8191 := by
    have hlt : n % 8191 < 8191 := Nat.mod_lt _ (by decide)
    simp only [slot, HISTORY_SERVE_WINDOW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (show n % 8191 < 2 ^ 256 by omega)]
  rw [hmod, hmod] at h
  simp only [HISTORY_SERVE_WINDOW] at hwindow
  omega

/-- A number and the number 8191 below it have the same slot. -/
theorem slot_eq_sub_window {parent : Nat} (hfull : HISTORY_SERVE_WINDOW ≤ parent) :
    slot parent = slot (parent - HISTORY_SERVE_WINDOW) := by
  simp only [HISTORY_SERVE_WINDOW] at hfull
  unfold slot HISTORY_SERVE_WINDOW
  rw [show parent % 8191 = (parent - 8191) % 8191 by omega]

/-! ## A run of writes

The storage `read i` is the storage of the contract after the first `i` writes of the run.

The write `i` stores the word of `hash (base + i)` at the slot of `base + i`.
-/

/-- A write keeps the slot of each earlier number less than 8191 below the written one. -/
theorem storage_unchanged_of_lt {height parent : Nat} {before after : U256 → U256} {word : U256}
    (hwrite : ∀ s, after s = if s = slot parent then word else before s)
    (hlt : height < parent) (hwindow : parent < height + HISTORY_SERVE_WINDOW) :
    after (slot height) = before (slot height) :=
  (hwrite _).trans (ite_eq_right (slot_ne_of_lt hlt hwindow))

/-- After the run, the slot of each of the last 8191 numbers holds the hash of that number. -/
theorem storage_at_height
    -- The first number and the count of the run, the hashes and the storage after each write.
    {base count : Nat} (hash : Nat → Hash32) (read : Nat → U256 → U256)
    -- Assumed: the write `i` stores the word of `hash (base + i)` at its slot, and nothing else.
    (hwrite : ∀ i, i < count → ∀ s, read (i + 1) s =
      if s = slot (base + i) then U256.fromBeBytes (hash (base + i)) else read i s)
    -- The number `height` is less than `base + count`.
    {height : Nat} (hlt : height < base + count)
    -- The number `base + count` is at most `height + 8191`.
    (hwindow : base + count ≤ height + HISTORY_SERVE_WINDOW) :
    -- After the run, the slot of `height` holds its hash if the run wrote it.
    read count (slot height) =
      -- A number before the run keeps the word of the storage before the run.
      if base ≤ height then U256.fromBeBytes (hash height) else read 0 (slot height) := by
  induction count with
  | zero =>
    exact (ite_eq_right (show ¬base ≤ height by omega)).symm
  | succ i ih =>
    by_cases heq : height = base + i
    · subst height
      rw [hwrite i (Nat.lt_succ_self i), ite_eq_left rfl,
        ite_eq_left (Nat.le_add_right _ _)]
    · rw [storage_unchanged_of_lt (hwrite i (Nat.lt_succ_self i)) (by omega) (by omega)]
      exact ih (fun j hj => hwrite j (by omega)) (by omega) (by omega)

/-- After a run of at least 8191 writes, the slot of the next write holds the hash 8191 below. -/
theorem storage_before_eviction
    -- The first number and the count of the run, the hashes and the storage after each write.
    {base count : Nat} (hash : Nat → Hash32)
    (read : Nat → U256 → U256)
    -- Assumed: the write `i` stores the word of `hash (base + i)` at its slot, and nothing else.
    (hwrite : ∀ i, i < count → ∀ s, read (i + 1) s =
      if s = slot (base + i) then U256.fromBeBytes (hash (base + i)) else read i s)
    -- The run has at least 8191 writes.
    (hfull : HISTORY_SERVE_WINDOW ≤ count) :
    -- After the run, the slot of `base + count` holds the hash of `base + count - 8191`.
    read count (slot (base + count)) =
      U256.fromBeBytes (hash (base + count - HISTORY_SERVE_WINDOW)) := by
  have hpositive : 0 < HISTORY_SERVE_WINDOW := by decide
  rw [slot_eq_sub_window (by omega), storage_at_height hash read hwrite (by omega) (by omega),
    ite_eq_left (show base ≤ base + count - HISTORY_SERVE_WINDOW by omega)]

/-- A write replaces the word at the slot of the number 8191 below the written one. -/
theorem storage_after_eviction {parent : Nat} {before after : U256 → U256} {word : U256}
    (hwrite : ∀ s, after s = if s = slot parent then word else before s)
    (hfull : HISTORY_SERVE_WINDOW ≤ parent) :
    after (slot (parent - HISTORY_SERVE_WINDOW)) = word := by
  rw [← slot_eq_sub_window hfull, hwrite, ite_eq_left rfl]

/-! ## Calls under the state gas meter -/

section MeteredRead

variable {message : Message fork} {state : TransactionState} {substate : Substate}

/-- From Glamsterdam, a message that runs the code returns what the read of EIP-2935 gives. -/
private theorem processMessage_getHash
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message runs the code at the history storage address.
    (haddress : message.codeAddress = some HISTORY_STORAGE_ADDRESS)
    -- The transaction maps the address to itself, as its default map of precompiles does.
    (hprecompiles :
      message.txEnv.precompiles HISTORY_STORAGE_ADDRESS = some HISTORY_STORAGE_ADDRESS)
    -- The message runs the code of EIP-2935.
    (hcode : message.code = CODE)
    -- The message sends no value.
    (hvalue : message.value = 0)
    -- The block number is at least 1.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The block number is less than `2^256`.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input has fewer than `2^256` bytes.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The call has at least 5,000 gas.
    (hgas : 5000 ≤ message.gas)
    -- The gas of the call fits in a word.
    (hfits : message.gas < 2 ^ 256) :
    -- The message, metered from its gas and reservoir, ends with a result `ended`.
    ∃ ended, processMessage fork message state substate
        (StateGasMeter.start message.gas message.reservoir) (Nat.le_refl _) = .ok ended ∧
      -- The state after the message reads as the state before it.
      TransactionState.ReadsAs ended.val.state state ∧
      -- The answer follows the read of EIP-2935 on the storage of the current target.
      match (generalizing := false)
        getHash message.blockEnv.number (storageOf state message.currentTarget)
          message.calldata with
      -- A read that gives a word returns that word with no error.
      | some word => ended.val.error = none ∧ ended.val.output = wordBytes word
      -- A read that gives nothing reverts with no output.
      | none => ended.val.error = some .revert ∧ ended.val.output = .empty := by
  have hpre : precompileAddress fork message = none := by
    simp [precompileAddress, haddress, hprecompiles, Precompiles.isPrecompile,
      addedAt_HISTORY_STORAGE_ADDRESS]
  exact processMessage_answer hfork supportedCode_CODE hcode hpre hvalue hfits
    (spec_get (Nat.le_trans (by decide) hfork) hcaller hnumber hbound hsize (by exact hgas))

/-- From Glamsterdam, a message that runs the code after a run of writes returns a hash. -/
theorem processMessage_get_of_writes
    -- The first number and the count of the run, the hashes and the storage after each write.
    {base count : Nat} (hash : Nat → Hash32)
    (read : Nat → U256 → U256)
    -- Assumed: the write `i` stores the word of `hash (base + i)` at its slot, and nothing else.
    (hwrite : ∀ i, i < count → ∀ s, read (i + 1) s =
      if s = slot (base + i) then U256.fromBeBytes (hash (base + i)) else read i s)
    -- The storage of the contract is the storage after the run.
    (hstate : storageOf state HISTORY_STORAGE_ADDRESS = read count)
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message runs at the history storage address.
    (htarget : message.currentTarget = HISTORY_STORAGE_ADDRESS)
    -- The message runs the code at the history storage address.
    (haddress : message.codeAddress = some HISTORY_STORAGE_ADDRESS)
    -- The transaction maps the address to itself, as its default map of precompiles does.
    (hprecompiles :
      message.txEnv.precompiles HISTORY_STORAGE_ADDRESS = some HISTORY_STORAGE_ADDRESS)
    -- The message runs the code of EIP-2935.
    (hcode : message.code = CODE)
    -- The message sends no value.
    (hvalue : message.value = 0)
    -- The call has at least 5,000 gas.
    (hgas : 5000 ≤ message.gas)
    -- The gas of the call fits in a word.
    (hfits : message.gas < 2 ^ 256)
    -- The call runs in the block `base + count`, whose system call made the last write, if any.
    (hnumber : message.blockEnv.number = base + count)
    -- That number is less than `2^256`.
    (hbound : base + count < 2 ^ 256)
    -- The input is 32 bytes.
    (hsize : message.calldata.size = 32)
    -- A block number `height`.
    {height : Nat}
    -- The input, read as a big-endian word, is the number `height`.
    (hinput : (inputWord message.calldata).toNat = height)
    -- The number `height` is less than the block number `base + count`.
    (hlt : height < base + count)
    -- The block number `base + count` is at most `height + 8191`.
    (hwindow : base + count ≤ height + HISTORY_SERVE_WINDOW) :
    -- The message ends with a result `ended`.
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      -- The state after the message reads as the state before it.
      TransactionState.ReadsAs ended.val.state state ∧
      -- The message ends with no error.
      ended.val.error = none ∧
      -- It returns the hash of `height` if the run wrote it.
      ended.val.output =
        -- A number that the run wrote returns its hash.
        if base ≤ height then ⟨(hash height).toArray⟩
        -- A number before the run returns the word of the storage before the run.
        else wordBytes (read 0 (slot height)) := by
  obtain ⟨ended, hrun, hreads, hanswer⟩ := processMessage_getHash (state := state)
    (substate := substate) hfork hcaller haddress hprecompiles hcode hvalue (by omega)
    (by omega) (by rw [hsize]; decide) hgas hfits
  have hget : getHash message.blockEnv.number (storageOf state message.currentTarget)
      message.calldata = some (read count (slot height)) := by
    simp [getHash, hnumber, htarget, hstate, hinput, hsize, hlt, hwindow]
  rw [hget] at hanswer
  refine ⟨ended, hrun, hreads, hanswer.1, hanswer.2.trans ?_⟩
  rw [storage_at_height hash read hwrite hlt hwindow]
  split
  · rw [wordBytes, U256.toBeBytes_fromBeBytes]
  · rfl

/-- From Glamsterdam, a message that runs the code reverts with no output on an invalid input. -/
theorem processMessage_revert_of_invalid
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The caller is not the system address.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message runs the code at the history storage address.
    (haddress : message.codeAddress = some HISTORY_STORAGE_ADDRESS)
    -- The transaction maps the address to itself, as its default map of precompiles does.
    (hprecompiles :
      message.txEnv.precompiles HISTORY_STORAGE_ADDRESS = some HISTORY_STORAGE_ADDRESS)
    -- The message runs the code of EIP-2935.
    (hcode : message.code = CODE)
    -- The message sends no value.
    (hvalue : message.value = 0)
    -- The call has at least 5,000 gas.
    (hgas : 5000 ≤ message.gas)
    -- The gas of the call fits in a word.
    (hfits : message.gas < 2 ^ 256)
    -- The block number is at least 1.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The block number is less than `2^256`.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input has fewer than `2^256` bytes, which the size word of the EVM can hold.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The input is not 32 bytes, or its number is not one of the last 8191 before the block.
    (hinvalid : ¬(message.calldata.size = 32 ∧
      (inputWord message.calldata).toNat < message.blockEnv.number ∧
      message.blockEnv.number ≤ (inputWord message.calldata).toNat + HISTORY_SERVE_WINDOW)) :
    -- The message ends with a result `ended`.
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      -- The state after the message reads as the state before it.
      TransactionState.ReadsAs ended.val.state state ∧
      -- The message reverts.
      ended.val.error = some .revert ∧
      -- The message returns no data.
      ended.val.output = .empty := by
  obtain ⟨ended, hrun, hreads, hanswer⟩ := processMessage_getHash (state := state)
    (substate := substate) hfork hcaller haddress hprecompiles hcode hvalue hnumber hbound
    hsize hgas hfits
  have hget : getHash message.blockEnv.number (storageOf state message.currentTarget)
      message.calldata = none := by simp [getHash, hinvalid]
  rw [hget] at hanswer
  exact ⟨ended, hrun, hreads, hanswer⟩

/-- From Glamsterdam, a direct call to the contract returns the read of EIP-2935. -/
theorem processMessageCall_query
    -- The chain identifier and any set of paid writes.
    {chainId : Nat} (paid : Std.ExtTreeSet Address)
    -- The fork is Glamsterdam or later, where the state gas meter of EIP-8037 applies.
    (hfork : .glamsterdam ≤ fork)
    -- The caller is not the system address, so the code takes its read path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The message reads storage at the history storage address.
    (htarget : message.currentTarget = HISTORY_STORAGE_ADDRESS)
    -- The call goes to the contract.
    (hto : message.target = some HISTORY_STORAGE_ADDRESS)
    -- Its code address is the contract address.
    (haddress : message.codeAddress = some HISTORY_STORAGE_ADDRESS)
    -- The transaction maps this address to itself in its table of precompiles.
    (hprecompiles :
      message.txEnv.precompiles HISTORY_STORAGE_ADDRESS = some HISTORY_STORAGE_ADDRESS)
    -- The account holds the code of EIP-2935.
    (hcode : state.getAccountCode HISTORY_STORAGE_ADDRESS = .ok CODE)
    -- The call sends no value.
    (hvalue : message.value = 0)
    -- The block number is positive.
    (hnumber : 1 ≤ message.blockEnv.number)
    -- The NUMBER opcode reads the block number without truncation.
    (hbound : message.blockEnv.number < 2 ^ 256)
    -- The input length fits in a word.
    (hsize : message.calldata.size < 2 ^ 256)
    -- The call has at least 5,000 gas, a bound that covers every read path.
    (hgas : 5000 ≤ message.gas)
    -- The execution gas fits in a word.
    (hfits : message.gas < 2 ^ 256) :
    -- With no authorizations, the call returns the stored word or reverts with no output.
    (Transactions.processMessageCall (Meter := StateGasMeter) chainId message state substate
        [] paid).map (fun out => (out.error, out.output)) =
      .ok (readResult (getHash message.blockEnv.number (storageOf state HISTORY_STORAGE_ADDRESS)
        message.calldata)) := by
  have prepared := Transactions.prepareFirstFrame_of_value_eq_zero (Meter := StateGasMeter)
    (chainId := chainId) (substate := substate) (paid := paid) hto hvalue hcode
    (fun _ => delegatedAddress_CODE)
  rw [Transactions.processMessageCall_error_output hto prepared]
  obtain ⟨ended, ran, -, answer⟩ := processMessage_getHash
    (message := { message with code := CODE })
    (state := state.recordAccountRead HISTORY_STORAGE_ADDRESS) (substate := substate) hfork hcaller
    haddress hprecompiles rfl hvalue hnumber hbound hsize hgas hfits
  erw [ran]
  rw [← htarget]
  dsimp only at answer
  -- Recording the read of the account leaves its storage unchanged.
  rw [show storageOf (state.recordAccountRead HISTORY_STORAGE_ADDRESS) = storageOf state
    from rfl] at answer
  -- A revert keeps its error and empty output even though it rolls back storage.
  revert answer
  cases getHash message.blockEnv.number (storageOf state message.currentTarget) message.calldata <;>
    exact fun h => by simp [Except.map, readResult, h.1, h.2]

end MeteredRead

end EthLib.Execution.Blocks.HistoryStorage
