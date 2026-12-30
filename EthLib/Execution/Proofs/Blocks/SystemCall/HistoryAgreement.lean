module

public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryTransition

/-!
# Proofs: direct history reads and BLOCKHASH after the opening calls

[EIP-2935, Specification][history] leaves the [Yellow Paper, Appendix H.2][yp] window unchanged.

The call runs from a state with the code and storage of the opening, as before each transaction.

[history]: https://eips.ethereum.org/EIPS/eip-2935#specification
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions
open EthLib.Execution.Blocks.SystemContract

variable {fork : Fork} {start chain : BlockChain} {parent : RecentBlock}
  {block : Block fork Transaction} {hashes : List Hash32} {body : BodyState}
  {m : Message fork} {q : Nat} {state : TransactionState}

/-- A direct read of history in the environment of the block. -/
structure DirectRead (env : BlockEnvironment fork) (m : Message fork) : Prop where
  /-- The message uses the block's number and recent hashes. -/
  environment : m.blockEnv = env
  /-- The caller takes the read path. -/
  caller : m.caller ≠ SYSTEM_ADDRESS
  /-- The message reads the storage of the contract. -/
  current : m.currentTarget = HISTORY_STORAGE_ADDRESS
  /-- The call goes to the contract. -/
  target : m.target = some HISTORY_STORAGE_ADDRESS
  /-- The call loads its code there. -/
  address : m.codeAddress = some HISTORY_STORAGE_ADDRESS
  /-- The precompile table does not redirect the call. -/
  precompiles : m.txEnv.precompiles HISTORY_STORAGE_ADDRESS = some HISTORY_STORAGE_ADDRESS
  /-- The message sends no value. -/
  value : m.value = 0
  /-- The input size fits in a word. -/
  size : m.calldata.size < 2 ^ 256
  /-- This gas covers every path of the read. -/
  gas : 5000 ≤ m.gas
  /-- The state gas meter proof needs the execution gas to fit in one word. -/
  gasFits : .glamsterdam ≤ fork → m.gas < 2 ^ 256

/-- The error and output of a direct call from a state, with no authorizations. -/
abbrev directResponse (state : TransactionState) (m : Message fork) (sub : Substate)
    (paid : Std.ExtTreeSet Address) :=
  withForkMeter fork fun Meter =>
    (processMessageCall (Meter := Meter) m.blockEnv.chainId.toNat m state sub [] paid).map
      (fun out => (out.error, out.output))

variable (sub : Substate) (paid : Std.ExtTreeSet Address)
  (opening : Opening start chain parent block hashes body)
  (call : DirectRead (blockEnvironment chain.config hashes block.header) m)
  (same : SameHistory body state)

include opening call same in
/-- A direct call reads the opening storage, or reverts for an invalid size or number. -/
theorem Opening.response_eq :
    directResponse state m sub paid =
      .ok (readResult (getHash block.header.number
        (storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS) m.calldata)) := by
  have number : m.blockEnv.number = block.header.number := by rw [call.environment]; rfl
  have pos : 1 ≤ m.blockEnv.number := number ▸ opening.positive
  have bound : m.blockEnv.number < 2 ^ 256 := number ▸ opening.fits
  rw [← number, ← same.storage]
  unfold directResponse withForkMeter
  split
  · rename_i late
    -- The first frame runs the installed code with the gas and reservoir of this message.
    have prepared := prepareFirstFrame_of_value_eq_zero (Meter := StateGasMeter)
      (chainId := m.blockEnv.chainId.toNat) (state := state) (substate := sub) (paid := paid)
      call.target call.value same.code (fun _ => delegatedAddress_CODE)
    dsimp only
    rw [processMessageCall_error_output call.target prepared]
    obtain ⟨ended, ran, -, answer⟩ := processMessage_getHash
      (message := { m with code := CODE })
      (state := state.recordAccountRead HISTORY_STORAGE_ADDRESS)
      (substate := sub) late call.caller call.address call.precompiles rfl call.value pos bound
      call.size call.gas (call.gasFits late)
    erw [ran]
    rw [← call.current]
    dsimp only at answer
    rw [show storageOf (state.recordAccountRead HISTORY_STORAGE_ADDRESS) = storageOf state
      from rfl] at answer
    -- A revert keeps its error and empty output even though it rolls back storage.
    revert answer
    cases getHash m.blockEnv.number (storageOf state m.currentTarget) m.calldata <;>
      exact fun h => by simp [Except.map, readResult, h.1, h.2]
  · exact processMessageCall_query_of_lt_glamsterdam paid (Nat.le_trans (by decide) opening.active)
      (Nat.lt_of_not_le ‹_›) call.caller call.current call.target call.address call.precompiles
      same.code call.value pos bound call.size call.gas

variable (size : m.calldata.size = 32) (query : (inputWord m.calldata).toNat = q)

include opening call same size query

/-- An in-range query returns exactly one word, even when the word is zero. -/
theorem Opening.response_of_mem (lt : q < block.header.number)
    (within : block.header.number ≤ q + HISTORY_SERVE_WINDOW) :
    directResponse state m sub paid = .ok (none, wordBytes
      (storageOf (.ofBlock body.blockState) HISTORY_STORAGE_ADDRESS (slot q))) := by
  rw [Opening.response_eq sub paid opening call same]
  simp [getHash, size, query, lt, within, readResult]

/-- For written ancestors up to 256 blocks old the direct call returns the BLOCKHASH word. -/
theorem Opening.response_eq_blockHash
    -- The run wrote the queried number.
    (written : parent.header.number ≤ q)
    -- It is within 256 blocks below the current block.
    (lt : q < block.header.number) (recent : block.header.number ≤ q + 256) :
    -- The call returns the BLOCKHASH word.
    directResponse state m sub paid =
      .ok (none, wordBytes (blockHash hashes block.header.number q)) := by
  have within : block.header.number ≤ q + HISTORY_SERVE_WINDOW := by
    unfold HISTORY_SERVE_WINDOW
    omega
  obtain ⟨_, stored, answer, -⟩ := opening.written q written lt within
  rw [Opening.response_of_mem sub paid opening call same size query lt within,
    stored, answer recent]

/-- From 257 through 8191 blocks back, the call serves a written hash and BLOCKHASH gives 0. -/
theorem Opening.response_of_old
    -- The run wrote the queried number.
    (written : parent.header.number ≤ q)
    -- It is outside the BLOCKHASH window.
    (old : q + 256 < block.header.number)
    -- The history contract still serves it.
    (within : block.header.number ≤ q + HISTORY_SERVE_WINDOW) :
    -- BLOCKHASH gives 0.
    blockHash hashes block.header.number q = 0 ∧
      -- The block after the queried block supplied the hash.
      ∃ hash, ParentHashOn HistoryBlock start chain block q hash ∧
        -- The call returns that hash in big-endian order.
        directResponse state m sub paid = .ok (none, wordBytes (U256.fromBeBytes hash)) := by
  have lt : q < block.header.number := by omega
  obtain ⟨hash, stored, -, source⟩ := opening.written q written lt within
  refine ⟨blockHash_of_not_mem (by omega), hash, source, ?_⟩
  rw [Opening.response_of_mem sub paid opening call same size query lt within, stored]

/-- During the initial fill an unwritten number in range returns its initial word. -/
theorem Opening.response_of_unwritten
    -- The number precedes the first write.
    (before : q < parent.header.number)
    -- It is within the 8191-block window.
    (lt : q < block.header.number) (within : block.header.number ≤ q + HISTORY_SERVE_WINDOW) :
    -- The call returns the initial word of its slot.
    directResponse state m sub paid =
      .ok (none, wordBytes (historyWords start.state (slot q))) := by
  rw [Opening.response_of_mem sub paid opening call same size query lt within,
    opening.unwritten q before lt within]

/-- During activation, an empty slot returns zero while BLOCKHASH reads its recent entry. -/
theorem Opening.response_during_fill
    -- The number precedes the first write.
    (before : q < parent.header.number)
    -- Its initial slot is empty.
    (empty : historyWords start.state (slot q) = 0)
    -- The number is in the BLOCKHASH window.
    (lt : q < block.header.number) (recent : block.header.number ≤ q + 256) :
    -- The call succeeds with 32 zero bytes.
    directResponse state m sub paid = .ok (none, wordBytes 0) ∧
      -- BLOCKHASH reads the entry even though the contract has no write for it.
      ∃ hash, hashes.reverse[block.header.number - q - 1]? = some hash ∧
        blockHash hashes block.header.number q = U256.fromBeBytes hash ∧
        -- A recent block numbered `q` has that hash.
        ∀ b ∈ chain.recent, b.header.number = q → b.header.hash = .ok hash := by
  obtain ⟨hash, hit, result, -, named⟩ := opening.window hashes opening.recent q lt recent
  refine ⟨?_, hash, hit, result, named⟩
  rw [Opening.response_of_unwritten sub paid opening call same size query before lt
    (by unfold HISTORY_SERVE_WINDOW; omega), empty]

/-- A current, future or evicted number makes the call revert, and BLOCKHASH gives 0. -/
theorem Opening.revert_of_not_mem
    (outside : ¬(q < block.header.number ∧ block.header.number ≤ q + HISTORY_SERVE_WINDOW)) :
    directResponse state m sub paid = .ok (some .revert, .empty) ∧
    blockHash hashes block.header.number q = 0 := by
  refine ⟨?_, blockHash_of_not_mem (by unfold HISTORY_SERVE_WINDOW at outside; omega)⟩
  rw [Opening.response_eq sub paid opening call same]
  simp [getHash, size, query, outside, readResult]

end EthLib.Execution.Blocks.HistoryStorage
