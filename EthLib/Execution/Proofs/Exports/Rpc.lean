module

public import EthLib.Execution.Exports.Rpc
import all EthLib.Execution.Exports.Rpc
import all EthLib.Base.Exports.Result
import EthLib.Execution.Proofs.Blocks.History
import EthLib.Execution.Proofs.Rpc.Config
import EthLib.Base.Proofs.Except

/-!
# Proofs: the chain view of the RPC export

A run of each block on all the records before it gives the records of the view.

From Paris the view passes only the last 255 recent blocks, which gives the same records.

When the configuration names the genesis context, views built from it answer `eth_config` alike.

That holds when their heads have the same block number and timestamp.
-/

@[expose] public section

namespace EthLib.Execution.Rpc.Exports

open EthLib.Base (ChainConfig)
open EthLib.Exports (Result UnreadArgument toResult)
open EthLib.Execution.Blocks (BlockChain RecentBlock stateTransition)
open EthLib.Execution.Blocks.Exports (blockOf)

/-- The last 255 entries of an array, as a list, drop the others from its list. -/
private theorem toList_extract_recent (recent : Array RecentBlock) :
    (recent.extract (recent.size - 255) recent.size).toList =
      recent.toList.drop (recent.toList.length - 255) := by
  rw [Array.toList_extract, List.extract_eq_take_drop, Array.length_toList]
  exact List.take_of_length_le (by simp)

/-- The next record, on recent blocks kept in an array, is the one on all the records before. -/
private theorem nextRecord_eq (verifiers : Evm.ProofVerifiers) (config : ChainConfig)
    (checkSeal : Bool) (lowest : BlockRecord)
    -- The array `recent` holds recent blocks, and `records` holds the records so far.
    (recent : Array RecentBlock) (records : List BlockRecord)
    -- The array of recent blocks holds the recent block of each record, in order.
    (hrecent : recent.toList = records.map BlockRecord.recent)
    -- The block is the name of its fork and its RLP form.
    (block : String × ByteArray) :
    -- The next record, after the last record or the lowest, is the run below.
    nextRecord verifiers config checkSeal recent (records.getLast?.getD lowest) block = (do
      -- The previous record is the last record, or the lowest when there is none.
      let prev := records.getLast?.getD lowest
      -- The block is read from its fork name and its RLP form.
      let ⟨_, block⟩ ← blockOf config block.1 block.2
      let chain : BlockChain :=
        { config, state := prev.postState, recent := records.map BlockRecord.recent, verifiers }
      let state ← toResult s!"block {block.header.number}" (stateTransition chain block checkSeal)
      -- The hash of the header is computed.
      let hash ← toResult none
        (block.header.hash.mapError fun e => UnreadArgument.mk s!"block hash: {reprStr e}")
      -- The record comes from the chain, the block, its hash and the state of the run.
      toResult s!"block {block.header.number}" (BlockRecord.ofRun chain block hash state)) := by
  unfold nextRecord
  refine bind_congr fun ⟨fork, block⟩ => ?_
  dsimp only
  by_cases h : .paris ≤ fork
  · -- From Paris, the chain keeps the last 255 recent blocks, and the run reads only those.
    simp only [h, ite_true, toList_extract_recent, hrecent]
    let chain : BlockChain :=
      { config, state := (records.getLast?.getD lowest).postState,
        recent := records.map BlockRecord.recent, verifiers }
    have hst := Blocks.stateTransition_drop_recent chain block checkSeal h
    have hrun := fun o p => Blocks.runBody_drop_recent chain block o p
    dsimp only [chain] at hst hrun
    simp only [hst, BlockRecord.ofRun, hrun]
  · -- Before Paris, the chain keeps every recent block.
    simp only [h, ite_false, hrecent]

/-- A run over records and their recent blocks in arrays is a run over the list of records. -/
private theorem foldlM_records (verifiers : Evm.ProofVerifiers) (config : ChainConfig)
    (checkSeal : Bool) (lowest : BlockRecord)
    -- The function `step` is a step of a run over the list of records.
    (step : List BlockRecord → String × ByteArray → Result (List BlockRecord))
    -- Each step appends the next record, on the recent blocks of all the records before it.
    (hstep : ∀ records block, step records block = (do
      let record ← nextRecord verifiers config checkSeal (records.map BlockRecord.recent).toArray
        (records.getLast?.getD lowest) block
      return records ++ [record]))
    -- The list `rest` holds the blocks still to run; the arrays hold the records and recent blocks.
    (rest : List (String × ByteArray)) (records : Array BlockRecord) (recent : Array RecentBlock)
    -- The array of recent blocks holds the recent block of each record, in order.
    (hrecent : recent.toList = records.toList.map BlockRecord.recent) :
    -- The run over the arrays goes through the blocks one at a time.
    (do
      let (records, _) ← rest.foldlM (init := (records, recent))
        fun (records, recent) block => do
          let record ←
            -- Each block gives the next record after the last one in the array.
            nextRecord verifiers config checkSeal recent (records.back?.getD lowest) block
          -- The record and its recent block join the arrays.
          return (records.push record, recent.push record.recent)
      -- The list of records that it returns is the run of the step over the list of records.
      return records.toList) = rest.foldlM step records.toList := by
  induction rest generalizing records recent with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.foldlM_cons, hstep, bind_assoc, pure_bind] at ih ⊢
    -- The array of recent blocks and the last record are those of the list of records.
    rw [← hrecent, Array.toArray_toList, Array.getLast?_toList]
    refine bind_congr fun record => ?_
    -- Both runs push the new record, and the arrays stay in step.
    have := ih (records.push record) (recent.push record.recent) (by simp [hrecent])
    rwa [Array.toList_push] at this

/-- The records of a view are those of a run over the list of all the records before each block.
-/
theorem recordsOf_eq (verifiers : Evm.ProofVerifiers) (config : ChainConfig) (checkSeal : Bool)
    (lowest : BlockRecord)
    -- The list `rest` holds the blocks after the lowest, each a fork name and an RLP form.
    (rest : List (String × ByteArray)) :
    -- The records of the view are those of a run that starts from the lowest record.
    recordsOf verifiers config checkSeal lowest rest =
      rest.foldlM (init := [lowest]) fun records block => do
        -- The previous record is the last record, or the lowest when there is none.
        let prev := records.getLast?.getD lowest
        -- The block is read from its fork name and its RLP form.
        let ⟨_, block⟩ ← blockOf config block.1 block.2
        let chain : BlockChain :=
        { config, state := prev.postState, recent := records.map BlockRecord.recent, verifiers }
        let state ← toResult s!"block {block.header.number}" (stateTransition chain block checkSeal)
        -- The hash of the header is computed.
        let hash ← toResult none
          (block.header.hash.mapError fun e => UnreadArgument.mk s!"block hash: {reprStr e}")
        -- The record comes from the chain, the block, its hash and the state of the run.
        let record ← toResult s!"block {block.header.number}"
          (BlockRecord.ofRun chain block hash state)
        -- The record joins the end of the list.
        return records ++ [record] := by
  unfold recordsOf
  -- The run starts from the lowest record and its recent block.
  refine foldlM_records verifiers config checkSeal lowest _ ?_ rest #[lowest] #[lowest.recent] rfl
  intro records block
  -- Each step is the next record on all the records before it.
  rw [nextRecord_eq verifiers config checkSeal lowest _ records rfl]
  simp only [bind_assoc]

/-- A view built from a configuration that names a genesis context keeps that context.

It also keeps the fork rules and the Merge fork block that it reads from that configuration. -/
private theorem viewOf_genesis_context {verifiers : Evm.ProofVerifiers} {inputs : ViewInputs}
    {view : ChainView} {context : Base.Hash32 × Nat}
    (contextRead : configGenesis inputs.1.toJson = .ok (some context))
    (built : viewOf verifiers inputs = .ok view) :
    view.genesis = some context ∧
      Base.ChainConfig.Exports.configOfJson inputs.1.toJson = .ok view.config ∧
      configNat inputs.1.toJson "mergeForkBlock" = .ok view.mergeForkBlock := by
  rcases inputs with ⟨raw, stateBytes, blocks, ⟨head, safe, finalized⟩, network, sealCheck⟩
  dsimp only at contextRead ⊢
  unfold viewOf at built
  dsimp only at built
  rw [contextRead, Base.ok_bind] at built
  obtain ⟨mergeBlock, mergeRead, built⟩ := Base.bind_ok_iff.mp built
  obtain ⟨config, configRead, built⟩ := Base.bind_ok_iff.mp built
  obtain ⟨_, _, built⟩ := Base.bind_ok_iff.mp built
  obtain ⟨_, _, built⟩ := Base.bind_ok_iff.mp built
  -- Every refusal of the export is an error, so it contradicts the built view.
  obtain _ | ⟨first, rest⟩ := blocks
  · cases built
  dsimp only at built
  rw [pure_bind] at built
  obtain ⟨⟨fork, lowest⟩, _, built⟩ := Base.bind_ok_iff.mp built
  dsimp only at built
  -- The lowest block passes the checks of its fork, state root and transactions.
  by_cases active : config.activeFork lowest.header.number lowest.header.timestamp.toNat = some fork
  on_goal 2 => rw [ite_eq_right active] at built; cases built
  rw [ite_eq_left active] at built
  obtain ⟨root, _, built⟩ := Base.bind_ok_iff.mp built
  by_cases sameRoot : root = lowest.header.stateRoot
  on_goal 2 => rw [ite_eq_right sameRoot] at built; cases built
  rw [ite_eq_left sameRoot] at built
  by_cases empty : lowest.transactions.isEmpty = true
  on_goal 2 => rw [ite_eq_right empty] at built; cases built
  rw [ite_eq_left empty] at built
  obtain ⟨record, _, built⟩ := Base.bind_ok_iff.mp built
  -- Block zero gives its own context, which must then equal the one the configuration names.
  rcases blockZero : record.genesis with _ | actual <;> rw [blockZero] at built <;>
    dsimp only at built
  on_goal 2 =>
    by_cases same : context = actual
    on_goal 2 => rw [ite_eq_right same] at built; cases built
    rw [ite_eq_left same] at built
    subst same
  all_goals
    obtain ⟨_, genesisRead, built⟩ := Base.bind_ok_iff.mp built
    cases genesisRead
    obtain ⟨records, _, built⟩ := Base.bind_ok_iff.mp built
    -- The records are not empty, and the head is the last one.
    split at built
    · cases built
    split at built
    case isFalse => cases built
    cases built
    exact ⟨rfl, configRead, mergeRead⟩

/-- Views built from one configuration that names a genesis context answer `eth_config` alike.

That holds when their heads have the same block number and timestamp. -/
theorem ethConfig_eq_of_viewOf {oneVerifiers otherVerifiers : Evm.ProofVerifiers}
    {oneInput otherInput : ViewInputs} {one other : ChainView} {context : Base.Hash32 × Nat}
    -- One view is built from its inputs, with its proof verifiers.
    (oneBuilt : viewOf oneVerifiers oneInput = .ok one)
    -- The other view is built from its own inputs, with its own proof verifiers.
    (otherBuilt : viewOf otherVerifiers otherInput = .ok other)
    -- Both inputs carry the same configuration.
    (sameConfig : oneInput.1.toJson = otherInput.1.toJson)
    -- The configuration gives an explicit genesis hash and timestamp.
    (genesisRead : configGenesis oneInput.1.toJson = .ok (some context))
    -- Both views have heads at the same block number.
    (sameNumber : one.head.block.header.number = other.head.block.header.number)
    -- Both views have heads at the same timestamp.
    (sameTime : one.head.block.header.timestamp = other.head.block.header.timestamp) :
    -- Both views return the same `eth_config` answer.
    one.ethConfig = other.ethConfig := by
  obtain ⟨oneGenesis, oneConfig, oneMerge⟩ := viewOf_genesis_context genesisRead oneBuilt
  obtain ⟨otherGenesis, otherConfig, otherMerge⟩ :=
    viewOf_genesis_context (sameConfig ▸ genesisRead) otherBuilt
  rw [sameConfig, otherConfig, Except.ok.injEq] at oneConfig
  rw [sameConfig, otherMerge, Except.ok.injEq] at oneMerge
  unfold ChainView.ethConfig
  rw [ChainView.configReport_congr (oneGenesis.trans otherGenesis.symm) oneConfig.symm
    oneMerge.symm sameNumber sameTime]

end EthLib.Execution.Rpc.Exports
