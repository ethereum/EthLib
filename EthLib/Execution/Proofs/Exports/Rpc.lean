module

public import EthLib.Execution.Exports.Rpc
import all EthLib.Execution.Exports.Rpc
import all EthLib.Base.Exports.Result
import EthLib.Execution.Proofs.Blocks.History
import EthLib.Execution.Proofs.Rpc.Config
import EthLib.Base.Proofs.Except
import all EthLib.Execution.Exports.Transition
import EthLib.Execution.Proofs.Blocks.Block
import EthLib.Execution.Proofs.Rpc.AccessList
import EthLib.Execution.Proofs.Rpc.Block
import EthLib.Execution.Proofs.Transactions.Envelope

/-!
# Proofs: the chain view of the RPC export

A run of each block on all the records before it gives the records of the view.

From Paris the view passes only the last 255 recent blocks, which gives the same records.

When the configuration names the genesis context, views built from it answer `eth_config` alike.

That holds when their heads have the same block number and timestamp.

The view that the export builds is valid, and after pruning each input height has the input RLP.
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
private theorem nextRecord_eq (config : ChainConfig) (checkSeal : Bool) (lowest : BlockRecord)
    -- The array `recent` holds recent blocks, and `records` holds the records so far.
    (recent : Array RecentBlock) (records : List BlockRecord)
    -- The array of recent blocks holds the recent block of each record, in order.
    (hrecent : recent.toList = records.map BlockRecord.recent)
    -- The block is the name of its fork and its RLP form.
    (block : String × ByteArray) :
    -- The next record, after the last record or the lowest, is the run below.
    nextRecord config checkSeal recent (records.getLast?.getD lowest) block = (do
      -- The previous record is the last record, or the lowest when there is none.
      let prev := records.getLast?.getD lowest
      -- The block is read from its fork name and its RLP form.
      let ⟨_, block⟩ ← blockOf config block.1 block.2
      -- The chain has the state of the previous record and the recent blocks of all the records.
      let chain : BlockChain :=
        { config, state := prev.postState, recent := records.map BlockRecord.recent }
      -- The state transition runs the block on that chain.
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
      ⟨config, (records.getLast?.getD lowest).postState, records.map BlockRecord.recent⟩
    have hst := Blocks.stateTransition_drop_recent chain block checkSeal h
    have hrun := fun o p => Blocks.runBody_drop_recent chain block o p
    dsimp only [chain] at hst hrun
    simp only [hst, BlockRecord.ofRun, hrun]
  · -- Before Paris, the chain keeps every recent block.
    simp only [h, ite_false, hrecent]

/-- A run over records and their recent blocks in arrays is a run over the list of records. -/
private theorem foldlM_records (config : ChainConfig) (checkSeal : Bool) (lowest : BlockRecord)
    -- The function `step` is a step of a run over the list of records.
    (step : List BlockRecord → String × ByteArray → Result (List BlockRecord))
    -- Each step appends the next record, on the recent blocks of all the records before it.
    (hstep : ∀ records block, step records block = (do
      let record ← nextRecord config checkSeal (records.map BlockRecord.recent).toArray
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
          -- Each block gives the next record after the last one in the array.
          let record ← nextRecord config checkSeal recent (records.back?.getD lowest) block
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
theorem recordsOf_eq (config : ChainConfig) (checkSeal : Bool) (lowest : BlockRecord)
    -- The list `rest` holds the blocks after the lowest, each a fork name and an RLP form.
    (rest : List (String × ByteArray)) :
    -- The records of the view are those of a run that starts from the lowest record.
    recordsOf config checkSeal lowest rest =
      rest.foldlM (init := [lowest]) fun records block => do
        -- The previous record is the last record, or the lowest when there is none.
        let prev := records.getLast?.getD lowest
        -- The block is read from its fork name and its RLP form.
        let ⟨_, block⟩ ← blockOf config block.1 block.2
        -- The chain has the state of the previous record and the recent blocks of all the records.
        let chain : BlockChain :=
          { config, state := prev.postState, recent := records.map BlockRecord.recent }
        -- The state transition runs the block on that chain.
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
  refine foldlM_records config checkSeal lowest _ ?_ rest #[lowest] #[lowest.recent] rfl
  intro records block
  -- Each step is the next record on all the records before it.
  rw [nextRecord_eq config checkSeal lowest _ records rfl]
  simp only [bind_assoc]

/-- A view built from a configuration that names a genesis context keeps that context.

It also keeps the fork rules and the Merge fork block that it reads from that configuration. -/
private theorem viewOf_genesis_context {inputs : ViewInputs} {view : ChainView}
    {context : Base.Hash32 × Nat}
    (contextRead : configGenesis inputs.1.toJson = .ok (some context))
    (built : viewOf inputs = .ok view) :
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
theorem ethConfig_eq_of_viewOf {oneInput otherInput : ViewInputs}
    {one other : ChainView} {context : Base.Hash32 × Nat}
    -- One view is built from its inputs.
    (oneBuilt : viewOf oneInput = .ok one)
    -- The other view is built from its own inputs.
    (otherBuilt : viewOf otherInput = .ok other)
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

section

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Transactions
open EthLib.Execution.Rpc
open EthLib.Serialization.JsonRpc (quantityJson)
open EthLib.Serialization.Rlp (Codec Item LawfulCodec)
open EthLib.Exports (PyValue)

/-- A transaction read from a block writes back the same RLP item. -/
private theorem bodyItem_of_decode {f : Fork} {x : Item} {tx : Transaction}
    (h : decodeBodyTransaction f x = .ok tx) : bodyItem tx = .ok x := by
  cases x with
  | list xs =>
    simp only [decodeBodyTransaction, mapError_ok_iff, map_ok_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp only [bodyItem, LawfulCodec.toItem_of_ofItem ht]
  | bytes b =>
    simp only [decodeBodyTransaction] at h
    split at h
    · split at h
      · rename_i hlt
        have he := (encodeTransaction_of_decodeTransaction h).1
        obtain ⟨_, hhead, -⟩ := encodeTransaction_head he
        have hn : tx.type ≠ .legacy := fun ht =>
          UInt8.not_le.mpr (UInt8.lt_trans hlt (by decide)) (hhead.mp ht)
        cases tx with
        | legacy => exact absurd rfl hn
        | _ => exact map_ok_iff.mpr ⟨b, he, rfl⟩
      · cases h
    · cases h

/-- A successful export result comes from a computation that succeeds with the same value. -/
private theorem ok_of_toResult {ε α : Type} [EthLib.Exports.ExportError ε]
    {ctx : Option String} {x : Except ε α} {a : α} (h : toResult ctx x = .ok a) : x = .ok a := by
  unfold toResult at h
  exact mapError_ok_iff.mp h

/-- Rebuilding the transaction items of an imported block recovers its input bytes. -/
private theorem encode_of_blockOf {C : ChainConfig} {name : String} {raw : ByteArray}
    {fb : (f : Fork) × Block f Transaction} (h : Blocks.Exports.blockOf C name raw = .ok fb) :
    ∃ b, bodyItems fb.2 = .ok b ∧ b.encode = .ok raw := by
  unfold Blocks.Exports.blockOf at h
  obtain ⟨f, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  obtain ⟨txs, ht, h⟩ := bind_ok_iff.mp h
  cases h
  refine ⟨b, ?_, Block.encode_of_decode (mapError_ok_iff.mp (ok_of_toResult hb))⟩
  have htx : txs.mapM bodyItem = .ok b.transactions := by
    obtain ⟨hlen, each⟩ := mapM_eq_ok_iff.mp ht
    rw [List.length_zipIdx] at hlen
    refine mapM_eq_ok_iff.mpr ⟨hlen.symm, fun i hi => ?_⟩
    have h := each i (by simpa [hlen] using hi)
    rw [List.getElem_zipIdx] at h
    exact bodyItem_of_decode (mapError_ok_iff.mp (ok_of_toResult h))
  simp only [bodyItems, htx, Except.mapError, ok_bind]
  rfl

/-- Body items that encode to `raw` give a block whose RLP form is `raw`. -/
private theorem rawBlock_of_encode {r : BlockRecord} {raw : ByteArray}
    (h : ∃ b, bodyItems r.block = .ok b ∧ b.encode = .ok raw) : r.rawBlock = .ok raw := by
  obtain ⟨b, hb, he⟩ := h
  exact bind_ok_iff.mpr ⟨b, mapError_ok_iff.mpr hb, mapError_ok_iff.mpr he⟩

/-- Records that start at the lowest block, keep their header hashes and encode the inputs so far.

Each record runs on all the records before it. -/
private def RecordPrefix (C : ChainConfig) (checkSeal : Bool)
    (lo : BlockRecord) (rs : List BlockRecord) (xs : List (String × ByteArray)) : Prop :=
  rs.head? = some lo ∧
  (∀ r ∈ rs, r.block.header.hash = .ok r.hash) ∧
  rs.map BlockRecord.rawBlock = xs.map (fun x => .ok x.2) ∧
  ∀ i (h : i + 1 < rs.length), ChainView.Follows
    { config := C, state := rs[i].postState,
      recent := (rs.take (i + 1)).map BlockRecord.recent } checkSeal rs[i + 1]

/-- Appending one more record and its input keeps the prefix invariant. -/
private theorem prefix_append {C : ChainConfig} {checkSeal : Bool}
    {lo : BlockRecord} {rs : List BlockRecord} {xs : List (String × ByteArray)}
    {x : String × ByteArray} {r : BlockRecord}
    -- The earlier inputs and records agree.
    (h : RecordPrefix C checkSeal lo rs xs)
    -- The next record has the hash of its header.
    (hh : r.block.header.hash = .ok r.hash)
    -- Its encoding is the next input.
    (hr : r.rawBlock = .ok x.2)
    -- Its transition uses the last state and all earlier records.
    (hf : ChainView.Follows
      { config := C, state := (rs.getLast?.getD lo).postState,
        recent := rs.map BlockRecord.recent } checkSeal r) :
    -- Appending both entries preserves the invariant.
    RecordPrefix C checkSeal lo (rs ++ [r]) (xs ++ [x]) := by
  obtain ⟨hhead, hashes, raws, follows⟩ := h
  refine ⟨by simp [List.head?_append, hhead], ?_, by simp [raws, hr], ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hashes a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact hh
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  have hprev : i < rs.length := by omega
  rw [List.getElem_append_left hprev]
  by_cases hn : i + 1 < rs.length
  · rw [List.getElem_append_left hn, List.take_append_of_le_length (Nat.le_of_lt hn)]
    exact follows i hn
  · have hlast : i + 1 = rs.length := by omega
    have hget : rs.getLast?.getD lo = rs[i] := by
      rw [List.getLast?_eq_getElem?, show rs.length - 1 = i by omega,
        List.getElem?_eq_getElem hprev]
      rfl
    rw [hget] at hf
    rw [List.getElem_append_right (by omega : rs.length ≤ i + 1)]
    simpa only [hlast, Nat.sub_self, List.getElem_cons_zero, List.take_left] using hf

/-- The records that the fold over later inputs builds satisfy the prefix invariant. -/
private theorem prefix_of_recordsOf {C : ChainConfig} {checkSeal : Bool}
    {lo : BlockRecord} {x : String × ByteArray} {rest : List (String × ByteArray)}
    {rs : List BlockRecord} (h : recordsOf C checkSeal lo rest = .ok rs)
    (hh : lo.block.header.hash = .ok lo.hash) (hr : lo.rawBlock = .ok x.2) :
    RecordPrefix C checkSeal lo rs (x :: rest) := by
  rw [recordsOf_eq] at h
  have base : RecordPrefix C checkSeal lo [lo] [x] := by
    refine ⟨rfl, ?_, by simp [hr], ?_⟩
    · simpa using hh
    · intro i hi
      simp at hi
  change RecordPrefix C checkSeal lo rs ([x] ++ rest)
  generalize [lo] = acc at h base
  generalize [x] = seen at base ⊢
  induction rest generalizing acc seen with
  | nil =>
    rw [List.foldlM_nil] at h
    cases h
    simpa using base
  | cons y ys ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, step, tail⟩ := bind_ok_iff.mp h
    dsimp only at step
    obtain ⟨⟨f, b⟩, hb, step⟩ := bind_ok_iff.mp step
    dsimp only at step
    obtain ⟨s, hs, step⟩ := bind_ok_iff.mp step
    obtain ⟨hash, hhash, step⟩ := bind_ok_iff.mp step
    obtain ⟨r, hr, step⟩ := bind_ok_iff.mp step
    cases step
    have run := ok_of_toResult hr
    have hf := ChainView.follows_of_ofRun (ok_of_toResult hs) run
    have extra : r.block.header.hash = .ok r.hash ∧ r.rawBlock = .ok y.2 := by
      unfold BlockRecord.ofRun at run
      obtain ⟨_, -, run⟩ := bind_ok_iff.mp run
      cases run
      exact ⟨mapError_ok_iff.mp (ok_of_toResult hhash), rawBlock_of_encode (encode_of_blockOf hb)⟩
    have more := prefix_append (x := y) base extra.1 extra.2 hf
    simpa only [List.append_assoc, List.singleton_append] using ih _ tail _ more

/-- A view that the export builds has no history, side or pending block.

Its records meet the prefix invariant. -/
private theorem prefix_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView}
    -- The export builds a view from these inputs.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v) :
    -- The export supplies no earlier history.
    v.history = [] ∧
    -- It adds no side blocks.
    v.side = [] ∧
    -- It has no pending block.
    v.pending = none ∧
    -- The lowest block is at its active fork.
    v.config.activeFork v.lowest.block.header.number v.lowest.block.header.timestamp.toNat =
      some v.lowest.fork ∧
    -- Its header holds the state root of its post-state.
    State.stateRoot Cryptography.Hash.Keccak.keccak256 v.lowest.postState =
      .ok v.lowest.block.header.stateRoot ∧
    -- It has no transactions.
    v.lowest.block.transactions = [] ∧
    -- The records start at that block and encode every input, each running on those before it.
    RecordPrefix v.config checkSeal v.lowest v.canonical xs := by
  rcases heads with ⟨head, safe, finalized⟩
  unfold viewOf at h
  dsimp only at h
  obtain ⟨g, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨m, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨C, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨setup, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨s, -, h⟩ := bind_ok_iff.mp h
  cases xs with
  | nil => cases h
  | cons x rest =>
    dsimp only at h
    rw [pure_bind] at h
    obtain ⟨⟨f, b⟩, hb, h⟩ := bind_ok_iff.mp h
    dsimp only at h
    by_cases active : C.activeFork b.header.number b.header.timestamp.toNat = some f
    case neg =>
      rw [ite_eq_right active] at h
      cases h
    rw [ite_eq_left active] at h
    obtain ⟨root, hroot, h⟩ := bind_ok_iff.mp h
    by_cases eqroot : root = b.header.stateRoot
    case neg =>
      rw [ite_eq_right eqroot] at h
      cases h
    rw [ite_eq_left eqroot] at h
    by_cases empty : b.transactions.isEmpty = true
    case neg =>
      rw [ite_eq_right empty] at h
      cases h
    rw [ite_eq_left empty] at h
    obtain ⟨lo, hlo, h⟩ := bind_ok_iff.mp h
    have out : recordsOf C checkSeal lo rest = .ok v.canonical ∧
        v.config = C ∧ v.history = [] ∧ v.side = [] ∧ v.pending = none := by
      cases hg : lo.genesis <;> rw [hg] at h
      case' some actual =>
        rcases g with _ | given <;> dsimp only at h
        case' some =>
          by_cases he : given = actual
          case neg =>
            rw [ite_eq_right he] at h
            cases h
          rw [ite_eq_left he] at h
      all_goals
        rw [pure_bind] at h
        obtain ⟨rs, hrs, h⟩ := bind_ok_iff.mp h
        by_cases ne : rs = []
        case pos =>
          rw [dite_eq_left ne] at h
          cases h
        rw [dite_eq_right ne] at h
        by_cases headOk : (rs.getLast ne).hash = head
        case neg =>
          rw [ite_eq_right headOk] at h
          cases h
        rw [ite_eq_left headOk] at h
        cases h
        exact ⟨hrs, rfl, rfl, rfl, rfl⟩
    obtain ⟨hrs, hc, hhistory, hside, hpending⟩ := out
    unfold recordOf at hlo
    obtain ⟨hash, hh, hlo⟩ := bind_ok_iff.mp hlo
    cases hlo
    have p := prefix_of_recordsOf (x := x) hrs (mapError_ok_iff.mp (ok_of_toResult hh))
      (rawBlock_of_encode (encode_of_blockOf hb))
    have he : v.lowest =
        { fork := f, block := b, hash, postState := s, receipts := [], logs := [] } :=
      Option.some.inj ((List.head?_eq_some_head v.nonempty).symm.trans p.1)
    refine ⟨hhistory, hside, hpending, ?_⟩
    rw [he, hc]
    subst root
    exact ⟨active, mapError_ok_iff.mp (ok_of_toResult hroot), List.isEmpty_iff.mp empty, p⟩

/-- In a valid view, the block `i` above the lowest resolves to the `i`-th canonical record. -/
private theorem resolve_number_at {w : ChainView} {checkSeal : Bool} (hv : w.Valid checkSeal)
    {i : Nat} (hi : i < w.canonical.length) :
    w.resolve (.number (w.lowest.block.header.number + i)) = .ok (some w.canonical[i]) := by
  have hhi : w.lowest.block.header.number + i ≤ w.head.block.header.number := by
    rw [w.head_eq_getElem, hv.number]
    exact Nat.add_le_add_left (show i ≤ w.canonical.length - 1 by omega) _
  obtain ⟨r, hr⟩ := hv.resolve_number (Nat.le_add_right _ i) hhi
  obtain ⟨hm, hn⟩ := ChainView.resolve_number hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
  have he : k = i := Nat.add_left_cancel ((hv.number k hk).symm.trans hn)
  subst k
  exact hr

/-- The view is valid, its lowest block holds no transaction, and its blocks encode the inputs. -/
private theorem valid_of_viewOf' {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView}
    -- Start from any successful export.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v) :
    -- The records satisfy the transition rules with the same seal check.
    v.Valid checkSeal ∧
      -- The lowest block has no transaction.
      v.lowest.block.transactions = [] ∧
      -- Reading the blocks in order recovers all the inputs.
      v.canonical.map BlockRecord.rawBlock = xs.map (fun x => .ok x.2) := by
  obtain ⟨hist, side, pend, active, root, empty, -, hashes, raws, follows⟩ := prefix_of_viewOf h
  refine ⟨{ hash := ?_, fork := ?_, history := ?_, lowest := root, follows := ?_, pending := ?_ },
    empty, raws⟩
  · simpa [side] using hashes
  · simpa [side] using active
  · simp [hist]
  · intro i hi
    unfold ChainView.chainAt
    simpa only [hist, List.nil_append] using follows i hi
  · simp [pend]

/-- The view that the RPC export builds follows the state transition from its lowest block on. -/
theorem valid_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView}
    -- The RPC export accepts the input blocks and opening state.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v) :
    -- The view is valid for the same seal check.
    v.Valid checkSeal :=
  (valid_of_viewOf' h).1

/-- Pruning access lists keeps the lowest block, or drops only its retained list. -/
private theorem lowest_pruneAccessLists (v : ChainView) (numbers : List Nat) :
    (v.pruneAccessLists numbers).lowest = v.lowest ∨
      (v.pruneAccessLists numbers).lowest = { v.lowest with accessList := none } := by
  rw [show (v.pruneAccessLists numbers).lowest = _ from List.head_map _]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- After access-list pruning, the block at each input index has the input RLP bytes. -/
private theorem rawBlock_getElem_pruneAccessLists {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView} (numbers : List Nat)
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v)
    {i : Nat} {name : String} {raw : ByteArray} (hi : xs[i]? = some (name, raw)) :
    ∃ hlt : i < (v.pruneAccessLists numbers).canonical.length,
      (v.pruneAccessLists numbers).canonical[i].rawBlock = .ok raw := by
  obtain ⟨-, -, he⟩ := valid_of_viewOf' h
  -- Pruning keeps every block, so it keeps every RLP form.
  have he : (v.pruneAccessLists numbers).canonical.map BlockRecord.rawBlock =
      xs.map (fun x => .ok x.2) := by
    rw [← he]
    change (v.canonical.map _).map _ = _
    rw [List.map_map]
    congr 1
    funext r
    simp only [Function.comp_apply]
    split <;> rfl
  have hlt : i < (v.pruneAccessLists numbers).canonical.length := by
    rw [← List.length_map (f := BlockRecord.rawBlock), he, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨hlt, ?_⟩
  have hi' := congrArg (fun l => l[i]?) he
  rw [List.getElem?_map, List.getElem?_map, hi, List.getElem?_eq_getElem hlt] at hi'
  exact Option.some.inj hi'

/-- After access-list pruning, looking up a block by height recovers its input RLP bytes. -/
theorem rawBlock_pruneAccessLists_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView}
    -- Prune the access lists at any block numbers.
    (numbers : List Nat)
    -- The RPC export accepts the input blocks and opening state.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v)
    -- Take any input block at index `i`.
    {i : Nat} {name : String} {raw : ByteArray} (hi : xs[i]? = some (name, raw)) :
    -- At the number of the lowest block plus `i`, the raw block getter returns the input bytes.
    (v.pruneAccessLists numbers).rawBlock (.number (v.lowest.block.header.number + i)) =
      .ok raw := by
  obtain ⟨hlt, hr⟩ := rawBlock_getElem_pruneAccessLists numbers h hi
  have hp := resolve_number_at ((valid_of_viewOf h).pruneAccessLists numbers) hlt
  rcases lowest_pruneAccessLists v numbers with e | e <;> rw [e] at hp <;>
    exact ChainView.ofBlockOrPruned_eq_ok.mpr ⟨_, hp, hr⟩

/-- After access-list pruning, the block getter by height succeeds on each input block.

The `size` of its object is the length of the input RLP bytes. -/
theorem blockByNumber_size_pruneAccessLists_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView}
    -- Prune the access lists at any block numbers.
    (numbers : List Nat)
    -- The RPC export accepts the input blocks and opening state.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v)
    -- Take any input block at index `i`.
    {i : Nat} {name : String} {raw : ByteArray} (hi : xs[i]? = some (name, raw))
    -- Request either full transaction objects or transaction hashes.
    (full : Bool) :
    -- The block getter returns a JSON object.
    ∃ j : Lean.Json,
      (v.pruneAccessLists numbers).blockByNumber (.number (v.lowest.block.header.number + i))
        full = .ok j ∧
      -- Its `size` is the length of the input bytes.
      j.getObjVal? "size" = .ok (quantityJson raw.size) := by
  obtain ⟨hlt, hr⟩ := rawBlock_getElem_pruneAccessLists numbers h hi
  obtain ⟨hv, empty, -⟩ := valid_of_viewOf' h
  have hw := hv.pruneAccessLists numbers
  -- The lowest block has no transaction, and each later block passed the transition.
  obtain ⟨j, hj⟩ : ∃ j, (v.pruneAccessLists numbers).canonical[i].blockJson full = .ok j := by
    refine blockJson_of_rawBlock full hr ?_
    cases i with
    | zero =>
      rw [← List.head_eq_getElem]
      intro tx htx
      change tx ∈ (v.pruneAccessLists numbers).lowest.block.transactions at htx
      rcases lowest_pruneAccessLists v numbers with e | e <;> rw [e, empty] at htx <;> cases htx
    | succ i => exact hw.exists_recoverSender hlt
  obtain ⟨_, hraw, size⟩ := size_blockJson hj
  cases hr.symm.trans hraw
  refine ⟨j, ?_, size⟩
  have hp := resolve_number_at hw hlt
  unfold ChainView.blockByNumber
  rcases lowest_pruneAccessLists v numbers with e | e <;> rw [e] at hp <;> rw [hp, ok_bind] <;>
    exact hj

end

end EthLib.Execution.Rpc.Exports
