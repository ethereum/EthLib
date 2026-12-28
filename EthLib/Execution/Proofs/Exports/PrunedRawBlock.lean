-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Exports.Rpc
public import EthLib.Execution.Proofs.Rpc.AccessList
public import EthLib.Execution.Proofs.Rpc.Block
import all EthLib.Execution.Exports.Rpc
import all EthLib.Execution.Exports.Transition
import all EthLib.Base.Exports.Result
import EthLib.Execution.Proofs.Blocks.Block
import EthLib.Execution.Proofs.Transactions.Envelope

/-!
# Proofs: RPC block getters recover input RLP after access-list pruning

A chain view built by `viewOf` remains valid after pruning access lists at any list of heights.

Block lookups by height recover the original input RLP bytes and the JSON `size` field.
-/

@[expose] public section

namespace EthLib.Execution.Rpc.Exports

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Transactions
open EthLib.Execution.Rpc
open EthLib.Serialization.JsonRpc (quantityJson)
open EthLib.Serialization.Rlp (Codec Item LawfulCodec)
open EthLib.Exports (toResult PyValue)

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

/-- Unwrap `toResult` on a successful computation. -/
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

/-- A block whose body items encode to `raw` has `rawBlock = .ok raw`. -/
private theorem rawBlock_of_encode {r : BlockRecord} {raw : ByteArray}
    (h : ∃ b, bodyItems r.block = .ok b ∧ b.encode = .ok raw) : r.rawBlock = .ok raw := by
  obtain ⟨b, hb, he⟩ := h
  exact bind_ok_iff.mpr ⟨b, mapError_ok_iff.mpr hb, mapError_ok_iff.mpr he⟩

/-- The records encode the inputs so far, and each successor runs on its full prefix. -/
private def RecordPrefix (C : ChainConfig) (checkSeal : Bool)
    (lo : BlockRecord) (rs : List BlockRecord) (xs : List (String × ByteArray)) : Prop :=
  rs.head? = some lo ∧
  (∀ r ∈ rs, r.block.header.hash = .ok r.hash) ∧
  rs.map BlockRecord.rawBlock = xs.map (fun x => .ok x.2) ∧
  ∀ i (h : i + 1 < rs.length), ChainView.Follows
    { config := C, state := rs[i].postState,
      recent := (rs.take (i + 1)).map BlockRecord.recent } checkSeal rs[i + 1]

/-- Appending one record and its input preserves `RecordPrefix`. -/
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

/-- Records built by `recordsOf` satisfy `RecordPrefix` for the input list. -/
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

/-- Extract the view shape and `RecordPrefix` invariant from a successful `viewOf` call. -/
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
    -- Its header commits to the input state.
    State.stateRoot Cryptography.Hash.Keccak.keccak256 v.lowest.postState =
      .ok v.lowest.block.header.stateRoot ∧
    -- It has no transactions.
    v.lowest.block.transactions = [] ∧
    -- The fold accounts for every input, starting with that block.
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

/-- Pruning access lists preserves validity, lowest empty transactions, and input RLP bytes. -/
private theorem valid_pruned_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView} (D : List Nat)
    -- Start from any successful export.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v) :
    -- Remove the requested access lists.
    let w := v.pruneAccessLists D
    -- The records satisfy the transition rules with the same seal check.
    w.Valid checkSeal ∧
      -- The lowest block retains its empty transaction list.
      w.lowest.block.transactions = [] ∧
      -- Reading the blocks in order recovers all the inputs.
      w.canonical.map BlockRecord.rawBlock = xs.map (fun x => .ok x.2) := by
  obtain ⟨hist, side, pend, active, root, empty, -, hashes, raws, follows⟩ := prefix_of_viewOf h
  intro w
  let trim := fun r : BlockRecord =>
    if r.block.header.number ∈ D then { r with accessList := none } else r
  have recent : BlockRecord.recent ∘ trim = BlockRecord.recent := by
    funext r
    simp only [Function.comp_apply, trim]
    split <;> rfl
  have same : BlockRecord.rawBlock ∘ trim = BlockRecord.rawBlock := by
    funext r
    simp only [Function.comp_apply, trim]
    split <;> rfl
  have post (r : BlockRecord) : (trim r).postState = r.postState := by
    unfold trim
    split <;> rfl
  have either (r : BlockRecord) : trim r = r ∨ trim r = { r with accessList := none } := by
    unfold trim
    split <;> simp
  have low : w.lowest = trim v.lowest := List.head_map _
  have off : w.side = [] := congrArg (List.map trim) side
  have noHist : w.history = [] := hist
  have noPend : w.pending = none := congrArg (Option.map trim) pend
  have wcfg : w.config = v.config := rfl
  refine ⟨{ hash := ?_, fork := ?_, history := ?_, lowest := ?_, follows := ?_, pending := ?_ },
    ?_, ?_⟩
  · intro a ha
    rw [off, List.append_nil] at ha
    change a ∈ v.canonical.map trim at ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rcases either r with e | e <;> rw [e] <;> exact hashes r hr
  · intro a ha
    rw [off, List.mem_singleton] at ha
    rw [ha, low, wcfg]
    rcases either v.lowest with e | e <;> rw [e] <;> exact active
  · simp [noHist]
  · rw [low]
    rcases either v.lowest with e | e <;> rw [e] <;> exact root
  · intro i hi
    have hi' : i + 1 < v.canonical.length := by
      change i + 1 < (v.canonical.map trim).length at hi
      simpa only [List.length_map] using hi
    have hf := follows i hi'
    have keep {chain : BlockChain} {r : BlockRecord}
        (hf : ChainView.Follows chain checkSeal r) :
        ChainView.Follows chain checkSeal (trim r) := by
      unfold trim
      split
      · obtain ⟨hs, b, hb, hr, hl, -⟩ := hf
        exact ⟨hs, b, hb, hr, hl, fun bal hbal => by cases hbal⟩
      · exact hf
    unfold ChainView.chainAt
    rw [noHist, List.nil_append]
    have wc : w.canonical = v.canonical.map trim := rfl
    simp only [wc, List.getElem_map, post, ← List.map_take, List.map_map, recent]
    exact keep hf
  · simp [noPend]
  · rw [low]
    rcases either v.lowest with e | e <;> rw [e] <;> exact empty
  · change (v.canonical.map trim).map BlockRecord.rawBlock = _
    rw [List.map_map, same, raws]

/-- With no transactions, block encoding suffices for either form of the block object. -/
private theorem blockJson_of_empty {r : BlockRecord} {raw : ByteArray} (full : Bool)
    (empty : r.block.transactions = []) (h : r.rawBlock = .ok raw) :
    ∃ j, r.blockJson full = .ok j := by
  have hsize : r.size = .ok raw.size := map_ok_iff.mpr ⟨raw, h, rfl⟩
  unfold BlockRecord.rawBlock at h
  obtain ⟨items, hi, he⟩ := bind_ok_iff.mp h
  have hb := mapError_ok_iff.mp hi
  unfold bodyItems at hb
  obtain ⟨txs, -, hb⟩ := bind_ok_iff.mp hb
  cases hb
  have he := mapError_ok_iff.mp he
  unfold Block.encode Block.toItem at he
  obtain ⟨eo, ho, -⟩ := (Serialization.Rlp.encode_list_size_gt _ raw he).2
    (ommersItem r.block.ommers) (by simp)
  obtain ⟨uncles, hu⟩ := mapM_exists_ok (xs := r.block.ommers)
    (f := fun o => o.2.hash.mapError fun _ => BlockRecord.encodingError "ommer hash")
    fun o hm => by
      unfold ommersItem at ho
      obtain ⟨e, he, -⟩ := (Serialization.Rlp.encode_list_size_gt _ eo ho).2
        (Codec.toItem o.2) (List.mem_map.mpr ⟨o, hm, rfl⟩)
      refine ⟨Cryptography.Hash.Keccak.keccak256 e, mapError_ok_iff.mpr ?_⟩
      unfold Header.hash Codec.encode
      rw [he, ok_bind]
      rfl
  cases full <;> exact ⟨_, by
    simp [BlockRecord.blockJson, hsize, hu, BlockRecord.transactionHashes,
      BlockRecord.transactionInfos, empty, bind, Except.bind, Functor.map, Except.map,
      pure, Except.pure]
    rfl⟩

/-- Consecutive heights in a valid view resolve to the record at that offset. -/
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

/-- Pruning access lists at any list of heights preserves validity of a view built by `viewOf`. -/
theorem valid_pruneAccessLists_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView} (D : List Nat)
    -- The RPC export accepts the input blocks and opening state.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v) :
    -- The pruned view remains valid for the same seal check.
    (v.pruneAccessLists D).Valid checkSeal :=
  (valid_pruned_of_viewOf D h).1

/-- After access-list pruning, looking up a block by height recovers its input RLP bytes. -/
theorem rawBlock_pruneAccessLists_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView} (D : List Nat)
    -- The RPC export accepts the input blocks and opening state.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v)
    -- Take any input block at index `i`.
    {i : Nat} {name : String} {raw : ByteArray} (hi : xs[i]? = some (name, raw)) :
    -- The raw block getter at height `lowest + i` returns the original input bytes.
    let w := v.pruneAccessLists D
    w.rawBlock (.number (w.lowest.block.header.number + i)) = .ok raw := by
  intro w
  obtain ⟨hv, -, he⟩ := valid_pruned_of_viewOf D h
  have len : w.canonical.length = xs.length := by
    simpa only [List.length_map] using congrArg List.length he
  have hlt : i < w.canonical.length := len.symm ▸ (List.getElem?_eq_some_iff.mp hi).choose
  have hr : w.canonical[i].rawBlock = .ok raw := by
    have hi' := congrArg (fun l => l[i]?) he
    rw [List.getElem?_map, List.getElem?_map, hi, List.getElem?_eq_getElem hlt] at hi'
    exact Option.some.inj hi'
  exact ChainView.ofBlock_eq_ok.mpr ⟨_, resolve_number_at hv hlt, hr⟩

/-- After access-list pruning, `blockByNumber` succeeds and reports the input RLP byte count. -/
theorem blockByNumber_size_pruneAccessLists_of_viewOf {cfg : PyValue} {state : ByteArray}
    {xs : List (String × ByteArray)} {heads : Hash32 × Hash32 × Hash32}
    {id : Nat} {checkSeal : Bool} {v : ChainView} (D : List Nat)
    -- The RPC export accepts the input blocks and opening state.
    (h : viewOf (cfg, state, xs, heads, id, checkSeal) = .ok v)
    -- Take any input block at index `i`.
    {i : Nat} {name : String} {raw : ByteArray} (hi : xs[i]? = some (name, raw))
    -- Request either full transaction objects or transaction hashes.
    (full : Bool) :
    -- The block getter returns a JSON object whose `size` field counts the original bytes.
    let w := v.pruneAccessLists D
    ∃ j : Lean.Json,
      w.blockByNumber (.number (w.lowest.block.header.number + i)) full = .ok j ∧
      j.getObjVal? "size" = .ok (quantityJson raw.size) := by
  intro w
  obtain ⟨hv, empty, he⟩ := valid_pruned_of_viewOf D h
  have len : w.canonical.length = xs.length := by
    simpa only [List.length_map] using congrArg List.length he
  have hlt : i < w.canonical.length := len.symm ▸ (List.getElem?_eq_some_iff.mp hi).choose
  have hr : w.canonical[i].rawBlock = .ok raw := by
    have hi' := congrArg (fun l => l[i]?) he
    rw [List.getElem?_map, List.getElem?_map, hi, List.getElem?_eq_getElem hlt] at hi'
    exact Option.some.inj hi'
  have hp := resolve_number_at hv hlt
  have hj : ∃ j, w.canonical[i].blockJson full = .ok j := by
    cases i with
    | zero =>
      have h0 : w.lowest = w.canonical[0] := List.head_eq_getElem _
      exact blockJson_of_empty full (h0 ▸ empty) hr
    | succ i => exact (hv.exists_blockJson_eq_ok_iff hlt full).mpr ⟨raw, hr⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨_, hraw, size⟩ := size_blockJson hj
  cases hr.symm.trans hraw
  refine ⟨j, ?_, size⟩
  unfold ChainView.blockByNumber
  rw [hp, ok_bind]
  exact hj

end EthLib.Execution.Rpc.Exports
