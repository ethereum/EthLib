module

public import EthLib.Engine.Exports.PayloadBodies
import all EthLib.Engine.Exports.PayloadBodies
import all EthLib.Base.Exports.Result
import all EthLib.Base.Exports
import all EthLib.Base.Exports.PyValueJson
import all EthLib.Engine.Json
import all EthLib.Engine.PayloadBodies
import all EthLib.Engine.Capabilities
import all Lean.Data.Json.Basic
import all Init.Data.Repr
import all Lean.Data.Json.FromToJson.Basic
public import EthLib.Engine.Proofs.PayloadBodies
import EthLib.Base.Proofs.Exports.PyValue
import EthLib.Base.Proofs.List

/-!
# Proofs: minimum by-hash calls to replay overlapping Engine payload ranges

A set of by-hash calls replays overlapping payload ranges exactly when it covers all occupied IDs.

Source: Engine API (`getPayloadBodiesByHash` and `getPayloadBodiesByRange`, V1 and V2).
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Base
open EthLib.Engine EthLib.Engine.Exports
open EthLib.Exports
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Blocks (Withdrawal)
open EthLib.Execution.Rpc (withdrawalJson)

namespace PayloadBatches

/-! ## The Python values of result fields -/

-- Python dictionaries expose fields in key order, independent of the JSON writer order.
private theorem py_withdrawal (w : Withdrawal) :
    PyValue.ofJson (withdrawalJson w) = .dict #[
      ("address", .ofJson (dataJson w.address.toList)),
      ("amount", .ofJson (quantityJson w.amount.toNat)),
      ("index", .ofJson (quantityJson w.index.toNat)),
      ("validatorIndex", .ofJson (quantityJson w.validatorIndex.toNat))] := by
  rfl

private theorem py_body1 (b : ExecutionPayloadBodyV1) :
    PyValue.ofJson (bodyV1Json b) = .dict #[
      ("transactions", .ofJson (listJson (dataJson ·.data.toList) b.transactions)),
      ("withdrawals", .ofJson (optionJson (listJson withdrawalJson) b.withdrawals))] := by
  rfl

private theorem py_body2 (b : ExecutionPayloadBodyV2) :
    PyValue.ofJson (bodyV2Json b) = .dict #[
      ("blockAccessList", .ofJson (optionJson (dataJson ·.data.toList) b.blockAccessList)),
      ("transactions", .ofJson (listJson (dataJson ·.data.toList) b.transactions)),
      ("withdrawals", .ofJson (optionJson (listJson withdrawalJson) b.withdrawals))] := by
  rfl

private theorem py_items (items : List Json) (out : Array PyValue) :
    (PyValue.ofJsonList items out).toList = out.toList ++ items.map PyValue.ofJson := by
  induction items generalizing out with
  | nil => simp [PyValue.ofJsonList]
  | cons j js ih => simp [PyValue.ofJsonList, ih]

private theorem py_list {α : Type} (f : α → Json) (xs : List α) :
    PyValue.ofJson (listJson f xs) = .list (xs.map (PyValue.ofJson ∘ f)).toArray := by
  unfold listJson
  rw [List.map_toArray, PyValue.ofJson, PyValue.list.injEq, ← Array.toList_inj]
  change (PyValue.ofJsonList (xs.map f) #[]).toList = _
  simp [py_items]

private theorem py_address {x y : Address}
    (h : PyValue.ofJson (dataJson x.toList) = PyValue.ofJson (dataJson y.toList)) :
    x = y := by
  have hh := congrArg (fun p => address "" p.toJson) h
  change address "" (dataJson x.toList) = address "" (dataJson y.toList) at hh
  rwa [address_dataJson, address_dataJson, Except.ok.injEq] at hh

private theorem py_uint {x y : UInt64}
    (h : PyValue.ofJson (quantityJson x.toNat) = PyValue.ofJson (quantityJson y.toNat)) :
    x = y := by
  have hh := congrArg PyValue.toJson h
  change quantityJson x.toNat = quantityJson y.toNat at hh
  rwa [quantityJson_inj, UInt64.toNat_inj] at hh

private theorem py_bytes {x y : ByteArray}
    (h : PyValue.ofJson (dataJson x.data.toList) = PyValue.ofJson (dataJson y.data.toList)) :
    x = y := by
  have hh := congrArg (fun p => bytes "" p.toJson) h
  change bytes "" (dataJson x.data.toList) = bytes "" (dataJson y.data.toList) at hh
  rwa [bytes_dataJson, bytes_dataJson, Except.ok.injEq] at hh

private theorem withdrawal_inj (x y : Withdrawal)
    (h : PyValue.ofJson (withdrawalJson x) = PyValue.ofJson (withdrawalJson y)) :
    x = y := by
  simp only [py_withdrawal, PyValue.dict.injEq, ← Array.toList_inj,
    List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  cases x
  cases y
  exact Withdrawal.mk.injEq .. ▸ ⟨py_uint h.2.2.1, py_uint h.2.2.2,
    py_address h.1, py_uint h.2.1⟩

private theorem list_inj {α : Type} {f : α → Json}
    (inj : ∀ x y, PyValue.ofJson (f x) = PyValue.ofJson (f y) → x = y)
    {xs ys : List α}
    (h : PyValue.ofJson (listJson f xs) = PyValue.ofJson (listJson f ys)) : xs = ys := by
  rw [py_list, py_list, PyValue.list.injEq] at h
  exact (List.map_inj_right inj).mp (List.toArray_inj h)

private theorem withdrawals_inj {xs ys : Option (List Withdrawal)}
    (h : PyValue.ofJson (optionJson (listJson withdrawalJson) xs) =
      PyValue.ofJson (optionJson (listJson withdrawalJson) ys)) : xs = ys := by
  cases xs <;> cases ys
  · rfl
  · rw [optionJson, optionJson, py_list, PyValue.ofJson] at h
    contradiction
  · rw [optionJson, optionJson, py_list, PyValue.ofJson] at h
    contradiction
  · exact congrArg some (list_inj withdrawal_inj h)

private theorem access_inj {x y : Option ByteArray}
    (h : PyValue.ofJson (optionJson (dataJson ·.data.toList) x) =
      PyValue.ofJson (optionJson (dataJson ·.data.toList) y)) : x = y := by
  cases x <;> cases y
  · rfl
  · simp [optionJson, dataJson, PyValue.ofJson] at h
  · simp [optionJson, dataJson, PyValue.ofJson] at h
  · exact congrArg some (py_bytes h)

private theorem body1_inj {x y : ExecutionPayloadBodyV1}
    (h : PyValue.ofJson (bodyV1Json x) = PyValue.ofJson (bodyV1Json y)) : x = y := by
  simp only [py_body1, PyValue.dict.injEq, ← Array.toList_inj, List.cons.injEq,
    Prod.mk.injEq, true_and, and_true] at h
  cases x
  cases y
  rw [ExecutionPayloadBodyV1.mk.injEq]
  exact ⟨list_inj (fun _ _ => py_bytes) h.1, withdrawals_inj h.2⟩

private theorem body2_inj {x y : ExecutionPayloadBodyV2}
    (h : PyValue.ofJson (bodyV2Json x) = PyValue.ofJson (bodyV2Json y)) : x = y := by
  simp only [py_body2, PyValue.dict.injEq, ← Array.toList_inj, List.cons.injEq,
    Prod.mk.injEq, true_and, and_true] at h
  rcases x with ⟨⟨_, _⟩, _⟩
  rcases y with ⟨⟨_, _⟩, _⟩
  rw [ExecutionPayloadBodyV2.mk.injEq, ExecutionPayloadBodyV1.mk.injEq]
  exact ⟨⟨list_inj (fun _ _ => py_bytes) h.2.1, withdrawals_inj h.2.2⟩, access_inj h.1⟩

private def wire (v : Nat) (b : ExecutionPayloadBodyV2) : PyValue :=
  if v = 1 then .ofJson (bodyV1Json b.toExecutionPayloadBodyV1)
  else .ofJson (bodyV2Json b)

private theorem wire_plain (v : Nat) (b : ExecutionPayloadBodyV2) :
    (wire v b).isPlain = true := by
  unfold wire
  split
  · rw [py_body1]
    rfl
  · rw [py_body2]
    rfl

private theorem wire_ne_none (v : Nat) (b : ExecutionPayloadBodyV2) :
    wire v b ≠ .none := by
  intro h
  have hp := wire_plain v b
  rw [h] at hp
  contradiction

-- Each equality is on the full Python object, including nested lists and absent fields.
private theorem wire_eq {v : Nat} (hv : v = 1 ∨ v = 2)
    (x y : ExecutionPayloadBodyV2) :
    wire v x = wire v y ↔
      x.transactions = y.transactions ∧ x.withdrawals = y.withdrawals ∧
      (v = 2 → x.blockAccessList = y.blockAccessList) := by
  rcases x with ⟨⟨xt, xw⟩, xa⟩
  rcases y with ⟨⟨yt, yw⟩, ya⟩
  rcases hv with rfl | rfl
  · simp [wire]
    constructor
    · intro h
      exact ExecutionPayloadBodyV1.mk.inj (body1_inj h)
    · rintro ⟨rfl, rfl⟩
      rfl
  · simp [wire]
    constructor
    · intro h
      obtain ⟨h1, ha⟩ := ExecutionPayloadBodyV2.mk.inj (body2_inj h)
      obtain ⟨ht, hw⟩ := ExecutionPayloadBodyV1.mk.inj h1
      exact ⟨ht, hw, ha⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl

/-! ## Which input fields survive decoding a store entry -/

private def unpack (w : WithdrawalEntry) : Withdrawal :=
  { index := w.1, validatorIndex := w.2.1, address := w.2.2.1, amount := w.2.2.2 }

private def visible (e : BodyEntry) : ExecutionPayloadBodyV2 :=
  { transactions := e.2.2.2.1
    withdrawals := e.2.2.2.2.1.map (List.map unpack)
    blockAccessList := e.2.2.2.2.2 }

private theorem unpack_inj (x y : WithdrawalEntry) (h : unpack x = unpack y) :
    x = y := by
  rcases x with ⟨_, _, _, _⟩
  rcases y with ⟨_, _, _, _⟩
  simpa only [unpack, Withdrawal.mk.injEq, Prod.mk.injEq] using h

private theorem visible_eq {v : Nat} (hv : v = 1 ∨ v = 2) (f e : BodyEntry) :
    wire v (visible f) = wire v (visible e) ↔
      f.2.2.2.1 = e.2.2.2.1 ∧ f.2.2.2.2.1 = e.2.2.2.2.1 ∧
      (v = 2 → f.2.2.2.2.2 = e.2.2.2.2.2) := by
  rw [wire_eq hv]
  simp only [visible, Option.map_inj_right (fun _ _ => (List.map_inj_right unpack_inj).mp)]

private theorem read_field {α : Type} {f fork : Fork} {what : String}
    {x : Option α} {value : Since f fork α} (h : storeField what x = .ok value) :
    sinceValue value = x := by
  cases x <;> by_cases hf : f ≤ fork <;>
    simp [storeField, EthLib.Engine.Json.sinceOfOption, hf, toResult, Except.mapError,
      EthLib.Engine.Json.invalid, pure, Except.pure] at h
  all_goals (rw [← Except.ok.inj h]; simp [sinceValue, hf])

private abbrev Row := Bytes32 × Option Nat × StoredBody

private theorem decode_row {e : BodyEntry} {r : Row} (h : storedOf e = .ok r) :
    r.1 = e.1 ∧ r.2.1 = e.2.1 ∧ r.2.2.toV2 = visible e := by
  rcases e with ⟨hash, number, name, tx, ws, bal⟩
  simp only [storedOf, bind_ok_iff, pure, Except.pure] at h
  obtain ⟨_, _, _, hw, _, ha, h⟩ := h
  rw [← Except.ok.inj h]
  refine ⟨rfl, rfl, ?_⟩
  simp only [StoredBody.toV2, StoredBody.toV1, read_field hw, read_field ha, visible]
  split <;> cases bal <;> rfl

private theorem decode_rows {es : List BodyEntry}
    (he : ∀ e ∈ es, ∃ row, storedOf e = .ok row) :
    ∃ rows : List Row, es.mapM storedOf = .ok rows ∧
      rows.map (fun r => (r.1, r.2.1, r.2.2.toV2)) =
      es.map (fun e => (e.1, e.2.1, visible e)) := by
  induction es with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨r, hr⟩ := he e List.mem_cons_self
    obtain ⟨rows, hrows, hmap⟩ := ih (fun x hx => he x (List.mem_cons_of_mem e hx))
    obtain ⟨hh, hn, hb⟩ := decode_row hr
    refine ⟨r :: rows, ?_, ?_⟩
    · rw [List.mapM_cons, hr, hrows]
      rfl
    · rw [List.map_cons, List.map_cons, hh, hn, hb, hmap]

/-! ## Relating the two store indices to their input entries -/

private def atNumber (es : List BodyEntry) (n : Nat) : Option BodyEntry :=
  es.find? (·.2.1 == some n)

private def atHash (es : List BodyEntry) (h : Bytes32) : Option BodyEntry :=
  es.find? (·.1 == h)

private theorem missing (es : List BodyEntry) (n : Nat) :
    atNumber es n = none ↔ n ∉ es.filterMap (·.2.1) := by
  simp only [atNumber, List.find?_eq_none, beq_iff_eq, List.mem_filterMap, not_exists, not_and]

private theorem find_unique {α β : Type} [BEq β] [LawfulBEq β]
    {es : List α} (key : α → Option β) (hn : (es.filterMap key).Nodup)
    {e : α} (he : e ∈ es) {k : β} (hk : key e = some k) :
    es.find? (fun x => key x == some k) = some e := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | hel
    · simp [hk]
    · have hmem : k ∈ es.filterMap key := List.mem_filterMap.mpr ⟨e, hel, hk⟩
      cases ha : key a with
      | none =>
        simp only [List.filterMap_cons, ha] at hn
        simp [ha, ih hn hel]
      | some x =>
        simp only [List.filterMap_cons, ha, List.nodup_cons] at hn
        have hx : x ≠ k := fun h => hn.1 (h ▸ hmem)
        simp [ha, hx, ih hn.2 hel]

private theorem number_iff {es : List BodyEntry} (hn : (es.filterMap (·.2.1)).Nodup)
    {n : Nat} {e : BodyEntry} :
    atNumber es n = some e ↔ e ∈ es ∧ e.2.1 = some n := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · rintro ⟨hm, he⟩
    exact find_unique (·.2.1) hn hm he

private theorem hash_iff {es : List BodyEntry} (hh : (es.map Prod.fst).Nodup)
    {h : Bytes32} {e : BodyEntry} :
    atHash es h = some e ↔ e ∈ es ∧ e.1 = h := by
  constructor
  · intro he
    exact ⟨List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
  · rintro ⟨hm, he⟩
    have hn : (es.filterMap (some ∘ Prod.fst)).Nodup := by
      rw [List.filterMap_eq_map]
      exact hh
    have hf := find_unique (some ∘ Prod.fst) hn hm (congrArg some he)
    simpa [atHash] using hf

private def canonical (rows : List Row) (n : Nat) : Option StoredBody :=
  (rows.find? (·.2.1 == some n)).map (·.2.2)

private def indexed (rows : List Row) (h : Bytes32) : Option StoredBody :=
  (rows.find? (·.1 == h)).map (·.2.2)

private theorem indices {es : List BodyEntry} {rows : List Row}
    (hm : rows.map (fun r => (r.1, r.2.1, r.2.2.toV2)) =
      es.map (fun e => (e.1, e.2.1, visible e))) :
    rows.map Prod.fst = es.map Prod.fst ∧
    rows.filterMap (·.2.1) = es.filterMap (·.2.1) ∧
    (∀ n, (canonical rows n).map StoredBody.toV2 = (atNumber es n).map visible) ∧
    (∀ h, (indexed rows h).map StoredBody.toV2 = (atHash es h).map visible) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (List.map Prod.fst) hm
    rw [List.map_map, List.map_map] at h
    exact h
  · have h := congrArg (List.filterMap (·.2.1)) hm
    rw [List.filterMap_map, List.filterMap_map] at h
    exact h
  · intro n
    have h := congrArg (fun ys => (ys.find? (·.2.1 == some n)).map (·.2.2)) hm
    simp only [List.find?_map, Option.map_map] at h
    rw [canonical, Option.map_map]
    exact h
  · intro h
    have eq := congrArg (fun ys => (ys.find? (·.1 == h)).map (·.2.2)) hm
    simp only [List.find?_map, Option.map_map] at eq
    rw [indexed, Option.map_map]
    exact eq

/-! ## Canonical Python requests reach the four supported methods -/

private theorem params_field (m : String) (p : PyValue) :
    (PyValue.dict #[("method", .str m), ("params", p)]).toJson.getObjValD "params" =
      p.toJson := by
  rfl

private theorem method_field (m : String) (p : PyValue) :
    ((PyValue.dict #[("method", .str m), ("params", p)]).toJson.getObjValAs? String
      "method").toOption = some m := by
  rfl

private theorem json_items (items : List PyValue) (out : Array Json) :
    (PyValue.toJsonList items out).toList = out.toList ++ items.map PyValue.toJson := by
  induction items generalizing out with
  | nil => simp [PyValue.toJsonList]
  | cons j js ih => simp [PyValue.toJsonList, ih]

private theorem json_list (xs : List PyValue) :
    (PyValue.list xs.toArray).toJson = .arr (xs.map PyValue.toJson).toArray := by
  change Json.arr (PyValue.toJsonList xs #[]) = _
  rw [Json.arr.injEq, ← Array.toList_inj]
  simp [json_items]

private theorem hash_params (hs : List Bytes32) :
    (PyValue.ofJson (bodiesByHashParamsJson hs)).toJson = bodiesByHashParamsJson hs := by
  let f := fun h : Bytes32 => dataJson h.toList
  change Json.arr #[(PyValue.ofJson (listJson f hs)).toJson] = .arr #[listJson f hs]
  rw [py_list, json_list, List.map_map, listJson, List.map_toArray]
  rfl

private theorem range_params (start count : UInt64) :
    (PyValue.ofJson (bodiesByRangeParamsJson start count)).toJson =
      bodiesByRangeParamsJson start count := by
  rfl

private theorem by_hash_method {v : Nat} (hv : v = 1 ∨ v = 2) :
    bodiesMethod (versionedMethod "getPayloadBodiesByHash" v) = some (v, false) := by
  rcases hv with rfl | rfl <;> rfl

private theorem by_range_method {v : Nat} (hv : v = 1 ∨ v = 2) :
    bodiesMethod (versionedMethod "getPayloadBodiesByRange" v) = some (v, true) := by
  rcases hv with rfl | rfl <;> rfl

/-! ## The actual payload-bodies export on accepted stores -/

private def output (v : Nat) (b : Option ExecutionPayloadBodyV2) : PyValue :=
  b.elim .none (wire v)

private theorem result1 (xs : List (Option StoredBody)) :
    PyValue.ofJson (payloadBodiesV1Json (xs.map (Option.map StoredBody.toV1))) =
      .list (xs.map (fun x => output 1 (x.map StoredBody.toV2))).toArray := by
  rw [payloadBodiesV1Json, py_list, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private theorem result2 (xs : List (Option StoredBody)) :
    PyValue.ofJson (payloadBodiesV2Json (xs.map (Option.map StoredBody.toV2))) =
      .list (xs.map (fun x => output 2 (x.map StoredBody.toV2))).toArray := by
  rw [payloadBodiesV2Json, py_list, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private def request (method : String) (params : PyValue) : PyValue :=
  .dict #[("method", .str method), ("params", params)]

private def invoke (es : List BodyEntry) (tip limit : Nat) (req : PyValue) : Result PyValue :=
  payloadBodiesExport (.tuple #[toPy es, .int tip, .int limit, req])

private theorem invoke_eq (es : List BodyEntry) (tip limit : Nat) (req : PyValue) :
    invoke es tip limit req = payloadBodiesOf (es, tip, limit, req) := by
  let args := (es, tip, limit, req)
  change pyExport payloadBodiesOf (.tuple (ToPyItems.items args).toArray) = _
  rw [pyExport_items]
  change (toPy <$> payloadBodiesOf args) = payloadBodiesOf args
  cases payloadBodiesOf args <;> rfl

private def store (rows : List Row) (tip limit : Nat)
    (hl : (canonical rows tip).isSome) (hm : MIN_BODIES_REQUEST_LIMIT ≤ limit) :
    BodyStore :=
  { byHash := indexed rows, canonical := canonical rows, latest := tip, latest_held := hl
    maxRequest := limit, le_maxRequest := hm }

-- All four branches read parameters, fetch bodies and write one version of the answer.
private theorem convert {α β : Type}
    -- Take the fetcher, field projection, JSON writer, and parsed request.
    (fetch : α → Except EngineError (List (Option StoredBody))) (field : StoredBody → β)
    (write : List (Option β) → Json) {read : Except EngineError α}
    {a : α} {xs : List (Option StoredBody)} {out : PyValue}
    -- The request decodes and the fetch succeeds.
    (hp : read = .ok a) (hx : fetch a = .ok xs)
    -- Writing the projected bodies gives the output value.
    (hw : PyValue.ofJson (write (xs.map (Option.map field))) = out) :
    -- The export pipeline returns that output value.
    (do
      let arg ← toResult "engine error" read
      let bodies ← toResult "engine error" ((·.map (Option.map field)) <$> fetch arg)
      pure (PyValue.ofJson (write bodies)) : Result PyValue) = .ok out := by
  simp only [hp, toResult, Except.mapError, bind, Except.bind, hx, Functor.map, Except.map,
    hw, pure, Except.pure]

private theorem serve {es : List BodyEntry} {rows : List Row} {tip limit v : Nat}
    -- The raw entries decode to stored rows.
    (hd : es.mapM storedOf = .ok rows)
    -- No block hash is repeated.
    (hh : firstRepeated (rows.map Prod.fst) = none)
    -- No block height is repeated.
    (hn : firstRepeated (rows.filterMap (·.2.1)) = none)
    -- The tip is present and the limit is at least the minimum.
    (hl : (canonical rows tip).isSome) (hm : MIN_BODIES_REQUEST_LIMIT ≤ limit)
    -- The Engine API version is 1 or 2.
    (hv : v = 1 ∨ v = 2)
    -- Take the method name, parameters, and dispatch flag.
    {method : String} (p : PyValue) {byRange : Bool}
    -- The method selects the given version and kind.
    (hmethod : bodiesMethod method = some (v, byRange))
    -- Take the returned list of optional bodies.
    (xs : List (Option StoredBody))
    -- For a range query, the parameters decode and the range call returns `xs`.
    (hr : byRange = true → ∃ start count : UInt64,
      bodiesByRangeParams p.toJson = .ok { start, count } ∧
      bodiesByRange (store rows tip limit hl hm) start count = .ok xs)
    -- For a by-hash query, the parameters decode and the hash call returns `xs`.
    (hb : byRange = false → ∃ hashes : List Bytes32,
      bodiesByHashParams p.toJson = .ok hashes ∧
      bodiesByHash (store rows tip limit hl hm) hashes = .ok xs) :
    -- Invoking the export returns the formatted list of bodies.
    invoke es tip limit (request method p) =
      .ok (.list (xs.map (fun x => output v (x.map StoredBody.toV2))).toArray) := by
  rw [invoke_eq]
  have notBelow := Nat.not_lt.mpr hm
  simp only [payloadBodiesOf, hd, bind, Except.bind, hh, hn, Option.isNone_none,
    ↓reduceIte, request, method_field, hmethod, params_field]
  have held : (canonical rows tip).isSome ≠ false := by simp [hl]
  unfold canonical at held
  rw [dite_eq_right held, dite_eq_right notBelow]
  let s := store rows tip limit hl hm
  cases byRange
  · obtain ⟨hashes, hp, hx⟩ := hb rfl
    rcases hv with rfl | rfl
    · exact convert (bodiesByHash s) StoredBody.toV1 payloadBodiesV1Json hp hx (result1 xs)
    · exact convert (bodiesByHash s) StoredBody.toV2 payloadBodiesV2Json hp hx (result2 xs)
  · obtain ⟨start, count, hp, hx⟩ := hr rfl
    let fetch := fun r : BodiesByRangeParams => bodiesByRange s r.start r.count
    rcases hv with rfl | rfl
    · exact convert fetch StoredBody.toV1 payloadBodiesV1Json hp hx (result1 xs)
    · exact convert fetch StoredBody.toV2 payloadBodiesV2Json hp hx (result2 xs)

private def readable (es : List BodyEntry) (tip : Nat) : Prop :=
  (∀ e ∈ es, ∃ row, storedOf e = .ok row) ∧
    (es.map Prod.fst).Nodup ∧ (es.filterMap (·.2.1)).Nodup ∧
    tip ∈ es.filterMap (·.2.1)

private theorem prepare {es : List BodyEntry} {tip : Nat} (h : readable es tip) :
    ∃ rows : List Row, es.mapM storedOf = .ok rows ∧
      firstRepeated (rows.map Prod.fst) = none ∧
      firstRepeated (rows.filterMap (·.2.1)) = none ∧
      (canonical rows tip).isSome ∧
      (∀ n, (canonical rows n).map StoredBody.toV2 = (atNumber es n).map visible) ∧
      (∀ k, (indexed rows k).map StoredBody.toV2 = (atHash es k).map visible) := by
  obtain ⟨he, hh, hn, hl⟩ := h
  obtain ⟨rows, hd, heq⟩ := decode_rows he
  obtain ⟨hkeys, hnums, hr, hb⟩ := indices heq
  refine ⟨rows, hd, ?_, ?_, ?_, hr, hb⟩
  · rwa [firstRepeated_eq_none_iff, hkeys]
  · rwa [firstRepeated_eq_none_iff, hnums]
  · have held : (atNumber es tip).isSome := by
      rw [Option.isSome_iff_ne_none]
      exact fun h => (missing es tip).mp h hl
    have eq := congrArg Option.isSome (hr tip)
    simpa only [Option.isSome_map, held] using eq

private def slot (v : Nat) (entry : Option BodyEntry) : PyValue :=
  output v (entry.map visible)

private theorem serve_range {es : List BodyEntry} {tip limit v : Nat} {start count : UInt64}
    (h : readable es tip) (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ limit)
    (hs : start ≠ 0) (hc : count ≠ 0) (hle : count.toNat ≤ limit) :
    let ns := List.range' start.toNat (min count.toNat (tip + 1 - start.toNat))
    invoke es tip limit (request (versionedMethod "getPayloadBodiesByRange" v)
      (.ofJson (bodiesByRangeParamsJson start count))) =
      .ok (.list (ns.map fun n => slot v (atNumber es n)).toArray) := by
  intro ns
  obtain ⟨rows, hd, hh, hn, hl, hr, _⟩ := prepare h
  let xs := ns.map (canonical rows)
  have hx : bodiesByRange (store rows tip limit hl hm) start count = .ok xs := by
    refine (bodiesByRange_eq_ok_iff _ _ _ _).mpr ⟨hs, hc, hle, ?_⟩
    unfold xs ns
    rw [List.range'_eq_map_range, List.map_map]
    rfl
  have hp : bodiesByRangeParams (PyValue.ofJson (bodiesByRangeParamsJson start count)).toJson =
      .ok { start, count } := by
    rw [range_params, bodiesByRangeParams_json]
  rw [serve hd hh hn hl hm hv _ (by_range_method hv) xs
    (fun _ => ⟨start, count, hp, hx⟩) (by simp)]
  simp only [xs, List.map_map, Function.comp_def, hr, slot]

private theorem serve_hash {es : List BodyEntry} {tip limit v : Nat}
    (h : readable es tip) (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ limit)
    {hashes : List Bytes32} (hle : hashes.length ≤ limit) :
    invoke es tip limit (request (versionedMethod "getPayloadBodiesByHash" v)
      (.ofJson (bodiesByHashParamsJson hashes))) =
      .ok (.list (hashes.map fun k => slot v (atHash es k)).toArray) := by
  obtain ⟨rows, hd, hh, hn, hl, _, hb⟩ := prepare h
  let xs := hashes.map (indexed rows)
  have hx : bodiesByHash (store rows tip limit hl hm) hashes = .ok xs :=
    (bodiesByHash_eq_ok_iff _ _ _).mpr ⟨hle, rfl⟩
  have hp : bodiesByHashParams (PyValue.ofJson (bodiesByHashParamsJson hashes)).toJson =
      .ok hashes := by
    rw [hash_params, bodiesByHashParams_json]
  rw [serve hd hh hn hl hm hv _ (by_hash_method hv) xs
    (by simp) (fun _ => ⟨hashes, hp, hx⟩)]
  simp only [xs, List.map_map, Function.comp_def, hb, slot]

/-! ## Sufficient input conditions stated entirely on the unprocessed rows -/

private theorem read_fork {f : Fork} (hf : f ≤ .glamsterdam) :
    forkUpTo .glamsterdam f.name.toUTF8 = .ok f := by
  have utf : String.fromUTF8? f.name.toByteArray = some f.name := by
    unfold String.fromUTF8?
    rw [dite_eq_left f.name.isValidUTF8]
    rfl
  simp [forkUpTo, forkOfName, utf, Fork.ofName?_name, hf, bind, Except.bind, pure, Except.pure]

private theorem accept_field {α : Type} {f fork : Fork} {x : Option α}
    (what : String) (hx : x.isSome ↔ f ≤ fork) :
    ∃ value : Since f fork α, storeField what x = .ok value := by
  cases x with
  | none =>
    have no : ¬f ≤ fork := fun h => Bool.false_ne_true (hx.mpr h)
    refine ⟨(fun h => absurd h no), ?_⟩
    simp [storeField, EthLib.Engine.Json.sinceOfOption, no, toResult, Except.mapError,
      pure, Except.pure]
  | some a =>
    have yes : f ≤ fork := hx.mp rfl
    refine ⟨(fun _ => a), ?_⟩
    simp [storeField, EthLib.Engine.Json.sinceOfOption, yes, toResult, Except.mapError,
      pure, Except.pure]

private theorem readable_of_fields {es : List BodyEntry} {tip : Nat}
    -- Every entry matches a fork up to Glamsterdam, with distinct hashes, heights, and tip.
    (h : (∀ k n name tx ws bal, (k, n, name, tx, ws, bal) ∈ es →
        ∃ f : Fork, f ≤ .glamsterdam ∧ name = f.name ∧
          (ws.isSome ↔ .shapella ≤ f) ∧ (bal.isSome → .glamsterdam ≤ f)) ∧
      (es.map Prod.fst).Nodup ∧
      let heights := es.filterMap (·.2.1)
      heights.Nodup ∧ tip ∈ heights) :
    -- Then the entry list is readable at the tip.
    readable es tip := by
  refine ⟨?_, h.2⟩
  rintro ⟨k, n, name, tx, ws, bal⟩ he
  obtain ⟨f, hf, rfl, hw, ha⟩ := h.1 k n name tx ws bal he
  have hws : (ws.map (List.map unpack)).isSome ↔ .shapella ≤ f := by
    rwa [Option.isSome_map]
  have hbal : (if .glamsterdam ≤ f then some bal else bal.map some).isSome ↔
      .glamsterdam ≤ f := by
    by_cases hg : Fork.glamsterdam ≤ f
    · simp [hg]
    · have no : ¬bal.isSome := fun h => hg (ha h)
      simp [hg, no]
  obtain ⟨withdrawals, vw⟩ := accept_field "withdrawals" hws
  obtain ⟨access, va⟩ := accept_field "block access list" hbal
  refine ⟨(k, n, {
    fork := f, transactions := tx, withdrawals := withdrawals, blockAccessList := access }), ?_⟩
  simp only [storedOf, bind, Except.bind, read_fork hf]
  erw [vw, va]
  rfl

/-! ## Observations on individual slots -/

private theorem slot_none (v : Nat) (e : Option BodyEntry) :
    slot v e = .none ↔ e = none := by
  cases e with
  | none => exact iff_of_true rfl rfl
  | some e =>
    change wire v (visible e) = .none ↔ _
    simp [wire_ne_none]

private theorem holes (v start len : Nat) (es : List BodyEntry)
    {i : Nat} (hi : i < len) :
    ((List.range' start len).map fun n => slot v (atNumber es n))[i]? = some .none ↔
      start + i ∉ es.filterMap (·.2.1) := by
  rw [List.getElem?_map, List.getElem?_range' hi, Nat.one_mul,
    Option.map_some, Option.some.injEq, slot_none, missing]

private theorem retained {v : Nat} (hv : v = 1 ∨ v = 2)
    {replay : List BodyEntry} (rh : (replay.map Prod.fst).Nodup)
    (hash : Bytes32) (n : Option Nat) (fork : String) (tx : List ByteArray)
    (ws : Option (List WithdrawalEntry)) (bal : Option ByteArray) :
    slot v (atHash replay hash) = wire v (visible (hash, n, fork, tx, ws, bal)) ↔
      ∃ height fork' bal', (hash, height, fork', tx, ws, bal') ∈ replay ∧
        (v = 2 → bal' = bal) := by
  constructor
  · intro heq
    cases hf : atHash replay hash with
    | none =>
      rw [hf] at heq
      have hn := wire_ne_none v (visible (hash, n, fork, tx, ws, bal))
      exact False.elim (hn heq.symm)
    | some f =>
      rw [hf] at heq
      rcases f with ⟨key, height, fork', tx', ws', bal'⟩
      obtain ⟨hmem, rfl⟩ := (hash_iff rh).mp hf
      have hvw := visible_eq hv (key, height, fork', tx', ws', bal')
        (key, n, fork, tx, ws, bal)
      obtain ⟨rfl, rfl, hbal⟩ := hvw.mp heq
      exact ⟨height, fork', bal', hmem, hbal⟩
  · rintro ⟨height, fork', bal', hmem, hbal⟩
    rw [(hash_iff rh).mpr ⟨hmem, rfl⟩]
    have hvw := visible_eq hv (hash, height, fork', tx, ws, bal')
      (hash, n, fork, tx, ws, bal)
    exact hvw.mpr ⟨rfl, rfl, hbal⟩


/-! ## A source layout records the address of every occupied output slot -/

private abbrev Span := UInt64 × UInt64
private abbrev Layout := List (List (Option Bytes32))
private abbrev Pages := List (List Bytes32)

private def valid (es : List BodyEntry) (tip : Nat) : Prop :=
  (∀ k n name tx ws bal, (k, n, name, tx, ws, bal) ∈ es →
    ∃ f : Fork, f ≤ .glamsterdam ∧ name = f.name ∧
      (ws.isSome ↔ .shapella ≤ f) ∧ (bal.isSome → .glamsterdam ≤ f)) ∧
  (es.map Prod.fst).Nodup ∧
  let heights := es.filterMap (·.2.1)
  heights.Nodup ∧ tip ∈ heights

private def cells (tip : Nat) (q : Span) :=
  List.range' q.1.toNat (min q.2.toNat (tip + 1 - q.1.toNat))

private def keyAt (es : List BodyEntry) (n : Nat) : Option Bytes32 :=
  (atNumber es n).map Prod.fst

private def layout (es : List BodyEntry) (tip : Nat) (queries : List Span) : Layout :=
  queries.map fun q => (cells tip q).map (keyAt es)

private def keys (m : Layout) := (m.flatten.filterMap id).eraseDups

private def answer (v : Nat) (es : List BodyEntry) (k : Bytes32) :=
  slot v (atHash es k)

private def fill (f : Bytes32 → PyValue) (m : Layout) : List (List PyValue) :=
  m.map fun row => row.map fun cell => (cell.map f).getD .none

private theorem key_iff {m : Layout} {k : Bytes32} :
    k ∈ keys m ↔ ∃ row ∈ m, some k ∈ row := by
  rw [keys, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨cell, hc, eq⟩
    change cell = some k at eq
    exact List.mem_flatten.mp (eq ▸ hc)
  · exact fun h => ⟨some k, List.mem_flatten.mpr h, rfl⟩

private theorem key_present {es : List BodyEntry} {tip : Nat} {qs : List Span}
    (h : valid es tip) {k : Bytes32} (hk : k ∈ keys (layout es tip qs)) :
    ∃ e ∈ es, e.1 = k := by
  obtain ⟨row, hr, hc⟩ := key_iff.mp hk
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hc
  unfold keyAt at hi
  cases he : atNumber es i with
  | none => simp [he] at hi
  | some e =>
    rw [he, Option.map_some, Option.some.injEq] at hi
    exact ⟨e, ((number_iff h.2.2.1).mp he).1, hi⟩

private theorem fill_eq (f g : Bytes32 → PyValue) (m : Layout) :
    fill f m = fill g m ↔ ∀ k ∈ keys m, f k = g k := by
  simp only [fill, List.map_inj_left]
  constructor
  · intro h k hk
    obtain ⟨row, hr, hc⟩ := key_iff.mp hk
    exact h row hr (some k) hc
  · intro h row hr cell hc
    cases cell with
    | none => rfl
    | some k => exact h k (key_iff.mpr ⟨row, hr, hc⟩)

private theorem filled_slot {es : List BodyEntry} {tip : Nat} (h : valid es tip) (v i : Nat) :
    ((keyAt es i).map (answer v es)).getD .none = slot v (atNumber es i) := by
  unfold keyAt
  cases he : atNumber es i with
  | none => rfl
  | some e =>
    have hm := ((number_iff h.2.2.1).mp he).1
    change slot v (atHash es e.1) = _
    rw [(hash_iff h.2.1).mpr ⟨hm, rfl⟩]

private def ranges (v : Nat) (es : List BodyEntry) (tip : Nat) (qs : List Span) :=
  qs.map (fun q => (cells tip q).map fun i => slot v (atNumber es i))

private theorem filled_ranges {es : List BodyEntry} {tip : Nat} (h : valid es tip)
    (v : Nat) (qs : List Span) :
    fill (answer v es) (layout es tip qs) = ranges v es tip qs := by
  simp only [fill, layout, ranges, List.map_map, Function.comp_def, filled_slot h]

private def matchRows (v : Nat) (ids : List Bytes32) (es ys : List BodyEntry) : Prop :=
  ∀ k n fork tx ws bal, k ∈ ids → (k, n, fork, tx, ws, bal) ∈ es →
    ∃ height fork' bal', (k, height, fork', tx, ws, bal') ∈ ys ∧ (v = 2 → bal' = bal)

private theorem match_iff {es ys : List BodyEntry} {latest head v : Nat} {qs : List Span}
    (he : valid es latest) (hy : valid ys head) (hv : v = 1 ∨ v = 2) :
    matchRows v (keys (layout es latest qs)) es ys ↔
      ∀ k ∈ keys (layout es latest qs), answer v ys k = answer v es k := by
  constructor
  · intro h k hk
    obtain ⟨⟨key, n, fork, tx, ws, bal⟩, hm, eq⟩ := key_present he hk
    change key = k at eq
    subst key
    unfold answer
    rw [(hash_iff he.2.1).mpr ⟨hm, rfl⟩]
    exact (retained hv hy.2.1 k n fork tx ws bal).mpr (h k n fork tx ws bal hk hm)
  · intro h k n fork tx ws bal hk hm
    apply (retained hv hy.2.1 k n fork tx ws bal).mp
    have eq := h k hk
    unfold answer at eq
    rw [(hash_iff he.2.1).mpr ⟨hm, rfl⟩] at eq
    exact eq


/-! ## Fixed page plans can repeat, reorder and over-request IDs -/

private def ask (v cap : Nat) (es : List BodyEntry) (tip : Nat) (p : List Bytes32) :=
  invoke es tip cap (request (versionedMethod "getPayloadBodiesByHash" v)
    (.ofJson (bodiesByHashParamsJson p)))

private def usable (cap : Nat) (pages : Pages) : Pages :=
  pages.filter (fun p => decide (p.length ≤ cap))

private theorem over_limit {v cap tip : Nat} {es : List BodyEntry}
    (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ cap)
    (h : valid es tip) {p : List Bytes32} (hp : cap < p.length) :
    ask v cap es tip p =
      toResult "engine error"
        (.error (.tooLargeRequest p.length cap) : Except EngineError PyValue) := by
  obtain ⟨rows, hd, hh, hn, hl, _, _⟩ := prepare (readable_of_fields h)
  have hmeth := by_hash_method hv
  have hdec : bodiesByHashParams (PyValue.ofJson (bodiesByHashParamsJson p)).toJson =
      .ok p := by rw [hash_params, bodiesByHashParams_json]
  have hx : bodiesByHash (store rows tip cap hl hm) p =
      .error (.tooLargeRequest p.length cap) :=
    (bodiesByHash_eq_error_iff _ _ _).mpr ⟨hp, rfl⟩
  rw [ask, invoke_eq]
  simp only [payloadBodiesOf, hd, bind, Except.bind, hh, hn, Option.isNone_none,
    ↓reduceIte, request, method_field, hmeth, params_field]
  have held : (canonical rows tip).isSome ≠ false := by simp [hl]
  unfold canonical at held
  rw [dite_eq_right held, dite_eq_right (Nat.not_lt.mpr hm)]
  let s := store rows tip cap hl hm
  have fail (f : StoredBody → ExecutionPayloadBodyV1) :
      ((·.map (Option.map f)) <$> bodiesByHash s p) =
        .error (.tooLargeRequest p.length cap) := by
    rw [show bodiesByHash s p = _ from hx]
    rfl
  rcases hv with rfl | rfl
  · change (do
      let hs ← toResult "engine error" (bodiesByHashParams _)
      let bs ← toResult "engine error" (getPayloadBodiesByHashV1 s hs)
      pure (.ofJson (payloadBodiesV1Json bs)) : Result PyValue) = _
    rw [hdec]
    simp only [toResult, Except.mapError, bind, Except.bind, getPayloadBodiesByHashV1,
      fail]
  · change (do
      let hs ← toResult "engine error" (bodiesByHashParams _)
      let bs ← toResult "engine error" (getPayloadBodiesByHashV2 s hs)
      pure (.ofJson (payloadBodiesV2Json bs)) : Result PyValue) = _
    rw [hdec]
    have b : bodiesByHash s p = .error (.tooLargeRequest p.length cap) := hx
    simp only [toResult, Except.mapError, bind, Except.bind, getPayloadBodiesByHashV2,
      b, Functor.map, Except.map]

private theorem pages_iff {v cap : Nat} {ys zs : List BodyEntry} {t u : Nat}
    (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ cap)
    (hy : valid ys t) (hz : valid zs u) (ps : Pages) :
    (∀ p ∈ ps, ask v cap ys t p = ask v cap zs u p) ↔
      ∀ k ∈ (usable cap ps).flatten, answer v ys k = answer v zs k := by
  have eq (p : List Bytes32) (hp : p.length ≤ cap) :
      ask v cap ys t p = ask v cap zs u p ↔
        ∀ k ∈ p, answer v ys k = answer v zs k := by
    unfold ask
    rw [serve_hash (readable_of_fields hy) hv hm hp, serve_hash (readable_of_fields hz) hv hm hp]
    rw [Except.ok.injEq, PyValue.list.injEq]
    change (p.map (answer v ys)).toArray = (p.map (answer v zs)).toArray ↔ _
    rw [← List.map_inj_left]
    constructor
    · intro h
      simpa only [List.toList_toArray] using congrArg Array.toList h
    · exact congrArg List.toArray
  constructor
  · intro h k hk
    obtain ⟨p, hm', hmem⟩ := List.mem_flatten.mp hk
    obtain ⟨hp, hc⟩ := List.mem_filter.mp hm'
    exact (eq p (of_decide_eq_true hc)).mp (h p hp) k hmem
  · intro h p hp
    by_cases hcap : p.length ≤ cap
    · exact (eq p hcap).mpr fun k hk => h k (List.mem_flatten.mpr
        ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hcap⟩, hk⟩)
    · rw [over_limit hv hm hy (Nat.lt_of_not_ge hcap), over_limit hv hm hz (Nat.lt_of_not_ge hcap)]


/-! ## Every selected ID can independently change the observed answer -/

-- The export accepts transaction byte arrays without interpreting them.
--
-- A single extra transaction preserves every index and fork constraint.
private def changeOne (key : Bytes32) (e : BodyEntry) : BodyEntry :=
  if e.1 = key then
    (e.1, e.2.1, e.2.2.1, ByteArray.empty :: e.2.2.2.1, e.2.2.2.2)
  else e

private theorem changed_key (k : Bytes32) (e : BodyEntry) : (changeOne k e).1 = e.1 := by
  unfold changeOne
  split <;> rfl

private theorem changed_height (k : Bytes32) (e : BodyEntry) :
    (changeOne k e).2.1 = e.2.1 := by
  unfold changeOne
  split <;> rfl

private theorem valid_change {es : List BodyEntry} {tip : Nat}
    (h : valid es tip) (key : Bytes32) : valid (es.map (changeOne key)) tip := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n name tx ws bal hm
    obtain ⟨⟨key', height, tag, bytes, opts, extra⟩, he, eq⟩ := List.mem_map.mp hm
    have orig := h.1 key' height tag bytes opts extra he
    unfold changeOne at eq
    split at eq <;> cases eq <;> exact orig
  · simpa only [List.map_map, Function.comp_def, changed_key] using h.2.1
  · simp only [List.filterMap_map, Function.comp_def, changed_height]
    exact h.2.2

private theorem answer_change {es : List BodyEntry} {tip v : Nat} (h : valid es tip)
    (hv : v = 1 ∨ v = 2) {key : Bytes32} (present : ∃ e ∈ es, e.1 = key)
    (k : Bytes32) :
    answer v (es.map (changeOne key)) k = answer v es k ↔ k ≠ key := by
  have fresh := valid_change h key
  unfold answer
  by_cases hp : ∃ e ∈ es, e.1 = k
  · obtain ⟨e, he, rfl⟩ := hp
    have ha := List.mem_map_of_mem (f := changeOne key) he
    rw [(hash_iff h.2.1).mpr ⟨he, rfl⟩,
      (hash_iff fresh.2.1).mpr ⟨ha, changed_key key e⟩]
    by_cases eq : e.1 = key
    · refine iff_of_false ?_ (fun hn => hn eq)
      intro same
      have tx := ((visible_eq hv (changeOne key e) e).mp same).1
      have len := congrArg List.length tx
      simp [changeOne, eq] at len
    · rw [show changeOne key e = e from ite_eq_right eq]
      exact iff_of_true rfl eq
  · have hne : k ≠ key := fun eq => hp (eq.symm ▸ present)
    have absent {ys : List BodyEntry} (hh : (ys.map Prod.fst).Nodup)
        (ha : ¬ ∃ e ∈ ys, e.1 = k) : atHash ys k = none := by
      cases eq : atHash ys k with
      | none => rfl
      | some e =>
        obtain ⟨hm, hk⟩ := (hash_iff hh).mp eq
        exact False.elim (ha ⟨e, hm, hk⟩)
    have ha : ¬ ∃ e ∈ es.map (changeOne key), e.1 = k := by
      rintro ⟨e, hem, he⟩
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hem
      exact hp ⟨f, hfm, (changed_key key f).symm.trans he⟩
    rw [absent fresh.2.1 ha, absent h.2.1 hp]
    exact iff_of_true rfl hne

private def decides (v cap : Nat) (ids : List Bytes32) (es : List BodyEntry)
    (ps : Pages) : Prop :=
  ∀ ys zs t u, valid ys t → valid zs u →
    (∀ p ∈ ps, ask v cap ys t p = ask v cap zs u p) →
    (matchRows v ids es ys ↔ matchRows v ids es zs)

private theorem coverage {es : List BodyEntry} {tip v cap : Nat}
    (h : valid es tip) (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ cap)
    (qs : List Span) (ps : Pages) :
    let ids := keys (layout es tip qs)
    decides v cap ids es ps ↔ ids ⊆ (usable cap ps).flatten := by
  intro ids
  constructor
  · intro decide k hk
    apply Classical.byContradiction
    intro missingKey
    have ch := valid_change h k
    have same : ∀ p ∈ ps, ask v cap (es.map (changeOne k)) tip p = ask v cap es tip p := by
      apply (pages_iff hv hm ch h ps).mpr
      exact fun j hj => (answer_change h hv (key_present h hk) j).mpr
        (fun eq => missingKey (eq ▸ hj))
    have ok : matchRows v ids es es :=
      (match_iff h h hv).mpr (fun _ _ => rfl)
    have both := (decide _ _ _ _ ch h same).mpr ok
    have eq := (match_iff h ch hv).mp both k hk
    exact (answer_change h hv (key_present h hk) k).mp eq rfl
  · intro cover ys zs t u hy hz eq
    have point := (pages_iff hv hm hy hz ps).mp eq
    rw [match_iff h hy hv, match_iff h hz hv]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [point k (cover hk)]


/-! ## Packing attains both lower bounds at the same time -/

private theorem distinct (xs : List Bytes32) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, distinct _⟩
    simp
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def pack (ids : List Bytes32) (cap m : Nat) : Pages :=
  (List.range m).map fun i => (ids.drop (i * cap)).take cap

private theorem packing (ids : List Bytes32) (cap m : Nat) :
    (pack ids cap m).flatten = ids.take (m * cap) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    unfold pack at *
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.take_add]
    simp

private theorem packed (ids : List Bytes32) (cap : Nat) (hcap : 0 < cap) :
    let m := (ids.length + cap - 1) / cap
    let pages := pack ids cap m
    pages.flatten = ids ∧ pages.length = m ∧
      (∀ p ∈ pages, p.length ≤ cap) ∧ usable cap pages = pages := by
  intro m ps
  have upper : ids.length + cap - 1 ≤ m * cap + cap - 1 :=
    (Nat.div_le_iff_le_mul hcap).mp (Nat.le_refl m)
  have fits : ∀ p ∈ ps, p.length ≤ cap := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rw [List.length_take]
    exact Nat.min_le_left _ _
  refine ⟨(packing ids cap m).trans (List.take_of_length_le (by omega)), ?_, fits, ?_⟩
  · simp [ps, pack]
  · exact List.filter_eq_self.mpr fun p hp => decide_eq_true (fits p hp)

private theorem page_bound (cap : Nat) (pages : Pages) :
    (usable cap pages).flatten.length ≤ pages.length * cap := by
  induction pages with
  | nil => simp [usable]
  | cons p ps ih =>
    rw [List.length_cons, Nat.succ_mul]
    unfold usable at *
    by_cases h : p.length ≤ cap
    · rw [List.filter_cons, ite_eq_left (decide_eq_true h), List.flatten_cons, List.length_append]
      omega
    · rw [List.filter_cons, ite_eq_right (by simpa using h)]
      omega

private theorem minimum {cap : Nat} {ids : List Bytes32}
    (hd : ids.Nodup) (hcap : 0 < cap) {pages : Pages}
    (covered : ids ⊆ (usable cap pages).flatten) :
    ids.length ≤ (usable cap pages).flatten.length ∧
    (ids.length + cap - 1) / cap ≤ pages.length := by
  have lower := hd.length_le_of_subset covered
  have n := Nat.le_trans lower (page_bound cap pages)
  exact ⟨lower, (Nat.div_le_iff_le_mul hcap).mpr (by omega)⟩


/-! ## Reconstruction uses only the known layout and the successful pages -/

private def byRange (v cap : Nat) (es : List BodyEntry) (tip : Nat) (q : Span) :=
  invoke es tip cap (request (versionedMethod "getPayloadBodiesByRange" v)
    (.ofJson (bodiesByRangeParamsJson q.1 q.2)))

private theorem serve_batch {v cap tip : Nat} {es : List BodyEntry}
    -- The store is valid, the version is 1 or 2, and every range query fits the limit.
    (h : valid es tip) (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ cap)
    {qs : List Span}
    -- Every range query has nonzero start and count within the limit.
    (fits : ∀ q ∈ qs, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2.toNat ≤ cap) :
    -- Each range query returns the expected row, length, and hole positions.
    List.Forall₂ (fun q (r : List PyValue) =>
      byRange v cap es tip q = .ok (.list r.toArray) ∧
      r.length = min q.2.toNat (tip + 1 - q.1.toNat) ∧
      ∀ i, i < r.length → (r[i]? = some .none ↔ q.1.toNat + i ∉ es.filterMap (·.2.1)))
      qs (ranges v es tip qs) := by
  induction qs with
  | nil => exact List.Forall₂.nil
  | cons q qs ih =>
    obtain ⟨hs, hc, hle⟩ := fits q List.mem_cons_self
    refine List.Forall₂.cons ⟨serve_range (readable_of_fields h) hv hm hs hc hle, ?_, ?_⟩
      (ih (fun q' hq => fits q' (List.mem_cons_of_mem q hq)))
    · simp [cells]
    · intro i hi
      simp only [cells, List.length_map, List.length_range'] at hi
      exact holes _ _ _ _ hi

private def replies (v : Nat) (ys : List BodyEntry) (ps : Pages) :=
  ps.map (List.map (answer v ys))

private theorem serve_pages {v cap tip : Nat} {es : List BodyEntry}
    (h : valid es tip) (hv : v = 1 ∨ v = 2) (hm : MIN_BODIES_REQUEST_LIMIT ≤ cap)
    {pages : Pages} (hle : ∀ page ∈ pages, page.length ≤ cap) :
    List.Forall₂ (fun p (r : List PyValue) =>
      ask v cap es tip p = .ok (.list r.toArray) ∧ r.length = p.length)
      pages (replies v es pages) := by
  induction pages with
  | nil => exact List.Forall₂.nil
  | cons p pages ih =>
    have hp := hle p List.mem_cons_self
    have ht := ih (fun q hq => hle q (List.mem_cons_of_mem p hq))
    exact List.Forall₂.cons
      ⟨serve_hash (readable_of_fields h) hv hm hp, List.length_map _⟩ ht

-- For each occupied position, read the answer at the first occurrence of its ID.
private def lookup (ps : Pages) (rs : List (List PyValue)) (k : Bytes32) :=
  (rs.flatten[ps.flatten.idxOf k]?).getD PyValue.none

private theorem lookup_exact {v : Nat} {ys : List BodyEntry}
    {ps : Pages} {k : Bytes32} (hk : k ∈ ps.flatten) :
    lookup ps (replies v ys ps) k = answer v ys k := by
  have idx := List.idxOf_lt_length_iff.mpr hk
  rw [lookup, replies, ← List.map_flatten, List.getElem?_map,
    List.getElem?_eq_getElem idx, List.getElem_idxOf idx]
  rfl

private theorem answer_absent {ys : List BodyEntry} {head : Nat}
    (hy : valid ys head) (v : Nat) (k : Bytes32) :
    answer v ys k = .none ↔ k ∉ ys.map Prod.fst := by
  rw [answer, slot_none]
  constructor
  · intro eq mem
    obtain ⟨e, he, hk⟩ := List.mem_map.mp mem
    rw [(hash_iff hy.2.1).mpr ⟨he, hk⟩] at eq
    contradiction
  · intro hn
    cases hs : atHash ys k with
    | none => rfl
    | some e =>
      obtain ⟨hm, hk⟩ := (hash_iff hy.2.1).mp hs
      exact False.elim (hn (List.mem_map.mpr ⟨e, hm, hk⟩))

private theorem reconstruct {es ys : List BodyEntry} {tip head v cap : Nat}
    -- Both stores are valid and the version is 1 or 2.
    (he : valid es tip) (hy : valid ys head) (hv : v = 1 ∨ v = 2)
    -- The page cap meets the minimum limit.
    (hm : MIN_BODIES_REQUEST_LIMIT ≤ cap) {qs : List Span} {ps : Pages}
    -- The within-limit pages cover every occupied block hash.
    (cover : keys (layout es tip qs) ⊆ (usable cap ps).flatten) :
    -- Let `ids` be the occupied hashes and `good` the within-limit pages.
    let ids := keys (layout es tip qs)
    let good := usable cap ps
    -- Replies exist for every usable page, matching single-hash lookups and range agreement.
    ∃ rs : List (List PyValue),
      -- Each usable page succeeds with one reply entry per requested hash.
      List.Forall₂ (fun p (r : List PyValue) =>
        ask v cap ys head p = .ok (.list r.toArray) ∧ r.length = p.length) good rs ∧
      let read := lookup good rs
      -- Looking up any occupied hash matches a single-hash query and detects absence.
      (∀ k ∈ ids, ask v cap ys head [k] = .ok (.list #[read k]) ∧
        (read k = .none ↔ k ∉ ys.map Prod.fst)) ∧
      -- Filling the range mask reproduces all range answers exactly when the stores agree on `ids`.
      (fill read (layout es tip qs) = ranges v es tip qs ↔ matchRows v ids es ys) := by
  intro ids good
  refine ⟨replies v ys good, serve_pages hy hv hm (fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2), ?_⟩
  intro read
  have exactValue (k : Bytes32) (hk : k ∈ ids) : read k = answer v ys k :=
    lookup_exact (cover hk)
  constructor
  · intro k hk
    rw [exactValue k hk]
    have one : [k].length ≤ cap := Nat.le_trans (by decide : 1 ≤ MIN_BODIES_REQUEST_LIMIT) hm
    exact ⟨serve_hash (readable_of_fields hy) hv hm one, answer_absent hy v k⟩
  · rw [← filled_ranges he, fill_eq, match_iff he hy hv]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [exactValue k hk]


/-- First-occurrence packing attains the minimum by-hash calls to replay overlapping payload ranges.

A set of by-hash calls decides agreement exactly when its pages cover every occupied ID. -/
theorem payloadBodiesByHash_optimal_replay
    -- Take the store entries, latest block number, range limit, hash-page cap, and API version.
    (entries : List BodyEntry) (latest limit cap version : Nat)
    -- Take the range queries and require Engine API version 1 or 2.
    (queries : List (UInt64 × UInt64)) (hv : version = 1 ∨ version = 2)
    -- Both the range limit and the by-hash page cap meet the minimum request limit.
    (hl : MIN_BODIES_REQUEST_LIMIT ≤ limit) (hc : MIN_BODIES_REQUEST_LIMIT ≤ cap)
    -- Every range query has nonzero start and count within the range limit.
    (fits : ∀ q ∈ queries, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2.toNat ≤ limit) :
    -- Store validity: forks up to Glamsterdam, distinct hashes and heights, and tip present.
    let ok := fun (es : List BodyEntry) (tip : Nat) =>
      -- Every entry has a valid fork up to Glamsterdam with matching optional fields.
      (∀ k n name tx ws bal, (k, n, name, tx, ws, bal) ∈ es →
        ∃ f : Fork, f ≤ .glamsterdam ∧ name = f.name ∧
          (ws.isSome ↔ .shapella ≤ f) ∧ (bal.isSome → .glamsterdam ≤ f)) ∧
      -- Block hashes are distinct.
      (es.map Prod.fst).Nodup ∧
      let heights := es.filterMap (·.2.1)
      -- Block heights are distinct and include the tip.
      heights.Nodup ∧ tip ∈ heights
    -- Helper to invoke the Engine payload bodies export.
    let call := fun (es : List BodyEntry) (tip bound : Nat) (name : String) (args : Json) =>
      payloadBodiesExport (.tuple #[toPy es, .int tip, .int bound, .dict #[
        ("method", .str (versionedMethod name version)), ("params", .ofJson args)]])
    let askPage := fun es tip page =>
      call es tip cap "getPayloadBodiesByHash" (bodiesByHashParamsJson page)
    let size := fun q : UInt64 × UInt64 => min q.2.toNat (latest + 1 - q.1.toNat)
    let mask := queries.map fun q =>
      (List.range' q.1.toNat (size q)).map fun n =>
        (entries.find? (·.2.1 == some n)).map Prod.fst
    let ids := (mask.flatten.filterMap id).eraseDups
    let agrees := fun (ys : List BodyEntry) =>
      ∀ k n fork tx ws bal, k ∈ ids → (k, n, fork, tx, ws, bal) ∈ entries →
        ∃ height fork' bal', (k, height, fork', tx, ws, bal') ∈ ys ∧
          (version = 2 → bal' = bal)
    let tests := fun (pages : List (List Bytes32)) =>
      ∀ ys zs t u, ok ys t → ok zs u →
        (∀ p ∈ pages, askPage ys t p = askPage zs u p) → (agrees ys ↔ agrees zs)
    let count := (ids.length + cap - 1) / cap
    let plan := (List.range count).map fun i => (ids.drop (i * cap)).take cap
    -- Assuming the source store is valid at `latest`:
    ok entries latest →
    -- The first-occurrence hash list is duplicate-free and packed into `count` complete pages.
    ids.Nodup ∧ plan.flatten = ids ∧ plan.length = count ∧
    (∀ p ∈ plan, p.length ≤ cap) ∧ tests plan ∧
    -- The range queries succeed with the expected rows and hole positions.
    ∃ rows : List (List PyValue),
      -- Each range query returns its row with holes exactly at missing heights.
      List.Forall₂ (fun q r =>
        call entries latest limit "getPayloadBodiesByRange" (bodiesByRangeParamsJson q.1 q.2) =
          .ok (.list r.toArray) ∧ r.length = size q ∧
        ∀ i, i < r.length → (r[i]? = some .none ↔
          q.1.toNat + i ∉ entries.filterMap (·.2.1))) queries rows ∧
      -- Any collection of by-hash pages decides agreement iff its usable pages cover `ids`.
      ∀ pages : List (List Bytes32),
        let good := pages.filter fun p => decide (p.length ≤ cap)
        -- Coverage equivalence.
        (tests pages ↔ ids ⊆ good.flatten) ∧
        -- Lower bounds on requested hashes and call count, plus exact range reconstruction.
        (tests pages →
          ids.length ≤ good.flatten.length ∧ count ≤ pages.length ∧
          ∀ ys tip, ok ys tip →
          ∃ rs : List (List PyValue),
            -- Every usable page succeeds with matching length.
            List.Forall₂ (fun p r => askPage ys tip p = .ok (.list r.toArray) ∧
              r.length = p.length) good rs ∧
            let read := fun k => (rs.flatten[good.flatten.idxOf k]?).getD PyValue.none
            -- Single-hash lookup agreement and absence detection.
            (∀ k ∈ ids, askPage ys tip [k] = .ok (.list #[read k]) ∧
              (read k = .none ↔ k ∉ ys.map Prod.fst)) ∧
            -- Filling the mask with page replies matches the range rows iff the stores agree.
            (mask.map (fun row => row.map fun pos => (pos.map read).getD .none) = rows ↔
              agrees ys)) := by
  intro ok call askPage size mask ids agrees tests count plan h
  have pos : 0 < cap := Nat.lt_of_lt_of_le (by decide : 0 < MIN_BODIES_REQUEST_LIMIT) hc
  have nd : ids.Nodup := distinct _
  obtain ⟨hf, hn, hs, hu⟩ := packed ids cap pos
  have exactTest (ps : Pages) : tests ps ↔ ids ⊆ (usable cap ps).flatten :=
    coverage (es := entries) (tip := latest) h hv hc queries ps
  have complete : tests plan := (exactTest plan).mpr (by
    change ids ⊆ (usable cap (pack ids cap count)).flatten
    rw [hu, hf]
    exact List.Subset.refl _)
  refine ⟨nd, hf, hn, hs, complete, ranges version entries latest queries,
    serve_batch (es := entries) (tip := latest) h hv hl fits, ?_⟩
  intro ps good
  refine ⟨exactTest ps, ?_⟩
  intro enough
  have cover := (exactTest ps).mp enough
  obtain ⟨a, b⟩ := minimum nd pos cover
  refine ⟨a, b, ?_⟩
  intro ys tip hy
  exact reconstruct (es := entries) (tip := latest) (ys := ys) (head := tip)
    (qs := queries) h hy hv hc cover

end PayloadBatches

end EthLib.Engine
