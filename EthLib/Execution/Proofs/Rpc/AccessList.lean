module

public import EthLib.Execution.Rpc.AccessList
public import EthLib.Execution.Proofs.Rpc.Base
public import EthLib.Execution.Proofs.Rpc.Raw
public import EthLib.Execution.Proofs.Blocks.BlockAccessList
public import EthLib.Base.Proofs.U256
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-!
# Proofs: block access-list queries

The JSON reader recovers every list that the writer writes, in the same order.

The raw getter decodes to the retained list too.

In a valid view from Glamsterdam, take a canonical block after the lowest.

Its retained list hashes to its header field.

The lowest block, side blocks and the pending block are inputs.

No transition checks their retained lists.
-/

public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Serialization.Rlp (Codec)
open EthLib.Execution.Blocks
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The fields of a written object read back as a permutation of its distinct fields. -/
private theorem blockAccessFields_mkObj {pairs : List (String × Json)}
    (hd : pairs.Pairwise fun a b => a.1 ≠ b.1) :
    ∃ fs, blockAccessFields (pairs.map Prod.fst) (Json.mkObj pairs) = .ok fs ∧ fs.Perm pairs := by
  -- Object keys may be reordered, so the reader sees a permutation of the written pairs.
  obtain ⟨kvs, hobj, -, hmem, hd'⟩ := toList_mkObj hd
  have nodup : ∀ l : List (String × Json), (l.Pairwise fun a b => a.1 ≠ b.1) → l.Nodup :=
    fun l h => h.imp_of_mem (fun {a b} _ _ hne heq => hne (by rw [heq]))
  have hp := (List.perm_ext_iff_of_nodup (nodup _ hd') (nodup _ hd)).mpr hmem
  refine ⟨kvs.toList, ?_, hp⟩
  simp only [hobj, blockAccessFields, hasExactly_of_perm hp, ↓reduceIte]

/-- An object of two fields with distinct names passes the field check, and each reads back. -/
private theorem blockAccessFields_pair {k l : String} {x y : Json} (hkl : k ≠ l) :
    ∃ fs, blockAccessFields [k, l] (Json.mkObj [(k, x), (l, y)]) = .ok fs ∧
      field "block access list" fs k = .ok x ∧ field "block access list" fs l = .ok y := by
  have hd : [(k, x), (l, y)].Pairwise fun a b => a.1 ≠ b.1 := by simp [hkl]
  obtain ⟨fs, hfs, hp⟩ := blockAccessFields_mkObj hd
  exact ⟨fs, hfs, field_of_perm hp hd (by simp), field_of_perm hp hd (by simp)⟩

/-- A storage word reads back from its 32-byte data form. -/
theorem storageWordOfJson_wordJson (word : U256) :
    storageWordOfJson (wordJson word) = .ok word := by
  unfold storageWordOfJson wordJson hash32
  rw [fixedBytes_dataJson]
  change Except.ok (U256.fromBeBytes (U256.toBeBytes word)) = .ok word
  rw [U256.fromBeBytes_toBeBytes]

/-- Every `StorageChange` reads back from its JSON object. -/
theorem storageChangeOfJson_storageChangeJson (c : StorageChange) :
    storageChangeOfJson (storageChangeJson c) = .ok c := by
  obtain ⟨fs, hfs, f0, f1⟩ := blockAccessFields_pair (k := "index") (l := "value")
    (x := quantityJson c.blockAccessIndex.toNat) (y := wordJson c.value) (by decide)
  unfold storageChangeOfJson storageChangeJson
  rw [hfs]
  simp only [bind, Except.bind, f0, f1,
    uint32_quantityJson,
    storageWordOfJson_wordJson, pure, Except.pure]

/-- Every `BalanceChange` reads back from its JSON object. -/
theorem balanceChangeOfJson_balanceChangeJson (c : BalanceChange) :
    balanceChangeOfJson (balanceChangeJson c) = .ok c := by
  obtain ⟨fs, hfs, f0, f1⟩ := blockAccessFields_pair (k := "index") (l := "value")
    (x := quantityJson c.blockAccessIndex.toNat) (y := quantityJson c.balance.toNat) (by decide)
  unfold balanceChangeOfJson balanceChangeJson
  rw [hfs]
  simp only [bind, Except.bind, f0, f1,
    uint32_quantityJson,
    uint256_quantityJson, pure, Except.pure]

/-- Every `NonceChange` reads back from its JSON object. -/
theorem nonceChangeOfJson_nonceChangeJson (c : NonceChange) :
    nonceChangeOfJson (nonceChangeJson c) = .ok c := by
  obtain ⟨fs, hfs, f0, f1⟩ := blockAccessFields_pair (k := "index") (l := "value")
    (x := quantityJson c.blockAccessIndex.toNat) (y := quantityJson c.nonce.toNat) (by decide)
  unfold nonceChangeOfJson nonceChangeJson
  rw [hfs]
  simp only [bind, Except.bind, f0, f1,
    uint32_quantityJson,
    uint64_toDigits, pure, Except.pure]

/-- Every `CodeChange` reads back from its JSON object. -/
theorem codeChangeOfJson_codeChangeJson (c : CodeChange) :
    codeChangeOfJson (codeChangeJson c) = .ok c := by
  obtain ⟨fs, hfs, f0, f1⟩ := blockAccessFields_pair (k := "index") (l := "code")
    (x := quantityJson c.blockAccessIndex.toNat) (y := dataJson c.code.data.toList) (by decide)
  unfold codeChangeOfJson codeChangeJson
  rw [hfs]
  simp only [bind, Except.bind, f0, f1,
    uint32_quantityJson,
    bytes_dataJson, pure, Except.pure]

/-- A `SlotChanges` value reads back from its JSON object, including an empty change list. -/
theorem slotChangesOfJson_slotChangesJson (c : SlotChanges) :
    slotChangesOfJson (slotChangesJson c) = .ok c := by
  obtain ⟨fs, hfs, f0, f1⟩ := blockAccessFields_pair (k := "key") (l := "changes")
    (x := wordJson c.slot) (y := listJson storageChangeJson c.changes) (by decide)
  unfold slotChangesOfJson slotChangesJson
  rw [hfs]
  simp only [bind, Except.bind, f0, f1,
    storageWordOfJson_wordJson,
    array_listJson_of _ storageChangeOfJson_storageChangeJson, pure, Except.pure]

/-- An `AccountChanges` value reads back from its JSON object, including empty change lists. -/
theorem accountChangesOfJson_accountChangesJson (c : AccountChanges) :
    accountChangesOfJson (accountChangesJson c) = .ok c := by
  let pairs : List (String × Json) := [("address", dataJson c.address.toList),
    ("storageChanges", listJson slotChangesJson c.storageChanges),
    ("storageReads", listJson wordJson c.storageReads),
    ("balanceChanges", listJson balanceChangeJson c.balanceChanges),
    ("nonceChanges", listJson nonceChangeJson c.nonceChanges),
    ("codeChanges", listJson codeChangeJson c.codeChanges)]
  have hd : pairs.Pairwise (fun a b => a.1 ≠ b.1) := by simp [pairs]
  obtain ⟨fs, hfs, hp⟩ := blockAccessFields_mkObj hd
  have f0 := field_of_perm (what := "block access list") hp hd
    (k := "address") (v := dataJson c.address.toList) (by simp [pairs])
  have f1 := field_of_perm (what := "block access list") hp hd
    (k := "storageChanges") (v := listJson slotChangesJson c.storageChanges) (by simp [pairs])
  have f2 := field_of_perm (what := "block access list") hp hd
    (k := "storageReads") (v := listJson wordJson c.storageReads) (by simp [pairs])
  have f3 := field_of_perm (what := "block access list") hp hd
    (k := "balanceChanges") (v := listJson balanceChangeJson c.balanceChanges) (by simp [pairs])
  have f4 := field_of_perm (what := "block access list") hp hd
    (k := "nonceChanges") (v := listJson nonceChangeJson c.nonceChanges) (by simp [pairs])
  have f5 := field_of_perm (what := "block access list") hp hd
    (k := "codeChanges") (v := listJson codeChangeJson c.codeChanges) (by simp [pairs])
  unfold accountChangesOfJson accountChangesJson
  change (do
    let fs ← blockAccessFields (pairs.map Prod.fst) (Json.mkObj pairs)
    return {
      address := ← address "address" (← field "block access list" fs "address")
      storageChanges := ← array "storageChanges" slotChangesOfJson
        (← field "block access list" fs "storageChanges")
      storageReads := ← array "storageReads" storageWordOfJson
        (← field "block access list" fs "storageReads")
      balanceChanges := ← array "balanceChanges" balanceChangeOfJson
        (← field "block access list" fs "balanceChanges")
      nonceChanges := ← array "nonceChanges" nonceChangeOfJson
        (← field "block access list" fs "nonceChanges")
      codeChanges := ← array "codeChanges" codeChangeOfJson
        (← field "block access list" fs "codeChanges")
    } : Read AccountChanges) = .ok c
  rw [hfs]
  simp only [bind, Except.bind, f0, f1, f2, f3, f4, f5,
    address_dataJson,
    array_listJson_of _ slotChangesOfJson_slotChangesJson,
    array_listJson_of _ storageWordOfJson_wordJson,
    array_listJson_of _ balanceChangeOfJson_balanceChangeJson,
    array_listJson_of _ nonceChangeOfJson_nonceChangeJson,
    array_listJson_of _ codeChangeOfJson_codeChangeJson, pure, Except.pure]

/-- Every list reads back from the JSON writer, with all account and change orders unchanged. -/
theorem blockAccessListOfJson_blockAccessListJson (bal : BlockAccessList) :
    blockAccessListOfJson (blockAccessListJson bal) = .ok bal :=
  array_listJson_of _ accountChangesOfJson_accountChangesJson bal

namespace BlockRecord

/-- A retained list is returned exactly from Glamsterdam on, when it is present. -/
theorem retainedAccessList_eq_ok_iff {r : BlockRecord} {bal : BlockAccessList} :
    r.retainedAccessList = .ok bal ↔ .glamsterdam ≤ r.fork ∧ r.accessList = some bal := by
  unfold retainedAccessList
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hf
    exact absurd hf (Nat.not_le_of_lt h)
  · rename_i h
    have hf : .glamsterdam ≤ r.fork := Nat.le_of_not_lt h
    cases r.accessList <;> simp [hf]

/-- A JSON answer is exactly the JSON form of an available list from Glamsterdam. -/
theorem blockAccessList_eq_ok_iff {r : BlockRecord} {j : Json} :
    r.blockAccessList = .ok j ↔ ∃ bal, .glamsterdam ≤ r.fork ∧
      r.accessList = some bal ∧ j = blockAccessListJson bal := by
  unfold blockAccessList
  rw [map_ok_iff]
  constructor
  · rintro ⟨bal, hb, hj⟩
    exact ⟨bal, (retainedAccessList_eq_ok_iff.mp hb).1,
      (retainedAccessList_eq_ok_iff.mp hb).2, hj.symm⟩
  · rintro ⟨bal, hf, hb, hj⟩
    exact ⟨bal, retainedAccessList_eq_ok_iff.mpr ⟨hf, hb⟩, hj.symm⟩

/-- A raw answer is exactly an encoding of an available list from Glamsterdam. -/
theorem rawBlockAccessList_eq_ok_iff {r : BlockRecord} {raw : ByteArray} :
    r.rawBlockAccessList = .ok raw ↔ ∃ bal, .glamsterdam ≤ r.fork ∧
      r.accessList = some bal ∧ Codec.encode bal = .ok raw := by
  unfold rawBlockAccessList
  rw [bind_ok_iff]
  constructor
  · rintro ⟨bal, hb, he⟩
    exact ⟨bal, (retainedAccessList_eq_ok_iff.mp hb).1,
      (retainedAccessList_eq_ok_iff.mp hb).2, mapError_ok_iff.mp he⟩
  · rintro ⟨bal, hf, hb, he⟩
    exact ⟨bal, retainedAccessList_eq_ok_iff.mpr ⟨hf, hb⟩, mapError_ok_iff.mpr he⟩

/-- Decoding a successful raw answer recovers the retained list. -/
theorem decode_of_rawBlockAccessList_eq_ok {r : BlockRecord} {raw : ByteArray}
    (h : r.rawBlockAccessList = .ok raw) :
    ∃ bal, r.retainedAccessList = .ok bal ∧ Codec.encode bal = .ok raw ∧
      Codec.decode raw = .ok bal := by
  obtain ⟨bal, hb, he⟩ := bind_ok_iff.mp h
  have he := mapError_ok_iff.mp he
  exact ⟨bal, hb, he, Codec.decode_encode he⟩

/-- The JSON and RLP answers both read back as the retained list of the record. -/
theorem blockAccessList_forms {r : BlockRecord} {j : Json} {raw : ByteArray}
    (hj : r.blockAccessList = .ok j) (hr : r.rawBlockAccessList = .ok raw) :
    ∃ bal, r.accessList = some bal ∧ blockAccessListOfJson j = .ok bal ∧
      Codec.decode raw = .ok bal := by
  obtain ⟨bal, hb, -, hd⟩ := decode_of_rawBlockAccessList_eq_ok hr
  have hj : j = blockAccessListJson bal := by
    unfold blockAccessList at hj
    rw [hb] at hj
    exact (Except.ok.inj hj).symm
  exact ⟨bal, (retainedAccessList_eq_ok_iff.mp hb).2,
    hj ▸ blockAccessListOfJson_blockAccessListJson bal, hd⟩

/-- A block before Glamsterdam is rejected before its retained list is read. -/
theorem retainedAccessList_of_lt {r : BlockRecord} (h : r.fork < .glamsterdam) :
    r.retainedAccessList =
      .error (resourceNotFound.toRpcError (some "block predates Amsterdam")) := by
  simp [retainedAccessList, h]

/-- From Glamsterdam, an unavailable list has the pruning error of the source. -/
theorem retainedAccessList_pruned {r : BlockRecord} (hf : .glamsterdam ≤ r.fork)
    (h : r.accessList = none) :
    r.retainedAccessList = .error (prunedHistoryUnavailable.toRpcError none) := by
  have hpre : ¬r.fork < .glamsterdam := Nat.not_lt_of_ge hf
  simp [retainedAccessList, hpre, h]

end BlockRecord

namespace ChainView

/-- The JSON RPC name dispatches a successfully read block parameter to its view method. -/
theorem dispatchMethod_blockAccessList {v : ChainView} {j : Json} {p : BlockParam}
    (hp : blockNumberOrTagOrHash "block" j = .ok p) :
    v.dispatchMethod "eth_getBlockAccessList" [j] = v.blockAccessList p := by
  change ((blockNumberOrTagOrHash "block" j).mapError RpcError.invalidParams >>=
    v.blockAccessList) = _
  rw [hp]
  rfl

/-- The raw RPC name writes the bytes returned by its view method as hexadecimal data. -/
theorem dispatchMethod_rawBlockAccessList {v : ChainView} {j : Json} {p : BlockParam}
    (hp : blockNumberOrTagOrHash "block" j = .ok p) :
    v.dispatchMethod "debug_getRawBlockAccessList" [j] =
      (fun raw => dataJson raw.data.toList) <$> v.rawBlockAccessList p := by
  change ((blockNumberOrTagOrHash "block" j).mapError RpcError.invalidParams >>= fun p =>
    (fun raw => dataJson raw.data.toList) <$> v.rawBlockAccessList p) = _
  rw [hp]
  rfl

/-- The JSON method answers `null` for `pending`, even if the view has a pending record. -/
@[simp] theorem blockAccessList_pending (v : ChainView) :
    v.blockAccessList (.tag .pending) = .ok .null := rfl

/-- A non-pending query uses the existing block resolver before reading a retained list. -/
theorem blockAccessList_of_ne {v : ChainView} {p : BlockParam} (hp : p ≠ .tag .pending) :
    v.blockAccessList p = v.resolve p >>= fun
      | none => .ok .null
      | some r => r.blockAccessList := by
  unfold blockAccessList
  split
  · exact absurd rfl hp
  · rfl

/-- A successful non-pending JSON query names either no block or the record supplying its list. -/
theorem blockAccessList_eq_ok_iff {v : ChainView} {p : BlockParam} {j : Json}
    (hp : p ≠ .tag .pending) :
    v.blockAccessList p = .ok j ↔
      (v.resolve p = .ok none ∧ j = .null) ∨
      ∃ r bal, v.resolve p = .ok (some r) ∧ .glamsterdam ≤ r.fork ∧
        r.accessList = some bal ∧ j = blockAccessListJson bal := by
  rw [blockAccessList_of_ne hp, bind_ok_iff]
  constructor
  · rintro ⟨found, hr, hj⟩
    cases found with
    | none => exact .inl ⟨hr, (Except.ok.inj hj).symm⟩
    | some r =>
      obtain ⟨bal, hf, hb, hj⟩ := BlockRecord.blockAccessList_eq_ok_iff.mp hj
      exact .inr ⟨r, bal, hr, hf, hb, hj⟩
  · rintro (⟨hr, rfl⟩ | ⟨r, bal, hr, hf, hb, hj⟩)
    · exact ⟨none, hr, rfl⟩
    · exact ⟨some r, hr, BlockRecord.blockAccessList_eq_ok_iff.mpr ⟨bal, hf, hb, hj⟩⟩

/-- A successful raw query encodes the retained list of the record that the resolver selects. -/
theorem rawBlockAccessList_eq_ok_iff {v : ChainView} {p : BlockParam} {raw : ByteArray} :
    v.rawBlockAccessList p = .ok raw ↔ ∃ r bal,
      v.resolve p = .ok (some r) ∧ .glamsterdam ≤ r.fork ∧
        r.accessList = some bal ∧ Codec.encode bal = .ok raw := by
  change v.ofBlockOrPruned p BlockRecord.rawBlockAccessList = .ok raw ↔ _
  rw [ofBlockOrPruned_eq_ok]
  constructor
  · rintro ⟨r, hr, hraw⟩
    obtain ⟨bal, hf, hb, he⟩ := BlockRecord.rawBlockAccessList_eq_ok_iff.mp hraw
    exact ⟨r, bal, hr, hf, hb, he⟩
  · rintro ⟨r, bal, hr, hf, hb, he⟩
    exact ⟨r, hr, BlockRecord.rawBlockAccessList_eq_ok_iff.mpr ⟨bal, hf, hb, he⟩⟩

/-- A successful query for a known non-pending block reads that block's retained list. -/
theorem blockAccessList_of_resolve {v : ChainView} {p : BlockParam} {r : BlockRecord}
    (hp : p ≠ .tag .pending) (hr : v.resolve p = .ok (some r)) :
    v.blockAccessList p = r.blockAccessList := by
  unfold blockAccessList
  split
  · exact absurd rfl hp
  · simp [hr, bind, Except.bind]

/-- For a non-pending query, both answers read back as the retained list of the resolved block. -/
theorem blockAccessList_forms {v : ChainView} {p : BlockParam} {j : Json} {raw : ByteArray}
    (hp : p ≠ .tag .pending) (hj : v.blockAccessList p = .ok j)
    (hr : v.rawBlockAccessList p = .ok raw) :
    ∃ r bal, v.resolve p = .ok (some r) ∧ r.accessList = some bal ∧
      blockAccessListOfJson j = .ok bal ∧ Codec.decode raw = .ok bal := by
  obtain ⟨r, hresolve, hraw⟩ := ofBlockOrPruned_eq_ok.mp hr
  rw [blockAccessList_of_resolve hp hresolve] at hj
  obtain ⟨bal, hb, hjson, hd⟩ := r.blockAccessList_forms hj hraw
  exact ⟨r, bal, hresolve, hb, hjson, hd⟩

/-- In a valid view, a retained list of a canonical block after the lowest hashes to its header. -/
theorem Valid.accessList_hash {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) (hf : .glamsterdam ≤ v.canonical[i + 1].fork)
    {bal : BlockAccessList} (hb : v.canonical[i + 1].accessList = some bal) :
    BlockAccessList.hash bal = .ok (v.canonical[i + 1].block.header.blockAccessListHash hf) := by
  obtain ⟨hst, result, hbody, -, -, hkept⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  -- The transition and the record ran the same body.
  obtain rfl : run.body = result := Except.ok.inj (run.bodyOk.symm.trans hbody)
  obtain ⟨_, -, hout, -⟩ := runBody_eq_ok.mp hbody
  -- The builder computes the list hash, and the output check equates it with the header.
  obtain ⟨value, hvalue, hhash⟩ := applyBody_accessListHash hout hf
  have hheader := accessListHash_of_outputChecks hf run.outputChecksOk
  have heq : value = v.canonical[i + 1].block.header.blockAccessListHash hf :=
    Option.some.inj (hvalue.symm.trans hheader)
  rw [← hkept bal hb, heq] at hhash
  exact hhash

/-- A retained list of an executed canonical block passes the order, uniqueness and size checks. -/
theorem Valid.check_accessList {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) (hf : .glamsterdam ≤ v.canonical[i + 1].fork)
    {bal : BlockAccessList} (hb : v.canonical[i + 1].accessList = some bal) :
    BlockAccessList.check v.canonical[i + 1].fork bal
      v.canonical[i + 1].block.header.gasLimit = .ok () := by
  obtain ⟨-, result, hbody, -, -, hkept⟩ := hv.follows i hi
  obtain ⟨hashes, -, hout, -⟩ := runBody_eq_ok.mp hbody
  obtain ⟨run, hOutput⟩ := applyBody_steps hout
  have hcheck := (accessListHashOf_eq_ok run.accessListHashOk hf).1
  -- The builder of the output is the builder after the requests.
  rw [show run.requested.accessListBuilder = result.output.body.accessListBuilder by rw [hOutput],
    ← hkept bal hb]
    at hcheck
  exact hcheck

/-- A valid executed canonical block with a retained list has both answers, bound to its header. -/
theorem Valid.blockAccessList_answers {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- Take the block parameter.
    {p : BlockParam}
    -- The parameter is not the pending tag.
    (hne : p ≠ .tag .pending)
    -- The position `i + 1` is a canonical block after the lowest.
    {i : Nat} (hi : i + 1 < v.canonical.length)
    -- The parameter resolves to that block.
    (hp : v.resolve p = .ok (some v.canonical[i + 1]))
    -- The fork of that block is Glamsterdam or later, and `bal` is an access list.
    (hf : .glamsterdam ≤ v.canonical[i + 1].fork) {bal : BlockAccessList}
    -- The block retains the list `bal`.
    (hb : v.canonical[i + 1].accessList = some bal) :
    -- Some bytes `raw` exist, and the JSON getter answers with the JSON form of `bal`.
    ∃ raw, v.blockAccessList p = .ok (blockAccessListJson bal) ∧
      -- The raw getter answers with `raw`.
      v.rawBlockAccessList p = .ok raw ∧
      -- The bytes `raw` decode to `bal`.
      Codec.decode raw = .ok bal ∧
      -- The hash of `raw` is the access-list hash in the header of the block.
      keccak256 raw = v.canonical[i + 1].block.header.blockAccessListHash hf := by
  have hhash := hv.accessList_hash hi hf hb
  -- The checked transition already computed these same RLP bytes, so encoding succeeds.
  unfold BlockAccessList.hash at hhash
  obtain ⟨raw, he, hk⟩ := bind_ok_iff.mp hhash
  refine ⟨raw, ?_, ?_, Codec.decode_encode he, Except.ok.inj hk⟩
  · rw [blockAccessList_of_resolve hne hp]
    exact BlockRecord.blockAccessList_eq_ok_iff.mpr ⟨bal, hf, hb, rfl⟩
  · apply ofBlockOrPruned_eq_ok.mpr
    exact ⟨v.canonical[i + 1], hp,
      BlockRecord.rawBlockAccessList_eq_ok_iff.mpr ⟨bal, hf, hb, he⟩⟩

/-- The dispatched replies recover a checked retained list whose raw bytes hash to its header. -/
theorem Valid.dispatchMethod_blockAccessList_answers {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- Take the JSON parameter and the block parameter.
    {j : Json} {p : BlockParam}
    -- The JSON parameter reads as the block number, tag or hash `p`.
    (hj : blockNumberOrTagOrHash "block" j = .ok p)
    -- The parameter is not the pending tag.
    (hne : p ≠ .tag .pending)
    -- The position `i + 1` is a canonical block after the lowest.
    {i : Nat} (hi : i + 1 < v.canonical.length)
    -- The parameter resolves to that block.
    (hp : v.resolve p = .ok (some v.canonical[i + 1]))
    -- The fork of that block is Glamsterdam or later, and `bal` is an access list.
    (hf : .glamsterdam ≤ v.canonical[i + 1].fork) {bal : BlockAccessList}
    -- The block retains the list `bal`.
    (hb : v.canonical[i + 1].accessList = some bal) :
    -- Some bytes `raw` exist, and the JSON method answers with the JSON form of `bal`.
    ∃ raw, v.dispatchMethod "eth_getBlockAccessList" [j] = .ok (blockAccessListJson bal) ∧
      -- The raw method answers with `raw` as hex data.
      v.dispatchMethod "debug_getRawBlockAccessList" [j] = .ok (dataJson raw.data.toList) ∧
      -- The JSON reader recovers `bal` from its JSON form.
      blockAccessListOfJson (blockAccessListJson bal) = .ok bal ∧
      -- The bytes `raw` decode to `bal`.
      Codec.decode raw = .ok bal ∧
      -- The list `bal` passes the order, uniqueness and size checks of the fork of the block.
      BlockAccessList.check v.canonical[i + 1].fork bal
        v.canonical[i + 1].block.header.gasLimit = .ok () ∧
      -- The hash of `raw` is the access-list hash in the header of the block.
      keccak256 raw = v.canonical[i + 1].block.header.blockAccessListHash hf := by
  obtain ⟨raw, hjson, hraw, hdecode, hhash⟩ := hv.blockAccessList_answers hne hi hp hf hb
  refine ⟨raw, ?_, ?_, blockAccessListOfJson_blockAccessListJson bal, hdecode,
    hv.check_accessList hi hf hb, hhash⟩
  · rw [dispatchMethod_blockAccessList hj]
    exact hjson
  · rw [dispatchMethod_rawBlockAccessList hj, hraw]
    rfl

/-- A raw answer for a checked canonical block hashes to that block's header field. -/
theorem Valid.rawBlockAccessList_hash {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BlockParam} {i : Nat} (hi : i + 1 < v.canonical.length)
    (hp : v.resolve p = .ok (some v.canonical[i + 1]))
    (hf : .glamsterdam ≤ v.canonical[i + 1].fork) {raw : ByteArray}
    (hr : v.rawBlockAccessList p = .ok raw) :
    keccak256 raw = v.canonical[i + 1].block.header.blockAccessListHash hf := by
  obtain ⟨r, hresolve, hraw⟩ := ofBlockOrPruned_eq_ok.mp hr
  obtain rfl : v.canonical[i + 1] = r := Option.some.inj (Except.ok.inj (hp.symm.trans hresolve))
  obtain ⟨bal, hb, he, -⟩ := BlockRecord.decode_of_rawBlockAccessList_eq_ok hraw
  have hk := hv.accessList_hash hi hf (BlockRecord.retainedAccessList_eq_ok_iff.mp hb).2
  unfold BlockAccessList.hash at hk
  obtain ⟨encoded, hencoded, hhash⟩ := bind_ok_iff.mp hk
  -- The codec is deterministic, so these are the bytes that the getter returned.
  obtain rfl : raw = encoded := Except.ok.inj (he.symm.trans hencoded)
  exact Except.ok.inj hhash

/-- Pruning access lists at some block numbers keeps a view valid, with the same seal check. -/
theorem Valid.pruneAccessLists {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    (numbers : List Nat) : (v.pruneAccessLists numbers).Valid checkSeal := by
  let prune := fun r : BlockRecord =>
    if r.block.header.number ∈ numbers then { r with accessList := none } else r
  -- Pruning changes only the retained access list of a record.
  have either (r : BlockRecord) : prune r = r ∨ prune r = { r with accessList := none } := by
    unfold prune
    split <;> simp
  have post (r : BlockRecord) : (prune r).postState = r.postState := by
    rcases either r with e | e <;> rw [e]
  have recent : BlockRecord.recent ∘ prune = BlockRecord.recent := by
    funext r
    simp only [Function.comp_apply, prune]
    split <;> rfl
  have low : (v.pruneAccessLists numbers).lowest = prune v.lowest := List.head_map _
  have top : (v.pruneAccessLists numbers).head = prune v.head := List.getLast_map _
  refine { hash := ?_, fork := ?_, history := ?_, lowest := ?_, follows := ?_, pending := ?_ }
  · intro a ha
    change a ∈ v.canonical.map prune ++ v.side.map prune at ha
    rw [← List.map_append] at ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rcases either r with e | e <;> rw [e] <;> exact hv.hash r hr
  · intro a ha
    change a ∈ (v.pruneAccessLists numbers).lowest :: v.side.map prune at ha
    rw [low, ← List.map_cons] at ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rcases either r with e | e <;> rw [e] <;> exact hv.fork r hr
  · rw [low]
    rcases either v.lowest with e | e <;> rw [e] <;> exact hv.history
  · rw [low]
    rcases either v.lowest with e | e <;> rw [e] <;> exact hv.lowest
  · intro i hi
    have hi' : i + 1 < v.canonical.length := by simpa [ChainView.pruneAccessLists] using hi
    obtain ⟨hs, result, hr, hreceipts, hlogs, hbal⟩ := hv.follows i hi'
    have canonical : (v.pruneAccessLists numbers).canonical = v.canonical.map prune := rfl
    have chain : (v.pruneAccessLists numbers).chainAt i (by omega) = v.chainAt i (by omega) := by
      unfold ChainView.chainAt
      simp only [canonical, List.getElem_map, post, ← List.map_take, List.map_map, recent]
      rfl
    have next : (v.pruneAccessLists numbers).canonical[i + 1] = prune v.canonical[i + 1] :=
      List.getElem_map ..
    rw [chain, next]
    rcases either v.canonical[i + 1] with e | e <;> rw [e]
    · exact ⟨hs, result, hr, hreceipts, hlogs, hbal⟩
    · exact ⟨hs, result, hr, hreceipts, hlogs, fun bal hb => by cases hb⟩
  · intro p hp
    change v.pending.map prune = some p at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [top]
    rcases either q with e | e <;> rcases either v.head with e' | e' <;> rw [e, e'] <;>
      exact hv.pending q hq

end ChainView

end EthLib.Execution.Rpc
