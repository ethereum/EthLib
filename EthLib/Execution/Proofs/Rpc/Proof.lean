module

public import EthLib.Execution.Rpc.Proof
public import EthLib.Execution.Proofs.Rpc.Account
public import EthLib.Execution.Proofs.Rpc.Base
public import EthLib.Execution.Proofs.Rpc.View
public import EthLib.Execution.Proofs.State.AccountProofOfState
import EthLib.Base.Proofs.ByteOrder
import ToMathlib.Data.ByteArray
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-!
# Proofs: the answer of `eth_getProof`

The answer agrees with the account queries at the same block.

At a canonical block of a valid view, the answer passes the check.

The check is against the state root of the header.

The reader of answers reads back what the writer writes, for a nonce below `2^64`.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.State (AccountProof StorageKey StorageProof State StorageMap EMPTY_ACCOUNT)
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- A number below `16 ^ k` has at most `k` hex digits, when `k` is positive. -/
private theorem toDigits_length_le {k : Nat} (hk : 0 < k) (n : Nat) (hn : n < 16 ^ k) :
    (Nat.toDigits 16 n).length ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 16)]
    split
    · simp only [List.length_singleton]; omega
    · rename_i h16
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · omega
        · simp at hn; omega
        · omega
      have := ih (n / 16) (by omega) (k := k - 1) (by omega) (by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        calc n < 16 ^ k := hn
          _ = 16 ^ (k - 1) * 16 := by rw [← Nat.pow_succ]; congr 1; omega)
      simp only [List.length_append, List.length_singleton]
      omega

/-- The reader of slots reads back the key that the writer writes as a quantity. -/
theorem bytesMax32_quantityJson (what : String) (key : Bytes32) :
    bytesMax32 what (quantityJson (ByteOrder.ofBE key.toList)) = .ok key := by
  have hv : (ByteOrder.toBE 32 (ByteOrder.ofBE key.toList)).toList = key.toList :=
    ByteOrder.toList_toBE_ofBE_of_length (by simp)
  have hlt : ByteOrder.ofBE key.toList < 16 ^ 64 := by
    have h2 := ByteOrder.ofBE_lt key.toList
    rw [Vector.length_toList] at h2
    exact lt_of_lt_of_eq h2 (by decide)
  obtain ⟨hall, hval, -⟩ := toDigits_hex (ByteOrder.ofBE key.toList)
  simp only [digitValue] at hval
  have hascii : ∀ c ∈ Nat.toDigits 16 (ByteOrder.ofBE key.toList), c.val ≤ 0x7F := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := hall c hc
    exact (asciiHexValue_digitChar d hd).2
  have hlen := toDigits_length_le (by decide : 0 < 64) _ hlt
  unfold bytesMax32 quantityJson
  rw [hexDigits_ascii _ _ hascii]
  simp only [bind, Except.bind]
  have hsize : (List.map (fun c => c.val.toUInt8)
      (Nat.toDigits 16 (ByteOrder.ofBE key.toList))).toByteArray.size ≤ 64 := by simpa using hlen
  rw [ite_eq_right (by omega), forIn_eq_forIn_toList]
  have hdata : (List.map (fun c => c.val.toUInt8)
      (Nat.toDigits 16 (ByteOrder.ofBE key.toList))).toByteArray.data.toList =
      List.map (fun c => c.val.toUInt8) (Nat.toDigits 16 (ByteOrder.ofBE key.toList)) := by simp
  rw [hdata, forIn_hex, hval]
  · simp only [pure, Except.pure, Except.ok.injEq]
    exact Vector.toList_inj.mp hv
  · intro c hc s
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d, hd, rfl⟩ := hall c' hc'
    rw [(asciiHexValue_digitChar d hd).1]
    rfl

/-- The digits of a number written as a quantity are those of its base-16 form, in ASCII. -/
private theorem hexDigits_quantityJson (what : String) (n : Nat) :
    hexDigits what (quantityJson n) =
      .ok ((Nat.toDigits 16 n).map fun c => c.val.toUInt8).toByteArray := by
  obtain ⟨hall, -, -⟩ := toDigits_hex n
  unfold quantityJson
  refine hexDigits_ascii _ _ fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := hall c hc
  exact (asciiHexValue_digitChar d hd).2

/-- The reader of answer keys reads back the key that the writer writes.

A key written as a number must be below `16^63`, so that it has at most 63 hex digits. -/
theorem answerKey_storageKeyJson (what : String) {key : StorageKey}
    (h : key.asBytes = true ∨ ByteOrder.ofBE key.slot.toList < 16 ^ 63) :
    answerKey what (storageKeyJson key) = .ok key := by
  obtain ⟨slot, asBytes⟩ := key
  unfold answerKey storageKeyJson
  cases asBytes with
  | true =>
    -- Written as 32 bytes, the key has 64 digits.
    simp only [↓reduceIte, bytesMax32_dataJson, bind, Except.bind]
    unfold dataJson
    rw [hexDigits_hexString]
    simp [byteHexDigits, pure, Except.pure, List.map_const']
  | false =>
    -- Written as a number below `16^63`, the key has at most 63 digits, and reads as a quantity.
    simp only [Bool.false_eq_true, false_or, ↓reduceIte] at h ⊢
    have hlen := toDigits_length_le (by decide : 0 < 63) _ h
    have hbits : ByteOrder.ofBE slot.toList < 2 ^ 256 := Nat.lt_of_lt_of_le h (by decide)
    have hsize : ¬(((Nat.toDigits 16 (ByteOrder.ofBE slot.toList)).map
        fun c => c.val.toUInt8).toByteArray.size = 64) := by
      simp only [List.size_toByteArray, List.length_map]
      omega
    simp only [bytesMax32_quantityJson, hexDigits_quantityJson, bind, Except.bind, hsize,
      ↓reduceIte, quantity_toDigits _ hbits, pure, Except.pure]

/-- The fields of an object of distinct names and values other than `null` find each pair. -/
private theorem lookup_fields_mkObj {pairs : List (String × Lean.Json)} (what : String)
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (hnn : ∀ p ∈ pairs, p.2.isNull = false) :
    ∃ fs, fields what (Lean.Json.mkObj pairs) = .ok fs ∧
      ∀ k v, (k, v) ∈ pairs → fs.lookup k = some v := by
  obtain ⟨fs, hfs, hperm⟩ := fields_mkObj what distinct hnn
  have hd : fs.Pairwise fun a b => a.1 ≠ b.1 :=
    (hperm.pairwise_iff fun h e => h e.symm).mpr distinct
  exact ⟨fs, hfs, fun k v h => lookup_of_mem hd (hperm.mem_iff.mpr h)⟩

/-- The reader of proof nodes reads back the nodes that the writer writes. -/
private theorem proofNodes_proofNodesJson (what : String) (nodes : List ByteArray) :
    proofNodes what (proofNodesJson nodes) = .ok nodes := by
  unfold proofNodes proofNodesJson
  rw [array_listJson]
  induction nodes with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.mapM_cons]
    have h : bytes what (dataJson n.toList) = .ok n := by
      unfold dataJson
      rw [bytes_hexString]
      congr 1
      exact ByteArray.ext (by simp [ByteArray.toList_eq_toList_data])
    rw [h, ih]
    rfl

/-- The reader of one slot of an answer reads back what the writer writes. -/
private theorem storageProofOfJson_storageProofJson {s : StorageProof}
    (hkey : s.key.asBytes = true ∨ ByteOrder.ofBE s.key.slot.toList < 16 ^ 63) :
    storageProofOfJson (storageProofJson s) = .ok s := by
  obtain ⟨fs, hfs, hl⟩ := lookup_fields_mkObj "slot" (pairs := [
    ("key", storageKeyJson s.key), ("value", quantityJson s.value.toNat),
    ("proof", proofNodesJson s.proof)]) (by simp)
    (by
      cases hb : s.key.asBytes <;>
        simp [Base.Toolchain.Json.isNull_eq, storageKeyJson, hb, quantityJson, proofNodesJson,
          listJson, dataJson])
  -- The writer writes the three properties of the schema, and no other.
  have honly : onlyKeys "slot" storageProofKeys (Lean.Json.mkObj [
      ("key", storageKeyJson s.key), ("value", quantityJson s.value.toNat),
      ("proof", proofNodesJson s.proof)]) = .ok () :=
    onlyKeys_mkObj "slot" (by simp) (by simp [storageProofKeys])
  have f1 : field "slot" fs "key" = .ok (storageKeyJson s.key) :=
    field_eq_ok_iff.mpr (hl "key" _ (by simp))
  have f2 : field "slot" fs "value" = .ok (quantityJson s.value.toNat) :=
    field_eq_ok_iff.mpr (hl "value" _ (by simp))
  have f3 : field "slot" fs "proof" = .ok (proofNodesJson s.proof) :=
    field_eq_ok_iff.mpr (hl "proof" _ (by simp))
  unfold storageProofOfJson
  rw [storageProofJson, hfs]
  simp only [bind, Except.bind, honly, f1, f2, f3, answerKey_storageKeyJson _ hkey,
    quantity_toDigits _ (bits := 256) (by simpa using s.value.isLt), proofNodes_proofNodesJson]
  simp [pure, Except.pure]

/-- The reader of the slots of an answer reads back the slots that the writer writes. -/
private theorem array_storageProofOfJson (what : String) {l : List StorageProof}
    (hkeys : ∀ s ∈ l, s.key.asBytes = true ∨ ByteOrder.ofBE s.key.slot.toList < 16 ^ 63) :
    array what storageProofOfJson (listJson storageProofJson l) = .ok l := by
  rw [array_listJson]
  induction l with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.mapM_cons]
    rw [ih fun s hs => hkeys s (List.mem_cons_of_mem _ hs),
      storageProofOfJson_storageProofJson (hkeys s List.mem_cons_self)]
    rfl

/-- The reader of answers reads back what the writer writes, for a nonce below `2^64`.

Each key written as a number must also be below `16^63`. -/
theorem accountProofOfJson_accountProofJson {p : AccountProof} (hnonce : p.nonce < 2 ^ 64)
    (hkeys : ∀ s ∈ p.storageProof,
      s.key.asBytes = true ∨ ByteOrder.ofBE s.key.slot.toList < 16 ^ 63) :
    accountProofOfJson (accountProofJson p) = .ok p := by
  obtain ⟨fs, hfs, hl⟩ := lookup_fields_mkObj "answer" (pairs := [
    ("address", dataJson p.address.toList), ("accountProof", proofNodesJson p.accountProof),
    ("balance", quantityJson p.balance.toNat), ("codeHash", dataJson p.codeHash.toList),
    ("nonce", quantityJson p.nonce), ("storageHash", dataJson p.storageHash.toList),
    ("storageProof", listJson storageProofJson p.storageProof)]) (by simp)
    (by simp [Base.Toolchain.Json.isNull_eq, quantityJson, proofNodesJson, listJson, dataJson])
  -- The writer writes the seven properties of the schema, and no other.
  have honly : onlyKeys "answer" accountProofKeys (Lean.Json.mkObj [
        ("address", dataJson p.address.toList), ("accountProof", proofNodesJson p.accountProof),
        ("balance", quantityJson p.balance.toNat), ("codeHash", dataJson p.codeHash.toList),
        ("nonce", quantityJson p.nonce), ("storageHash", dataJson p.storageHash.toList),
        ("storageProof", listJson storageProofJson p.storageProof)]) = .ok () :=
    onlyKeys_mkObj "answer" (by simp) (by simp [accountProofKeys])
  have f1 : field "answer" fs "address" = .ok (dataJson p.address.toList) :=
    field_eq_ok_iff.mpr (hl "address" _ (by simp))
  have f2 : field "answer" fs "accountProof" = .ok (proofNodesJson p.accountProof) :=
    field_eq_ok_iff.mpr (hl "accountProof" _ (by simp))
  have f3 : field "answer" fs "balance" = .ok (quantityJson p.balance.toNat) :=
    field_eq_ok_iff.mpr (hl "balance" _ (by simp))
  have f4 : field "answer" fs "codeHash" = .ok (dataJson p.codeHash.toList) :=
    field_eq_ok_iff.mpr (hl "codeHash" _ (by simp))
  have f5 : field "answer" fs "nonce" = .ok (quantityJson p.nonce) :=
    field_eq_ok_iff.mpr (hl "nonce" _ (by simp))
  have f6 : field "answer" fs "storageHash" = .ok (dataJson p.storageHash.toList) :=
    field_eq_ok_iff.mpr (hl "storageHash" _ (by simp))
  have f7 : field "answer" fs "storageProof" = .ok (listJson storageProofJson p.storageProof) :=
    field_eq_ok_iff.mpr (hl "storageProof" _ (by simp))
  unfold accountProofOfJson
  rw [accountProofJson, hfs]
  simp only [bind, Except.bind, honly, f1, f2, f3, f4, f5, f6, f7, proofNodes_proofNodesJson,
    array_storageProofOfJson _ hkeys, quantity_toDigits _ hnonce,
    quantity_toDigits _ (bits := 256) (by simpa using p.balance.isLt)]
  unfold dataJson
  simp only [fixedBytes_hexString, address]
  simp [pure, Except.pure]

/-- A slot of an answer with a key outside the `StorageProof` schema is rejected. -/
theorem storageProofOfJson_unknown_key {kvs : Std.TreeMap.Raw String Lean.Json compare}
    {name : String} {value : Lean.Json} (hmem : (name, value) ∈ kvs.toList)
    (hk : name ∉ storageProofKeys) (s : StorageProof) : storageProofOfJson (.obj kvs) ≠ .ok s := by
  obtain ⟨e, he⟩ := onlyKeys_rejects "slot" hmem hk
  intro hs
  simp [storageProofOfJson, he, bind, Except.bind] at hs

/-- An answer with a key outside the `AccountProof` schema is rejected. -/
theorem accountProofOfJson_unknown_key {kvs : Std.TreeMap.Raw String Lean.Json compare}
    {name : String} {value : Lean.Json} (hmem : (name, value) ∈ kvs.toList)
    (hk : name ∉ accountProofKeys) (p : AccountProof) : accountProofOfJson (.obj kvs) ≠ .ok p := by
  obtain ⟨e, he⟩ := onlyKeys_rejects "answer" hmem hk
  intro hp
  simp [accountProofOfJson, he, bind, Except.bind] at hp

/-- The word of the storage map that the state gives is the word that the proof reads. -/
private theorem getD_storage (state : State) (a : Address) (key : Bytes32) :
    (state.storage.getD a ∅).getD key 0 = state.getStorage a key := by
  unfold State.getStorage StorageMap.slot
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases state.storage[a]? <;> simp

/-- The fields of a built answer: the address, the account fields and the keys in order. -/
private theorem ofState_spec {hash : ByteArray → Hash32} {state : State} {a : Address}
    -- Take the requested keys and the answer.
    {keys : List StorageKey} {answer : AccountProof}
    -- The answer is the one that the state builds for the address and the keys.
    (hp : AccountProof.ofState hash state a keys = .ok answer) :
    -- The answer gives the requested address.
    answer.address = a ∧
      -- Its nonce is that of the account, or 0 when the state has no account at the address.
      answer.nonce = (state.accounts[a]?.getD EMPTY_ACCOUNT).nonce ∧
      -- Its balance is that of the account, or 0 when the state has no account at the address.
      answer.balance = (state.accounts[a]?.getD EMPTY_ACCOUNT).balance ∧
      -- Its slots give the requested keys, in order.
      answer.storageProof.map (·.key) = keys ∧
      -- When the state has an account at the address, the next fact holds.
      (state.accounts[a]?.isSome = true →
        -- The words of the slots are those of the storage at the keys, in order.
        answer.storageProof.map (·.value) = keys.map fun key => state.getStorage a key.slot) ∧
      -- When the state has no account at the address, the next facts hold.
      (state.accounts[a]? = none →
        -- The code hash and the storage root of the answer are zero.
        answer.codeHash = Vector.replicate 32 0 ∧ answer.storageHash = Vector.replicate 32 0 ∧
          -- Each slot has the word zero and no proof node.
          ∀ s ∈ answer.storageProof, s.value = 0 ∧ s.proof = []) := by
  unfold AccountProof.ofState at hp
  obtain ⟨_, _, hp⟩ := bind_ok_iff.mp hp
  obtain ⟨_, _, hp⟩ := bind_ok_iff.mp hp
  try dsimp only at hp
  rcases hs : state.accounts[a]? with _ | acc <;> rw [hs] at hp <;> dsimp only at hp
  · -- No account: the node fills the answer without reading the storage.
    obtain rfl := Except.ok.inj hp
    refine ⟨rfl, by simp [EMPTY_ACCOUNT], by simp [EMPTY_ACCOUNT], by simp [Function.comp_def],
      by simp,
      fun _ => ⟨rfl, rfl, ?_⟩⟩
    intro s hs'
    obtain ⟨key, -, rfl⟩ := List.mem_map.mp hs'
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, hp⟩ := bind_ok_iff.mp hp
    obtain ⟨_, _, hp⟩ := bind_ok_iff.mp hp
    obtain ⟨_, _, hp⟩ := bind_ok_iff.mp hp
    obtain ⟨sp, hsp, hp⟩ := bind_ok_iff.mp hp
    obtain rfl := Except.ok.inj hp
    refine ⟨rfl, rfl, rfl, ?_, fun _ => ?_, by simp⟩
    · rw [map_of_mapM_ok (q := id) ?_ hsp, List.map_id]
      intro x y hy
      obtain ⟨_, _, hy⟩ := bind_ok_iff.mp hy
      obtain rfl := Except.ok.inj hy
      rfl
    · rw [map_of_mapM_ok (q := fun key => (state.storage.getD a ∅).getD key.slot 0) ?_ hsp]
      · exact List.map_congr_left fun key _ => getD_storage state a key.slot
      intro x y hy
      obtain ⟨_, _, hy⟩ := bind_ok_iff.mp hy
      obtain rfl := Except.ok.inj hy
      rfl

/-- Success means that the answer echoes the request and the proof gives the same outcome. -/
theorem verifyAccountProofFor_eq_ok_iff {hash : ByteArray → Hash32} {stateRoot : Hash32}
    {a : Address} {keys : List StorageKey} {answer : AccountProof}
    {outcome : State.AccountOutcome} :
    verifyAccountProofFor hash stateRoot a keys answer = .ok outcome ↔
      answer.address = a ∧ answer.storageProof.map (·.key) = keys ∧
        answer.verify hash stateRoot = .ok outcome := by
  unfold verifyAccountProofFor
  split <;> rename_i ha
  · split <;> rename_i hk
    · cases answer.verify hash stateRoot <;> simp [ha, hk, Except.mapError]
    · simp [hk]
  · simp [ha]

/-- Failure names the first check that fails: the address, then the keys, then the proof. -/
theorem verifyAccountProofFor_eq_error_iff {hash : ByteArray → Hash32} {stateRoot : Hash32}
    {a : Address} {keys : List StorageKey} {answer : AccountProof} {error : ProofRequestError} :
    verifyAccountProofFor hash stateRoot a keys answer = .error error ↔
      (answer.address ≠ a ∧ error = .addressMismatch) ∨
      (answer.address = a ∧ answer.storageProof.map (·.key) ≠ keys ∧ error = .keysMismatch) ∨
      (answer.address = a ∧ answer.storageProof.map (·.key) = keys ∧
        ∃ e, answer.verify hash stateRoot = .error e ∧ error = .proof e) := by
  unfold verifyAccountProofFor
  split <;> rename_i ha
  · split <;> rename_i hk
    · cases answer.verify hash stateRoot <;> simp [ha, hk, Except.mapError, eq_comm]
    · simp [ha, hk, eq_comm]
  · simp [ha, eq_comm]

/-- Two errors with one code come from one constructor. -/
theorem ProofRequestError.code_injective (e₁ e₂ : ProofRequestError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  cases e₁ <;> cases e₂ <;> simp only [ProofRequestError.code] at h <;>
    first | rfl | simp at h | (rename_i e; cases e <;> simp [State.AccountProofError.code] at h)

/-- A request error never has the code of a proof error, so one Python class carries both. -/
theorem ProofRequestError.code_ne_proof (e : ProofRequestError) (r : Trie.ProofError) :
    e.code ≠ r.code := by
  cases e with
  | proof e => exact e.code_ne_proof r
  | _ => cases r <;> simp only [ProofRequestError.code, Trie.ProofError.code] <;> decide

/-- A request error never has the code of a trie error, so one Python class carries both. -/
theorem ProofRequestError.code_ne_trie (e : ProofRequestError) (r : Trie.TrieError) :
    e.code ≠ r.code := by
  cases e with
  | proof e => exact e.code_ne_trie r
  | _ => cases r <;> simp only [ProofRequestError.code, Trie.TrieError.code] <;> decide

/-- A request error never has the code of a range error, so one Python class carries both. -/
theorem ProofRequestError.code_ne_range (e : ProofRequestError) (r : Trie.RangeError) :
    e.code ≠ r.code := by
  cases e with
  | proof e => exact e.code_ne_range r
  | _ => cases r <;> simp only [ProofRequestError.code, Trie.RangeError.code] <;> decide

namespace ChainView

/-- When the proof query answers, a block resolves and the answer is that of the builder. -/
private theorem accountProof_eq_ok {v : ChainView} {a : Address} {keys : List StorageKey}
    {p : BlockParam} {answer : AccountProof} (h : v.accountProof a keys p = .ok answer) :
    ∃ r, v.resolve p = .ok (some r) ∧
      AccountProof.ofState keccak256 r.postState a keys = .ok answer := by
  unfold accountProof at h
  split at h
  · cases h
  obtain ⟨r, hr, hf⟩ := ofBlock_eq_ok.mp h
  refine ⟨r, hr, ?_⟩
  cases hx : AccountProof.ofState keccak256 r.postState a keys with
  | error e => rw [hx] at hf; cases hf
  | ok x => rw [hx] at hf; exact congrArg Except.ok (Except.ok.inj hf)

/-- A request with more storage keys than the limit gets code -32602, whatever its block. -/
theorem accountProof_tooManyKeys {v : ChainView} {a : Address} {keys : List StorageKey}
    (p : BlockParam) (h : maxProofKeys < keys.length) :
    v.accountProof a keys p =
      .error (RpcError.invalidParams s!"storage keys: more than {maxProofKeys}") := by
  simp [accountProof, h]

/-- A request with at most 1024 storage keys is served at its block, as the method requires. -/
theorem accountProof_of_le {v : ChainView} {a : Address} {keys : List StorageKey}
    (p : BlockParam) (h : keys.length ≤ 1024) :
    v.accountProof a keys p = v.ofBlock p fun r =>
      (AccountProof.ofState keccak256 r.postState a keys).mapError fun _ =>
        internalError.toRpcError (some "proof: the state has no proof") := by
  simp [accountProof, maxProofKeys, Nat.not_lt.mpr h]

/-- When the proof query answers, it agrees with the account queries of the same block. -/
theorem accountProof_agree {v : ChainView} {a : Address} {keys : List StorageKey}
    -- Take the block parameter and the answer.
    {p : BlockParam} {answer : AccountProof}
    -- The proof query answers `answer` at the block that `p` names.
    (h : v.accountProof a keys p = .ok answer) :
    -- Its balance and nonce are the answers of the balance and nonce queries.
    v.balance a p = .ok answer.balance ∧ v.nonce a p = .ok answer.nonce ∧
      -- It echoes the address and the keys, in order.
      answer.address = a ∧ answer.storageProof.map (·.key) = keys ∧
      -- The parameter resolves to a block record `r`.
      ∃ r, v.resolve p = .ok (some r) ∧
        -- When the state after that block has an account at the address, the next fact holds.
        (r.postState.accounts[a]?.isSome = true →
          -- The words of the answer are those of the one-key storage query, in order.
          keys.mapM (fun key => v.storageAt a key.slot p) =
            .ok (answer.storageProof.map (·.value))) := by
  obtain ⟨r, hr, hp⟩ := accountProof_eq_ok h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := ofState_spec hp
  refine ⟨ofBlock_eq_ok.mpr ⟨r, hr, ?_⟩, ofBlock_eq_ok.mpr ⟨r, hr, ?_⟩, h1, h4, r, hr,
    fun hsome => ?_⟩
  · rw [h3]
    simp [BlockRecord.account, State.getAccountOptional]
  · rw [h2]
    simp [BlockRecord.account, State.getAccountOptional]
  · rw [h5 hsome]
    exact mapM_eq_ok_map (g := fun (key : StorageKey) => r.postState.getStorage a key.slot)
      fun key _ =>
      ofBlock_eq_ok.mpr ⟨r, hr, rfl⟩

/-- For an address with no account after the block, the answer has zero hashes.

Each slot has the word zero and no proof node, whatever the storage of the state holds. -/
theorem accountProof_absent {v : ChainView} {a : Address} {keys : List StorageKey}
    {p : BlockParam} {answer : AccountProof} (h : v.accountProof a keys p = .ok answer)
    {r : BlockRecord} (hres : v.resolve p = .ok (some r))
    (hnone : r.postState.accounts[a]? = none) :
    answer.codeHash = Vector.replicate 32 0 ∧ answer.storageHash = Vector.replicate 32 0 ∧
      ∀ s ∈ answer.storageProof, s.value = 0 ∧ s.proof = [] := by
  obtain ⟨r', hr', hp⟩ := accountProof_eq_ok h
  have hrr : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hres))
  rw [hrr] at hp
  exact (ofState_spec hp).2.2.2.2.2 hnone

/-- Completeness: at a canonical block of a valid view, the answer passes the check. -/
theorem Valid.verify_accountProof {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- Take the block parameter and a block record.
    {p : BlockParam} {r : BlockRecord}
    -- The parameter resolves to the block of `r`.
    (hres : v.resolve p = .ok (some r))
    -- That block is on the canonical chain.
    (hr : r ∈ v.canonical)
    -- Take the address, the requested keys and the answer.
    {a : Address} {keys : List StorageKey} {answer : AccountProof}
    -- The proof query answers `answer` at that block.
    (h : v.accountProof a keys p = .ok answer) :
    -- Against the header's state root, the check gives the outcome of the state after the block.
    answer.verify keccak256 r.block.header.stateRoot =
        -- That outcome has the account present exactly when the state after the block has it.
        .ok (AccountProof.outcomeOfState r.postState a keys) ∨
      -- Or the search over the keys that the tries of the answer read returns a pair.
      ∃ pair, AccountProof.findAnswerCollision keccak256 r.postState a keys = some pair ∧
        -- That pair is two different keys with one hash.
        IsCollision keccak256 pair := by
  obtain ⟨r', hr', hp⟩ := accountProof_eq_ok h
  have hrr : r' = r := Option.some.inj (Except.ok.inj (hr'.symm.trans hres))
  rw [hrr] at hp
  exact AccountProof.verify_ofState (hv.stateRoot_eq hr) hp

/-- The answer of a node always passes the request check, so only the proof check can fail. -/
theorem verifyAccountProofFor_accountProof {v : ChainView} {a : Address}
    {keys : List StorageKey} {p : BlockParam} {answer : AccountProof}
    (h : v.accountProof a keys p = .ok answer) (hash : ByteArray → Hash32) (stateRoot : Hash32) :
    verifyAccountProofFor hash stateRoot a keys answer =
      (answer.verify hash stateRoot).mapError .proof := by
  -- The node returns the requested address and each key in order.
  obtain ⟨-, -, ha, hk, -⟩ := accountProof_agree h
  simp [verifyAccountProofFor, ha, hk]

end ChainView

end EthLib.Execution.Rpc
