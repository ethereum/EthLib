module

public import EthLib.Execution.Network.SnapRange
public import EthLib.Execution.Network.SnapServing
public import EthLib.Execution.Proofs.Trie.RangeComplete
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.List
import EthLib.Execution.Proofs.Network.SnapRangeComplete
import EthLib.Execution.Proofs.State.Root
import EthLib.Execution.Proofs.Trie.Total

/-!
# Proofs: the AccountRange answer that a node gives from a state

The answer from a state with a root follows the rule for its request.

A node whose state has a root answers every request.

If it is the root of the request, the requester accepts the answer.

The only other cases are Keccak-256 collisions: two addresses of the state, or two proof nodes.

Sources: the sections [GetAccountRange (0x00)][get] and [AccountRange (0x01)][range].

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getaccountrange-0x00
[range]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#accountrange-0x01
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp

/-! ## The accounts by hash -/

/-- The nibbles of two byte strings compare as their bytes do, from the first. -/
private theorem bytesToNibbleList_lt_iff {a b : ByteArray} :
    bytesToNibbleList a < bytesToNibbleList b ↔ a.data.toList < b.data.toList := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  induction a generalizing b with
  | nil => cases b <;> simp [bytesToNibbleList_nil, bytesToNibbleList_cons]
  | cons first rest ih =>
    cases b with
    | nil => simp [bytesToNibbleList_nil, bytesToNibbleList_cons]
    | cons other others =>
      -- The high nibble of a byte compares first, then the low one.
      simp only [bytesToNibbleList_cons, List.cons_lt_cons_iff, ih, Fin.lt_def, Fin.ext_iff,
        highNibble, lowNibble, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
      by_cases below : rest < others <;> simp only [below, and_true, and_false, or_false] <;> omega

/-- The same comparison, where the two can be equal. -/
private theorem bytesToNibbleList_le_iff {a b : ByteArray} :
    bytesToNibbleList a ≤ bytesToNibbleList b ↔ a.data.toList ≤ b.data.toList :=
  not_congr bytesToNibbleList_lt_iff

/-- The accounts of a state, with their entries in its trie and in an answer. -/
private theorem exists_witnesses {state : State} {accounts : List (Address × Account)}
    {entries : List (ByteArray × ByteArray)}
    -- Each account has a storage root and an entry in the trie.
    (h : (accounts.mapM fun entry =>
      storageRoot keccak256 (state.storage.getD entry.1 ∅) >>= fun storageHash =>
        (encodeAccount entry.2 storageHash).mapError .rlp >>= fun encoded =>
          pure (⟨entry.1.toArray⟩, encoded)) = .ok entries) :
    -- Some witnesses have these entries.
    ∃ data : List AccountRangeWitness, data.map AccountRangeWitness.trieEntry = entries ∧
      -- Their keys are the addresses.
      (data.map (·.key) = accounts.map fun entry => ⟨entry.1.toArray⟩) ∧
      -- The node reads the accounts of an answer from them.
      (accounts.mapM fun entry =>
        storageRoot keccak256 (state.storage.getD entry.1 ∅) >>= fun storageHash =>
          pure { hash := keccak256 ⟨entry.1.toArray⟩, data := slimAccount entry.2 storageHash }) =
        .ok (data.map AccountRangeWitness.rangeEntry) := by
  induction accounts generalizing entries with
  | nil =>
    obtain rfl := Except.ok.inj h
    exact ⟨[], rfl, rfl, rfl⟩
  | cons entry rest ih =>
    obtain ⟨first, others, hfirst, hothers, rfl⟩ := mapM_cons_ok.mp h
    obtain ⟨data, hentries, hkeys, hslim⟩ := ih hothers
    obtain ⟨storageHash, hstorage, hfirst⟩ := bind_ok_iff.mp hfirst
    obtain ⟨full, hfull, hfirst⟩ := bind_ok_iff.mp hfirst
    obtain rfl := Except.ok.inj hfirst
    exact ⟨{ key := ⟨entry.1.toArray⟩, account := entry.2, storageRoot := storageHash
             full, encode_full := mapError_ok_iff.mp hfull } :: data,
      congrArg (List.cons _) hentries, congrArg (List.cons _) hkeys,
      mapM_cons_ok.mpr ⟨_, _, bind_ok_iff.mpr ⟨_, hstorage, rfl⟩, hslim, rfl⟩⟩

/-- Distinct hashes, sorted, are strictly increasing. -/
private theorem pairwise_lt_sorted {α : Type} (hash : α → Hash32) {data : List α}
    -- No two elements have one hash.
    (distinct : data.Pairwise fun a b => hash a ≠ hash b) :
    (data.mergeSort fun a b => decide ((hash a).toList ≤ (hash b).toList)).Pairwise
      fun a b => (hash a).toList < (hash b).toList := by
  have sorted := List.pairwise_mergeSort
    (le := fun a b : α => decide ((hash a).toList ≤ (hash b).toList))
    (fun _ _ _ first second => decide_eq_true
      (List.le_trans (of_decide_eq_true first) (of_decide_eq_true second)))
    (fun a b => by simpa using List.le_total (hash a).toList (hash b).toList) data
  have differ := (List.mergeSort_perm data fun a b =>
    decide ((hash a).toList ≤ (hash b).toList)).symm.pairwise distinct fun same => same.symm
  exact (sorted.and differ).imp fun ⟨atMost, differ⟩ =>
    (List.le_iff_lt_or_eq.mp (of_decide_eq_true atMost)).resolve_right
      fun same => differ (Vector.toList_inj.mp same)

/-- The accounts of a state with a root, as the node lists them by hash. -/
private theorem exists_sorted {state : State} {root : Hash32}
    -- The state has this root.
    (hroot : stateRoot keccak256 state = .ok root) :
    -- The node lists some accounts.
    ∃ data : List AccountRangeWitness,
      accountsByHash state = .ok (data.map AccountRangeWitness.rangeEntry) ∧
      -- Take a state where the key search finds no two addresses with one hash.
      (findKeyCollision keccak256
          (state.accounts.keys.map fun address => ⟨address.toArray⟩) = none →
        -- The hashes increase strictly.
        (data.Pairwise fun a b => (keccak256 a.key).toList < (keccak256 b.key).toList) ∧
          -- The accounts build the state trie.
          Trie.root keccak256
            { secured := true, data := data.map AccountRangeWitness.trieEntry } = .ok root ∧
          -- Their keys are the addresses of the state.
          ∀ holds : ByteArray → Bool, (data.any fun a => holds a.key) =
            state.accounts.keys.any fun address => holds ⟨address.toArray⟩) := by
  obtain ⟨entries, hentries, htrie⟩ := stateRoot_eq_ok_iff.mp hroot
  rw [stateEntries_eq keccak256] at hentries
  obtain ⟨found, rfl, hkeys, hslim⟩ := exists_witnesses hentries
  have hkeys : found.map (·.key) = state.accounts.keys.map fun address => ⟨address.toArray⟩ := by
    rw [hkeys, ← Std.ExtTreeMap.map_fst_toList_eq_keys, List.map_map]
    rfl
  refine ⟨found.mergeSort fun a b => decide ((keccak256 a.key).toList ≤ (keccak256 b.key).toList),
    ?_, fun hsearch => ?_⟩
  · refine (congrArg (· >>= fun accounts => pure (accounts.mergeSort fun a b =>
      decide (a.hash.toList ≤ b.hash.toList))) hslim).trans (congrArg Except.ok ?_)
    exact (List.map_mergeSort (f := AccountRangeWitness.rangeEntry) fun _ _ _ _ => rfl).symm
  · have hperm := List.mergeSort_perm found fun a b =>
      decide ((keccak256 a.key).toList ≤ (keccak256 b.key).toList)
    have hnodup : (found.map (·.key)).Nodup :=
      hkeys ▸ nodup_map_of_injective bytes_injective state.accounts.nodup_keys
    rw [← hkeys] at hsearch
    have differ := List.pairwise_map.mp (List.pairwise_map.mp
      (nodup_map_of_findKeyCollision keccak256 _ hnodup hsearch))
    refine ⟨pairwise_lt_sorted (fun a : AccountRangeWitness => keccak256 a.key) differ, ?_,
      fun holds => ?_⟩
    · have hfirst : (found.map AccountRangeWitness.trieEntry).map Prod.fst =
          found.map (·.key) := by
        rw [List.map_map]
        rfl
      rcases root_secured_perm keccak256 (hperm.symm.map AccountRangeWitness.trieEntry)
        (hfirst ▸ hnodup) with same | ⟨pair, hpair, -⟩
      · exact same.symm.trans htrie
      · rw [hfirst, hsearch] at hpair
        cases hpair
    · have listed := congrArg (List.any · holds) hkeys
      simp only [List.any_map] at listed
      exact hperm.any_eq.trans listed

/-- The entries that the node puts into its trie are those of the accounts by hash. -/
private theorem filterMap_fullAccount (data : List AccountRangeWitness) :
    ((data.map AccountRangeWitness.rangeEntry).filterMap fun entry =>
      (fullAccount entry.data).map fun value => ((⟨entry.hash.toArray⟩ : ByteArray), value)) =
      data.map fun a => (⟨(keccak256 a.key).toArray⟩, a.full) := by
  rw [List.filterMap_map, ← List.filterMap_eq_map]
  refine congrArg (List.filterMap · data) (funext fun a => ?_)
  simp [AccountRangeWitness.rangeEntry, fullAccount_slimAccount a.encode_full]

/-! ## The accounts that the answer sends -/

/-- The cut at the byte limit keeps the first accounts, and at least one if there is any. -/
private theorem upToSize_prefix : ∀ (limit : Nat) (accounts : List (RangeEntry Item)),
    upToSize limit accounts <+: accounts ∧ (accounts ≠ [] → upToSize limit accounts ≠ [])
  | _, [] => ⟨List.prefix_refl _, id⟩
  | limit, entry :: rest => by
    rw [upToSize]
    refine ⟨(List.prefix_cons_inj entry).mpr ?_, fun _ => List.cons_ne_nil _ _⟩
    split
    · exact List.nil_prefix
    · exact (upToSize_prefix _ rest).1

/-- The accounts sent are the first ones from the starting hash on, at least one if there is any. -/
private theorem exists_wanted {stored : List (RangeEntry Item)}
    -- The hashes increase strictly.
    (sorted : stored.Pairwise fun a b => a.hash.toList < b.hash.toList)
    -- Take the fields of the request.
    (root start limit : Hash32) (responseBytes : Nat) :
    -- The request wants some accounts.
    ∃ wanted, accountRangeWanted (fun _ => some stored) root start limit = some wanted ∧
      -- The cut keeps the first ones from the starting hash on.
      upToSize responseBytes wanted <+:
        (stored.filter fun entry => !decide (entry.hash.toList < start.toList)) ∧
      -- It keeps none only if there is none.
      (upToSize responseBytes wanted = [] →
        (stored.filter fun entry => !decide (entry.hash.toList < start.toList)) = []) := by
  -- The accounts up to the limit hash come before the others.
  have joined := eq_filter_append
    (p := fun entry : RangeEntry Item => !decide (limit.toList < entry.hash.toList))
    (fun _ _ past inside below => by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true, decide_eq_true_eq,
        decide_eq_false_iff_not] at past inside
      exact inside (List.lt_trans past below))
    (sorted.filter fun entry => !decide (entry.hash.toList < start.toList))
  simp only [Bool.not_not] at joined
  refine ⟨_, rfl, (upToSize_prefix _ _).1.trans ?_, fun noneSent => ?_⟩
  · conv => rhs; rw [joined]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix 1 _)
  · have noneWanted := Decidable.not_imp_not.mp (upToSize_prefix _ _).2 noneSent
    rw [List.append_eq_nil_iff, List.take_eq_nil_iff] at noneWanted
    rw [joined, noneWanted.1, noneWanted.2.resolve_left Nat.one_ne_zero, List.append_nil]

/-- The answer that a node builds from a state with a root follows the rule for its request. -/
theorem servesAccountRange_accountRangeOfState {state : State} {held root start limit : Hash32}
    {stored accounts : List (RangeEntry Item)} {responseBytes : Nat} {proof : List ByteArray}
    -- Assumed of the state of the node: it has a root, here `held`.
    (hheld : stateRoot keccak256 state = .ok held)
    -- Its accounts by increasing hash are `stored`.
    (hstored : accountsByHash state = .ok stored)
    -- The node gives the answer `accounts` with `proof`.
    (hanswer : accountRangeOfState state root start limit responseBytes = .ok (accounts, proof)) :
    -- The rule passes for a node that has these accounts under `held`, and no other state.
    servesAccountRange (fun asked => if asked = held then some stored else none)
      root start limit accounts proof := by
  by_cases other : root = held
  · subst other
    obtain ⟨wanted, hwanted⟩ : ∃ wanted,
        accountRangeWanted (fun _ => some stored) root start limit = some wanted := ⟨_, rfl⟩
    have hwanted' : accountRangeWanted (fun asked => if asked = root then some stored else none)
        root start limit = some wanted := by
      rw [← hwanted]
      simp [accountRangeWanted]
    -- With and without a proof, the answer sends the same accounts.
    obtain rfl : upToSize responseBytes wanted = accounts := by
      simp only [accountRangeOfState, hheld, hstored, hwanted, ok_bind, ne_eq, not_true_eq_false,
        ↓reduceIte, Option.getD_some] at hanswer
      split at hanswer
      · exact congrArg Prod.fst (Except.ok.inj hanswer)
      · obtain ⟨_, -, hanswer⟩ := bind_ok_iff.mp hanswer
        obtain ⟨_, -, hanswer⟩ := bind_ok_iff.mp hanswer
        exact congrArg Prod.fst (Except.ok.inj hanswer)
    exact (servesAccountRange_of_some hwanted').mpr (upToSize_prefix _ _)
  · -- Without the state of the root, the answer is the empty reply.
    simp only [accountRangeOfState, hheld, ok_bind, ne_eq, Ne.symm other, not_false_eq_true,
      ↓reduceIte] at hanswer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hanswer)
    exact (servesAccountRange_of_none (accountRangeWanted_eq_none_iff.mpr
      (ite_eq_right other))).mpr ⟨rfl, rfl⟩

/-- The value of an account in the state trie is short. -/
private theorem encodeAccount_size_lt {account : Account} {storageRoot : Hash32} {full : ByteArray}
    -- The bytes are the encoding of the account with a storage root.
    (h : encodeAccount account storageRoot = .ok full) : full.size < 2 ^ 32 := by
  have shape : account.toItem storageRoot = .list [.bytes (bigEndian account.nonce.toNat),
      .bytes (bigEndian account.balance.toNat), .bytes ⟨storageRoot.toArray⟩,
      .bytes ⟨account.codeHash.toArray⟩] := rfl
  have bound := (encode_size_bounds (account.toItem storageRoot) full h).2
  have nonce := bigEndian_size_le account.nonce.toNat 8 account.nonce.toNat_lt
  have balance := bigEndian_size_le account.balance.toNat 32 account.balance.isLt
  have root : (⟨storageRoot.toArray⟩ : ByteArray).size = 32 := storageRoot.size_toArray
  have code : (⟨account.codeHash.toArray⟩ : ByteArray).size = 32 := account.codeHash.size_toArray
  simp only [shape, Item.leafByteCount, Item.leafByteCountList, Item.nodeCount,
    Item.nodeCountList] at bound
  omega

/-- A node whose state has a root gives an answer to every request. -/
theorem accountRangeOfState_ok {state : State} {held : Hash32}
    -- Assumed of the state of the node: it has a root, here `held`.
    (hheld : stateRoot keccak256 state = .ok held)
    -- Take any request, also one for another root.
    (root start limit : Hash32) (responseBytes : Nat) :
    -- The node gives an answer.
    ∃ answer, accountRangeOfState state root start limit responseBytes = .ok answer := by
  by_cases other : held = root
  · subst other
    obtain ⟨data, hstored, -⟩ := exists_sorted hheld
    simp only [accountRangeOfState, hheld, hstored, ok_bind, ne_eq, not_true_eq_false, ↓reduceIte,
      filterMap_fullAccount]
    split
    · exact ⟨_, rfl⟩
    · -- The trie has short keys and short values, and no value is empty, so it has a root.
      obtain ⟨digest, hplain⟩ := (root_exists_ok_iff keccak256
        { secured := false, data := data.map fun a => (⟨(keccak256 a.key).toArray⟩, a.full) }
        (List.forall_mem_map.mpr fun a _ =>
          ⟨by rw [ByteArray.size, Vector.size_toArray]; decide,
            encodeAccount_size_lt a.encode_full⟩)).mpr
        (List.forall_mem_map.mpr fun a _ =>
          Nat.ne_of_gt (one_le_encode_size _ _ a.encode_full))
      -- So it can be prepared, and it has a proof for each key.
      obtain ⟨trie, htrie, -⟩ :=
        map_ok_iff.mp ((root_eq_map_prepareProof keccak256 _).symm.trans hplain)
      obtain ⟨paths, hpaths⟩ := mapM_exists_ok fun (hash : Hash32) _ =>
        (getProof_ok keccak256 hplain ⟨hash.toArray⟩).imp fun _ h =>
          (getProof_of_prepareProof htrie _).symm.trans h
      exact ⟨_, bind_ok_iff.mpr ⟨trie, htrie, bind_ok_iff.mpr ⟨paths, hpaths, rfl⟩⟩⟩
  · -- Without the state of the root, the answer is the empty reply.
    simp only [accountRangeOfState, hheld, ok_bind, ne_eq, other, not_false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

/-! ## The requester -/

/-- A collision between some nodes of a proof and the whole proof is one within the proof. -/
private theorem collides_in_proof {nodes proof : List ByteArray}
    -- The proof has each of the nodes.
    (sub : ∀ node ∈ nodes, node ∈ proof)
    -- The search between the two returns a collision.
    (h : ∃ pair, findCrossCollision keccak256 nodes proof = some pair ∧
      IsCollision keccak256 pair) :
    -- The search within the proof returns one too.
    ∃ pair, findCrossCollision keccak256 proof proof = some pair ∧ IsCollision keccak256 pair := by
  cases within : findCrossCollision keccak256 proof proof with
  | some pair => exact ⟨pair, rfl, findCrossCollision_valid keccak256 within⟩
  | none =>
    obtain ⟨pair, found, different, same⟩ := h
    obtain ⟨sent, listed⟩ := mem_of_findCrossCollision keccak256 found
    exact absurd ((findCrossCollision_eq_none_iff keccak256).mp within _ (sub _ listed) _ sent same)
      different

/-- The requester accepts the answer of a node that has the state of the root.

The requester learns whether the state has more accounts after those sent.

In the other cases, two addresses of the state or two nodes of the proof have one hash. -/
theorem verifyAccountRange_accountRangeOfState {state : State} {root start limit : Hash32}
    {responseBytes : Nat} {accounts : List (RangeEntry Item)} {proof : List ByteArray}
    -- The state has the root of the request.
    (hroot : stateRoot keccak256 state = .ok root)
    -- The node gives the answer `accounts` with `proof`.
    (hanswer : accountRangeOfState state root start limit responseBytes = .ok (accounts, proof)) :
    -- The check passes.
    --
    -- More follow when an address of the state has a hash from the start on, after all those sent.
    verifyAccountRange root start accounts proof =
        .ok (.ofMore (state.accounts.keys.any fun address =>
          decide (start.toList ≤ (keccak256 ⟨address.toArray⟩).toList) &&
            accounts.all fun entry =>
              decide (entry.hash.toList < (keccak256 ⟨address.toArray⟩).toList))) ∨
      -- Or the node search returns two different nodes of the proof with one Keccak-256 hash.
      (∃ pair, findCrossCollision keccak256 proof proof = some pair ∧
        IsCollision keccak256 pair) ∨
      -- Or the key search returns two different addresses of the state with one Keccak-256 hash.
      ∃ pair, findKeyCollision keccak256
          (state.accounts.keys.map fun address => ⟨address.toArray⟩) = some pair ∧
        IsCollision keccak256 pair := by
  cases hsearch : findKeyCollision keccak256
      (state.accounts.keys.map fun address => ⟨address.toArray⟩) with
  | some pair => exact .inr (.inr ⟨pair, rfl, findKeyCollision_valid keccak256 _ hsearch⟩)
  | none =>
  obtain ⟨data, hstored, facts⟩ := exists_sorted hroot
  obtain ⟨sorted, hsecured, hmembers⟩ := facts hsearch
  -- The verdict on the addresses of the state is one on these accounts.
  suffices ∃ more : Bool, (more ↔ ∃ a ∈ data, start.toList ≤ (keccak256 a.key).toList ∧
      ∀ entry ∈ accounts, entry.hash.toList < (keccak256 a.key).toList) ∧
      (verifyAccountRange root start accounts proof = .ok (.ofMore more) ∨
        ∃ pair, findCrossCollision keccak256 proof proof = some pair ∧
          IsCollision keccak256 pair) by
    obtain ⟨more, hmore, accepted⟩ := this
    refine accepted.imp (fun h => h.trans (congrArg (Except.ok ∘ RangeAnswer.ofMore) ?_)) .inl
    rw [← hmembers fun key => decide (start.toList ≤ (keccak256 key).toList) &&
      accounts.all fun entry => decide (entry.hash.toList < (keccak256 key).toList)]
    exact Bool.eq_iff_iff.mpr (by simpa using hmore)
  have hchain : isChain (· < ·) (data.map fun a =>
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩) = true :=
    isChain_decide_of_pairwise (List.pairwise_map.mpr (sorted.imp bytesToNibbleList_lt_iff.mpr))
  -- The node sends the first of them from the starting hash on.
  obtain ⟨wanted, hwanted, hprefix, hnone⟩ := exists_wanted
    (stored := data.map AccountRangeWitness.rangeEntry) (List.pairwise_map.mpr sorted)
    root start limit responseBytes
  simp only [accountRangeOfState, hroot, hstored, hwanted, ok_bind, ne_eq, not_true_eq_false,
    ↓reduceIte, Option.getD_some, filterMap_fullAccount] at hanswer
  have hfrom : ((data.map AccountRangeWitness.rangeEntry).filter fun entry =>
      !decide (entry.hash.toList < start.toList)) =
      (data.filter fun a => bytesToNibbleList ⟨start.toArray⟩ ≤
        bytesToNibbleList ⟨(keccak256 a.key).toArray⟩).map AccountRangeWitness.rangeEntry := by
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun a _ => ?_)
    rw [Function.comp_apply, ← decide_not, decide_eq_decide]
    exact (bytesToNibbleList_le_iff (a := ⟨start.toArray⟩)
      (b := ⟨(keccak256 a.key).toArray⟩)).symm
  rw [hfrom] at hprefix hnone
  generalize upToSize responseBytes wanted = sent at hprefix hnone hanswer
  by_cases whole : start = Vector.replicate 32 0 ∧
      sent = data.map AccountRangeWitness.rangeEntry ∧ sent ≠ []
  · -- The entire state goes without a proof, and no account follows the last one.
    rw [ite_eq_left whole] at hanswer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hanswer)
    obtain ⟨rfl, rfl, nonempty⟩ := whole
    have filled : data ≠ [] := fun noData => nonempty (congrArg _ noData)
    refine ⟨false, ⟨nofun, fun ⟨a, member, _, above⟩ =>
      absurd (above _ (List.mem_map_of_mem member)) (List.lt_irrefl _)⟩, .inl ?_⟩
    rw [verifyAccountRange_whole (Vector.replicate 32 0) hsecured hchain
      fun _ _ => zeroHash_path_le _, List.isEmpty_eq_false_iff.mpr filled]
    rfl
  · -- Any other answer has the proof of the starting hash, and that of the last account sent.
    rw [ite_eq_right whole] at hanswer
    obtain ⟨trie, htrie, hanswer⟩ := bind_ok_iff.mp hanswer
    obtain ⟨paths, hpaths, hanswer⟩ := bind_ok_iff.mp hanswer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hanswer)
    obtain ⟨first, others, hfirst, hothers, rfl⟩ := mapM_cons_ok.mp hpaths
    have hfirst := (getProof_of_prepareProof htrie _).trans hfirst
    cases hlast : sent.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp hlast
      have sub : ∀ node ∈ first, node ∈ ((first :: others).flatten).eraseDups := by
        simp +contextual
      -- Every account of the state comes before the starting hash.
      have before (a : AccountRangeWitness) (member : a ∈ data) :
          bytesToNibbleList ⟨(keccak256 a.key).toArray⟩ < bytesToNibbleList ⟨start.toArray⟩ := by
        simpa using List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp (hnone rfl)) a member
      exact ⟨false, ⟨nofun, fun ⟨a, member, fromStart, _⟩ =>
        absurd (bytesToNibbleList_lt_iff.mp (before a member)) fromStart⟩,
        (verifyAccountRange_complete_nil start hsecured hchain before hfirst sub).imp id
          (collides_in_proof sub)⟩
    | some last =>
      have hsent := List.prefix_iff_eq_take.mp hprefix
      rw [← List.map_take] at hsent
      have hmapped := hlast
      rw [hsent, List.getLast?_map] at hmapped
      obtain ⟨final, hfinal, rfl⟩ := Option.map_eq_some_iff.mp hmapped
      rw [hlast] at hothers
      obtain ⟨second, rest, hsecond, -, rfl⟩ := mapM_cons_ok.mp hothers
      have hsecond := (getProof_of_prepareProof htrie _).trans hsecond
      have sub : ∀ node ∈ first ++ second,
          node ∈ ((first :: second :: rest).flatten).eraseDups := by
        simp +contextual [or_imp]
      have h := verifyAccountRange_complete start sent.length hsecured hchain rfl hfinal hfirst
        hsecond sub
      rw [← hsent] at h
      refine ⟨_, ?_, h.imp id (collides_in_proof sub)⟩
      simp only [List.any_eq_true, decide_eq_true_eq, bytesToNibbleList_lt_iff]
      refine exists_congr fun a => and_congr_right fun _ =>
        ⟨fun after => ⟨?_, ?_⟩, fun above => above.2 _ (List.mem_of_getLast? hlast)⟩
      · -- The last account sent is not before the starting hash, so no later one is.
        have fromStart := (List.mem_filter.mp
          (List.mem_of_mem_take (List.mem_of_getLast? hfinal))).2
        exact List.le_of_lt (List.lt_of_le_of_lt
          (bytesToNibbleList_le_iff.mp (of_decide_eq_true fromStart)) after)
      · -- An account after the last one sent is after each of them.
        have ordered : sent.Pairwise fun a b => a.hash.toList < b.hash.toList :=
          .sublist hprefix.sublist (List.pairwise_map.mpr (sorted.filter _))
        obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp hlast
        rw [hfront, List.pairwise_append] at ordered
        exact hfront ▸ List.forall_mem_append.mpr
          ⟨fun entry inFront => List.lt_trans
            (ordered.2.2 entry inFront _ (List.mem_singleton_self _)) after,
            List.forall_mem_singleton.mpr after⟩

end EthLib.Execution.Network
