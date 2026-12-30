module

public import EthLib.Execution.Network.SnapRange
public import EthLib.Execution.Network.SnapServing
public import EthLib.Execution.Proofs.Network.SnapFlatState
public import EthLib.Execution.Proofs.Network.SnapRangeComplete
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.List
import EthLib.Execution.Proofs.State.Root
import EthLib.Execution.Proofs.Trie.Total
import EthLib.Serialization.Proofs.Rlp.Scalar

/-!
# Proofs: serving account ranges, storage ranges and bytecodes from a state or flat state

The answer from a state follows the rule for its request.

A node answers every request, from every state.

The requester accepts ranges for the state and accounts that the node holds.

The only other cases are Keccak-256 collisions of addresses, slot keys or proof nodes.

For accounts see [GetAccountRange (0x00)][get] and [AccountRange (0x01)][range].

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

/-- Unless two addresses share a hash, the accounts by hash build the state trie, by rising hash.

Their keys are the addresses of the state. -/
theorem accountsByHash_eq_witnesses {state : State} {root : Hash32}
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
          (data.map (·.key)).Perm (state.accounts.keys.map fun address => ⟨address.toArray⟩)) := by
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
      ?_⟩
    · have hfirst : (found.map AccountRangeWitness.trieEntry).map Prod.fst =
          found.map (·.key) := by
        rw [List.map_map]
        rfl
      rcases root_secured_perm keccak256 (hperm.symm.map AccountRangeWitness.trieEntry)
        (hfirst ▸ hnodup) with same | ⟨pair, hpair, -⟩
      · exact same.symm.trans htrie
      · rw [hfirst, hsearch] at hpair
        cases hpair
    · exact hkeys ▸ hperm.map (·.key)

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
private theorem accountsUpToBytes_prefix :
    ∀ (limit : Nat) (accounts : List (RangeEntry Item)),
      accountsUpToBytes limit accounts <+: accounts ∧
        (accounts ≠ [] → accountsUpToBytes limit accounts ≠ [])
  | _, [] => ⟨List.prefix_refl _, id⟩
  | limit, entry :: rest => by
    rw [accountsUpToBytes]
    refine ⟨(List.prefix_cons_inj entry).mpr ?_, fun _ => List.cons_ne_nil _ _⟩
    split
    · exact List.nil_prefix
    · exact (accountsUpToBytes_prefix _ rest).1

/-- The accounts sent are the first ones from the starting hash on, at least one if there is any. -/
private theorem exists_wanted {stored : List (RangeEntry Item)}
    -- The hashes increase strictly.
    (sorted : stored.Pairwise fun a b => a.hash.toList < b.hash.toList)
    -- Take the fields of the request.
    (root start limit : Hash32) (responseBytes : Nat) :
    -- The request wants some accounts.
    ∃ wanted, accountRangeWanted (fun _ => some stored) root start limit = some wanted ∧
      -- The cut keeps the first ones from the starting hash on.
      accountsUpToBytes responseBytes wanted <+:
        (stored.filter fun entry => !decide (entry.hash.toList < start.toList)) ∧
      -- It keeps none only if there is none.
      (accountsUpToBytes responseBytes wanted = [] →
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
  refine ⟨_, rfl, (accountsUpToBytes_prefix _ _).1.trans ?_, fun noneSent => ?_⟩
  · conv => rhs; rw [joined]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix 1 _)
  · have noneWanted := Decidable.not_imp_not.mp (accountsUpToBytes_prefix _ _).2 noneSent
    rw [List.append_eq_nil_iff, List.take_eq_nil_iff] at noneWanted
    rw [joined, noneWanted.1, noneWanted.2.resolve_left Nat.one_ne_zero, List.append_nil]

/-- A reply below the byte limit sends every wanted account. -/
theorem accountsUpToBytes_eq_self_of_sum_lt {accounts : List (RangeEntry Item)} {limit : Nat}
    -- The accounts of the reply have fewer bytes than the limit.
    (small : ((accountsUpToBytes limit accounts).map accountEntryBytes).sum < limit) :
    -- The reply holds every wanted account.
    accountsUpToBytes limit accounts = accounts := by
  induction accounts generalizing limit with
  | nil => rfl
  | cons e es ih =>
    rw [accountsUpToBytes] at small ⊢
    simp only [List.map_cons, List.sum_cons] at small
    -- Even the whole reply falls short, so the first account leaves room.
    have room : ¬limit ≤ accountEntryBytes e := by omega
    dsimp only
    rw [ite_eq_right room] at small ⊢
    exact congrArg (e :: ·) (ih (limit := limit - accountEntryBytes e) (by omega))

/-- Only the last account can bring the reply to a positive limit. -/
theorem accountsUpToBytes_dropLast_sum_lt {accounts : List (RangeEntry Item)} {limit : Nat}
    -- The limit is not zero, since at zero the reply still holds one account.
    (positive : 0 < limit) :
    -- The accounts before the last one have fewer bytes than the limit.
    ((accountsUpToBytes limit accounts).dropLast.map accountEntryBytes).sum < limit := by
  induction accounts generalizing limit with
  | nil => simpa [accountsUpToBytes] using positive
  | cons e es ih =>
    rw [accountsUpToBytes]
    dsimp only
    split
    · simpa using positive
    · rename_i room
      -- The tail has the budget left after the first account.
      have small := ih (limit := limit - accountEntryBytes e) (by omega)
      cases sent : accountsUpToBytes (limit - accountEntryBytes e) es with
      | nil => simpa using positive
      | cons first more =>
        rw [sent] at small
        simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons] at small ⊢
        omega

/-- Even a zero limit keeps the first wanted account, if any. -/
theorem accountsUpToBytes_zero (accounts : List (RangeEntry Item)) :
    accountsUpToBytes 0 accounts = accounts.take 1 := by
  cases accounts <;> simp [accountsUpToBytes]

/-- The cut keeps all accounts exactly when at most one exists or all but the last fit the limit. -/
theorem accountsUpToBytes_eq_self_iff {accounts : List (RangeEntry Item)} {limit : Nat} :
    accountsUpToBytes limit accounts = accounts ↔
      -- There is at most one account, which even a zero limit keeps.
      accounts.length ≤ 1 ∨
      -- The accounts before the last one have fewer bytes than the limit.
      (accounts.dropLast.map accountEntryBytes).sum < limit := by
  induction accounts generalizing limit with
  | nil => simp [accountsUpToBytes]
  | cons entry rest ih =>
    rw [accountsUpToBytes]
    dsimp only
    cases rest with
    | nil => split <;> simp [accountsUpToBytes]
    | cons next more =>
      simp only [List.cons.injEq, true_and, List.length_cons, List.dropLast_cons_cons,
        List.map_cons, List.sum_cons]
      split
      · exact iff_of_false (by simp) (by omega)
      · rw [ih]
        cases more <;> simp <;> omega

/-- A node with the requested state cuts the wanted accounts at the byte limit. -/
theorem accountRangeOfState_accounts {state : State} {root start limit : Hash32}
    {stored wanted accounts : List (RangeEntry Item)} {responseBytes : Nat} {proof : List ByteArray}
    -- The root matches the request.
    (hheld : stateRoot keccak256 state = .ok root)
    -- The node reads the accounts in hash order.
    (hstored : accountsByHash state = .ok stored)
    -- The two hashes select the accounts before the cut.
    (hwanted : accountRangeWanted (fun _ => some stored) root start limit = some wanted)
    -- The node replies with accounts and a proof.
    (hanswer : accountRangeOfState state root start limit responseBytes = .ok (accounts, proof)) :
    -- The node sends the wanted accounts, cut at the byte limit.
    accounts = accountsUpToBytes responseBytes wanted := by
  symm
  simp only [accountRangeOfState, accountRangeOfAccounts, hheld, hstored, hwanted, ok_bind,
    ne_eq, not_true_eq_false, ↓reduceIte, Option.getD_some] at hanswer
  split at hanswer
  · exact congrArg Prod.fst (Except.ok.inj hanswer)
  · obtain ⟨_, -, hanswer⟩ := bind_ok_iff.mp hanswer
    obtain ⟨_, -, hanswer⟩ := bind_ok_iff.mp hanswer
    exact congrArg Prod.fst (Except.ok.inj hanswer)

/-- The answer that a node builds from a state with a root follows the rule for its request. -/
theorem servesAccountRange_accountRangeOfState {state : State} {held root start limit : Hash32}
    {stored accounts : List (RangeEntry Item)} {responseBytes : Nat} {proof : List ByteArray}
    -- Name the root of the state `held`: any answer computes it.
    (hheld : stateRoot keccak256 state = .ok held)
    -- Name the accounts of the state, sorted by hash, `stored`.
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
    rw [accountRangeOfState_accounts hheld hstored hwanted hanswer]
    exact (servesAccountRange_of_some hwanted').mpr (accountsUpToBytes_prefix _ _)
  · -- Without the state of the root, the answer is the empty reply.
    simp only [accountRangeOfState, hheld, ok_bind, ne_eq, Ne.symm other, not_false_eq_true,
      ↓reduceIte] at hanswer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hanswer)
    exact (servesAccountRange_of_none (accountRangeWanted_eq_none_iff.mpr
      (ite_eq_right other))).mpr ⟨rfl, rfl⟩

/-- A node with the state sends the accounts inside, then the first one past the limit hash.

It does so exactly when there are none inside or they have fewer bytes than the byte limit. -/
theorem accountRangeOfState_eq_append_iff {state : State} {root start limit : Hash32}
    {stored sent : List (RangeEntry Item)} {bytes : Nat} {proof : List ByteArray}
    -- The node holds the requested state.
    (hheld : stateRoot keccak256 state = .ok root)
    -- These are the accounts in hash order.
    (hstored : accountsByHash state = .ok stored)
    -- The node answers the request.
    (hanswer : accountRangeOfState state root start limit bytes = .ok (sent, proof)) :
    -- Only accounts at or above the starting hash are eligible.
    let eligible := stored.filter fun e => !decide (e.hash.toList < start.toList)
    -- Accounts exactly at the limit hash still lie inside.
    let inside := eligible.filter fun e => !decide (limit.toList < e.hash.toList)
    -- Suppose there is a first eligible account strictly past the limit hash.
    ∀ next, (eligible.filter fun e => decide (limit.toList < e.hash.toList)).head? = some next →
      -- The reply holds the accounts inside, then that account, exactly in two cases.
      (sent = inside ++ [next] ↔
        -- With no account inside, even a zero byte limit keeps the first one past the limit hash.
        inside = [] ∨
        -- With some, the accounts inside have fewer bytes than the byte limit.
        (inside.map accountEntryBytes).sum < bytes) := by
  intro eligible inside next first
  -- The wanted list adds just the head of the accounts beyond the limit.
  have wanted : accountRangeWanted (fun _ => some stored) root start limit =
      some (inside ++ [next]) := by
    rw [accountRangeWanted_of_some rfl, List.take_one, first]
    rfl
  rw [accountRangeOfState_accounts hheld hstored wanted hanswer,
    accountsUpToBytes_eq_self_iff, List.dropLast_concat]
  simp

/-- The value of an account in the state trie is short. -/
private theorem encodeAccount_size_lt {account : Account} {storageRoot : Hash32} {full : ByteArray}
    -- The bytes are the encoding of the account with a storage root.
    (h : encodeAccount account storageRoot = .ok full) : full.size < 2 ^ 32 := by
  obtain ⟨bytes, encoded, bound⟩ := encodeAccount_exists_ok account storageRoot
  cases h.symm.trans encoded
  omega

/-- The shared cut answers every request when the trie of the full account bodies has a root. -/
private theorem accountRangeOfAccounts_ok {stored : List (RangeEntry Item)} {digest : Hash32}
    -- The trie of the full bodies has a root.
    (hplain : Trie.root keccak256 { secured := false, data := stored.filterMap (fun entry =>
      (fullAccount entry.data).map fun value => ((⟨entry.hash.toArray⟩ : ByteArray), value)) } =
      .ok digest)
    -- Take any request.
    (requested start limit : Hash32) (responseBytes : Nat) :
    -- The cut gives an answer.
    ∃ answer, accountRangeOfAccounts stored requested start limit responseBytes = .ok answer := by
  simp only [accountRangeOfAccounts]
  split
  · exact ⟨_, rfl⟩
  · -- The trie can be prepared, and it has a proof for each key.
    obtain ⟨trie, htrie, -⟩ :=
      map_ok_iff.mp ((root_eq_map_prepareProof keccak256 _).symm.trans hplain)
    obtain ⟨paths, hpaths⟩ := mapM_exists_ok fun (hash : Hash32) _ =>
      (getProof_ok keccak256 hplain ⟨hash.toArray⟩).imp fun _ h =>
        (getProof_of_prepareProof htrie _).symm.trans h
    exact ⟨_, bind_ok_iff.mpr ⟨trie, htrie, bind_ok_iff.mpr ⟨paths, hpaths, rfl⟩⟩⟩

/-- A node gives an answer to every request, from every state. -/
theorem accountRangeOfState_ok (state : State)
    -- Take any request, also one for another root.
    (root start limit : Hash32) (responseBytes : Nat) :
    -- The node gives an answer.
    ∃ answer, accountRangeOfState state root start limit responseBytes = .ok answer := by
  -- Every state has a root, here `held`.
  obtain ⟨held, hheld⟩ := stateRoot_exists_ok keccak256 state
  by_cases other : held = root
  · subst other
    obtain ⟨data, hstored, -⟩ := accountsByHash_eq_witnesses hheld
    simp only [accountRangeOfState, hheld, hstored, ok_bind, ne_eq, not_true_eq_false,
      ↓reduceIte]
    -- The trie has short keys and short values, and no value is empty, so it has a root.
    obtain ⟨digest, hplain⟩ := (root_exists_ok_iff keccak256
      { secured := false, data := data.map fun a => (⟨(keccak256 a.key).toArray⟩, a.full) }
      (List.forall_mem_map.mpr fun a _ =>
        ⟨by rw [ByteArray.size, Vector.size_toArray]; decide,
          encodeAccount_size_lt a.encode_full⟩)).mpr
      (List.forall_mem_map.mpr fun a _ =>
        Nat.ne_of_gt (one_le_encode_size _ _ a.encode_full))
    rw [← filterMap_fullAccount] at hplain
    exact accountRangeOfAccounts_ok hplain _ _ _ _
  · -- Without the state of the root, the answer is the empty reply.
    simp only [accountRangeOfState, hheld, ok_bind, ne_eq, other, not_false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- The exact proof of an AccountRange reply from a node with the state. -/
theorem accountRangeOfState_proof {state : State} {root start limit : Hash32}
    {stored sent : List (RangeEntry Item)} {responseBytes : Nat} {proof : List ByteArray}
    -- The node holds the state of the requested root.
    (hheld : stateRoot keccak256 state = .ok root)
    -- These are all the accounts in hash order.
    (hstored : accountsByHash state = .ok stored)
    -- The reply gives the accounts and the proof.
    (hanswer : accountRangeOfState state root start limit responseBytes = .ok (sent, proof)) :
    -- A reply with the whole nonempty state from the zero hash carries no proof.
    if start = Vector.replicate 32 0 ∧ sent = stored ∧ sent ≠ [] then proof = [] else
      -- Otherwise the proof covers the starting hash and, if any, the last account sent.
      let ends := start :: (sent.getLast?.map (·.hash)).toList
      -- Each path is read from the trie of full account bodies keyed by account hash.
      ∃ paths, (ends.mapM fun hash => getProof keccak256
          { secured := false, data := stored.filterMap fun entry =>
              (fullAccount entry.data).map fun value => (⟨entry.hash.toArray⟩, value) }
          ⟨hash.toArray⟩) = .ok paths ∧
        -- Each node on those paths occurs once.
        proof = paths.flatten.eraseDups := by
  simp only [accountRangeOfState, accountRangeOfAccounts, hheld, hstored, ok_bind,
    ne_eq, not_true_eq_false, ↓reduceIte] at hanswer
  split at hanswer
  · rename_i full
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hanswer)
    rw [ite_eq_left full]
  · rename_i part
    obtain ⟨_, prepared, built⟩ := bind_ok_iff.mp hanswer
    obtain ⟨paths, hp, built⟩ := bind_ok_iff.mp built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [ite_eq_right part]
    -- Reading each path from the prepared trie gives the same nodes as a fresh lookup.
    exact ⟨paths, (mapM_congr fun _ _ => getProof_of_prepareProof prepared _).trans hp, rfl⟩

/-! ## The requester -/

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
  obtain ⟨data, hstored, facts⟩ := accountsByHash_eq_witnesses hroot
  obtain ⟨sorted, hsecured, hmembers⟩ := facts hsearch
  -- The verdict on the addresses of the state is one on these accounts.
  suffices ∃ more : Bool, (more ↔ ∃ a ∈ data, start.toList ≤ (keccak256 a.key).toList ∧
      ∀ entry ∈ accounts, entry.hash.toList < (keccak256 a.key).toList) ∧
      (verifyAccountRange root start accounts proof = .ok (.ofMore more) ∨
        ∃ pair, findCrossCollision keccak256 proof proof = some pair ∧
          IsCollision keccak256 pair) by
    obtain ⟨more, hmore, accepted⟩ := this
    refine accepted.imp (fun h => h.trans (congrArg (Except.ok ∘ RangeAnswer.ofMore) ?_)) .inl
    have listed := hmembers.any_eq
      (f := fun key => decide (start.toList ≤ (keccak256 key).toList) &&
        accounts.all fun entry => decide (entry.hash.toList < (keccak256 key).toList))
    simp only [List.any_map, Function.comp_def] at listed
    rw [← listed]
    exact Bool.eq_iff_iff.mpr (by simpa using hmore)
  have hchain : isChain (· < ·) (data.map fun a =>
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩) = true :=
    isChain_decide_of_pairwise (List.pairwise_map.mpr (sorted.imp bytesToNibbleList_lt_iff.mpr))
  -- The node sends the first of them from the starting hash on.
  obtain ⟨wanted, hwanted, hprefix, hnone⟩ := exists_wanted
    (stored := data.map AccountRangeWitness.rangeEntry) (List.pairwise_map.mpr sorted)
    root start limit responseBytes
  simp only [accountRangeOfState, accountRangeOfAccounts, hroot, hstored, hwanted, ok_bind,
    ne_eq, not_true_eq_false, ↓reduceIte, Option.getD_some, filterMap_fullAccount] at hanswer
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
  generalize accountsUpToBytes responseBytes wanted = sent at hprefix hnone hanswer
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
          fun ⟨_, found, _⟩ => findCrossCollision_self_of_subset keccak256 sub found⟩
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
      refine ⟨_, ?_, h.imp id fun ⟨_, found, _⟩ =>
        findCrossCollision_self_of_subset keccak256 sub found⟩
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

/-! ## Account ranges from the flat state -/

/-- With distinct key hashes, the flat map gives the same slim accounts in the same order. -/
theorem FlatState.accountsByHash_ofState {state : State}
    -- The search checks addresses and the slot keys at each address.
    (search : findFlatCollision state [] = none) :
    -- The flat form lists the accounts of the state, in the same order and with the same bodies.
    (FlatState.ofState state).accountsByHash = Network.accountsByHash state := by
  have order := FlatState.toList_accounts_ofState_perm search
  -- Use the same storage root for each account in the two traversals.
  obtain ⟨digest, hashed⟩ := Classical.axiomOfChoice fun hash =>
    FlatState.storageRoot_exists_ok ((FlatState.ofState state).storage.getD hash ∅)
  let slim (p : Hash32 × Account) : RangeEntry Item :=
    { hash := p.1, data := slimAccount p.2 (digest p.1) }
  let entry (p : Address × Account) := slim (FlatState.keyHash p.1, p.2)
  have flat : (FlatState.ofState state).accountsByHash =
      .ok ((FlatState.ofState state).accounts.toList.map slim) := by
    refine mapM_eq_ok_map ?_
    rintro ⟨hash, account⟩ _
    simp only [hashed, ok_bind]
    rfl
  have ordinary : Network.accountsByHash state = .ok ((state.accounts.toList.map entry).mergeSort
      fun a b => decide (a.hash.toList ≤ b.hash.toList)) := by
    unfold Network.accountsByHash
    rw [mapM_eq_ok_map (g := entry)]
    · rfl
    rintro ⟨a, account⟩ member
    have inside : a ∈ state.accounts := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
      (by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member]; rfl)
    simp only [← FlatState.storageRoot_getD_ofState search inside, hashed, ok_bind]
    rfl
  rw [flat, ordinary]
  -- The map compares hashes by the same bytes as the sort.
  have sorted : ((FlatState.ofState state).accounts.toList.map slim).Pairwise
      (fun a b => a.hash.toList < b.hash.toList) := by
    refine List.pairwise_map.mpr (Std.ExtTreeMap.ordered_keys_toList.imp fun h => ?_)
    rw [Vector.compare_eq_compare_toList] at h
    exact Std.compare_eq_lt.mp h
  have perm : ((FlatState.ofState state).accounts.toList.map slim).Perm
      (state.accounts.toList.map entry) := by
    have result := order.map slim
    rw [List.map_map] at result
    exact result
  -- The same entries in strictly increasing order give equal lists.
  have distinct : (state.accounts.toList.map entry).Pairwise (fun a b => a.hash ≠ b.hash) := by
    apply perm.pairwise _ (fun h => h.symm)
    refine sorted.imp fun lt eq => ?_
    rw [eq] at lt
    exact List.lt_irrefl _ lt
  exact congrArg Except.ok (List.Perm.eq_of_pairwise
    (fun _ _ _ _ lt gt => absurd gt (List.lt_asymm lt)) sorted
    (pairwise_lt_sorted (fun e : RangeEntry Item => e.hash) distinct)
    (perm.trans (List.mergeSort_perm _ _).symm))

/-- Flat states that agree on accounts and their words give identical replies. -/
theorem accountRangeOfFlatState_congr {held flat : FlatState}
    -- The account maps agree.
    (accounts : held.accounts = flat.accounts)
    -- At each account, every slot hash has the same word in both, 0 when it is not set.
    (words : ∀ hash ∈ flat.accounts, ∀ key,
      (held.storage.getD hash ∅).getD key 0 = (flat.storage.getD hash ∅).getD key 0)
    -- Take any request, including a request for another root.
    (root start limit : Hash32) (bytes : Nat) :
    -- Both the accounts and the proof agree.
    accountRangeOfFlatState held root start limit bytes =
      accountRangeOfFlatState flat root start limit bytes := by
  rw [accountRangeOfFlatState, accountRangeOfFlatState, FlatState.stateRoot_congr accounts words,
    FlatState.accountsByHash_congr accounts words]

/-- The flat and the state server send the same reply unless the search returns a collision. -/
theorem accountRangeOfFlatState_ofState (state : State)
    -- Take any request, including a request for another root.
    (root start limit : Hash32) (bytes : Nat) :
    -- The flat form gives the same accounts and proof nodes, or fails with the same error.
    accountRangeOfFlatState (FlatState.ofState state) root start limit bytes =
      accountRangeOfState state root start limit bytes ∨
      -- The search checks addresses and the slot keys at each address.
      ∃ pair, findFlatCollision state [] = some pair ∧ IsCollision keccak256 pair := by
  cases search : findFlatCollision state [] with
  | some pair => exact .inr ⟨pair, rfl, findFlatCollision_valid search⟩
  | none =>
    obtain same | ⟨_, found, -⟩ := FlatState.stateRoot_ofState state
    · exact .inl (by rw [accountRangeOfFlatState, accountRangeOfState, same,
        FlatState.accountsByHash_ofState search])
    · simp [search] at found

/-- A node gives an answer to every request, from every flat state. -/
theorem accountRangeOfFlatState_ok (flat : FlatState)
    -- Take any request, also one for another root.
    (root start limit : Hash32) (responseBytes : Nat) :
    -- The node gives an answer.
    ∃ answer, accountRangeOfFlatState flat root start limit responseBytes = .ok answer := by
  -- Fix the storage root and the full body of each account.
  obtain ⟨digest, hashed⟩ := Classical.axiomOfChoice fun hash =>
    FlatState.storageRoot_exists_ok (flat.storage.getD hash ∅)
  obtain ⟨value, encoded⟩ := Classical.axiomOfChoice fun hash =>
    Classical.axiomOfChoice fun account => encodeAccount_exists_ok account (digest hash)
  let slim (p : Hash32 × Account) : RangeEntry Item :=
    { hash := p.1, data := slimAccount p.2 (digest p.1) }
  let data := flat.accounts.toList.map fun p => ((⟨p.1.toArray⟩ : ByteArray), value p.1 p.2)
  have entries : flat.trieEntries = .ok data := by
    refine mapM_eq_ok_map ?_
    rintro ⟨hash, account⟩ _
    simp only [hashed, (encoded hash account).1, bind, Except.bind, Except.mapError]
    rfl
  have stored : flat.accountsByHash = .ok (flat.accounts.toList.map slim) := by
    refine mapM_eq_ok_map ?_
    rintro ⟨hash, account⟩ _
    simp only [hashed, ok_bind]
    rfl
  -- The trie has short keys and short values, and no value is empty, so it has a root.
  obtain ⟨held, hplain⟩ := (root_exists_ok_iff keccak256 { secured := false, data }
    (List.forall_mem_map.mpr fun p _ =>
      ⟨by rw [ByteArray.size, Vector.size_toArray]; decide,
        encodeAccount_size_lt (encoded p.1 p.2).1⟩)).mpr
    (List.forall_mem_map.mpr fun p _ =>
      Nat.ne_of_gt (one_le_encode_size _ _ (encoded p.1 p.2).1))
  have held_root : flat.stateRoot = .ok held := by
    rw [FlatState.stateRoot, entries]
    exact hplain
  by_cases other : held = root
  · subst other
    simp only [accountRangeOfFlatState, held_root, stored, ok_bind, ne_eq, not_true_eq_false,
      ↓reduceIte]
    -- The full bodies of the slim accounts are the entries of the state trie.
    have full : ((flat.accounts.toList.map slim).filterMap fun entry =>
        (fullAccount entry.data).map fun v => ((⟨entry.hash.toArray⟩ : ByteArray), v)) = data := by
      rw [List.filterMap_map]
      show _ = List.map _ _
      rw [← List.filterMap_eq_map]
      refine congrArg (List.filterMap · _) (funext fun p => ?_)
      simp [slim, fullAccount_slimAccount (encoded p.1 p.2).1]
    rw [← full] at hplain
    exact accountRangeOfAccounts_ok hplain _ _ _ _
  · -- Without the state of the root, the answer is the empty reply.
    simp only [accountRangeOfFlatState, held_root, ok_bind, ne_eq, other, not_false_eq_true,
      ↓reduceIte]
    exact ⟨_, rfl⟩

/-! ## The storage ranges that the answer sends

See [GetStorageRanges (0x02)][get-storage] and [StorageRanges (0x03)][storage].

[get-storage]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getstorageranges-0x02
[storage]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#storageranges-0x03
-/

private abbrev Slots := List (RangeEntry ByteArray)

/-- A cut keeps whole ranges before the last and stops early only after reaching a slot. -/
private theorem splitStorageRanges_spec (bytes : Nat) (range : Slots) (ranges : List Slots) :
    -- The cut has a last range and a budget for that range.
    ∃ whole last left rest, splitStorageRanges bytes range ranges = (whole, last, left) ∧
      -- Only the tail after that range is dropped.
      range :: ranges = whole ++ last :: rest ∧
      -- A range with no slot can end the answer only at the end of the request.
      (last = [] → rest = []) := by
  induction ranges generalizing bytes range with
  | nil => exact ⟨[], range, bytes, [], rfl, rfl, fun _ => rfl⟩
  | cons next ranges ih =>
    simp only [splitStorageRanges]
    split
    · obtain ⟨whole, last, left, rest, cut, eq, stop⟩ :=
        ih (bytes - (range.map fun entry => 32 + entry.data.size).sum) next
      exact ⟨range :: whole, last, left, rest, by rw [cut], congrArg (range :: ·) eq, stop⟩
    · rename_i h
      exact ⟨[], range, bytes, next :: ranges, rfl, rfl, fun empty => by simp [empty] at h⟩

/-- The last range sends a prefix with at least one slot if possible. -/
private theorem slotsUpToBytes_prefix (bytes : Nat) (slots : Slots) :
    slotsUpToBytes bytes slots <+: slots ∧ (slotsUpToBytes bytes slots = [] → slots = []) := by
  induction slots generalizing bytes with
  | nil => exact ⟨List.prefix_refl _, id⟩
  | cons slot slots ih =>
    rw [slotsUpToBytes]
    refine ⟨(List.prefix_cons_inj slot).mpr ?_, nofun⟩
    split
    · exact List.nil_prefix
    · exact (ih _).1

/-- With several accounts the zero start keeps every slot. -/
private theorem filter_zero_slots (slots : Slots) :
    (slots.filter fun entry =>
      !decide (entry.hash.toList < (Vector.replicate 32 0 : Hash32).toList)) = slots := by
  refine List.filter_eq_self.mpr fun entry _ => ?_
  rw [← decide_not, decide_eq_true_eq]
  exact bytesToNibbleList_le_iff.mp (zeroHash_path_le entry.hash)

/-- The requested ranges start with the whole ones and then the eligible slots of the last. -/
private theorem wanted_split {accounts : List Hash32} {whole rest : List Slots} {last : Slots}
    -- There is one stored range per requested account.
    (hlen : (whole ++ last :: rest).length = accounts.length) (start : Hash32) :
    -- Use the requested start for one account and zero for several.
    let first := if accounts.length = 1 then start else Vector.replicate 32 0
    -- The rule filters only the one range of a single account.
    (if accounts.length = 1 then (whole ++ last :: rest).map
      (·.filter fun entry => !decide (entry.hash.toList < start.toList))
    else whole ++ last :: rest) =
      -- For several accounts a filter from zero keeps the whole last range.
      whole ++ (last.filter fun entry => !decide (entry.hash.toList < first.toList)) :: rest := by
  by_cases one : accounts.length = 1
  · have lengths : whole = [] ∧ rest = [] := by
      simp only [List.length_append, List.length_cons] at hlen
      exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    simp [one, lengths.1, lengths.2]
  · simp only [one, ↓reduceIte, filter_zero_slots]

/-- The answer follows the serving rule for a node that holds this state alone. -/
theorem servesStorageRanges_storageRangesOfState {state : State} {held root start : Hash32}
    {accounts : List Hash32} {bytes : Nat} {slots : List (List (RangeEntry ByteArray))}
    {proof : List ByteArray}
    -- The state has a root.
    (hheld : stateRoot keccak256 state = .ok held)
    -- The node answers the request.
    (answer : storageRangesOfState state root accounts start bytes = .ok (slots, proof)) :
    -- The rule checks the ranges against the slots held under each account hash.
    servesStorageRanges (fun asked => if asked = held then some (slotsByHash state) else none)
      root accounts start slots proof := by
  by_cases same : held = root
  case neg =>
    simp only [storageRangesOfState, hheld, ok_bind, ne_eq, same, not_false_eq_true,
      ↓reduceIte] at answer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj answer)
    simp [servesStorageRanges, storageRangesWanted, Ne.symm same]
  subst held
  cases stored : accounts.mapM (slotsByHash state) with
  | none =>
    simp only [storageRangesOfState, hheld, ok_bind, ne_eq, not_true_eq_false,
      ↓reduceIte, stored] at answer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj answer)
    simp [servesStorageRanges, storageRangesWanted, stored]
  | some ranges =>
    have wanted : storageRangesWanted
        (fun asked => if asked = root then some (slotsByHash state) else none)
        root accounts start = some (if accounts.length = 1 then ranges.map
          (·.filter fun entry => !decide (entry.hash.toList < start.toList)) else ranges) := by
      simp [storageRangesWanted, stored]
      split <;> rfl
    have hlen : ranges.length = accounts.length := mapM_some_length stored
    cases ranges with
    | nil =>
      simp only [storageRangesOfState, hheld, ok_bind, ne_eq, not_true_eq_false,
        ↓reduceIte, stored] at answer
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj answer)
      apply (servesStorageRanges_of_some wanted).mpr
      simp [show accounts = [] from List.length_eq_zero_iff.mp hlen.symm]
    | cons range ranges =>
      obtain ⟨whole, last, left, rest, cut, eq, stop⟩ :=
        splitStorageRanges_spec bytes range ranges
      rw [eq] at hlen wanted
      rw [wanted_split hlen start] at wanted
      simp only [storageRangesOfState, hheld, ok_bind, ne_eq, not_true_eq_false, ↓reduceIte,
        stored, cut] at answer
      obtain ⟨_, _, ha⟩ := bind_ok_iff.mp answer
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
      let first := if accounts.length = 1 then start else Vector.replicate 32 0
      let eligible := last.filter fun entry => !decide (entry.hash.toList < first.toList)
      obtain ⟨⟨tail, joined⟩, empty⟩ := slotsUpToBytes_prefix left eligible
      refine (servesStorageRanges_of_some wanted).mpr ⟨.inr ⟨whole, _, tail, rfl, ?_⟩,
        ?_, fun _ => by simp⟩
      · rw [joined]
        exact ⟨rest, by simp [eligible, first]⟩
      · intro nonempty noneSent
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.append_eq_nil_iff] at noneSent
        have noSlots : eligible = [] := empty noneSent.2
        have noMore : rest = [] := by
          by_cases one : accounts.length = 1
          · simp only [List.length_append, List.length_cons] at hlen
            exact List.length_eq_zero_iff.mp (by omega)
          · apply stop
            simpa only [eligible, first, one, ↓reduceIte, filter_zero_slots] using noSlots
        apply nonempty
        change (whole ++ eligible :: rest).flatten = []
        simp [noSlots, noMore, noneSent.1]

/-! ## The byte limit over all requested accounts -/

/-- A cut of two lists reaches the second exactly when the first is empty or under budget. -/
private theorem slotsUpToBytes_append (bytes : Nat) (xs ys : Slots) :
    slotsUpToBytes bytes (xs ++ ys) =
      if xs.isEmpty || (xs.map fun e => 32 + e.data.size).sum < bytes then
        xs ++ slotsUpToBytes (bytes - (xs.map fun e => 32 + e.data.size).sum) ys
      else slotsUpToBytes bytes xs := by
  induction xs generalizing bytes with
  | nil => simp
  | cons e es ih =>
    simp only [List.cons_append, slotsUpToBytes, List.isEmpty_cons, Bool.false_or,
      decide_eq_true_eq, List.map_cons, List.sum_cons]
    -- The first slot alone can use up the budget.
    by_cases full : bytes ≤ 32 + e.data.size
    · rw [ite_eq_left full, ite_eq_left full, ite_eq_right (by omega)]
    -- The remaining slots have a positive budget, even when there are none.
    rw [ite_eq_right full, ite_eq_right full, ih]
    have room : (es.isEmpty || decide ((es.map fun e => 32 + e.data.size).sum <
        bytes - (32 + e.data.size))) = true ↔
        32 + e.data.size + (es.map fun e => 32 + e.data.size).sum < bytes := by
      simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq]
      constructor
      · rintro (rfl | below)
        · simp only [List.map_nil, List.sum_nil]; omega
        · omega
      · exact fun _ => .inr (by omega)
    simp only [room, Nat.sub_sub]
    split <;> rfl

/-- Splitting at account boundaries spends the same budget as a single cut through all slots. -/
private theorem splitStorageRanges_flatten {bytes : Nat} {range last : Slots}
    {ranges whole : List Slots} {left : Nat}
    (cut : splitStorageRanges bytes range ranges = (whole, last, left)) :
    whole.flatten ++ slotsUpToBytes left last =
      slotsUpToBytes bytes (range :: ranges).flatten := by
  induction ranges generalizing bytes range whole with
  | nil =>
    obtain ⟨rfl, cutTail⟩ := Prod.mk.inj cut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj cutTail
    simp
  | cons next rest ih =>
    rw [List.flatten_cons, slotsUpToBytes_append]
    simp only [splitStorageRanges] at cut
    split
    · rename_i room
      rw [ite_eq_left room] at cut
      obtain ⟨front, final, budget, _, subcut, _, _⟩ :=
        splitStorageRanges_spec (bytes - (range.map fun e => 32 + e.data.size).sum) next rest
      rw [subcut] at cut
      obtain ⟨rfl, cutTail⟩ := Prod.mk.inj cut
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj cutTail
      rw [List.flatten_cons, List.append_assoc, ih subcut]
    · rename_i full
      rw [ite_eq_right full] at cut
      obtain ⟨rfl, cutTail⟩ := Prod.mk.inj cut
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj cutTail
      rfl

/-- A zero limit keeps just the first slot, if any. -/
theorem slotsUpToBytes_zero (xs : List (RangeEntry ByteArray)) :
    slotsUpToBytes 0 xs = xs.take 1 := by
  cases xs <;> simp [slotsUpToBytes]

/-- A cut below the limit retains all slots. -/
theorem slotsUpToBytes_eq_self_of_sum_lt {xs : List (RangeEntry ByteArray)} {limit : Nat}
    -- The slots of the cut have fewer bytes than the limit.
    (small : ((slotsUpToBytes limit xs).map fun e => 32 + e.data.size).sum < limit) :
    -- The cut holds every slot.
    slotsUpToBytes limit xs = xs := by
  induction xs generalizing limit with
  | nil => rfl
  | cons e es ih =>
    rw [slotsUpToBytes] at small ⊢
    simp only [List.map_cons, List.sum_cons] at small
    -- The first slot leaves room because even the full reply falls short.
    have lt : ¬limit ≤ 32 + e.data.size := by omega
    dsimp only
    rw [ite_eq_right lt] at small ⊢
    exact congrArg (e :: ·) (ih (limit := limit - (32 + e.data.size)) (by omega))

/-- Only the last slot can bring a reply to a positive limit. -/
theorem slotsUpToBytes_dropLast_sum_lt {xs : List (RangeEntry ByteArray)} {limit : Nat}
    -- The limit is not zero, since at zero the cut still holds one slot.
    (positive : 0 < limit) :
    -- The slots before the last one have fewer bytes than the limit.
    ((slotsUpToBytes limit xs).dropLast.map fun e => 32 + e.data.size).sum < limit := by
  induction xs generalizing limit with
  | nil => simpa [slotsUpToBytes] using positive
  | cons e es ih =>
    rw [slotsUpToBytes]
    dsimp only
    split
    · simpa using positive
    · rename_i room
      -- Apply the bound to the slots sent with the remaining bytes.
      have small := ih (limit := limit - (32 + e.data.size)) (by omega)
      cases sent : slotsUpToBytes (limit - (32 + e.data.size)) es with
      | nil => simpa using positive
      | cons first more =>
        rw [sent] at small
        simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons] at small ⊢
        omega

/-- The reply spends a single byte budget across all the wanted slots in request order. -/
theorem storageRangesOfState_flatten {state : State} {root start : Hash32}
    {accounts : List Hash32} {bytes : Nat} {wanted sent : List (List (RangeEntry ByteArray))}
    {proof : List ByteArray}
    -- The root matches the request.
    (hheld : stateRoot keccak256 state = .ok root)
    -- All accounts are present, with the starting hash applied to a single account only.
    (hwanted : storageRangesWanted (fun _ => some (slotsByHash state)) root accounts start =
      some wanted)
    -- The node sends the ranges and their proof.
    (answer : storageRangesOfState state root accounts start bytes = .ok (sent, proof)) :
    -- Without the account boundaries, the slots are one cut of the wanted slots by the limit.
    sent.flatten = slotsUpToBytes bytes wanted.flatten := by
  cases stored : accounts.mapM (slotsByHash state) with
  | none => simp [storageRangesWanted, stored] at hwanted
  | some ranges =>
    have hlen : ranges.length = accounts.length := mapM_some_length stored
    simp only [storageRangesOfState, hheld, ok_bind, ne_eq, not_true_eq_false,
      ↓reduceIte, stored] at answer
    cases ranges with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj answer)
      have : accounts.length = 0 := hlen.symm
      simp [storageRangesWanted, stored, this] at hwanted
      subst wanted
      rfl
    | cons range ranges =>
      obtain ⟨whole, last, left, rest, cut, eq, _⟩ := splitStorageRanges_spec bytes range ranges
      simp only [cut] at answer
      obtain ⟨_, _, ha⟩ := bind_ok_iff.mp answer
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
      by_cases one : accounts.length = 1
      · -- One account has no earlier ranges to charge.
        have tail : ranges = [] := by simpa [one] using hlen
        subst ranges
        simp [splitStorageRanges] at cut
        obtain ⟨rfl, rfl, rfl⟩ := cut
        simp [storageRangesWanted, stored, one] at hwanted
        subst wanted
        simp [one]
      · -- Several accounts start at zero, so no range loses a prefix.
        simp [storageRangesWanted, stored, one] at hwanted
        subst wanted
        simp only [one, ↓reduceIte, filter_zero_slots, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        exact splitStorageRanges_flatten cut

/-- The split reaches the final range exactly when the earlier ranges leave room. -/
private theorem splitStorageRanges_length_iff (bytes : Nat) (range : Slots) (rest : List Slots) :
    -- The split reaches the final range.
    (splitStorageRanges bytes range rest).1.length = rest.length ↔
      -- The earlier ranges hold no slot, or their slots cost fewer bytes than the limit.
      let front := (range :: rest).dropLast.flatten
      front = [] ∨ (front.map fun e => 32 + e.data.size).sum < bytes := by
  induction rest generalizing bytes range with
  | nil => simp [splitStorageRanges]
  | cons next more ih =>
    simp only [splitStorageRanges, List.dropLast_cons_cons, List.flatten_cons, List.map_append,
      List.sum_append, List.append_eq_nil_iff, List.length_cons]
    cases range with
    | nil => simpa using ih bytes next
    | cons slot slots =>
      -- A nonempty first range must leave a positive budget for the others.
      simp only [List.isEmpty_cons, Bool.false_or, decide_eq_true_eq, reduceCtorEq, false_and,
        false_or]
      split
      · simp only [List.length_cons, Nat.succ.injEq, ih]
        rename_i room
        constructor
        · rintro (empty | small)
          · rw [empty]
            simpa using room
          · omega
        · exact fun _ => .inr (by omega)
      · simp only [List.length_nil]
        omega

/-- Exactly when a StorageRanges reply reaches the last requested account. -/
theorem storageRangesOfState_length_eq_iff {state : State} {root start : Hash32}
    {accounts : List Hash32} {bytes : Nat} {wanted sent : List (List (RangeEntry ByteArray))}
    {proof : List ByteArray}
    -- The node holds the requested state.
    (hheld : stateRoot keccak256 state = .ok root)
    -- Every requested account is present.
    (hwanted : storageRangesWanted (fun _ => some (slotsByHash state)) root accounts start =
      some wanted)
    -- The node sends these ranges.
    (answer : storageRangesOfState state root accounts start bytes = .ok (sent, proof)) :
    -- The reply has a range for every requested account, the last possibly partial.
    sent.length = wanted.length ↔
      -- All ranges before the last are empty.
      wanted.dropLast.flatten = [] ∨
      -- Or the slots in those ranges leave room for another account.
      (wanted.dropLast.flatten.map fun e => 32 + e.data.size).sum < bytes := by
  cases stored : accounts.mapM (slotsByHash state) with
  | none => simp [storageRangesWanted, stored] at hwanted
  | some ranges =>
    have hlen : ranges.length = accounts.length := mapM_some_length stored
    simp only [storageRangesOfState, hheld, ok_bind, ne_eq, not_true_eq_false,
      ↓reduceIte, stored] at answer
    cases ranges with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj answer)
      have : accounts.length = 0 := hlen.symm
      simp [storageRangesWanted, stored, this] at hwanted
      subst wanted
      simp
    | cons range rest =>
      obtain ⟨whole, last, left, _, cut, _, _⟩ := splitStorageRanges_spec bytes range rest
      simp only [cut] at answer
      obtain ⟨_, _, ha⟩ := bind_ok_iff.mp answer
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
      by_cases one : accounts.length = 1
      · -- A starting hash can shorten a single range but cannot remove it.
        have tail : rest = [] := by simpa [one] using hlen
        subst rest
        simp [splitStorageRanges] at cut
        obtain ⟨rfl, rfl, rfl⟩ := cut
        simp [storageRangesWanted, stored, one] at hwanted
        subst wanted
        simp
      · simp [storageRangesWanted, stored, one] at hwanted
        subst wanted
        simpa only [cut, List.length_append, List.length_cons, List.length_nil,
          Nat.succ.injEq] using splitStorageRanges_length_iff bytes range rest

/-- Exactly when a StorageRanges reply holds every wanted range, empty ones included. -/
theorem storageRangesOfState_eq_wanted_iff {state : State} {root start : Hash32}
    {accounts : List Hash32} {bytes : Nat} {wanted sent : List (List (RangeEntry ByteArray))}
    {proof : List ByteArray}
    -- The node holds the requested state.
    (hheld : stateRoot keccak256 state = .ok root)
    -- Every requested account is present.
    (hwanted : storageRangesWanted (fun _ => some (slotsByHash state)) root accounts start =
      some wanted)
    -- The node sends these ranges.
    (answer : storageRangesOfState state root accounts start bytes = .ok (sent, proof)) :
    -- The reply holds the wanted ranges, including any empty ones.
    sent = wanted ↔
      -- Earlier ranges leave room for the final account, even if that account has no slots.
      (wanted.dropLast.flatten = [] ∨
        (wanted.dropLast.flatten.map fun e => 32 + e.data.size).sum < bytes) ∧
      -- The cut through all wanted slots keeps them all.
      slotsUpToBytes bytes wanted.flatten = wanted.flatten := by
  rw [← storageRangesOfState_length_eq_iff hheld hwanted answer,
    ← storageRangesOfState_flatten hheld hwanted answer]
  refine ⟨fun same => by simp [same], ?_⟩
  rintro ⟨length, flat⟩
  have rule := servesStorageRanges_storageRangesOfState hheld answer
  have present : storageRangesWanted
      (fun asked => if asked = root then some (slotsByHash state) else none)
      root accounts start = some wanted := by
    simpa [storageRangesWanted] using hwanted
  -- Only the last range of a reply by the rule can be partial.
  rcases ((servesStorageRanges_of_some present).mp rule).1 with
    empty | ⟨before, last, rest, rfl, initial⟩
  · rw [empty] at length ⊢
    exact (List.length_eq_zero_iff.mp length.symm).symm
  · have all := initial.eq_of_length (by simpa using length)
    rw [← all] at flat ⊢
    -- With all accounts present, equality of the slot lists leaves no omitted suffix.
    simp at flat
    simp [flat]

/-! ## A node whose state has a root can always answer -/

/-- The encoding of each stored word has between 1 and 33 bytes. -/
private theorem storageEntries_small (storage : Std.ExtTreeMap Bytes32 U256) :
    ∃ data, storageEntries storage = .ok data ∧
      ∀ entry ∈ data, 1 ≤ entry.2.size ∧ entry.2.size ≤ 33 := by
  refine mapM_exists_ok_forall _ ?_
  rintro ⟨key, v⟩ _
  obtain ⟨e, he, bound⟩ := encode_scalar_exists_ok _ v.isLt
  have encoded : Codec.encode v = .ok e := he
  exact ⟨(⟨key.toArray⟩, e), by simp only [encoded]; rfl, one_le_encode_size _ _ he, bound⟩

/-- Any range found under an account hash has short, nonempty values. -/
private theorem short_slots {state : State} {accounts : List Hash32} {ranges : List Slots}
    (read : accounts.mapM (slotsByHash state) = some ranges) :
    ∀ range ∈ ranges, ∀ slot ∈ range, 1 ≤ slot.data.size ∧ slot.data.size ≤ 33 := by
  intro range member
  -- Each range is the lookup of one requested account.
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  rw [mapM_some_getElem? read] at atIndex
  obtain ⟨account, -, head⟩ := Option.bind_eq_some_iff.mp atIndex
  unfold slotsByHash at head
  cases found : state.accounts.keys.find? (fun a => keccak256 ⟨a.toArray⟩ == account) with
  | none => simp [found] at head
  | some a =>
    obtain ⟨entries, encoded, small⟩ := storageEntries_small (state.storage.getD a ∅)
    simp [found, encoded, Except.toOption] at head
    rw [← head]
    intro slot member
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp
      ((List.mergeSort_perm _ _).mem_iff.mp member)
    exact small entry hentry

/-- A storage trie with short, nonempty values has proofs for both boundaries. -/
private theorem storageRangeProof_ok (first : Hash32) (stored sent : Slots)
    (small : ∀ slot ∈ stored, 1 ≤ slot.data.size ∧ slot.data.size ≤ 33) :
    ∃ proof, storageRangeProof first stored sent = .ok proof := by
  unfold storageRangeProof
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨digest, hplain⟩ := (root_exists_ok_iff keccak256
      { secured := false, data := stored.map fun entry => (⟨entry.hash.toArray⟩, entry.data) }
      (List.forall_mem_map.mpr fun entry member =>
        ⟨by rw [ByteArray.size, Vector.size_toArray]; decide,
          Nat.lt_of_le_of_lt (small entry member).2 (by decide)⟩)).mpr
      (List.forall_mem_map.mpr fun entry member => Nat.ne_of_gt (small entry member).1)
    obtain ⟨trie, htrie, -⟩ :=
      map_ok_iff.mp ((root_eq_map_prepareProof keccak256 _).symm.trans hplain)
    obtain ⟨paths, hpaths⟩ := mapM_exists_ok fun (hash : Hash32) _ =>
      (getProof_ok keccak256 hplain ⟨hash.toArray⟩).imp fun _ h =>
        (getProof_of_prepareProof htrie _).symm.trans h
    exact ⟨_, bind_ok_iff.mpr ⟨trie, htrie, bind_ok_iff.mpr ⟨paths, hpaths, rfl⟩⟩⟩

/-- A node answers every GetStorageRanges request, from every state. -/
theorem storageRangesOfState_ok (state : State)
    -- Take any request, also one for another root.
    (root : Hash32) (accounts : List Hash32) (start : Hash32) (bytes : Nat) :
    -- The node gives an answer.
    ∃ answer, storageRangesOfState state root accounts start bytes = .ok answer := by
  -- Every state has a root, here `held`.
  obtain ⟨held, hheld⟩ := stateRoot_exists_ok keccak256 state
  simp only [storageRangesOfState, hheld, ok_bind]
  split
  · exact ⟨_, rfl⟩
  cases read : accounts.mapM (slotsByHash state) with
  | none => exact ⟨_, rfl⟩
  | some ranges =>
    cases ranges with
    | nil => exact ⟨_, rfl⟩
    | cons range ranges =>
      obtain ⟨whole, last, left, rest, cut, eq, -⟩ := splitStorageRanges_spec bytes range ranges
      have small := short_slots read last (by rw [eq]; simp)
      simp only [cut]
      obtain ⟨proof, hproof⟩ := storageRangeProof_ok _ _ _ small
      exact ⟨_, bind_ok_iff.mpr ⟨proof, hproof, rfl⟩⟩

/-- A missing account anywhere in the request forces the empty reply. -/
theorem storageRangesOfState_missing {state : State} {root start missing : Hash32}
    {accounts : List Hash32} {bytes : Nat}
    -- The request includes this hash.
    (asked : missing ∈ accounts)
    -- No address in the state has that hash.
    (absent : ∀ a ∈ state.accounts.keys, keccak256 ⟨a.toArray⟩ ≠ missing) :
    -- The answer has neither ranges nor proof.
    storageRangesOfState state root accounts start bytes = .ok ([], []) := by
  obtain ⟨held, hheld⟩ := stateRoot_exists_ok keccak256 state
  obtain ⟨⟨slots, proof⟩, answer⟩ := storageRangesOfState_ok state root accounts start bytes
  have served := servesStorageRanges_storageRangesOfState hheld answer
  have noSlots : slotsByHash state missing = none := by
    have : (state.accounts.keys.find? fun a => keccak256 ⟨a.toArray⟩ == missing) = none :=
      List.find?_eq_none.mpr fun a mem h => absent a mem (beq_iff_eq.mp h)
    simp [slotsByHash, this]
  -- Another root and a missing account both leave nothing wanted.
  have nothing : storageRangesWanted (fun asked => if asked = held then some (slotsByHash state)
      else none) root accounts start = none := by
    refine storageRangesWanted_eq_none_iff.mpr ?_
    by_cases same : root = held
    · exact .inr ⟨slotsByHash state, by simp [same], missing, asked, noSlots⟩
    · exact .inl (by simp [same])
  obtain ⟨rfl, rfl⟩ := (servesStorageRanges_of_none nothing).mp served
  exact answer

/-! ## The storage tries of the requested accounts -/

private abbrev StorageTrie := Hash32 × List (ByteArray × ByteArray)

/-- The secured trie has the given storage root and its paths increase strictly. -/
private def OrderedStorage (t : StorageTrie) : Prop :=
  Trie.root keccak256 { secured := true, data := t.2 } = .ok t.1 ∧
    isChain (· < ·) (t.2.map fun slot => bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true

/-- With no address collision, a lookup by hash reads the storage of the requested address. -/
private theorem slotsByHash_eq {state : State} {a : Address}
    -- The account exists.
    (mem : a ∈ state.accounts.keys)
    -- No two different addresses of the state have the same hash.
    (search : findKeyCollision keccak256
      (state.accounts.keys.map fun address => ⟨address.toArray⟩) = none)
    {entries : List (ByteArray × ByteArray)}
    -- The storage entries are the encoded nonzero words.
    (encoded : storageEntries (state.storage.getD a ∅) = .ok entries) :
    -- The node sorts those entries by the hashes of the slot keys.
    slotsByHash state (keccak256 ⟨a.toArray⟩) = some (storageRangeEntries
      (entries.mergeSort fun x y => decide ((keccak256 x.1).toList ≤ (keccak256 y.1).toList))) := by
  have found : (state.accounts.keys.find? fun b =>
      keccak256 ⟨b.toArray⟩ == keccak256 ⟨a.toArray⟩) = some a := by
    cases h : state.accounts.keys.find? _ with
    | none => exact False.elim (List.find?_eq_none.mp h a mem (by simp))
    | some b =>
      have eq : b = a := by
        apply Decidable.byContradiction
        intro differ
        have same := List.find?_some h
        simp at same
        exact hash_ne_of_findKeyCollision keccak256 _ search _
          (List.mem_map.mpr ⟨b, List.mem_of_find?_eq_some h, rfl⟩) _
          (List.mem_map.mpr ⟨a, mem, rfl⟩) (fun same => differ (bytes_injective same))
          same
      rw [eq]
  simp only [slotsByHash, found, encoded, Option.bind_eq_bind, Option.bind_some,
    Except.toOption, storageRangeEntries]
  apply congrArg some
  exact (List.map_mergeSort (f := fun entry : ByteArray × ByteArray =>
    { hash := keccak256 entry.1, data := entry.2 : RangeEntry ByteArray }) fun _ _ _ _ => rfl).symm

/-- The state supplies all the requested tries in order, unless two slot keys share a hash. -/
private theorem storage_witnesses {state : State} {root : Hash32} {addresses : List Address}
    -- The state has the requested root.
    (hroot : stateRoot keccak256 state = .ok root)
    -- It holds every requested account.
    (present : ∀ a ∈ addresses, a ∈ state.accounts.keys)
    -- The address search found no collision.
    (search : findKeyCollision keccak256
      (state.accounts.keys.map fun address => ⟨address.toArray⟩) = none) :
    -- Each trie has the storage root of its account.
    (∃ tries : List StorageTrie, (addresses.mapM fun a =>
        storageRoot keccak256 (state.storage.getD a ∅)) = .ok (tries.map Prod.fst) ∧
      -- The slots of the node come from these tries.
      (addresses.map fun a => keccak256 ⟨a.toArray⟩).mapM (slotsByHash state) =
        some (tries.map fun t => storageRangeEntries t.2) ∧
      -- All those tries are sorted and have the claimed roots.
      ∀ t ∈ tries, OrderedStorage t) ∨
    -- Or the search finds two keys with one hash in a requested account.
    ∃ a ∈ addresses, ∃ entries pair, storageEntries (state.storage.getD a ∅) = .ok entries ∧
      findKeyCollision keccak256 (entries.map Prod.fst) = some pair ∧
      -- The keys differ but their hashes agree.
      IsCollision keccak256 pair := by
  induction addresses with
  | nil => exact .inl ⟨[], rfl, rfl, by simp⟩
  | cons a addresses ih =>
    rcases ih (fun b hb => present b (List.mem_cons_of_mem _ hb)) with
      ⟨tries, roots, slots, ordered⟩ | ⟨b, hb, collision⟩
    case inr => exact .inr ⟨b, List.mem_cons_of_mem _ hb, collision⟩
    -- Computing the state root computed the storage root at this address.
    have mem := present a List.mem_cons_self
    obtain ⟨_, hentries, -⟩ := stateRoot_eq_ok_iff.mp hroot
    rw [stateEntries_eq keccak256] at hentries
    have member := mem
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys] at member
    obtain ⟨⟨_, account⟩, hmem, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, step⟩ := mapM_ok_of_mem hentries _ hmem
    obtain ⟨digest, hstorage, -⟩ := bind_ok_iff.mp step
    obtain ⟨entries, encoded, -⟩ := storageRoot_eq_ok_iff.mp hstorage
    cases keys : findKeyCollision keccak256 (entries.map Prod.fst) with
    | some pair =>
      exact .inr ⟨_, List.mem_cons_self, entries, pair, encoded, keys,
        findKeyCollision_valid keccak256 _ keys⟩
    | none =>
      -- Sorting preserves the root and makes the order strict.
      let sorted := entries.mergeSort fun x y =>
        decide ((keccak256 x.1).toList ≤ (keccak256 y.1).toList)
      have perm : sorted.Perm entries := List.mergeSort_perm _ _
      have same := (storageRoot_perm keccak256 encoded perm.symm).resolve_right
        fun ⟨_, found, _⟩ => by rw [keys] at found; cases found
      have distinct := List.pairwise_map.mp (List.pairwise_map.mp
        (nodup_map_of_findKeyCollision keccak256 _ (storageEntries_nodup encoded) keys))
      have strict := pairwise_lt_sorted (fun x : ByteArray × ByteArray => keccak256 x.1) distinct
      refine .inl ⟨(digest, sorted) :: tries,
        mapM_cons_ok.mpr ⟨_, _, hstorage, roots, rfl⟩, ?_, List.forall_mem_cons.mpr
          ⟨⟨same.symm.trans hstorage, isChain_decide_of_pairwise
            (List.pairwise_map.mpr (strict.imp bytesToNibbleList_lt_iff.mpr))⟩, ordered⟩⟩
      rw [List.map_cons]
      erw [List.mapM_cons (m := Option) (f := slotsByHash state),
        slotsByHash_eq mem search encoded, slots]
      rfl

/-! ## The storage range check -/

/-- Whether a slot follows the last one sent in its account, when the ranges follow the stored. -/
def moreStorageSlots (stored sent : List (List (RangeEntry ByteArray))) : Bool :=
  -- The peer may have stopped before the last requested account.
  stored[sent.length - 1]?.any fun range =>
    (sent.getLast?.bind List.getLast?).any fun last =>
      range.any fun slot => decide (last.hash.toList < slot.hash.toList)

/-- Only the storage trie of the last range determines whether more slots follow. -/
private theorem moreStorageSlots_last (whole rest : List Slots) (last sent : Slots) :
    moreStorageSlots (whole ++ last :: rest) (whole ++ [sent]) =
      sent.getLast?.any fun endSlot =>
        last.any fun slot => decide (endSlot.hash.toList < slot.hash.toList) := by
  simp only [moreStorageSlots, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getLast?_append]
  rfl

/-- No slot of a whole range follows its last slot. -/
private theorem no_more_of_whole {t : StorageTrie} (ordered : OrderedStorage t) :
    ((storageRangeEntries t.2).getLast?.any fun last =>
      (storageRangeEntries t.2).any fun slot => decide (last.hash.toList < slot.hash.toList)) =
        false := by
  have strict := (isChain_decide_iff_pairwise (R := (· < ·))
    (fun _ _ _ => List.lt_trans)).mp ordered.2
  have increasing : (storageRangeEntries t.2).Pairwise fun a b =>
      a.hash.toList < b.hash.toList :=
    List.pairwise_map.mpr ((List.pairwise_map.mp strict).imp bytesToNibbleList_lt_iff.mp)
  cases h : (storageRangeEntries t.2).getLast? with
  | none => rfl
  | some last =>
    obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp h
    rw [eq, List.pairwise_append] at increasing
    rw [Option.any_some, List.any_eq_false, eq]
    intro slot member after
    rcases List.mem_append.mp member with before | same
    · exact List.lt_asymm (increasing.2.2 slot before last List.mem_cons_self)
        (of_decide_eq_true after)
    · obtain rfl := List.mem_singleton.mp same
      exact List.lt_irrefl _ (of_decide_eq_true after)

/-- The last range passes with its boundary paths, or the proof contains a collision. -/
private theorem verify_storage_last (whole : List StorageTrie) (t : StorageTrie)
    -- Take the requested start, the effective start, the later accounts and the bytes left.
    (start first : Hash32) (remaining : List Hash32) (bytes : Nat) {proof : List ByteArray}
    -- Only a single account uses the requested start.
    (hfirst : first = if (whole.map Prod.fst ++ t.1 :: remaining).length = 1 then start
      else Vector.replicate 32 0)
    -- Each whole trie has its storage root and strictly increasing paths.
    (before : ∀ entry ∈ whole, OrderedStorage entry)
    -- So does the last trie.
    (ordered : OrderedStorage t)
    -- Take the slots sent from the last range.
    (sent : Slots)
    -- The node takes the first slots from the start up to the byte limit.
    (hsent : sent = slotsUpToBytes bytes ((storageRangeEntries t.2).filter fun entry =>
      !decide (entry.hash.toList < first.toList)))
    -- The proof comes from this last trie.
    (built : storageRangeProof first (storageRangeEntries t.2) sent = .ok proof) :
    -- The requester learns whether any slot of that trie follows the last one sent.
    verifyStorageRanges (whole.map Prod.fst ++ t.1 :: remaining) start
        (whole.map (fun entry => storageRangeEntries entry.2) ++ [sent]) proof =
      .ok (.ofMore (sent.getLast?.any fun last =>
        (storageRangeEntries t.2).any fun slot => decide (last.hash.toList < slot.hash.toList))) ∨
    -- Otherwise the proof contains two different nodes with one hash.
    ∃ pair, findCrossCollision keccak256 proof proof = some pair ∧ IsCollision keccak256 pair := by
  have fromStart : ((storageRangeEntries t.2).filter fun entry =>
      !decide (entry.hash.toList < first.toList)) =
      storageRangeEntries (t.2.filter fun slot => bytesToNibbleList ⟨first.toArray⟩ ≤
        bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) := by
    unfold storageRangeEntries
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun slot _ => ?_)
    rw [Function.comp_apply, ← decide_not, decide_eq_decide]
    exact (bytesToNibbleList_le_iff (a := ⟨first.toArray⟩)
      (b := ⟨(keccak256 slot.1).toArray⟩)).symm
  rw [fromStart] at hsent
  obtain ⟨initial, empty⟩ := slotsUpToBytes_prefix bytes
    (slots := storageRangeEntries (t.2.filter fun slot => bytesToNibbleList ⟨first.toArray⟩ ≤
      bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩))
  rw [← hsent] at initial empty
  unfold storageRangeProof at built
  split at built
  · -- The entire trie went without a proof, so the filter kept all of its slots.
    rename_i allSent
    clear hsent
    subst sent
    obtain rfl := Except.ok.inj built
    have size := initial.length_le
    simp only [storageRangeEntries, List.length_map] at size
    have kept := List.filter_sublist.eq_of_length_le size
    rw [no_more_of_whole ordered]
    exact .inl (verifyStorageRanges_whole whole t.1 start first remaining hfirst before
      ordered.1 ordered.2 fun slot member => of_decide_eq_true
        (List.filter_eq_self.mp kept slot member))
  · -- Read the paths from the trie prepared by the server.
    obtain ⟨trie, prepared, built⟩ := bind_ok_iff.mp built
    obtain ⟨paths, pathsEq, built⟩ := bind_ok_iff.mp built
    obtain rfl := Except.ok.inj built
    obtain ⟨left, others, hleft, hothers, rfl⟩ := mapM_cons_ok.mp pathsEq
    have leftPath := (getProof_of_prepareProof prepared _).trans hleft
    simp only [storageRangeEntries, List.map_map, Function.comp_def] at leftPath
    cases lastEq : sent.getLast? with
    | none =>
      -- An empty suffix needs only the proof of the start.
      obtain rfl := List.getLast?_eq_none_iff.mp lastEq
      have sub : ∀ node ∈ left, node ∈ (left :: others).flatten.eraseDups := by
        simp +contextual
      have prior := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp (empty rfl))
      exact (verifyStorageRanges_complete_nil whole t.1 start first remaining hfirst before
        ordered.1 ordered.2 (fun slot member => by simpa using prior slot member)
        leftPath sub).imp id fun ⟨_, found, _⟩ =>
          findCrossCollision_self_of_subset keccak256 sub found
    | some last =>
      -- Lift the last sent hash to its original slot key.
      have taken := List.prefix_iff_eq_take.mp initial
      unfold storageRangeEntries at taken
      rw [← List.map_take] at taken
      have mapped := lastEq
      rw [taken, List.getLast?_map] at mapped
      obtain ⟨key, hkey, rfl⟩ := Option.map_eq_some_iff.mp mapped
      rw [lastEq] at hothers
      obtain ⟨right, rest, hright, _, rfl⟩ := mapM_cons_ok.mp hothers
      have rightPath := (getProof_of_prepareProof prepared _).trans hright
      simp only [storageRangeEntries, List.map_map, Function.comp_def] at rightPath
      have sub : ∀ node ∈ left ++ right,
          node ∈ (left :: right :: rest).flatten.eraseDups := by
        simp +contextual [or_imp]
      have check := verifyStorageRanges_complete whole t.1 start first remaining sent.length
        hfirst before ordered.1 ordered.2 rfl hkey leftPath rightPath sub
      simp only [storageRangeEntries, ← taken] at check
      refine check.imp (fun h => h.trans ?_) fun ⟨_, found, _⟩ =>
        findCrossCollision_self_of_subset keccak256 sub found
      simp only [storageRangeEntries, Option.any_some, List.any_map, bytesToNibbleList_lt_iff]
      rfl

/-- The requester accepts the ranges of present accounts or a search returns a collision. -/
theorem verifyStorageRanges_storageRangesOfState {state : State} {root start : Hash32}
    {addresses : List Address} {bytes : Nat}
    {slots : List (List (RangeEntry ByteArray))} {proof : List ByteArray}
    -- The node holds the requested state.
    (hroot : stateRoot keccak256 state = .ok root)
    -- The request names at least one account.
    (asked : addresses ≠ [])
    -- All requested accounts are present, even those beyond the byte limit.
    (present : ∀ a ∈ addresses, a ∈ state.accounts.keys)
    -- The request names each account by the hash of its address.
    (answer : storageRangesOfState state root
      (addresses.map fun a => keccak256 ⟨a.toArray⟩) start bytes = .ok (slots, proof)) :
    -- The storage roots come from the state in request order.
    (∃ roots stored, (addresses.mapM fun a => storageRoot keccak256 (state.storage.getD a ∅)) =
        .ok roots ∧
      -- The node has these ranges before it cuts the answer.
      (addresses.map fun a => keccak256 ⟨a.toArray⟩).mapM (slotsByHash state) = some stored ∧
      -- The check says whether another slot follows in the last account served.
      verifyStorageRanges roots start slots proof = .ok (.ofMore (moreStorageSlots stored slots))) ∨
    -- Or two nodes of the proof have the same hash.
    (∃ pair, findCrossCollision keccak256 proof proof = some pair ∧ IsCollision keccak256 pair) ∨
    -- Or two different addresses of the state have the same hash.
    (∃ pair, findKeyCollision keccak256
        (state.accounts.keys.map fun a => ⟨a.toArray⟩) = some pair ∧ IsCollision keccak256 pair) ∨
    -- Or two different slot keys of a requested account have the same hash.
    ∃ a ∈ addresses, ∃ entries pair, storageEntries (state.storage.getD a ∅) = .ok entries ∧
      findKeyCollision keccak256 (entries.map Prod.fst) = some pair ∧
      -- The keys differ but their hashes agree.
      IsCollision keccak256 pair := by
  cases search : findKeyCollision keccak256
      (state.accounts.keys.map fun a => ⟨a.toArray⟩) with
  | some pair => exact .inr (.inr (.inl ⟨pair, rfl, findKeyCollision_valid keccak256 _ search⟩))
  | none =>
  rcases storage_witnesses hroot present search with ⟨tries, roots, stored, ordered⟩ | collision
  case inr => exact .inr (.inr (.inr collision))
  have length := mapM_ok_length roots
  rw [List.length_map] at length
  cases tries with
  | nil => exact False.elim (asked (List.length_eq_zero_iff.mp length.symm))
  | cons t ts =>
    -- The split of the wire entries is a split of the corresponding storage tries.
    obtain ⟨front, last, left, rest, cut, splitEq, -⟩ := splitStorageRanges_spec bytes
      (storageRangeEntries t.2) (ts.map fun entry => storageRangeEntries entry.2)
    have splitTries : ((t :: ts).map fun entry => storageRangeEntries entry.2) =
        front ++ last :: rest := splitEq
    obtain ⟨whole, after, eq, hwhole, hafter⟩ := List.map_eq_append_iff.mp splitTries
    obtain ⟨final, others, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hafter
    subst front
    simp only [storageRangesOfState, hroot, ok_bind, ne_eq, not_true_eq_false, ↓reduceIte] at answer
    erw [stored, List.map_cons, List.length_map] at answer
    simp only [cut] at answer
    obtain ⟨nodes, built, ha⟩ := bind_ok_iff.mp answer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
    rw [eq, List.forall_mem_append, List.forall_mem_cons] at ordered
    -- Count the requested accounts, including those beyond the cut.
    have first : (if addresses.length = 1 then start else Vector.replicate 32 0) =
        if (whole.map Prod.fst ++ final.1 :: others.map Prod.fst).length = 1 then start
        else Vector.replicate 32 0 := by
      rw [eq] at length
      simp only [List.length_append, List.length_map, List.length_cons] at length ⊢
      rw [length]
    have check := verify_storage_last whole final start _ (others.map Prod.fst) left first
      ordered.1 ordered.2.1 _ rfl built
    refine check.imp (fun accepted => ⟨_, _, roots, stored, ?_⟩) .inl
    rw [eq, List.map_append, List.map_append, List.map_cons, List.map_cons, moreStorageSlots_last]
    exact accepted

/-- Only a partial last range has a proof: the paths to the start and to the last slot sent. -/
theorem storageRangesOfState_proof {state : State} {root start : Hash32}
    {accounts : List Hash32} {bytes : Nat} {whole : List (List (RangeEntry ByteArray))}
    {sent : List (RangeEntry ByteArray)} {proof : List ByteArray}
    -- The answer ends with the range in question.
    (answer : storageRangesOfState state root accounts start bytes =
      .ok (whole ++ [sent], proof)) :
    -- The full trie is the one at the same position in the request.
    ∃ ranges stored, accounts.mapM (slotsByHash state) = some ranges ∧
      ranges[whole.length]? = some stored ∧
      -- A whole trie has no proof.
      if sent = stored then proof = [] else
        -- Otherwise prove the effective start, even for an empty suffix.
        let first := if accounts.length = 1 then start else Vector.replicate 32 0
        -- The other endpoint is the last slot sent, if any.
        let ends := first :: (sent.getLast?.map (·.hash)).toList
        -- Each node of these paths appears once.
        ∃ paths, (ends.mapM fun hash => getProof keccak256
            { secured := false, data := stored.map fun entry => (⟨entry.hash.toArray⟩, entry.data) }
            ⟨hash.toArray⟩) = .ok paths ∧ proof = paths.flatten.eraseDups := by
  -- An answer with a range comes from a state with the requested root.
  obtain ⟨held, hroot⟩ := stateRoot_exists_ok keccak256 state
  obtain rfl : held = root := Decidable.byContradiction fun other => by
    simp only [storageRangesOfState, hroot, ok_bind, ne_eq, other, not_false_eq_true,
      ↓reduceIte] at answer
    simp [pure, Except.pure] at answer
  simp only [storageRangesOfState, hroot, ok_bind, ne_eq, not_true_eq_false, ↓reduceIte] at answer
  cases read : accounts.mapM (slotsByHash state) with
  | none => simp [read, pure, Except.pure] at answer
  | some ranges =>
    cases ranges with
    | nil => simp [read, pure, Except.pure] at answer
    | cons range ranges =>
      obtain ⟨front, last, left, rest, cut, eq, -⟩ := splitStorageRanges_spec bytes range ranges
      simp only [read, cut] at answer
      obtain ⟨_, built, ha⟩ := bind_ok_iff.mp answer
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp same
      refine ⟨_, last, rfl, ?_, ?_⟩
      · rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · unfold storageRangeProof at built
        generalize (if accounts.length = 1 then start else Vector.replicate 32 0) = first at built ⊢
        split
        · rename_i full
          rw [ite_eq_left full] at built
          exact (Except.ok.inj built).symm
        · rename_i part
          rw [ite_eq_right part] at built
          obtain ⟨_, prepared, built⟩ := bind_ok_iff.mp built
          obtain ⟨paths, hp, built⟩ := bind_ok_iff.mp built
          exact ⟨paths, (mapM_congr fun _ _ => getProof_of_prepareProof prepared _).trans hp,
            (Except.ok.inj built).symm⟩

/-! ## The bytecodes of the state -/

/-- The reply keeps the first available codes, in request order. -/
theorem byteCodesOfState_prefix (state : State) (limit : Nat) (hashes : List Hash32) :
    (byteCodesOfState state limit hashes).IsPrefix
      (hashes.filterMap fun hash => (state.getCode hash).toOption) := by
  induction hashes generalizing limit with
  | nil => exact List.nil_prefix
  | cons hash rest ih =>
    cases found : state.getCode hash with
    | error => simpa [byteCodesOfState, List.filterMap, found, Except.toOption] using ih limit
    | ok code =>
      simp only [byteCodesOfState, found, List.filterMap, Except.toOption]
      split
      · simp
      · exact (List.prefix_cons_inj code).mpr (ih _)

/-- The peer sends no bytecodes exactly when every requested lookup fails. -/
theorem byteCodesOfState_nil_iff (state : State) (limit : Nat) (hashes : List Hash32) :
    byteCodesOfState state limit hashes = [] ↔
      ∀ hash ∈ hashes, (state.getCode hash).toOption = none := by
  induction hashes with
  | nil => simp [byteCodesOfState]
  | cons hash rest ih =>
    cases found : state.getCode hash <;> simp [byteCodesOfState, ih, found, Except.toOption]

/-- The reply follows the serving rule of GetByteCodes, for the codes that the state holds. -/
theorem servesCodes_byteCodesOfState (state : State) (limit : Nat) (hashes : List Hash32) :
    servesCodes (fun hash => (state.getCode hash).toOption) hashes
      (byteCodesOfState state limit hashes) = true :=
  servesCodes_eq_true_iff.mpr ⟨byteCodesOfState_prefix state limit hashes, fun available empty =>
    available (List.filterMap_eq_nil_iff.mpr ((byteCodesOfState_nil_iff ..).mp empty))⟩

/-- If the reply falls short of the byte limit, the peer sent every available code. -/
theorem byteCodesOfState_eq_filterMap_of_sum_lt {state : State} {limit : Nat}
    {hashes : List Hash32}
    -- The codes of the reply have fewer bytes than the limit.
    (small : ((byteCodesOfState state limit hashes).map ByteArray.size).sum < limit) :
    -- The reply holds every available code, in request order.
    byteCodesOfState state limit hashes =
      hashes.filterMap fun hash => (state.getCode hash).toOption := by
  induction hashes generalizing limit with
  | nil => rfl
  | cons hash rest ih =>
    cases found : state.getCode hash with
    | error =>
      simp only [byteCodesOfState, found, List.filterMap, Except.toOption] at small ⊢
      exact ih small
    | ok code =>
      simp only [byteCodesOfState, found, List.filterMap, Except.toOption, List.map_cons,
        List.sum_cons] at small ⊢
      have room : ¬limit ≤ code.size := by omega
      rw [ite_eq_right room] at small ⊢
      rw [ih (limit := limit - code.size) (by omega)]
      rfl

/-- At a byte limit of zero, the reply holds the first available code alone. -/
theorem byteCodesOfState_zero (state : State) (hashes : List Hash32) :
    byteCodesOfState state 0 hashes =
      (hashes.filterMap fun hash => (state.getCode hash).toOption).take 1 := by
  induction hashes with
  | nil => rfl
  | cons hash rest ih =>
    cases found : state.getCode hash <;>
      simp [byteCodesOfState, found, List.filterMap, Except.toOption, ih]

/-- The codes before the last stay below a nonzero limit, so the last is the first to reach it. -/
theorem byteCodesOfState_dropLast_sum_lt {state : State} {limit : Nat} {hashes : List Hash32}
    -- The limit is not zero, since at zero the reply still holds one code.
    (positive : 0 < limit) :
    -- The codes before the last one have fewer bytes than the limit.
    ((byteCodesOfState state limit hashes).dropLast.map ByteArray.size).sum < limit := by
  induction hashes generalizing limit with
  | nil => simpa [byteCodesOfState] using positive
  | cons hash rest ih =>
    cases found : state.getCode hash with
    | error => simpa [byteCodesOfState, found] using ih positive
    | ok code =>
      simp only [byteCodesOfState, found]
      split
      · simpa using positive
      · rename_i room
        have below := ih (limit := limit - code.size) (by omega)
        cases sent : byteCodesOfState state (limit - code.size) rest with
        | nil => simpa using positive
        | cons first more =>
          rw [sent] at below
          simp only [List.dropLast_cons_cons, List.map_cons, List.sum_cons] at below ⊢
          omega

/-- A larger byte limit keeps all the codes sent at a smaller one, in order. -/
theorem byteCodesOfState_prefix_of_le (state : State) (hashes : List Hash32)
    {small large : Nat} (grows : small ≤ large) :
    byteCodesOfState state small hashes <+: byteCodesOfState state large hashes := by
  induction hashes generalizing small large with
  | nil => exact List.nil_prefix
  | cons hash rest ih =>
    cases found : state.getCode hash with
    | error => simpa [byteCodesOfState, found] using ih grows
    | ok code =>
      simp only [byteCodesOfState, found, List.prefix_cons_inj]
      -- If the smaller budget admits another lookup, so does the larger one.
      split
      · exact List.nil_prefix
      · rw [ite_eq_right (by omega)]
        exact ih (Nat.sub_le_sub_right grows _)

/-- Exactly when the reply holds every available code, empty codes included. -/
theorem byteCodesOfState_eq_filterMap_iff (state : State) (limit : Nat) (hashes : List Hash32) :
    -- The reply holds each successful lookup, in request order.
    byteCodesOfState state limit hashes =
        hashes.filterMap (fun hash => (state.getCode hash).toOption) ↔
      -- The first available code always goes out, even at a limit of zero.
      (hashes.filterMap fun hash => (state.getCode hash).toOption).length ≤ 1 ∨
      -- Otherwise the codes before the last stay below the limit, so the last one is still sent.
      ((hashes.filterMap fun hash => (state.getCode hash).toOption).dropLast.map
        ByteArray.size).sum < limit := by
  constructor
  · intro full
    by_cases zero : limit = 0
    · subst limit
      left
      rw [← full, byteCodesOfState_zero, List.length_take]
      omega
    · right
      rw [← full]
      exact byteCodesOfState_dropLast_sum_lt (by omega)
  · intro fits
    have initial := byteCodesOfState_prefix state limit hashes
    rcases fits with few | room
    · apply initial.eq_of_length_le
      by_cases empty : byteCodesOfState state limit hashes = []
      · rw [List.filterMap_eq_nil_iff.mpr ((byteCodesOfState_nil_iff ..).mp empty)]
        exact Nat.zero_le _
      · exact Nat.le_trans few (List.length_pos_iff.mpr empty)
    · -- A shorter reply lies within the codes before the last, so it stays below the limit.
      obtain ⟨tail, eq⟩ := initial
      cases tail with
      | nil => simpa using eq
      | cons next rest =>
        rw [← eq, List.dropLast_append_cons, List.map_append, List.sum_append] at room
        exact byteCodesOfState_eq_filterMap_of_sum_lt (by omega)

end EthLib.Execution.Network
