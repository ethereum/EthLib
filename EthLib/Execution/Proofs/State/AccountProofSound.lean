module

public import EthLib.Execution.Proofs.State.AccountProofOfState
import EthLib.Execution.Proofs.State.Account
import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: an answer of `eth_getProof` that passes the check matches the state

An answer that passes its check against the root of a state gives the outcome of that state.

For an account, the answer then gives its fields, its storage root and the word of each slot.

For no account, it gives the fields of an absent account and the word `0` for each slot.

Otherwise a search over the answer and the state finds a collision of the hash.

Source: the account and storage proofs of [EIP-1186][eip-1186].

[eip-1186]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-1186.md
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp

namespace AccountProof

/-- A collision of the hash that an answer shows against a state, if any.

It looks for two addresses with one hash among the address and those of the state.

It looks for two slots with one hash among the slots and the storage keys of the address.

It then compares each proof of the answer, node by node, with the proof that the state gives. -/
def findGetProofCollision (hash : ByteArray → Hash32) (state : State) (p : AccountProof) :
    Option (ByteArray × ByteArray) :=
  -- The slots that the answer proves.
  let keys := p.storageProof.map (·.key)
  (findAnswerCollision hash state p.address keys).or <|
    match stateRoot hash state, ofState hash state p.address keys with
    | .ok stateRoot', .ok own =>
      -- The account proof, as the check reads it, against the proof that the state gives.
      (findProofCollision hash (readNodes hash stateRoot' p.accountProof) own.accountProof).or <|
        -- Each slot proof, read against the storage root of the answer, against the state's own.
        (p.storageProof.zip own.storageProof).findSome? fun (slot, ownSlot) =>
          findProofCollision hash (readNodes hash p.storageHash slot.proof) ownSlot.proof
    | _, _ => none

/-- A proof, read against any root, holds no collision with itself. -/
private theorem findProofCollision_readNodes_self (hash : ByteArray → Hash32) (root : Hash32)
    (proof : List ByteArray) :
    findProofCollision hash (readNodes hash root proof) proof = none := by
  cases proof with
  | nil =>
    generalize readNodes hash root [] = read
    cases read <;> rfl
  | cons node rest => exact findProofCollision_self hash (node :: rest)

/-- The answer that a state gives keeps the address and the slots, and holds the tries' proofs. -/
private theorem ofState_spec {hash : ByteArray → Hash32} {state : State} {address : Address}
    -- Take the slots asked for and the answer `own`.
    {keys : List StorageKey} {own : AccountProof}
    -- The state gives the answer `own` for the address and the slots.
    (h : ofState hash state address keys = .ok own) :
    -- The answer keeps the address.
    own.address = address ∧
      -- It keeps the slots, in order.
      own.storageProof.map (·.key) = keys ∧
      -- Its account proof is the proof of the address in the state trie.
      (∃ entries, stateEntries hash state = .ok entries ∧
        getProof hash { secured := true, data := entries } ⟨address.toArray⟩ =
          .ok own.accountProof) ∧
      -- For an account, each slot proof is the proof of the slot in the storage trie.
      ∀ sentries, storageEntries (state.storage.getD address ∅) = .ok sentries →
        state.accounts[address]? ≠ none → ∀ s ∈ own.storageProof,
          getProof hash { secured := true, data := sentries } ⟨s.key.slot.toArray⟩ =
            .ok s.proof := by
  cases hentries : stateEntries hash state with
  | error e => simp [ofState, hentries, bind, Except.bind] at h
  | ok entries =>
  cases haccProof : getProof hash ⟨true, entries⟩ ⟨address.toArray⟩ with
  | error e => simp [ofState, hentries, haccProof, bind, Except.bind] at h
  | ok accountProof =>
  simp only [ofState, hentries, haccProof, bind, Except.bind, pure, Except.pure] at h
  cases hacc : state.accounts[address]? with
  | none =>
    simp only [hacc, Except.ok.injEq] at h
    subst h
    refine ⟨rfl, ?_, ⟨entries, rfl, haccProof⟩, fun _ _ hne => absurd rfl hne⟩
    simp [List.map_map, Function.comp_def]
  | some account =>
    simp only [hacc] at h
    cases hsentries : storageEntries (state.storage.getD address ∅) with
    | error e => simp [hsentries, Except.mapError] at h
    | ok sentries =>
    simp only [hsentries, Except.mapError] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i prepared hprepared
    split at h
    · cases h
    rename_i slots hmap
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨rfl, ?_, ⟨entries, rfl, haccProof⟩, fun sentries' hsentries' _ s hs => ?_⟩
    · refine (map_of_mapM_ok (p := (·.key)) (q := id) (fun key s hs => ?_) hmap).trans
        (List.map_id keys)
      split at hs
      · cases hs
      simp only [Except.ok.injEq] at hs
      subst hs
      rfl
    · cases hsentries'
      obtain ⟨key, -, hs⟩ := mapM_ok_mem hmap s hs
      split at hs
      · cases hs
      rename_i proof hproof
      simp only [Except.ok.injEq] at hs
      subst hs
      rw [getProof_of_prepareProof hprepared]
      exact hproof

/-- A state with a root gives an answer for every address and every list of slots. -/
private theorem ofState_exists {hash : ByteArray → Hash32} {state : State} {stateRoot' : Hash32}
    (hroot : stateRoot hash state = .ok stateRoot') (address : Address)
    (keys : List StorageKey) : ∃ own, ofState hash state address keys = .ok own := by
  obtain ⟨entries, hentries, htrie⟩ := stateRoot_eq_ok_iff.mp hroot
  obtain ⟨accountProof, haccProof⟩ := getProof_ok hash htrie ⟨address.toArray⟩
  have hfind := find_stateEntries hentries address
  cases hacc : state.accounts[address]? with
  | none =>
    simp only [ofState, hentries, haccProof, hacc, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  | some account =>
  -- The account has an entry, so its storage has a root.
  cases hf : (entries.find? fun entry => entry.1 = ⟨address.toArray⟩).map Prod.snd with
  | none =>
    rw [hf, hacc] at hfind
    cases hfind
  | some bytes =>
  rw [hf] at hfind
  obtain ⟨_, _, -, hsr, -⟩ := hfind
  obtain ⟨sentries, hsentries, hsroot⟩ := storageRoot_eq_ok_iff.mp hsr
  have hprep := root_eq_map_prepareProof hash ⟨true, sentries⟩
  cases hprepared : prepareProof hash ⟨true, sentries⟩ with
  | error e =>
    rw [hsroot, hprepared] at hprep
    cases hprep
  | ok prepared =>
  -- Each slot has a proof in the prepared storage trie.
  obtain ⟨slots, hslots⟩ := mapM_exists_ok (xs := keys) (f := fun key => do
      let proof ← prepared.proof hash ⟨key.slot.toArray⟩
      return ({ key, value := (state.storage.getD address ∅).getD key.slot 0, proof } :
        StorageProof)) fun key _ => by
    obtain ⟨proof, hproof⟩ := getProof_ok hash hsroot ⟨key.slot.toArray⟩
    rw [getProof_of_prepareProof hprepared] at hproof
    simp only [hproof, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  simp only [bind, Except.bind, pure, Except.pure] at hslots
  simp only [ofState, hentries, haccProof, hacc, hsentries, hsroot, hprepared, hslots,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Every pair that the search returns is a collision. -/
theorem findGetProofCollision_valid (hash : ByteArray → Hash32) {state : State}
    {p : AccountProof} {pair : ByteArray × ByteArray}
    (h : findGetProofCollision hash state p = some pair) : IsCollision hash pair := by
  simp only [findGetProofCollision] at h
  cases hfirst : findAnswerCollision hash state p.address (p.storageProof.map (·.key)) with
  | some found =>
    rw [hfirst, Option.some_or] at h
    cases h
    exact findAnswerCollision_valid hash hfirst
  | none =>
    rw [hfirst, Option.none_or] at h
    split at h
    · cases haccount : findProofCollision hash _ _ with
      | some found =>
        rw [haccount, Option.some_or] at h
        cases h
        exact findProofCollision_valid hash _ _ haccount
      | none =>
        rw [haccount, Option.none_or] at h
        obtain ⟨_, -, hslot⟩ := List.exists_of_findSome?_eq_some h
        exact findProofCollision_valid hash _ _ hslot
    · cases h

/-- The search finds nothing in the answer that the state gives, unless two keys share a hash. -/
theorem findGetProofCollision_ofState (hash : ByteArray → Hash32) {state : State}
    {address : Address} {keys : List StorageKey} {p : AccountProof}
    -- The answer `p` is the one that the state gives for the address and the slots.
    (hp : ofState hash state address keys = .ok p)
    -- No two of the keys that the answer reads have one hash.
    (hkeys : findAnswerCollision hash state address keys = none) :
    findGetProofCollision hash state p = none := by
  obtain ⟨haddress, hkeys', -⟩ := ofState_spec hp
  unfold findGetProofCollision
  simp only [hkeys', haddress, hkeys, Option.none_or, hp]
  split
  · rename_i hself
    cases hself
    rw [findProofCollision_readNodes_self, Option.none_or, List.findSome?_eq_none_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_zip]
    exact findProofCollision_readNodes_self hash _ _
  · rfl

/-- An answer that passes against the root of a state gives the outcome that the state gives.

For an account, it gives its fields, its storage root and each slot word.

Otherwise the search over the answer and the state returns a collision. -/
theorem verify_sound_state (hash : ByteArray → Hash32) {state : State} {stateRoot' : Hash32}
    -- Let `p` be the answer and `outcome` the outcome of its check.
    {p : AccountProof} {outcome : AccountOutcome}
    -- The state has the root `stateRoot'`.
    (hroot : stateRoot hash state = .ok stateRoot')
    -- The whole answer passes its check against that root, with the outcome `outcome`.
    (hverify : p.verify hash stateRoot' = .ok outcome) :
    -- Either the outcome is the one that the state gives for the address and the slots.
    (outcome = outcomeOfState state p.address (p.storageProof.map (·.key)) ∧
      match state.accounts[p.address]? with
      -- With an account at the address, the answer gives its nonce, balance and code hash.
      | some account => p.account = account ∧
        -- The storage root of the answer is the root of the storage at the address.
        storageRoot hash (state.storage.getD p.address ∅) = .ok p.storageHash ∧
        -- Each slot of the answer holds the word of that storage, `0` when unset.
        ∀ slot ∈ p.storageProof,
          slot.value = (state.storage.getD p.address ∅).getD slot.key.slot 0
      -- With no account, the answer gives the fields of an address with no account.
      | none => p.absentFields = true ∧
        -- Each slot of the answer holds the word `0`.
        ∀ slot ∈ p.storageProof, slot.value = 0) ∨
      -- Or the search over the answer and the state returns a pair.
      ∃ pair, findGetProofCollision hash state p = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair := by
  cases hsearch : findGetProofCollision hash state p with
  | some pair => exact .inr ⟨pair, rfl, findGetProofCollision_valid hash hsearch⟩
  | none =>
  refine .inl ?_
  -- The state gives its own answer, with its own proofs.
  obtain ⟨own, hown⟩ := ofState_exists hroot p.address (p.storageProof.map (·.key))
  obtain ⟨-, hownKeys, ⟨entries, hentries, hhonest⟩, hownSlots⟩ := ofState_spec hown
  obtain ⟨entries', hentries', htrie⟩ := stateRoot_eq_ok_iff.mp hroot
  rw [hentries] at hentries'
  cases hentries'
  -- The search finds nothing, so none of its parts does.
  simp only [findGetProofCollision, hroot, hown] at hsearch
  obtain ⟨hanswer, hrest⟩ := Option.or_eq_none_iff.mp hsearch
  obtain ⟨haccountSearch, hslotSearch⟩ := Option.or_eq_none_iff.mp hrest
  rw [List.findSome?_eq_none_iff] at hslotSearch
  unfold findAnswerCollision at hanswer
  obtain ⟨hfirst, hsecond⟩ := Option.or_eq_none_iff.mp hanswer
  -- The address has the value of its own entry, since no address shares its hash.
  have hkeys := stateEntries_keys hentries
  have hvalue : valueAt hash ⟨true, entries⟩ ⟨p.address.toArray⟩ =
      (entries.find? fun entry => entry.1 = ⟨p.address.toArray⟩).map Prod.snd := by
    rw [valueAt_secured hash ?_, find?_entry_beq_eq_find?_entry_eq]
    intro other hother hne
    rw [hkeys] at hother
    exact hash_ne_of_findKeyCollision hash _ hfirst other (List.mem_cons_of_mem _ hother) _
      List.mem_cons_self hne
  -- No two addresses of the state share a hash.
  have hpath : findPathCollision hash ⟨true, entries⟩ = none := by
    simp only [findPathCollision, ↓reduceIte]
    refine findKeyCollision_of_subset (stateEntries_nodup hentries) (fun x hx => ?_) hfirst
    rw [hkeys] at hx
    exact List.mem_cons_of_mem _ hx
  have hfind := find_stateEntries hentries p.address
  cases outcome with
  | absent =>
    obtain ⟨haccount, hslots⟩ := verify_eq_ok_absent_iff.mp hverify
    rcases verifyAccount_sound_state hentries htrie hhonest haccount with
      hmain | ⟨pair, hpair, -⟩ | ⟨pair, hpair, -⟩
    · rw [hvalue] at hmain
      cases hf : (entries.find? fun entry => entry.1 = ⟨p.address.toArray⟩).map Prod.snd with
      | some bytes =>
        rw [hf] at hmain
        simp at hmain
      | none =>
        rw [hf] at hmain hfind
        obtain ⟨habsent, -⟩ := hmain
        simp only [outcomeOfState, hfind, true_and]
        exact ⟨habsent, fun s hs => (hslots s hs).1⟩
    · rw [haccountSearch] at hpair
      cases hpair
    · rw [hpath] at hpair
      cases hpair
  | present slots =>
    obtain ⟨haccount, hslots⟩ := verify_eq_ok_present_iff.mp hverify
    rcases verifyAccount_sound_state hentries htrie hhonest haccount with
      hmain | ⟨pair, hpair, -⟩ | ⟨pair, hpair, -⟩
    rotate_left
    · rw [haccountSearch] at hpair
      cases hpair
    · rw [hpath] at hpair
      cases hpair
    rw [hvalue] at hmain
    cases hf : (entries.find? fun entry => entry.1 = ⟨p.address.toArray⟩).map Prod.snd with
    | none =>
      rw [hf] at hmain
      simp at hmain
    | some bytes =>
    rw [hf] at hmain hfind
    obtain ⟨account, storageHash, hacc, hsr, henc⟩ := hfind
    -- The account proof shows the account and the storage root of the state.
    obtain ⟨hdecode, -⟩ := hmain
    rw [decodeAccount_encodeAccount henc] at hdecode
    obtain ⟨haccEq, hshEq⟩ := Prod.mk.inj (Except.ok.inj hdecode)
    obtain ⟨sentries, hsentries, hsroot⟩ := storageRoot_eq_ok_iff.mp hsr
    rw [← hshEq] at hslots hslotSearch
    obtain ⟨hlen, hall⟩ := verifySlots_eq_ok_iff.mp hslots
    have hownSlots' := hownSlots sentries hsentries (by rw [hacc]; exact Option.some_ne_none _)
    have hownLen : own.storageProof.length = p.storageProof.length := by
      simpa using congrArg List.length hownKeys
    -- No two keys of the storage share a hash.
    have hpathS : findPathCollision hash ⟨true, sentries⟩ = none := by
      simp only [findPathCollision, ↓reduceIte]
      refine findKeyCollision_of_subset (storageEntries_nodup hsentries) (fun x hx => ?_) hsecond
      obtain ⟨k, hk, rfl⟩ := mem_storageEntries_keys hsentries x hx
      exact List.mem_append_right _ (List.mem_map_of_mem hk)
    -- Each slot of the answer holds the word of the storage, and its outcome says whether it is 0.
    have hslot : ∀ (i : Nat) (hi : i < p.storageProof.length),
        p.storageProof[i].value =
          (state.storage.getD p.address ∅).getD p.storageProof[i].key.slot 0 ∧
        slots[i]'(by omega) =
          if (state.storage.getD p.address ∅).getD p.storageProof[i].key.slot 0 = 0 then
            .absent else .set := by
      intro i hi
      have hiOwn : i < own.storageProof.length := by omega
      -- The state's own proof of the slot sits at the same place of its answer.
      have hkey : own.storageProof[i].key = p.storageProof[i].key := by
        have hmapped := List.getElem_of_eq hownKeys (by simpa using hiOwn)
        rwa [List.getElem_map, List.getElem_map] at hmapped
      have hhon := hownSlots' _ (List.getElem_mem hiOwn)
      rw [hkey] at hhon
      have hmemKey : p.storageProof[i].key ∈ p.storageProof.map (·.key) :=
        List.mem_map_of_mem (List.getElem_mem hi)
      -- The slot has the value of its own entry, since no storage key shares its hash.
      have hvalueS : valueAt hash ⟨true, sentries⟩ ⟨p.storageProof[i].key.slot.toArray⟩ =
          (sentries.find? fun entry => entry.1 = ⟨p.storageProof[i].key.slot.toArray⟩).map
            Prod.snd := by
        rw [valueAt_secured hash ?_, find?_entry_beq_eq_find?_entry_eq]
        intro other hother hne
        obtain ⟨k, hk', rfl⟩ := mem_storageEntries_keys hsentries other hother
        exact hash_ne_of_findKeyCollision hash _ hsecond _
          (List.mem_append_right _ (List.mem_map_of_mem hk')) _
          (List.mem_append_left _ (List.mem_map_of_mem hmemKey)) hne
      rcases verifySlot_sound_storage hsentries hsroot hhon (hall i hi) with
        hmainS | ⟨pair, hpair, -⟩ | ⟨pair, hpair, -⟩
      rotate_left
      · -- The search compares this slot proof with the state's own.
        have hzip : (p.storageProof[i], own.storageProof[i]) ∈
            p.storageProof.zip own.storageProof := by
          have hmem := List.getElem_mem
            (by rw [List.length_zip]; omega : i < (p.storageProof.zip own.storageProof).length)
          simpa using hmem
        have hnone := hslotSearch _ hzip
        dsimp only at hnone
        rw [hnone] at hpair
        cases hpair
      · rw [hpathS] at hpair
        cases hpair
      rw [hvalueS] at hmainS
      have hfs := find_storageEntries hsentries p.storageProof[i].key.slot
      cases hfs' : (sentries.find? fun entry =>
          entry.1 = ⟨p.storageProof[i].key.slot.toArray⟩).map Prod.snd with
      | none =>
        rw [hfs'] at hmainS hfs
        obtain ⟨hzero, houtcome⟩ := hmainS
        rw [hfs, hzero, houtcome]
        simp
      | some b =>
        rw [hfs'] at hmainS hfs
        obtain ⟨word, hw, hne, hencw⟩ := hfs
        obtain ⟨hdecodeS, houtcome⟩ := hmainS
        rw [Codec.decode_encode hencw] at hdecodeS
        rw [hw, houtcome, ← Except.ok.inj hdecodeS]
        exact ⟨rfl, (ite_eq_right hne).symm⟩
    simp only [outcomeOfState, hacc]
    refine ⟨?_, haccEq.symm, hshEq ▸ hsr, fun s hs => ?_⟩
    · congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      rw [List.getElem_map, List.getElem_map]
      exact (hslot i (by omega)).2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      exact (hslot i hi).1

end AccountProof

end EthLib.Execution.State
