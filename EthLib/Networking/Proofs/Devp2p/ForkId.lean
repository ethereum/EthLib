module

public import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.List
public import EthLib.Cryptography.Proofs.Hash.Crc.Basic
public import EthLib.Networking.Devp2p.ForkId
public import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: the fork identifier

A node accepts its own identifier.

It accepts the identifier of a peer at an earlier or a later head of its chain.

It refuses a peer at its fork that announces a fork it has passed.

It refuses a syncing peer that announces another next fork, and a hash it never had.
-/

@[expose] public section

namespace EthLib.Networking.Devp2p

open EthLib.Base
open EthLib.Cryptography.Hash
open EthLib.Serialization.Rlp

/-- An identifier reads back from its RLP item. -/
instance : LawfulCodec ForkId where
  ofItem_toItem id := by
    show ForkId.ofItem (ForkId.toItem id) = _
    simp_fixed_list_roundtrip ForkId.ofItem ForkId.toItem
  toItem_of_ofItem {item id} h := by
    change ForkId.ofItem item = .ok id at h
    unfold ForkId.ofItem at h
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    obtain ⟨x, rfl, h1⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨y, rfl, h2⟩ := Item.field_bind_eq_ok.mp h1
    cases h2
    rfl

/-- Two errors with one code come from one constructor. -/
theorem ForkIdError.code_injective : Function.Injective ForkIdError.code := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [ForkIdError.code] at h)

/-- One more fork continues the CRC of the hash before it with the 8 bytes of the fork.

So a node updates its hash fork by fork. -/
theorem ForkSchedule.remainder_checksumInput_append (g : Hash32) (forks : List Activation)
    (a : Activation) :
    Crc.remainder Crc32.generator (ForkSchedule.checksumInput g (forks ++ [a]))
      = ((ByteOrder.toBE 8 (activationValue a)).toList).foldl (Crc.shiftByte Crc32.generator)
          (Crc.remainder Crc32.generator (ForkSchedule.checksumInput g forks)) := by
  have : ForkSchedule.checksumInput g (forks ++ [a])
      = ForkSchedule.checksumInput g forks ++
        ⟨(ByteOrder.toBE 8 (activationValue a)).toArray⟩ := by
    simp [ForkSchedule.checksumInput, ByteArray.ext_iff, ByteArray.data_append]
    rfl
  rw [this, Crc.remainder_append]
  rfl

/-! ## The passed forks -/

/-- Values below 2^64 that give the same 8-byte big-endian bytes, one after the other, are equal. -/
theorem flatMap_toBE_inj :
    ∀ {l l' : List Nat}, (∀ v ∈ l, v < 2 ^ 64) → (∀ v ∈ l', v < 2 ^ 64) →
      l.flatMap (fun x => (ByteOrder.toBE 8 x).toList)
        = l'.flatMap (fun x => (ByteOrder.toBE 8 x).toList) → l = l' := by
  intro l l' hl hl' h
  -- Equal byte lengths give the same number of eight-byte blocks.
  have hlen := congrArg List.length h
  simp only [ByteOrder.length_flatMap_toBE] at hlen
  have hcount : l.length = l'.length := by omega
  -- The shared bytes, read back block by block, give the first list and also the second.
  have readBack := ByteOrder.map_range_ofBE_flatMap_toBE (w := 8) hl
  rw [hcount, h] at readBack
  exact readBack.symm.trans (ByteOrder.map_range_ofBE_flatMap_toBE (w := 8) hl')

namespace ForkSchedule

variable (s : ForkSchedule) (number timestamp : Nat)

/-- A head never passes more forks than the chain has. -/
theorem length_passed_le : (s.passed number timestamp).length ≤ s.forks.length :=
  (List.takeWhile_sublist _).length_le

/-- The list of hashes has one more element than the chain has forks. -/
theorem length_checksums : s.checksums.length = s.forks.length + 1 := by
  simp [checksums]

/-- The hash after `k` forks, for each `k` up to the number of forks. -/
theorem checksums_getElem? {k : Nat} (hk : k ≤ s.forks.length) :
    s.checksums[k]? = some (checksum s.genesisHash (s.forks.take k)) := by
  simp [checksums, Nat.lt_succ_of_le hk]

/-- The hash of a node is the hash after as many forks as it has passed. -/
theorem checksums_passed :
    s.checksums[(s.passed number timestamp).length]? = some (s.forkId number timestamp).hash := by
  rw [checksums_getElem? s (length_passed_le s number timestamp)]
  simp only [forkId, passed, ← List.takeWhile_eq_take]

/-- `FORK_NEXT` is the first fork that the head has not reached, or 0. -/
theorem forkId_next :
    (s.forkId number timestamp).next =
      match s.forks[(s.passed number timestamp).length]? with
      | none => 0
      | some a => UInt64.ofNat (activationValue a) := by
  simp only [forkId, passed, List.dropWhile_eq_drop]
  cases h : s.forks[(s.forks.takeWhile (·.reached number timestamp)).length]? <;>
    cases hd : s.forks.drop (s.forks.takeWhile (·.reached number timestamp)).length <;>
    simp_all [← List.head?_drop]

/-- The first fork after the passed ones is a fork that the head has not reached. -/
theorem not_reached_of_next {a : Activation}
    (h : s.forks[(s.passed number timestamp).length]? = some a) :
    a.reached number timestamp = false ∧ a ∈ s.forks := by
  have hd := List.head?_dropWhile_not (·.reached number timestamp) s.forks
  rw [List.dropWhile_eq_drop, List.head?_drop] at hd
  simp only [passed] at h
  rw [h] at hd
  exact ⟨hd, List.mem_of_getElem? h⟩

/-- A fork of the chain is a fork block or a fork timestamp. -/
theorem mem_forks {a : Activation} (h : a ∈ s.forks) :
    (∃ b ∈ s.forkBlocks, a = .block b) ∨ (∃ t ∈ s.forkTimes, a = .time t) := by
  simp only [forks, List.mem_append, List.mem_map] at h
  rcases h with ⟨b, hb, rfl⟩ | ⟨t, ht, rfl⟩
  · exact .inl ⟨b, hb, rfl⟩
  · exact .inr ⟨t, ht, rfl⟩

/-! ## Forks below 2^64 -/

/-- When its forks are below 2^64, `FORK_NEXT` holds the first fork that the head has not reached.

It is 0 when the head has passed every fork. -/
theorem forkId_next_toNat (hb : s.Bounded) :
    (s.forkId number timestamp).next.toNat =
      match s.forks[(s.passed number timestamp).length]? with
      | none => 0
      | some a => activationValue a := by
  rw [forkId_next]
  split
  · rfl
  · rename_i a ha
    exact UInt64.toNat_ofNat_of_lt' (hb a (List.mem_of_getElem? ha))

/-- When its forks are below 2^64, so are the forks that a head has passed. -/
theorem passed_bounded (hb : s.Bounded) :
    ∀ a ∈ s.passed number timestamp, activationValue a < ACTIVATION_BOUND :=
  fun a ha => hb a ((List.takeWhile_sublist _).subset ha)

/--
Two lists of forks below 2^64 give one checksum input exactly when they hold the same values.

So the input that `FORK_HASH` checksums holds each such fork whole.
-/
theorem checksumInput_eq_iff {g : Hash32} {forks forks' : List Activation}
    (h : ∀ a ∈ forks, activationValue a < ACTIVATION_BOUND)
    (h' : ∀ a ∈ forks', activationValue a < ACTIVATION_BOUND) :
    checksumInput g forks = checksumInput g forks' ↔
      forks.map activationValue = forks'.map activationValue := by
  have hflat (l : List Activation) :
      l.flatMap (fun a => (ByteOrder.toBE 8 (activationValue a)).toList) =
      (l.map activationValue).flatMap (fun x => (ByteOrder.toBE 8 x).toList) := by
    simp [List.flatMap_map]
  simp only [checksumInput, ByteArray.mk.injEq, hflat]
  constructor
  · intro he
    have := congrArg Array.toList he
    simp only [List.append_cancel_left_eq] at this
    exact flatMap_toBE_inj (by simpa using h) (by simpa using h') this
  · intro he
    rw [he]

/-! ## Validation -/

/-- A head has passed a next fork exactly when the fork is not 0 and the head has reached it.

The head reaches it when the fork is at most the head's block number.

The head also reaches a fork above the timestamp threshold and at most its timestamp. -/
theorem passedNext_iff {number timestamp next : Nat} :
    passedNext number timestamp next = true ↔
      0 < next ∧ (next ≤ number ∨ (TIMESTAMP_THRESHOLD < next ∧ next ≤ timestamp)) := by
  simp [passedNext]

/-- A next fork of 0 announces nothing, so no head has passed it. -/
theorem passedNext_zero (number timestamp : Nat) : passedNext number timestamp 0 = false := by
  simp [passedNext]

/-- Rule 1: at one fork, a node refuses a peer exactly when it has passed the peer's next fork. -/
theorem validatePeerForkId_of_hash_eq {remote : ForkId}
    (h : (s.forkId number timestamp).hash = remote.hash) :
    s.validatePeerForkId number timestamp remote =
      if passedNext number timestamp remote.next.toNat then .error .localIncompatibleOrStale
      else .ok () := by
  simp only [validatePeerForkId, h, ↓reduceIte]
  split <;> rfl

/--
The forks fit rule 1a, which tells a block from a timestamp by its size.

Each fork block is at most the threshold, and each fork timestamp is above it and below 2^64.
-/
def Separated : Prop :=
  (∀ b ∈ s.forkBlocks, b ≤ TIMESTAMP_THRESHOLD) ∧
    ∀ t ∈ s.forkTimes, TIMESTAMP_THRESHOLD < t ∧ t < 2 ^ 64

instance : Decidable s.Separated := inferInstanceAs (Decidable (_ ∧ _))

/-- A node accepts its own identifier, when its forks fit rule 1a and its head is a real block. -/
theorem validatePeerForkId_forkId_self (hs : s.Separated) (hn : number ≤ TIMESTAMP_THRESHOLD) :
    s.validatePeerForkId number timestamp (s.forkId number timestamp) = .ok () := by
  rw [validatePeerForkId_of_hash_eq s number timestamp rfl, forkId_next]
  split
  · simp [passedNext]
  · rename_i a ha
    obtain ⟨hr, hmem⟩ := not_reached_of_next s number timestamp ha
    have hT : TIMESTAMP_THRESHOLD < 2 ^ 64 := by decide
    rcases mem_forks s hmem with ⟨b, hb, rfl⟩ | ⟨t, ht, rfl⟩
    · have := hs.1 b hb
      simp only [Activation.reached, decide_eq_false_iff_not, Nat.not_le] at hr
      simp [passedNext, activationValue, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
      omega
    · have := hs.2 t ht
      simp only [Activation.reached, decide_eq_false_iff_not, Nat.not_le] at hr
      simp [passedNext, activationValue, Nat.mod_eq_of_lt this.2]
      omega

/--
Rule 2: a node accepts a peer of its chain whose head is behind its own.

The hashes of the chain must differ, and the forks must be below 2^64.
-/
theorem validatePeerForkId_behind (hnd : s.checksums.Nodup)
    (hfit : ∀ a ∈ s.forks, activationValue a < 2 ^ 64) {number' timestamp' : Nat}
    (hlt : (s.passed number' timestamp').length < (s.passed number timestamp).length) :
    s.validatePeerForkId number timestamp (s.forkId number' timestamp') = .ok () := by
  have hi := length_passed_le s number timestamp
  have hlen := length_checksums s
  obtain ⟨hi', hci⟩ := List.getElem?_eq_some_iff.mp (checksums_passed s number timestamp)
  obtain ⟨hj', hcj⟩ := List.getElem?_eq_some_iff.mp (checksums_passed s number' timestamp')
  have hne : (s.forkId number timestamp).hash ≠ (s.forkId number' timestamp').hash := by
    rw [← hci, ← hcj]
    intro h
    have := hnd.eq_of_getElem_eq (by omega) (by omega) h
    omega
  have hfind : (s.checksums.take (s.passed number timestamp).length).findIdx?
      (· = (s.forkId number' timestamp').hash) = some (s.passed number' timestamp').length := by
    have hj : (s.passed number' timestamp').length
        < (s.checksums.take (s.passed number timestamp).length).length := by simp; omega
    have := List.findIdx?_eq_of_nodup (hnd.sublist (List.take_sublist _ _)) hj
    rwa [List.getElem_take, hcj] at this
  have hfj : s.forks[(s.passed number' timestamp').length]?
      = some s.forks[(s.passed number' timestamp').length] :=
    List.getElem?_eq_getElem (by omega)
  have hv := hfit _ (List.getElem_mem (l := s.forks) (n := (s.passed number' timestamp').length)
    (by omega))
  simp only [validatePeerForkId, hne, hfind, forkId_next s number' timestamp', hfj, Option.map_some,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv, ↓reduceIte]
  rfl

/--
Rule 2 for any peer: a peer whose hash comes after `j` forks, fewer than the node's, is syncing.

The node accepts it exactly when the peer's next fork is the fork that follows those `j` forks.

Otherwise the peer is stale, and the node refuses it.

The hashes of the chain must differ.
-/
theorem validatePeerForkId_past
    -- The hashes of the chain after each number of forks are distinct.
    (hnd : s.checksums.Nodup) {remote : ForkId} {j : Nat}
    -- The peer has passed fewer forks than the node.
    (hj : j < (s.passed number timestamp).length)
    -- The peer's hash is the hash of the chain after `j` forks.
    (hhash : s.checksums[j]? = some remote.hash) :
    -- Accept exactly when the peer's next fork is the fork after those `j`; else it is stale.
    s.validatePeerForkId number timestamp remote =
      if s.forks[j]?.map activationValue = some remote.next.toNat then .ok ()
      else .error .remoteStale := by
  obtain ⟨hi', hci⟩ := List.getElem?_eq_some_iff.mp (checksums_passed s number timestamp)
  obtain ⟨hj', hcj⟩ := List.getElem?_eq_some_iff.mp hhash
  have hne : (s.forkId number timestamp).hash ≠ remote.hash := by
    rw [← hci, ← hcj]
    intro h
    have := hnd.eq_of_getElem_eq (by omega) (by omega) h
    omega
  have hfind : (s.checksums.take (s.passed number timestamp).length).findIdx?
      (· = remote.hash) = some j := by
    have hjt : j < (s.checksums.take (s.passed number timestamp).length).length := by
      simp; omega
    have := List.findIdx?_eq_of_nodup (hnd.sublist (List.take_sublist _ _)) hjt
    rwa [List.getElem_take, hcj] at this
  simp only [validatePeerForkId, hne, hfind, ↓reduceIte]
  split <;> rfl

/--
Rule 3 for any peer: a hash after more forks than the node has passed is accepted.

The peer's next fork may be anything: rule 3 does not check it.

The hashes of the chain must differ.
-/
theorem validatePeerForkId_future
    -- The hashes of the chain after each number of forks are distinct.
    (hnd : s.checksums.Nodup) {remote : ForkId} {k : Nat}
    -- The peer has passed more forks than the node.
    (hk : (s.passed number timestamp).length < k)
    -- The peer's hash is the hash of the chain after `k` forks.
    (hhash : s.checksums[k]? = some remote.hash) :
    -- Accept: the local node is the one syncing.
    s.validatePeerForkId number timestamp remote = .ok () := by
  obtain ⟨hi', hci⟩ := List.getElem?_eq_some_iff.mp (checksums_passed s number timestamp)
  obtain ⟨hk', hck⟩ := List.getElem?_eq_some_iff.mp hhash
  have hne : (s.forkId number timestamp).hash ≠ remote.hash := by
    rw [← hci, ← hck]
    intro h
    have := hnd.eq_of_getElem_eq (by omega) (by omega) h
    omega
  have hfind : (s.checksums.take (s.passed number timestamp).length).findIdx?
      (· = remote.hash) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.getElem_take, decide_eq_false_iff_not, ← hck]
    have hm' := List.length_take_le (s.passed number timestamp).length s.checksums
    intro h
    have := hnd.eq_of_getElem_eq (by omega) (by omega) h
    omega
  have hmem : remote.hash ∈ s.checksums.drop ((s.passed number timestamp).length + 1) := by
    rw [List.mem_iff_getElem]
    refine ⟨k - ((s.passed number timestamp).length + 1), by simp; omega, ?_⟩
    rw [List.getElem_drop, ← hck]
    congr 1
    omega
  simp [validatePeerForkId, hne, hfind, hmem]
  rfl

/-- Rule 3: a node accepts a peer of its chain whose head is ahead of its own.

The hashes of the chain must differ. -/
theorem validatePeerForkId_ahead (hnd : s.checksums.Nodup) {number' timestamp' : Nat}
    (hlt : (s.passed number timestamp).length < (s.passed number' timestamp').length) :
    s.validatePeerForkId number timestamp (s.forkId number' timestamp') = .ok () :=
  validatePeerForkId_future s number timestamp hnd hlt (checksums_passed s number' timestamp')

/-- Rule 4: a node refuses a hash that it never had. -/
theorem validatePeerForkId_unknown {remote : ForkId} (h : remote.hash ∉ s.checksums) :
    s.validatePeerForkId number timestamp remote = .error .localIncompatibleOrStale := by
  have hne : (s.forkId number timestamp).hash ≠ remote.hash := by
    intro he
    exact h (he ▸ List.mem_of_getElem? (checksums_passed s number timestamp))
  have hfind : (s.checksums.take (s.passed number timestamp).length).findIdx?
      (· = remote.hash) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact h (List.mem_of_mem_take hx)
  have hdrop : (s.checksums.drop ((s.passed number timestamp).length + 1)).contains remote.hash
      = false := by
    rw [Bool.eq_false_iff]
    intro hc
    exact h (List.mem_of_mem_drop (List.contains_iff_mem.mp hc))
  simp only [validatePeerForkId, hne, ↓reduceIte, hfind, hdrop, Bool.false_eq_true]
  rfl

/-- A fork block is a block of the configuration other than Paris, or `FORK_NEXT_VALUE`. -/
theorem mem_forkBlocks {b : Nat} (h : b ∈ s.forkBlocks) :
    (∃ f, f ≠ .paris ∧ (f, Activation.block b) ∈ s.config.activations) ∨
      s.mergeForkBlock = some b := by
  simp only [forkBlocks, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter, List.mem_append,
    List.mem_filterMap, Option.mem_toList] at h
  obtain ⟨⟨⟨f, a⟩, ha, he⟩ | hm, -⟩ := h
  · left
    cases a with
    | block n =>
      by_cases hp : f = .paris
      · simp [hp] at he
      · simp only [hp, ↓reduceIte, Option.some.injEq] at he
        subst he
        exact ⟨f, hp, ha⟩
    | time _ => simp at he
  · exact .inr (by simpa [eq_comm] using hm)

/-- A fork timestamp is a timestamp of the configuration after the genesis time. -/
theorem mem_forkTimes {t : Nat} (h : t ∈ s.forkTimes) :
    (∃ f, (f, Activation.time t) ∈ s.config.activations) ∧ s.genesisTime < t := by
  simp only [forkTimes, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter,
    List.mem_filterMap] at h
  obtain ⟨⟨⟨f, a⟩, ha, he⟩, hg⟩ := h
  cases a with
  | block _ => simp at he
  | time n => simp at he; subst he; exact ⟨⟨f, ha⟩, by simpa using hg⟩

/-- The forks of mainnet fit rule 1a. -/
theorem mainnet_separated : mainnet.Separated := by
  constructor
  · intro b hb
    rcases mem_forkBlocks mainnet hb with ⟨f, -, hf⟩ | hm
    · simp only [mainnet, ChainConfig.mainnet, List.mem_cons, Prod.mk.injEq,
        reduceCtorEq, Activation.block.injEq, List.not_mem_nil] at hf
      repeat' (first | (obtain ⟨-, rfl⟩ | hf := hf) | (obtain ⟨-, rfl⟩ := hf))
      all_goals simp_all [TIMESTAMP_THRESHOLD]
    · simp [mainnet] at hm
  · intro t ht
    obtain ⟨⟨f, hf⟩, -⟩ := mem_forkTimes mainnet ht
    simp only [mainnet, ChainConfig.mainnet, List.mem_cons, Prod.mk.injEq,
      reduceCtorEq, Activation.time.injEq, List.not_mem_nil, and_false, false_or, or_false] at hf
    rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [TIMESTAMP_THRESHOLD]

/-- When its activations and `FORK_NEXT_VALUE` are below 2^64, so are its forks. -/
theorem bounded_of_activations
    (hact : ∀ p ∈ s.config.activations, activationValue p.2 < ACTIVATION_BOUND)
    (hmerge : ∀ n, s.mergeForkBlock = some n → n < ACTIVATION_BOUND) : s.Bounded := by
  intro a ha
  rcases mem_forks s ha with ⟨b, hb, rfl⟩ | ⟨t, ht, rfl⟩
  · rcases mem_forkBlocks s hb with ⟨f, -, hf⟩ | hm
    · exact hact _ hf
    · exact hmerge b hm
  · obtain ⟨⟨f, hf⟩, -⟩ := mem_forkTimes s ht
    exact hact _ hf

/-- When its forks fit rule 1a, each is below 2^64. -/
theorem bounded_of_separated (hs : s.Separated) : s.Bounded := by
  intro a ha
  rcases mem_forks s ha with ⟨b, hb, rfl⟩ | ⟨t, ht, rfl⟩
  · have := hs.1 b hb
    simp only [activationValue, ACTIVATION_BOUND, TIMESTAMP_THRESHOLD] at this ⊢
    omega
  · exact (hs.2 t ht).2

/-- The forks of mainnet are below 2^64. -/
theorem mainnet_bounded : mainnet.Bounded :=
  bounded_of_separated mainnet mainnet_separated

end ForkSchedule

end EthLib.Networking.Devp2p

