module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Execution.Proofs.Trie.Proof

/-!
# Proofs: the root binds the value of every key

Every 32-byte hash of byte strings has collisions.

So "two tries with one root agree, or the hash collides" would say nothing.

Instead, each theorem names a search that returns the collision.
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Serialization.Rlp

/-! ## The search -/

/-- The first place where two proofs hold different nodes with one hash. -/
def findProofCollision (hash : ByteArray → Hash32) :
    List ByteArray → List ByteArray → Option (ByteArray × ByteArray)
  -- The search reads the two proofs node by node from the root.
  --
  -- It returns the first two nodes at one place that differ but have one hash.
  | a :: p, b :: q => if a ≠ b ∧ hash a = hash b then some (a, b) else findProofCollision hash p q
  | _, _ => none

/-- Every pair that the search returns is a collision. -/
theorem findProofCollision_valid (hash : ByteArray → Hash32) :
    (p q : List ByteArray) → {pair : ByteArray × ByteArray} →
      findProofCollision hash p q = some pair → IsCollision hash pair
  | a :: p, b :: q, pair, h => by
    simp only [findProofCollision] at h
    split at h
    · rename_i hfound
      cases h
      exact hfound
    · exact findProofCollision_valid hash p q h

/-- A proof compared with itself has no collision. -/
theorem findProofCollision_self (hash : ByteArray → Hash32) :
    (p : List ByteArray) → findProofCollision hash p p = none
  | [] => rfl
  | a :: p => by simp [findProofCollision, findProofCollision_self hash p]

/-- A common prefix of two proofs holds no collision. -/
theorem findProofCollision_append (hash : ByteArray → Hash32) (p q : List ByteArray) :
    (used : List ByteArray) →
      findProofCollision hash (used ++ p) (used ++ q) = findProofCollision hash p q
  | [] => rfl
  | a :: used => by simp [findProofCollision, findProofCollision_append hash p q used]

/-- The pair that the proof search returns holds a node of each proof. -/
theorem mem_of_findProofCollision (hash : ByteArray → Hash32) :
    (p q : List ByteArray) → {pair : ByteArray × ByteArray} →
      findProofCollision hash p q = some pair → pair.1 ∈ p ∧ pair.2 ∈ q
  | [], _, _, h => by simp [findProofCollision] at h
  | _ :: _, [], _, h => by simp [findProofCollision] at h
  | a :: p, b :: q, pair, h => by
    simp only [findProofCollision] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨hp, hq⟩ := mem_of_findProofCollision hash p q h
      exact ⟨List.mem_cons_of_mem a hp, List.mem_cons_of_mem b hq⟩

/-! ## Two proofs of one key

Two proofs that verify against one root follow one path while their nodes agree.

So when the search finds nothing, the two proofs are one proof, and give the key one value.
-/

/-- Two proofs with no collision follow one reference to one item.

They use the same proof nodes to reach it. -/
theorem resolve_binding (hash : ByteArray → Hash32) {reference : Item} {p q p' q' : List ByteArray}
    {item item' : Item} {isRoot : Bool} (hp : resolve hash reference p isRoot = .ok (item, p'))
    (hq : resolve hash reference q isRoot = .ok (item', q'))
    (hcollision : findProofCollision hash p q = none) :
    item = item' ∧ ∃ used, p = used ++ p' ∧ q = used ++ q' := by
  unfold resolve at hp hq
  split at hp
  · -- A node held inside its parent takes no proof node.
    simp only [Except.ok.injEq, Prod.mk.injEq] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨rfl, [], rfl, rfl⟩
  · rename_i digest
    split at hp
    · -- The empty reference points to no node, and takes no proof node.
      rename_i hsize
      simp only [hsize, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hp hq
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨rfl, [], rfl, rfl⟩
    · rename_i hsize
      split at hp
      · -- A node held by hash is the next node of each proof, and both have the hash.
        rename_i hsize32
        simp only [hsize32, ↓reduceIte] at hq
        match p, q, hp, hq with
        | [], _, hp, _ => cases hp
        | _ :: _, [], _, hq => simp at hq
        | a :: p, b :: q, hp, hq =>
          simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte] at hp hq
          by_cases ha : (hash a).toList = digest.data.toList
          · by_cases hb : (hash b).toList = digest.data.toList
            · -- The two nodes have one hash, so without a collision they are one node.
              have hhash : hash a = hash b := Vector.toList_inj.mp (ha.trans hb.symm)
              simp only [findProofCollision, hhash, and_true, ite_not] at hcollision
              split at hcollision
              · rename_i hab
                subst hab
                simp only [ha, ↓reduceIte] at hp hq
                -- The node passes the size check, or both proofs fail on it.
                have hlong : (isRoot || decide (32 ≤ a.size)) = true := by
                  cases hcheck : (isRoot || decide (32 ≤ a.size))
                  · simp only [hcheck, Bool.false_eq_true, ↓reduceIte] at hp
                    cases hp
                  · rfl
                simp only [hlong, ↓reduceIte] at hp hq
                cases hdecode : decode a with
                | error => simp [hdecode, Except.mapError, Bind.bind, Except.bind] at hp
                | ok decoded =>
                  simp only [hdecode, Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hp hq
                  obtain ⟨rfl, rfl⟩ := hp
                  obtain ⟨rfl, rfl⟩ := hq
                  exact ⟨rfl, [a], rfl, rfl⟩
              · cases hcollision
            · simp [hb] at hq
          · simp [ha] at hp
      · cases hp

/-- Two proofs with no collision that the walk accepts on one path from one item give one value.

They use the same proof nodes to reach it. -/
theorem walk_binding (hash : ByteArray → Hash32) :
    (fuel : Nat) → (node : Item) → (path : List Nibble) → {p q p' q' : List ByteArray} →
      {v w : Option ByteArray} → walk hash fuel node path p = .ok (v, p') →
      walk hash fuel node path q = .ok (w, q') →
      findProofCollision hash p q = none → v = w ∧ ∃ used, p = used ++ p' ∧ q = used ++ q'
  | 0, _, _, _, _, _, _, _, _, hp, _, _ => by cases hp
  | fuel + 1, .bytes data, path, p, q, p', q', v, w, hp, hq, _ => by
    -- The empty byte string is no node, so neither proof sets the key or uses a node.
    simp only [walk] at hp hq
    split at hp
    · rename_i hsize
      simp only [hsize, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hp hq
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨rfl, [], rfl, rfl⟩
    · cases hp
  | fuel + 1, .list items, path, p, q, p', q', v, w, hp, hq, hcollision => by
    cases hdecode : decodeNode (.list items) with
    | error => simp [walk, hdecode, Bind.bind, Except.bind] at hp
    | ok decoded =>
      -- Both proofs follow one child to one item, and walk on from it.
      have hfollow : ∀ (reference : Item) (rest : List Nibble) {p q p' q' : List ByteArray}
          {v w : Option ByteArray}, follow hash fuel reference rest p = .ok (v, p') →
          follow hash fuel reference rest q = .ok (w, q') →
          findProofCollision hash p q = none → v = w ∧ ∃ used, p = used ++ p' ∧ q = used ++ q' := by
        intro reference rest p q p' q' v w hp hq hcollision
        simp only [follow] at hp hq
        cases hp' : resolve hash reference p with
        | error => simp [hp', Except.bind] at hp
        | ok next =>
          cases hq' : resolve hash reference q with
          | error => simp [hq', Except.bind] at hq
          | ok next' =>
            obtain ⟨item, after⟩ := next
            obtain ⟨item', after'⟩ := next'
            simp only [hp', hq', Except.bind] at hp hq
            obtain ⟨rfl, used, rfl, rfl⟩ := resolve_binding hash hp' hq' hcollision
            rw [findProofCollision_append] at hcollision
            obtain ⟨hvalue, used', rfl, rfl⟩ := walk_binding hash fuel _ rest hp hq hcollision
            exact ⟨hvalue, used ++ used', by simp, by simp⟩
      cases decoded with
      | leaf restOfKey value =>
        simp only [walk_decoded hash fuel hdecode] at hp hq
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp hq
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨rfl, rfl⟩ := hq
        exact ⟨rfl, [], rfl, rfl⟩
      | extension keySegment subnode =>
        simp only [walk_decoded hash fuel hdecode] at hp hq
        split at hp
        · -- Both proofs follow the child of the extension to one branch, and walk on from it.
          rename_i hsegment
          rw [ite_eq_left hsegment] at hq
          simp only [followBranch] at hp hq
          cases hp' : resolve hash subnode p with
          | error => simp [hp', Except.bind] at hp
          | ok next =>
            cases hq' : resolve hash subnode q with
            | error => simp [hq', Except.bind] at hq
            | ok next' =>
              obtain ⟨item, after⟩ := next
              obtain ⟨item', after'⟩ := next'
              simp only [hp', hq', Except.bind] at hp hq
              obtain ⟨rfl, used, rfl, rfl⟩ := resolve_binding hash hp' hq' hcollision
              split at hp
              · rename_i hbranch
                rw [ite_eq_left hbranch] at hq
                rw [findProofCollision_append] at hcollision
                obtain ⟨hvalue, used', rfl, rfl⟩ := walk_binding hash fuel _ _ hp hq hcollision
                exact ⟨hvalue, used ++ used', by simp, by simp⟩
              · cases hp
        · rename_i hsegment
          rw [ite_eq_right hsegment] at hq
          simp only [Except.ok.injEq, Prod.mk.injEq] at hp hq
          obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨rfl, [], rfl, rfl⟩
      | branch subnodes value =>
        simp only [walk_decoded hash fuel hdecode] at hp hq
        cases path with
        | nil =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hp hq
          obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨rfl, [], rfl, rfl⟩
        | cons nibble rest => exact hfollow _ _ hp hq hcollision

/-- Binding of a proof: two proofs that verify one key against one root read as one, or collide. -/
theorem verifyProof_binding (hash : ByteArray → Hash32) {root : Hash32} {secured : Bool}
    -- The key, the two proofs and the values that they give.
    {key : ByteArray} {p q : List ByteArray} {v w : Option ByteArray}
    -- The proof `p` verifies the key against the root, with the value `v`.
    (hp : verifyProof hash root secured key p = .ok v)
    -- The proof `q` verifies the key against the root, with the value `w`.
    (hq : verifyProof hash root secured key q = .ok w) :
    -- The two proofs read as the same nodes, the empty proof as `0x80` against the empty root.
    (readNodes hash root p = readNodes hash root q ∧
      -- So the two proofs give one value.
      v = w) ∨
      -- Otherwise the search, over the nodes that the two proofs read as, returns a pair.
      ∃ pair,
        findProofCollision hash (readNodes hash root p) (readNodes hash root q) = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair := by
  simp only [verifyProof, Bind.bind, Except.bind] at hp hq
  -- The check reads each proof as its nodes, so the rest is about those nodes.
  generalize readNodes hash root p = p at hp hq ⊢
  generalize readNodes hash root q = q at hp hq ⊢
  cases hcollision : findProofCollision hash p q with
  | some pair => exact .inr ⟨pair, rfl, findProofCollision_valid hash p q hcollision⟩
  | none =>
    refine .inl ?_
    -- Both proofs resolve the root to one item, then walk the key's path from it.
    cases hp' : resolve hash (.bytes ⟨root.toArray⟩) p true with
    | error => simp [hp'] at hp
    | ok next =>
      cases hq' : resolve hash (.bytes ⟨root.toArray⟩) q true with
      | error => simp [hq'] at hq
      | ok next' =>
        obtain ⟨item, rest⟩ := next
        obtain ⟨item', rest'⟩ := next'
        obtain ⟨rfl, used, rfl, rfl⟩ := resolve_binding hash hp' hq' hcollision
        rw [findProofCollision_append] at hcollision
        simp only [hp', hq'] at hp hq
        generalize keyPath hash secured key = path at hp hq
        cases hp'' : walk hash (path.length + 1) item path rest with
        | error => simp [hp''] at hp
        | ok outcome =>
          cases hq'' : walk hash (path.length + 1) item path rest' with
          | error => simp [hq''] at hq
          | ok outcome' =>
            obtain ⟨value, unused⟩ := outcome
            obtain ⟨value', unused'⟩ := outcome'
            obtain ⟨hvalue, used', rfl, rfl⟩ := walk_binding hash _ _ _ hp'' hq'' hcollision
            simp only [hp'', hq''] at hp hq
            -- Each proof is the nodes that the walk used, with no node left.
            split at hp
            · split at hq
              · rename_i hunused hunused'
                simp only [pure, Except.pure, Except.ok.injEq] at hp hq
                simp [List.isEmpty_iff.mp hunused, List.isEmpty_iff.mp hunused', ← hp, ← hq, hvalue]
              · cases hq
            · cases hp

/-! ## Keys with one hash

The same search covers two keys that share a path in soundness and in binding.
-/

/-- The first two different keys of the list with one hash, if any. -/
def findKeyCollision (hash : ByteArray → Hash32) : List ByteArray → Option (ByteArray × ByteArray)
  | [] => none
  | key :: rest =>
    match rest.find? fun other => other ≠ key ∧ hash other = hash key with
    | some other => some (key, other)
    | none => findKeyCollision hash rest

/-- Every pair that the search returns is a collision. -/
theorem findKeyCollision_valid (hash : ByteArray → Hash32) :
    (keys : List ByteArray) → {pair : ByteArray × ByteArray} →
      findKeyCollision hash keys = some pair → IsCollision hash pair
  | [], _, h => by cases h
  | key :: rest, pair, h => by
    unfold findKeyCollision at h
    split at h
    · rename_i other hfind
      cases h
      have hother := List.find?_some hfind
      simp only [ne_eq, decide_eq_true_eq] at hother
      exact ⟨fun heq => hother.1 heq.symm, hother.2.symm⟩
    · exact findKeyCollision_valid hash rest h

/-- Keys with distinct hashes have no collision, so the search can return none. -/
theorem findKeyCollision_of_nodup (hash : ByteArray → Hash32) :
    (keys : List ByteArray) → (keys.map hash).Nodup → findKeyCollision hash keys = none
  | [], _ => rfl
  | key :: rest, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    unfold findKeyCollision
    rw [List.find?_eq_none.mpr fun other hmem hother => h.1 other hmem (by simp_all)]
    exact findKeyCollision_of_nodup hash rest h.2

/-- Distinct keys in which the search finds no collision have distinct hashes. -/
theorem nodup_map_of_findKeyCollision (hash : ByteArray → Hash32) :
    (keys : List ByteArray) → keys.Nodup → findKeyCollision hash keys = none →
      (keys.map hash).Nodup
  | [], _, _ => List.nodup_nil
  | key :: rest, hkeys, h => by
    rw [List.nodup_cons] at hkeys
    unfold findKeyCollision at h
    split at h
    · cases h
    · rename_i hfind
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      refine ⟨fun other hmem heq => ?_, nodup_map_of_findKeyCollision hash rest hkeys.2 h⟩
      have hother := List.find?_eq_none.mp hfind other hmem
      simp only [ne_eq, decide_eq_true_eq, not_and] at hother
      -- A key with the hash of the first key is the first key, which the rest does not hold.
      exact hkeys.1 (Decidable.byContradiction (fun hne => hother hne heq) ▸ hmem)

/-- The pair that the key search returns holds two keys of the list. -/
theorem mem_of_findKeyCollision (hash : ByteArray → Hash32) :
    (keys : List ByteArray) → {pair : ByteArray × ByteArray} →
      findKeyCollision hash keys = some pair → pair.1 ∈ keys ∧ pair.2 ∈ keys
  | [], _, h => by cases h
  | key :: rest, pair, h => by
    unfold findKeyCollision at h
    split at h
    · rename_i other hfind
      cases h
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem key (List.mem_of_find?_eq_some hfind)⟩
    · obtain ⟨hfirst, hsecond⟩ := mem_of_findKeyCollision hash rest h
      exact ⟨List.mem_cons_of_mem key hfirst, List.mem_cons_of_mem key hsecond⟩

/-- When the key search finds no pair, no two different keys in the list share a hash. -/
theorem hash_ne_of_findKeyCollision (hash : ByteArray → Hash32) :
    (keys : List ByteArray) → findKeyCollision hash keys = none →
      ∀ x ∈ keys, ∀ y ∈ keys, x ≠ y → hash x ≠ hash y
  | [], _, _, hmem, _, _, _ => by cases hmem
  | first :: rest, h, x, hx, y, hy, hne => by
    unfold findKeyCollision at h
    split at h
    · cases h
    · rename_i hfind
      have hno : ∀ z ∈ rest, z ≠ first → hash z ≠ hash first := by
        intro z hz hzne hzhash
        exact absurd (List.find?_eq_none.mp hfind z hz) (by simp [hzne, hzhash])
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd rfl hne
        · exact fun heq => hno y hy' hne.symm heq.symm
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hno x hx' hne
        · exact hash_ne_of_findKeyCollision hash rest h x hx' y hy' hne

/-- Two different keys of a trie with one path.

Only a secured trie can have them, as two keys with one hash. -/
def findPathCollision (hash : ByteArray → Hash32) (trie : Trie) : Option (ByteArray × ByteArray) :=
  if trie.secured then findKeyCollision hash (trie.data.map Prod.fst) else none

/-- Every pair that the search returns is a collision. -/
theorem findPathCollision_valid (hash : ByteArray → Hash32) {trie : Trie}
    {pair : ByteArray × ByteArray} (h : findPathCollision hash trie = some pair) :
    IsCollision hash pair := by
  unfold findPathCollision at h
  split at h
  · exact findKeyCollision_valid hash _ h
  · cases h

/-- Distinct keys have distinct paths, unless the search finds two keys with one hash. -/
theorem keyPath_nodup (hash : ByteArray → Hash32) {trie : Trie}
    (hkeys : (trie.data.map Prod.fst).Nodup) (hsearch : findPathCollision hash trie = none) :
    (trie.data.map fun entry => keyPath hash trie.secured entry.1).Nodup := by
  obtain ⟨secured, data⟩ := trie
  unfold findPathCollision at hsearch
  cases secured with
  | false =>
    -- A plain trie: distinct keys have distinct nibbles.
    simpa [keyPath_eq, List.map_map, Function.comp_def] using
      nodup_map_of_injective (fun _ _ h => bytesToNibbleList_injective h) hkeys
  | true =>
    -- A secured trie: distinct hashes have distinct bytes, and distinct bytes distinct nibbles.
    simp only [↓reduceIte] at hsearch
    have hhashes := nodup_map_of_findKeyCollision hash _ hkeys hsearch
    have hbytes := nodup_map_of_injective hashBytes_injective hhashes
    simpa [keyPath_eq, List.map_map, Function.comp_def] using
      nodup_map_of_injective (fun _ _ h => bytesToNibbleList_injective h) hbytes

/-- Soundness: a proof that verifies against the trie's root gives the trie's value, or collides. -/
theorem verifyProof_sound (hash : ByteArray → Hash32) {trie : Trie} {key : ByteArray}
    -- The root, the trie's own proof of the key, another proof and the value that it gives.
    {root' : Hash32}
    {honestProof proof : List ByteArray} {result : Option ByteArray}
    -- The trie has the root `root'`.
    (hroot : root hash trie = .ok root')
    -- The trie builds the proof `honestProof` of the key.
    (hhonest : getProof hash trie key = .ok honestProof)
    -- The keys of the trie must be distinct.
    (hkeys : (trie.data.map Prod.fst).Nodup)
    -- The proof `proof` verifies the key against the root, with the value `result`.
    (hverify : verifyProof hash root' trie.secured key proof = .ok result) :
    -- The proof reads as the trie's own, the empty proof as `0x80` against the empty root.
    (readNodes hash root' proof = honestProof ∧
      -- So the proof gives the trie's value of the key.
      result = valueAt hash trie key) ∨
      -- Otherwise the search finds a pair between this proof, as read, and the honest one.
      (∃ pair, findProofCollision hash (readNodes hash root' proof) honestProof = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair) ∨
      -- Or the trie is secured, and the key search finds two of its keys with one hash.
      ∃ pair, findPathCollision hash trie = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair := by
  cases hsearch : findPathCollision hash trie with
  | some pair => exact .inr (.inr ⟨pair, rfl, findPathCollision_valid hash hsearch⟩)
  | none =>
    have hpaths := keyPath_nodup hash hkeys hsearch
    -- The honest proof has a node, so it reads as itself.
    have hself := readNodes_of_ne_nil hash root' (getProof_ne_nil hhonest)
    rcases verifyProof_binding hash hverify (verifyProof_getProof hash hroot hhonest hpaths)
      with hhonest | hfound
      <;> rw [hself] at *
    · exact .inl hhonest
    · exact .inr (.inl hfound)

/-- Soundness for the map built by setting pairs in order, as in the trie root export. -/
theorem verifyProof_sound_setPairs (hash : ByteArray → Hash32) (secured : Bool)
    (pairs : List (ByteArray × ByteArray)) :
    -- The trie sets the pairs in order: a later value wins, and an empty value removes its key.
    let trie : Trie := { secured, data := setPairs pairs }
    -- The key, the root, the trie's own proof, another proof and the value that it gives.
    ∀ {key : ByteArray} {root' : Hash32} {honestProof proof : List ByteArray}
      {result : Option ByteArray},
      -- The trie has the root `root'`.
      root hash trie = .ok root' →
      -- The trie builds the proof `honestProof` of the key.
      getProof hash trie key = .ok honestProof →
      -- The proof verifies against the root, hashing the key exactly when the trie does.
      verifyProof hash root' secured key proof = .ok result →
      -- The proof reads as the trie's own, the empty proof as `0x80` against the empty root.
      (readNodes hash root' proof = honestProof ∧
        -- So the proof gives the trie's value of the key.
        result = valueAt hash trie key) ∨
        -- Otherwise the search finds a pair between this proof, as read, and the honest one.
        (∃ pair, findProofCollision hash (readNodes hash root' proof) honestProof = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair) ∨
        -- Or the trie is secured, and the key search finds two of its keys with one hash.
        ∃ pair, findPathCollision hash trie = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair :=
  -- The construction gives distinct keys, which the trie of Yellow Paper Appendix D assumes.
  fun hroot hhonest hverify =>
    verifyProof_sound hash hroot hhonest (nodup_keys_setPairs pairs) hverify

/-! ## Two tries with one root -/

/-- The first collision in the proofs of one key in two tries, if any. -/
def findCollision (hash : ByteArray → Hash32) (trie₁ trie₂ : Trie) (key : ByteArray) :
    Option (ByteArray × ByteArray) :=
  match getProof hash trie₁ key, getProof hash trie₂ key with
  | .ok p, .ok q => findProofCollision hash p q
  | _, _ => none

/-- Every pair that the search returns is a collision. -/
theorem findCollision_valid (hash : ByteArray → Hash32) {trie₁ trie₂ : Trie} {key : ByteArray}
    {pair : ByteArray × ByteArray} (h : findCollision hash trie₁ trie₂ key = some pair) :
    IsCollision hash pair := by
  unfold findCollision at h
  split at h
  · exact findProofCollision_valid hash _ _ h
  · cases h

/-- A trie compared with itself has no collision. -/
theorem findCollision_self (hash : ByteArray → Hash32) (trie : Trie) (key : ByteArray) :
    findCollision hash trie trie key = none := by
  unfold findCollision
  split
  · rename_i p q hp hq
    rw [hp] at hq
    cases hq
    exact findProofCollision_self hash p
  · rfl

/-- Binding of the root: two tries with one root give every key one value, or a search collides. -/
theorem root_binding (hash : ByteArray → Hash32) {trie₁ trie₂ : Trie} {root' : Hash32}
    -- The two tries must hash their keys alike.
    (hsecured : trie₁.secured = trie₂.secured)
    -- The first trie has the root `root'`.
    (hroot₁ : root hash trie₁ = .ok root')
    -- The second trie has the same root.
    (hroot₂ : root hash trie₂ = .ok root')
    -- The keys of the first trie must be distinct.
    (hkeys₁ : (trie₁.data.map Prod.fst).Nodup)
    -- The keys of the second trie must be distinct.
    (hkeys₂ : (trie₂.data.map Prod.fst).Nodup)
    -- The key is any byte string.
    (key : ByteArray) :
    -- The two tries give the key one value.
    valueAt hash trie₁ key = valueAt hash trie₂ key ∨
      -- Otherwise the search of the proofs of that key in the two tries returns a pair.
      (∃ pair, findCollision hash trie₁ trie₂ key = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair) ∨
      -- Or the first trie is secured, and the key search finds two of its keys with one hash.
      (∃ pair, findPathCollision hash trie₁ = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair) ∨
      -- Or the second trie is secured, and the key search finds two of its keys with one hash.
      ∃ pair, findPathCollision hash trie₂ = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair := by
  -- A secured trie with two keys of one hash gives the collision outright.
  cases hsearch₁ : findPathCollision hash trie₁ with
  | some pair => exact .inr (.inr (.inl ⟨pair, rfl, findPathCollision_valid hash hsearch₁⟩))
  | none =>
  cases hsearch₂ : findPathCollision hash trie₂ with
  | some pair => exact .inr (.inr (.inr ⟨pair, rfl, findPathCollision_valid hash hsearch₂⟩))
  | none =>
  have hpaths₁ := keyPath_nodup hash hkeys₁ hsearch₁
  have hpaths₂ := keyPath_nodup hash hkeys₂ hsearch₂
  -- Each trie's proof of the key verifies against the one root, with the trie's value of the key.
  obtain ⟨p, hp⟩ := getProof_ok hash hroot₁ key
  obtain ⟨q, hq⟩ := getProof_ok hash hroot₂ key
  have hverify₁ := verifyProof_getProof hash hroot₁ hp hpaths₁
  have hverify₂ := verifyProof_getProof hash hroot₂ hq hpaths₂
  rw [hsecured] at hverify₁
  rcases verifyProof_binding hash hverify₁ hverify₂ with ⟨-, hvalue⟩ | ⟨pair, hfind, hvalid⟩
  · exact .inl hvalue
  -- Each proof that a trie builds has a node, so it reads as itself.
  rw [readNodes_of_ne_nil hash root' (getProof_ne_nil hp),
    readNodes_of_ne_nil hash root' (getProof_ne_nil hq)] at hfind
  · exact .inr (.inl ⟨pair, by simp [findCollision, hp, hq, hfind], hvalid⟩)

/-- Binding for maps built by setting pairs in order, as in the trie root export. -/
theorem root_binding_setPairs (hash : ByteArray → Hash32) (secured : Bool)
    -- The two lists may repeat keys or remove them with empty values.
    (pairs₁ pairs₂ : List (ByteArray × ByteArray)) :
    -- The first trie sets the first list in order.
    let trie₁ : Trie := { secured, data := setPairs pairs₁ }
    -- The second trie sets the second list in order, and hashes its keys alike.
    let trie₂ : Trie := { secured, data := setPairs pairs₂ }
    -- The first trie has the root `root'`.
    ∀ {root' : Hash32}, root hash trie₁ = .ok root' →
      -- The second trie has the same root.
      root hash trie₂ = .ok root' →
      -- Any key has one value in the two tries.
      ∀ key : ByteArray, valueAt hash trie₁ key = valueAt hash trie₂ key ∨
        -- Otherwise the search of the proofs of that key in the two tries returns a pair.
        (∃ pair, findCollision hash trie₁ trie₂ key = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair) ∨
        -- Or the first trie is secured, and the key search finds two of its keys with one hash.
        (∃ pair, findPathCollision hash trie₁ = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair) ∨
        -- Or the second trie is secured, and the key search finds two of its keys with one hash.
        ∃ pair, findPathCollision hash trie₂ = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair :=
  -- Both tries hash keys alike, and each has distinct keys, as Yellow Paper Appendix D assumes.
  fun hroot₁ hroot₂ key =>
    root_binding (trie₁ := ⟨secured, setPairs pairs₁⟩) (trie₂ := ⟨secured, setPairs pairs₂⟩)
      hash rfl hroot₁ hroot₂ (nodup_keys_setPairs pairs₁) (nodup_keys_setPairs pairs₂) key

/-- Two tries that set pairs in order, hash keys alike and read alike at every key have one root.

Otherwise the first trie is secured, and the search over its keys finds two with one hash. -/
theorem root_setPairs_eq_of_trieGet_eq (hash : ByteArray → Hash32) (secured : Bool)
    -- The two lists can set, remove and order their keys differently.
    (pairs pairs' : List (ByteArray × ByteArray)) :
    -- The first trie sets the first list in order.
    let trie : Trie := { secured, data := setPairs pairs }
    -- The second trie sets the second list in order, and hashes its keys alike.
    let trie' : Trie := { secured, data := setPairs pairs' }
    -- The two tries read the same value at every key.
    (∀ key, trieGet trie key = trieGet trie' key) →
      -- The two tries have the same root.
      root hash trie = root hash trie' ∨
        -- Or the key search of the first trie returns a pair.
        ∃ pair, findPathCollision hash trie = some pair ∧
          -- That pair is a collision of the hash.
          IsCollision hash pair := by
  intro trie trie' hget
  cases hfind : findPathCollision hash trie with
  | some pair => exact .inr ⟨pair, rfl, findPathCollision_valid hash hfind⟩
  | none =>
    -- Equal reads give equal entries, and distinct keys make them a permutation.
    refine .inl (root_perm hash
      ((List.perm_ext_iff_of_nodup (nodup_of_map _ (nodup_keys_setPairs pairs))
        (nodup_of_map _ (nodup_keys_setPairs pairs'))).mpr fun entry => ?_)
      (keyPath_nodup hash (trie := trie) (nodup_keys_setPairs pairs) hfind))
    obtain ⟨key, value⟩ := entry
    rw [mem_setPairs_iff secured, mem_setPairs_iff secured, hget key]

/-- Order of a secured trie: any order of its entries gives one root.

Otherwise the search over its keys returns two keys with one hash.

The keys must be distinct. -/
theorem root_secured_perm (hash : ByteArray → Hash32) {data data' : List (ByteArray × ByteArray)}
    (hperm : data.Perm data') (hkeys : (data.map Prod.fst).Nodup) :
    root hash { secured := true, data } = root hash { secured := true, data := data' } ∨
      ∃ pair, findKeyCollision hash (data.map Prod.fst) = some pair ∧ IsCollision hash pair := by
  cases hfind : findKeyCollision hash (data.map Prod.fst) with
  | some pair => exact .inr ⟨pair, rfl, findKeyCollision_valid hash _ hfind⟩
  | none =>
    refine .inl (root_perm hash hperm ?_)
    -- Distinct hashes have distinct bytes, and distinct bytes have distinct nibbles.
    have hhashes := nodup_map_of_findKeyCollision hash _ hkeys hfind
    have hbytes := nodup_map_of_injective hashBytes_injective hhashes
    simpa [keyPath_eq, List.map_map, Function.comp_def] using
      nodup_map_of_injective (fun _ _ h => bytesToNibbleList_injective h) hbytes

/-! ## Two secured tries with one root -/

/-- A collision in the proofs of a key in two secured tries, or among the keys, if any.

First, the search checks the proofs of the key in both tries.

When the two entry lists differ, the search then checks that key and all keys of both tries. -/
def findSecuredCollision (hash : ByteArray → Hash32)
    (entries₁ entries₂ : List (ByteArray × ByteArray)) (key : ByteArray) :
    Option (ByteArray × ByteArray) :=
  (findCollision hash
      { secured := true, data := entries₁ } { secured := true, data := entries₂ } key).or
    (if entries₁ = entries₂ then none
     else findKeyCollision hash (key :: entries₁.map Prod.fst ++ entries₂.map Prod.fst))

/-- Every pair that the secured-trie search returns is a collision. -/
theorem findSecuredCollision_valid (hash : ByteArray → Hash32)
    {entries₁ entries₂ : List (ByteArray × ByteArray)} {key : ByteArray}
    {pair : ByteArray × ByteArray}
    (h : findSecuredCollision hash entries₁ entries₂ key = some pair) :
    IsCollision hash pair := by
  unfold findSecuredCollision at h
  rcases Option.or_eq_some_iff.mp h with hcol | ⟨-, hkey⟩
  · exact findCollision_valid hash hcol
  · split at hkey
    · cases hkey
    · exact findKeyCollision_valid hash _ hkey

/-- A secured trie compared with itself has no collision. -/
theorem findSecuredCollision_self (hash : ByteArray → Hash32)
    (entries : List (ByteArray × ByteArray)) (key : ByteArray) :
    findSecuredCollision hash entries entries key = none := by
  simp [findSecuredCollision, findCollision_self]

/-- Binding of a secured root: two secured tries with one root give a key one value, or collide. -/
theorem root_binding_secured (hash : ByteArray → Hash32)
    -- The entries of the two secured tries, and their common root.
    {entries₁ entries₂ : List (ByteArray × ByteArray)} {root' : Hash32}
    -- The first secured trie has the root `root'`.
    (hroot₁ : root hash { secured := true, data := entries₁ } = .ok root')
    -- The second secured trie has the same root.
    (hroot₂ : root hash { secured := true, data := entries₂ } = .ok root')
    -- The keys of the first trie must be distinct.
    (hkeys₁ : (entries₁.map Prod.fst).Nodup)
    -- The keys of the second trie must be distinct.
    (hkeys₂ : (entries₂.map Prod.fst).Nodup)
    -- The key is any byte string.
    (key : ByteArray) :
    -- The first entry with the key's bytes holds the same value in both lists, or neither has one.
    (entries₁.find? fun entry => entry.1 == key).map Prod.snd =
        (entries₂.find? fun entry => entry.1 == key).map Prod.snd ∨
      -- Otherwise the secured-trie search returns a pair.
      ∃ pair, findSecuredCollision hash entries₁ entries₂ key = some pair ∧
        -- That pair is a collision of the hash.
        IsCollision hash pair := by
  cases hsearch : findSecuredCollision hash entries₁ entries₂ key with
  | some pair => exact .inr ⟨pair, rfl, findSecuredCollision_valid hash hsearch⟩
  | none =>
  refine .inl ?_
  obtain ⟨hcol, hkeys⟩ := Option.or_eq_none_iff.mp hsearch
  by_cases hsame : entries₁ = entries₂
  · rw [hsame]
  · simp only [hsame, ↓reduceIte] at hkeys
    have hdisj := hash_ne_of_findKeyCollision hash _ hkeys
    -- No two keys of either trie share a hash, so neither trie has two keys with one path.
    have hpath₁ : findPathCollision hash ⟨true, entries₁⟩ = none := by
      simp only [findPathCollision, ↓reduceIte]
      exact findKeyCollision_of_nodup hash _ (List.pairwise_map.mpr
        (List.Pairwise.imp_of_mem (fun hx hy hne => hdisj _ (by simp [hx]) _ (by simp [hy]) hne)
          hkeys₁))
    have hpath₂ : findPathCollision hash ⟨true, entries₂⟩ = none := by
      simp only [findPathCollision, ↓reduceIte]
      exact findKeyCollision_of_nodup hash _ (List.pairwise_map.mpr
        (List.Pairwise.imp_of_mem (fun hx hy hne => hdisj _ (by simp [hx]) _ (by simp [hy]) hne)
          hkeys₂))
    rw [← valueAt_secured hash fun k hk hne => hdisj k (by simp [hk]) key (by simp) hne,
      ← valueAt_secured hash fun k hk hne => hdisj k (by simp [hk]) key (by simp) hne]
    rcases root_binding hash (trie₁ := ⟨true, entries₁⟩) (trie₂ := ⟨true, entries₂⟩) rfl
        hroot₁ hroot₂ hkeys₁ hkeys₂ key with hval | ⟨_, hf, -⟩ | ⟨_, hf, -⟩ | ⟨_, hf, -⟩
    · exact hval
    · simp [hcol] at hf
    · simp [hpath₁] at hf
    · simp [hpath₂] at hf

end EthLib.Execution.Trie
