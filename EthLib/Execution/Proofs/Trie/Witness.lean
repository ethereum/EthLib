module

public import EthLib.Execution.Proofs.Trie.RangeComplete
public import EthLib.Execution.Trie.Witness
public import Std.Data.TreeMap.Lemmas

/-!
# Proofs: reading a key from a trie witness
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The index resolves every reference as the first matching entry in the list does. -/
theorem lookupIndexed_witnessIndex (nodes : List (Hash32 × ByteArray)) :
    lookupIndexed (witnessIndex nodes) = lookupNode nodes := by
  funext reference
  cases reference with
  | list => rfl
  | bytes digest =>
    by_cases size : digest.size = 32
    · have he : (witnessIndex nodes)[(⟨digest.data, size⟩ : Hash32)]? =
          (nodes.find? fun e => e.1.toList == digest.data.toList).map Prod.snd := by
        induction nodes with
        | nil => simp [witnessIndex]
        | cons e es ih =>
          rw [show witnessIndex (e :: es) = (witnessIndex es).insert e.1 e.2 from rfl,
            Std.TreeMap.getElem?_insert, ih]
          simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
          cases e with
          | mk h v =>
            by_cases same : h.toArray = digest.data
            · have : h = ⟨digest.data, size⟩ := Vector.toArray_inj.mp same
              simp [this, Vector.toList]
            · have : h ≠ ⟨digest.data, size⟩ := fun eq => same (by rw [eq])
              simp [this, Vector.toList, same]
      simp only [lookupIndexed, lookupNode, size, Nat.succ_ne_zero, ↓reduceIte, ↓reduceDIte, he]
      cases nodes.find? (fun e => e.1.toList == digest.data.toList) <;> rfl
    · simp only [lookupIndexed, lookupNode, size, ↓reduceIte, ↓reduceDIte]

/-- The encoded root and all children held by hash, once each, or no nodes for the empty trie. -/
def trieNodes (hash : ByteArray → Hash32) (trie : Trie) : List ByteArray :=
  match prepareProof hash trie with
  | .error _ => []
  | .ok prepared =>
    (trie.data.flatMap fun (key, _) => (prepared.proof hash key).toOption.getD []).eraseDups

/-- A proof below a node does not list the encoding of an absent node. -/
theorem proofBelow_mem_ne_empty (hash : ByteArray → Hash32) :
    (fuel : Nat) → ∀ {obj level path below},
      proofBelow hash fuel obj level path = .ok below →
        ∀ node ∈ below, node ≠ ⟨#[0x80]⟩
  | 0, obj, level, path, below, h => by
    rw [proofBelow_zero] at h
    cases h
    simp
  | fuel + 1, obj, level, path, below, h => by
    have hcat : ∀ {encoded : ByteArray} {below' : List ByteArray},
        (∀ item ∈ below', item ≠ ⟨#[0x80]⟩) →
        below = (if encoded.size < 32 then [] else [encoded]) ++ below' →
        ∀ item ∈ below, item ≠ ⟨#[0x80]⟩ := by
      intro encoded below' hrest hconcat item hitem
      rw [hconcat, List.mem_append] at hitem
      rcases hitem with hitem | hitem
      · by_cases hshort : encoded.size < 32
        · simp [hshort] at hitem
        · have hitem' : item = encoded := by simpa [hshort] using hitem
          rw [hitem']
          intro heq
          have hsize : (⟨#[0x80]⟩ : ByteArray).size = 1 := rfl
          rw [heq, hsize] at hshort
          omega
      · exact hrest item hitem
    cases hbuilt : patricialize hash obj level with
    | error error =>
      simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind] at h
      cases h
    | ok node =>
      have hbuilt' := built_of_patricialize hash hbuilt
      cases hbuilt' with
      | none hobj =>
        simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at h
        have hbelow : below = [] := (Except.ok.inj h).symm
        rw [hbelow]
        simp
      | leaf key value hobj =>
        simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at h
        have hbelow : below = [] := (Except.ok.inj h).symm
        rw [hbelow]
        simp
      | extension segment subnode child _ _ hchild hsubnode =>
        by_cases hfollow : segment = path.take segment.length
        · obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
          obtain ⟨below', hbelow, hconcat⟩ := proofBelow_extension hbuilt hchild hencode
            hfollow h
          exact hcat (proofBelow_mem_ne_empty hash fuel hbelow) hconcat
        · simp only [proofBelow_succ, hbuilt, hfollow, Bind.bind, Except.bind, pure,
            Except.pure] at h
          have hbelow : below = [] := (Except.ok.inj h).symm
          rw [hbelow]
          simp
      | branch subnodes hchildren value _ =>
        cases path with
        | nil =>
          simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at h
          have hbelow : below = [] := (Except.ok.inj h).symm
          rw [hbelow]
          simp
        | cons nibble rest =>
          obtain ⟨child, hchild, hsubnode⟩ := hchildren nibble
          obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
          obtain ⟨below', hbelow, hconcat⟩ := proofBelow_branch hbuilt hchild hencode h
          exact hcat (proofBelow_mem_ne_empty hash fuel hbelow) hconcat

/-- A longer proof budget keeps every node of a shorter proof. -/
private theorem proofBelow_mem_of_le (hash : ByteArray → Hash32) :
    (fuel : Nat) → ∀ {more obj level path below below' node}, fuel ≤ more →
      patricialize hash obj level = .ok node →
      proofBelow hash fuel obj level path = .ok below →
      proofBelow hash more obj level path = .ok below' →
      ∀ item ∈ below, item ∈ below'
  | 0, more, obj, level, path, below, below', node, hle, hnode, hbelow, hbelow', item, hitem => by
    rw [proofBelow_zero] at hbelow
    cases hbelow
    cases hitem
  | fuel + 1, more, obj, level, path, below, below', node, hle, hnode, hbelow, hbelow', item,
      hitem => by
    cases more with
    | zero => omega
    | succ more =>
      have hle' : fuel ≤ more := by omega
      cases hbuilt : patricialize hash obj level with
      | error error =>
        simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind] at hbelow hbelow'
        cases hbelow
      | ok builtNode =>
        have hbuilt' := built_of_patricialize hash hbuilt
        cases hbuilt' with
        | none hobj =>
          simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure,
            Except.pure] at hbelow hbelow'
          cases hbelow
          cases hitem
        | leaf key value hobj =>
          simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure,
            Except.pure] at hbelow hbelow'
          cases hbelow
          cases hitem
        | extension segment subnode child hsegment hcommon hchild hsubnode =>
          by_cases hfollow : segment = path.take segment.length
          · obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
            obtain ⟨belowSmall, hbelowSmall, hconcatSmall⟩ :=
              proofBelow_extension hbuilt hchild hencode hfollow hbelow
            obtain ⟨belowLarge, hbelowLarge, hconcatLarge⟩ :=
              proofBelow_extension hbuilt hchild hencode hfollow hbelow'
            rw [hconcatSmall] at hitem
            rw [hconcatLarge]
            simp only [List.mem_append] at hitem ⊢
            rcases hitem with hitem | hitem
            · exact Or.inl hitem
            · exact Or.inr (proofBelow_mem_of_le hash fuel
                (more := more) (obj := obj) (level := level + segment.length)
                (path := path.drop segment.length) (below := belowSmall) (below' := belowLarge)
                (node := child) hle' hchild hbelowSmall hbelowLarge item hitem)
          · simp only [proofBelow_succ, hbuilt, hfollow, Bind.bind, Except.bind, pure,
              Except.pure] at hbelow
            cases hbelow
            cases hitem
        | branch subnodes hchildren value hvalue =>
          cases path with
          | nil =>
            simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at hbelow
            cases hbelow
            cases hitem
          | cons nibble rest =>
            obtain ⟨child, hchild, hsubnode⟩ := hchildren nibble
            obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
            obtain ⟨belowSmall, hbelowSmall, hconcatSmall⟩ :=
              proofBelow_branch hbuilt hchild hencode hbelow
            obtain ⟨belowLarge, hbelowLarge, hconcatLarge⟩ :=
              proofBelow_branch hbuilt hchild hencode hbelow'
            rw [hconcatSmall] at hitem
            rw [hconcatLarge]
            simp only [List.mem_append] at hitem ⊢
            rcases hitem with hitem | hitem
            · exact Or.inl hitem
            · exact Or.inr (proofBelow_mem_of_le hash fuel
                (more := more)
                (obj := obj.filter fun entry => decide (entry.1[level]? = some nibble))
                (level := level + 1) (path := rest) (below := belowSmall)
                (below' := belowLarge) (node := child) hle' hchild hbelowSmall hbelowLarge
                item hitem)

/-- A node below a built node occurs in a complete proof of one source key. -/
theorem proofBelow_mem_of_mem_exact (hash : ByteArray → Hash32) :
    (fuel : Nat) → ∀ {obj level path below node},
      patricialize hash obj level = .ok node →
      proofBelow hash fuel obj level path = .ok below →
      ∀ item ∈ below, ∃ entry ∈ obj, ∃ entryBelow,
        proofBelow hash ((entry.1.drop level).length + 1) obj level
            (entry.1.drop level) = .ok entryBelow ∧ item ∈ entryBelow
  | 0, obj, level, path, below, node, hnode, hbelow, item, hitem => by
    rw [proofBelow_zero] at hbelow
    cases hbelow
    cases hitem
  | fuel + 1, obj, level, path, below, node, hnode, hbelow, item, hitem => by
    cases hbuilt : patricialize hash obj level with
    | error error =>
      simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind] at hbelow
      cases hbelow
    | ok builtNode =>
      have hbuilt' := built_of_patricialize hash hbuilt
      cases hbuilt' with
      | none hobj =>
        simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at hbelow
        cases hbelow
        cases hitem
      | leaf key value hobj =>
        simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at hbelow
        cases hbelow
        cases hitem
      | extension segment subnode child _ hcommon hchild hsubnode =>
        by_cases hfollow : segment = path.take segment.length
        · obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
          obtain ⟨below', hbelow', hconcat⟩ :=
            proofBelow_extension hbuilt hchild hencode hfollow hbelow
          rw [hconcat] at hitem
          simp only [List.mem_append] at hitem
          rcases hitem with hitem | hitem
          · by_cases hshort : encoded.size < 32
            · simp [hshort] at hitem
            · simp only [hshort] at hitem
              have hitem' : item = encoded := by simpa using hitem
              obtain ⟨entry, hentry⟩ := exists_mem_of_patricialize_some hbuilt
              have hentryFollow : segment = (entry.1.drop level).take segment.length := by
                exact (hcommon entry hentry).symm
              obtain ⟨fullBelow, hfullBelow⟩ :=
                proofBelow_ok hash ((entry.1.drop level).length + 1) hbuilt
                  (entry.1.drop level)
              obtain ⟨belowEntry, hbelowEntry, hconcatEntry⟩ :=
                proofBelow_extension hbuilt hchild hencode hentryFollow hfullBelow
              refine ⟨entry, hentry, fullBelow, hfullBelow, ?_⟩
              rw [hconcatEntry]
              simp [hshort, hitem']
          · obtain ⟨entry, hentry, entryBelow, hentryBelow, hentryMem⟩ :=
              proofBelow_mem_of_mem_exact hash fuel hchild hbelow' item hitem
            have hentryFollow : segment = (entry.1.drop level).take segment.length := by
              exact (hcommon entry hentry).symm
            obtain ⟨fullBelow, hfullBelow⟩ :=
              proofBelow_ok hash ((entry.1.drop level).length + 1) hbuilt
                (entry.1.drop level)
            obtain ⟨belowLarge, hbelowLarge⟩ :=
              proofBelow_ok hash ((entry.1.drop level).length) hchild
                (entry.1.drop (level + segment.length))
            have hsourcePath : (entry.1.drop level).drop segment.length =
                entry.1.drop (level + segment.length) := by
              rw [List.drop_drop]
            have hrestLength : (entry.1.drop (level + segment.length)).length + 1 ≤
                (entry.1.drop level).length := by
              have hpositive : 0 < segment.length := List.length_pos_iff.mpr ‹segment ≠ []›
              have hsegmentLe : segment.length ≤ (entry.1.drop level).length := by
                rw [hentryFollow]
                simp only [List.length_take]
                exact Nat.min_le_right _ _
              have hdropLength : (entry.1.drop (level + segment.length)).length =
                  (entry.1.drop level).length - segment.length := by
                rw [← hsourcePath]
                simp only [List.length_drop]
              rw [hdropLength]
              omega
            have hbelowLarge' :
                proofBelow hash ((entry.1.drop level).length) obj
                    (level + segment.length)
                    (entry.1.drop (level + segment.length)) = .ok belowLarge :=
              hbelowLarge
            have hentryMemLarge : item ∈ belowLarge :=
              proofBelow_mem_of_le hash
                ((entry.1.drop (level + segment.length)).length + 1)
                (more := (entry.1.drop level).length)
                (obj := obj) (level := level + segment.length)
                (path := entry.1.drop (level + segment.length))
                (below := entryBelow) (below' := belowLarge) (node := child)
                hrestLength hchild hentryBelow hbelowLarge' item hentryMem
            obtain ⟨belowParent, hbelowParent, hconcatParent⟩ :=
              proofBelow_extension hbuilt hchild hencode hentryFollow hfullBelow
            have hbelowParent' := hbelowParent
            rw [hsourcePath] at hbelowParent'
            have hbelowEq : belowParent = belowLarge :=
              Except.ok.inj (hbelowParent'.symm.trans hbelowLarge')
            have hentryMemParent : item ∈ belowParent := by
              simpa [hbelowEq] using hentryMemLarge
            refine ⟨entry, hentry, fullBelow, hfullBelow, ?_⟩
            rw [hconcatParent]
            exact List.mem_append_right _ hentryMemParent
        · simp only [proofBelow_succ, hbuilt, hfollow, Bind.bind, Except.bind, pure,
            Except.pure] at hbelow
          cases hbelow
          cases hitem
      | branch subnodes hchildren value hvalue =>
        cases path with
        | nil =>
          simp only [proofBelow_succ, hbuilt, Bind.bind, Except.bind, pure, Except.pure] at hbelow
          cases hbelow
          cases hitem
        | cons nibble rest =>
          obtain ⟨child, hchild, hsubnode⟩ := hchildren nibble
          obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
          obtain ⟨below', hbelow', hconcat⟩ :=
            proofBelow_branch hbuilt hchild hencode hbelow
          have hentryParent : ∀ entry ∈ obj.filter
              (fun entry => decide (entry.1[level]? = some nibble)),
              ∃ fullBelow belowParent,
                proofBelow hash ((entry.1.drop level).length + 1) obj level
                  (entry.1.drop level) = .ok fullBelow ∧
                proofBelow hash (nibble :: entry.1.drop (level + 1)).length
                  (obj.filter fun entry => decide (entry.1[level]? = some nibble))
                  (level + 1) (entry.1.drop (level + 1)) = .ok belowParent ∧
                fullBelow = (if encoded.size < 32 then [] else [encoded]) ++ belowParent := by
            intro entry hentry
            have hget : entry.1[level]? = some nibble := by
              simpa using (List.mem_filter.mp hentry).2
            have hentryNext : entry.1.drop level = nibble :: entry.1.drop (level + 1) := by
              obtain ⟨inside, hget'⟩ := List.getElem?_eq_some_iff.mp hget
              rw [List.drop_eq_getElem_cons inside]
              simp [hget']
            obtain ⟨fullBelow, hfullBelow⟩ :=
              proofBelow_ok hash ((entry.1.drop level).length + 1) hbuilt (entry.1.drop level)
            have hfullBelowPath := hfullBelow
            rw [hentryNext] at hfullBelowPath
            obtain ⟨belowParent, hbelowParent, hconcat⟩ :=
              proofBelow_branch hbuilt hchild hencode hfullBelowPath
            exact ⟨fullBelow, belowParent, hfullBelow, hbelowParent, hconcat⟩
          rw [hconcat] at hitem
          simp only [List.mem_append] at hitem
          rcases hitem with hitem | hitem
          · by_cases hshort : encoded.size < 32
            · simp [hshort] at hitem
            · simp only [hshort] at hitem
              have hitem' : item = encoded := by simpa using hitem
              cases child with
              | none =>
                have hencoded : encoded = ⟨#[0x80]⟩ := by
                  change (Except.ok (⟨#[0x80]⟩ : ByteArray)) = .ok encoded at hencode
                  exact (Except.ok.inj hencode).symm
                rw [hencoded] at hshort
                have hsize : (⟨#[0x80]⟩ : ByteArray).size = 1 := rfl
                rw [hsize] at hshort
                omega
              | some childNode =>
                obtain ⟨entry, hentry⟩ := exists_mem_of_patricialize_some hchild
                obtain ⟨fullBelow, belowEntry, hfullBelow, -, hconcatEntry⟩ :=
                  hentryParent entry hentry
                refine ⟨entry, (List.mem_filter.mp hentry).1, fullBelow, hfullBelow, ?_⟩
                rw [hconcatEntry]
                simp [hshort, hitem']
          · obtain ⟨entry, hentry, entryBelow, hentryBelow, hentryMem⟩ :=
              proofBelow_mem_of_mem_exact hash fuel hchild hbelow' item hitem
            have hentryObj : entry ∈ obj := (List.mem_filter.mp hentry).1
            obtain ⟨fullBelow, belowParent, hfullBelow, hbelowParent, hconcatParent⟩ :=
              hentryParent entry hentry
            have hentryBelow' :
                proofBelow hash (nibble :: entry.1.drop (level + 1)).length
                    (obj.filter fun entry => decide (entry.1[level]? = some nibble))
                    (level + 1) (entry.1.drop (level + 1)) = .ok entryBelow := by
              simpa using hentryBelow
            have hbelowEq : belowParent = entryBelow :=
              Except.ok.inj (hbelowParent.symm.trans hentryBelow')
            have hentryMemParent : item ∈ belowParent := by
              simpa [hbelowEq] using hentryMem
            refine ⟨entry, hentryObj, fullBelow, hfullBelow, ?_⟩
            rw [hconcatParent]
            exact List.mem_append_right _ hentryMemParent

/-- A prepared trie starts the proof of every key with its root encoding. -/
theorem getProof_head_of_prepareProof {hash : ByteArray → Hash32} {trie : Trie}
    {prepared : ProofTrie} (hprepare : prepareProof hash trie = .ok prepared) (key : ByteArray) :
    ∃ below, getProof hash trie key = .ok (prepared.encodedRoot :: below) := by
  rw [getProof_of_prepareProof hprepare key]
  exact ⟨_, rfl⟩

/-- The root encoding of a prepared trie encodes the root node of its prepared entries. -/
private theorem encodedRoot_of_prepareProof {hash : ByteArray → Hash32} {trie : Trie}
    {prepared : ProofTrie} (hprepare : prepareProof hash trie = .ok prepared) :
    ∃ obj rootNode, prepareData hash trie.data trie.secured = .ok obj ∧
      patricialize hash obj 0 = .ok rootNode ∧
      encode (unencoded rootNode) = .ok prepared.encodedRoot := by
  obtain ⟨below, hget⟩ := getProof_head_of_prepareProof hprepare .empty
  rw [getProof_eq] at hget
  obtain ⟨obj, hobj, hrest⟩ := bind_ok_iff.mp hget
  dsimp only at hrest
  obtain ⟨rootNode, hnode, hrest⟩ := bind_ok_iff.mp hrest
  obtain ⟨encoded, hencode, hrest⟩ := bind_ok_iff.mp hrest
  obtain ⟨below', -, hrest⟩ := bind_ok_iff.mp hrest
  simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq] at hrest
  exact ⟨obj, rootNode, hobj, mapError_ok_iff.mp hnode, hrest.1 ▸ mapError_ok_iff.mp hencode⟩

/-- A successful root computation gives the prepared entries, the root node and its encoding. -/
theorem prepareProof_of_root (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    (hroot : root hash trie = .ok r) :
    ∃ rootNode encoded,
      prepareData hash trie.data trie.secured =
        .ok (trie.data.map fun entry => (keyPath hash trie.secured entry.1, entry.2)) ∧
      patricialize hash (trie.data.map fun entry => (keyPath hash trie.secured entry.1, entry.2))
        0 = .ok rootNode ∧
      encode (unencoded rootNode) = .ok encoded ∧ r = hash encoded ∧
      ∃ prepared, prepareProof hash trie = .ok prepared ∧ prepared.encodedRoot = encoded := by
  have hfull : ∀ entry ∈ trie.data, entry.2.size ≠ 0 := by
    intro entry hmem hsize
    rw [root_emptyValue hash trie ⟨entry, hmem, hsize⟩] at hroot
    cases hroot
  have hobj := prepareData_ok hash trie.secured trie.data hfull
  have hroot' := hroot
  simp only [root_eq, hobj, Bind.bind, Except.bind, Except.mapError] at hroot'
  cases hnode : patricialize hash
      (trie.data.map fun entry => (keyPath hash trie.secured entry.1, entry.2)) 0 with
  | error error => simp [hnode] at hroot'
  | ok rootNode =>
    cases hencode : encode (unencoded rootNode) with
    | error error => simp [hnode, hencode] at hroot'
    | ok encoded =>
      simp only [hnode, hencode, pure, Except.pure, Except.ok.injEq] at hroot'
      refine ⟨rootNode, encoded, hobj, rfl, hencode, hroot'.symm, ?_⟩
      cases hprep : prepareProof hash trie with
      | error e =>
        obtain ⟨proof, hproof⟩ := getProof_ok hash hroot .empty
        simp only [prepareProof, ExceptT.run] at hprep
        simp [getProof, getProofM, ExceptT.run, exceptT_id_bind, hprep, Except.bind] at hproof
      | ok prepared =>
        obtain ⟨obj', rootNode', hobj', hnode', hencode'⟩ := encodedRoot_of_prepareProof hprep
        obtain rfl := Except.ok.inj (hobj.symm.trans hobj')
        obtain rfl := Except.ok.inj (hnode.symm.trans hnode')
        exact ⟨prepared, rfl, (Except.ok.inj (hencode.symm.trans hencode')).symm⟩

/-- A prepared proof trie gives the root as the hash of its root encoding. -/
theorem root_of_prepareProof (hash : ByteArray → Hash32) {trie : Trie} {prepared : ProofTrie}
    (hprepare : prepareProof hash trie = .ok prepared) :
    root hash trie = .ok (hash prepared.encodedRoot) := by
  obtain ⟨obj, rootNode, hdata, hnode, hencode⟩ := encodedRoot_of_prepareProof hprepare
  rw [root_of_prepareData hdata, hnode]
  simp [hencode, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

/-- A trie whose root encodes as the empty string has no entries. -/
private theorem data_nil_of_encoded_empty (hash : ByteArray → Hash32) {trie : Trie}
    {rootNode : Option InternalNode} {encoded : ByteArray}
    (hnode : patricialize hash
      (trie.data.map fun entry => (keyPath hash trie.secured entry.1, entry.2)) 0 = .ok rootNode)
    (hencode : encode (unencoded rootNode) = .ok encoded) (hencodedEmpty : encoded = ⟨#[0x80]⟩) :
    trie.data = [] := by
  cases rootNode with
  | none =>
    have hb := built_of_patricialize hash hnode
    cases hb with
    | none hempty =>
      cases hdata' : trie.data with
      | nil => rfl
      | cons entry rest => simp [hdata'] at hempty
  | some rootNode =>
    have hempty : encode (.bytes .empty) = .ok (⟨#[0x80]⟩ : ByteArray) := rfl
    have hitem : unencoded (some rootNode) = .bytes .empty := by
      apply encode_injective (unencoded (some rootNode)) (.bytes .empty) encoded
        hencode (hencodedEmpty ▸ hempty)
    exact (unencoded_some_ne_empty rootNode hitem).elim

/-- The honest nodes are exactly the encodings on key proofs other than the synthetic empty root. -/
theorem mem_trieNodes_iff_of_root (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    (hroot : root hash trie = .ok r) (node : ByteArray) :
    node ∈ trieNodes hash trie ↔ node ≠ ⟨#[0x80]⟩ ∧
      ∃ key proof, getProof hash trie key = .ok proof ∧ node ∈ proof := by
  let obj := trie.data.map fun entry => (keyPath hash trie.secured entry.1, entry.2)
  obtain ⟨rootNode, encoded, hobj, hnode, hencode, hrootHash, hcanonical⟩ :=
    prepareProof_of_root hash hroot
  obtain ⟨prepared, hcanonical, -⟩ := hcanonical
  change prepareData hash trie.data trie.secured = .ok obj at hobj
  change patricialize hash obj 0 = .ok rootNode at hnode
  unfold trieNodes
  rw [hcanonical]
  simp only [List.mem_eraseDups, List.mem_flatMap]
  have hproof_structure : ∀ key proof, prepared.proof hash key = .ok proof →
      ∃ below, proof = encoded :: below ∧
        proofBelow hash ((keyPath hash trie.secured key).length + 1) obj 0
            (keyPath hash trie.secured key) = .ok below := by
    intro key proof hproof
    have hget := (getProof_of_prepareProof hcanonical key).trans hproof
    rw [getProof_eq] at hget
    simp only [hobj, Bind.bind, Except.bind, Except.mapError, hnode, hencode] at hget
    generalize hpath : keyPath hash trie.secured key = path at hget
    cases hbelow : proofBelow hash (path.length + 1) obj 0 path with
    | error error => simp [hbelow] at hget
    | ok below =>
      simp only [hbelow, pure, Except.pure, Except.ok.injEq] at hget
      exact ⟨below, hget.symm, by simp⟩
  have hencoded_ne_empty : trie.data ≠ [] → encoded ≠ ⟨#[0x80]⟩ :=
    fun hdata hencoded => hdata (data_nil_of_encoded_empty hash hnode hencode hencoded)
  have hproof_from_below : ∀ key path below,
      keyPath hash trie.secured key = path →
      proofBelow hash (path.length + 1) obj 0 path = .ok below →
      prepared.proof hash key = .ok (encoded :: below) := by
    intro key path below hpath hbelow
    rw [← getProof_of_prepareProof hcanonical key]
    rw [getProof_eq]
    simp only [hobj, Bind.bind, Except.bind, Except.mapError]
    simp only [hpath, hnode, hencode, hbelow, pure, Except.pure]
  constructor
  · rintro ⟨source, hsource, hmem⟩
    obtain ⟨proof, hproofGet⟩ := getProof_ok hash hroot source.1
    have hproof : prepared.proof hash source.1 = .ok proof := by
      rw [← getProof_of_prepareProof hcanonical source.1, hproofGet]
    rw [hproof] at hmem
    have hmemProof : node ∈ proof := hmem
    obtain ⟨below, hproofEq, hbelow⟩ := hproof_structure source.1 proof hproof
    have hmem' : node ∈ encoded :: below := by simpa [hproofEq] using hmemProof
    have hne : node ≠ ⟨#[0x80]⟩ := by
      cases List.mem_cons.mp hmem' with
      | inl hrootMem =>
        have hdata : trie.data ≠ [] := List.ne_nil_of_mem hsource
        intro heq
        exact hencoded_ne_empty hdata (hrootMem.symm.trans heq)
      | inr hbelowMem => exact proofBelow_mem_ne_empty hash _ hbelow node hbelowMem
    exact ⟨hne, source.1, proof, hproofGet, hmemProof⟩
  · rintro ⟨hne, key, proof, hget, hmem⟩
    have hproof : prepared.proof hash key = .ok proof := by
      rw [← getProof_of_prepareProof hcanonical key, hget]
    obtain ⟨below, hproofEq, hbelow⟩ := hproof_structure key proof hproof
    rw [hproofEq] at hmem
    cases List.mem_cons.mp hmem with
    | inl hrootMem =>
      have hdata : trie.data ≠ [] := by
        intro hempty
        have hobjEmpty : obj = [] := by simp [obj, hempty]
        have hnil : patricialize hash [] 0 = .ok none := by
          rw [patricialize_eq]
          exact patricializeAux_nil hash _ _
        have hrootNone : rootNode = none := by
          have hnode' := hnode
          rw [hobjEmpty, hnil] at hnode'
          exact (Except.ok.inj hnode').symm
        have hencode' : encode (unencoded none) = .ok encoded := by
          simpa [hrootNone] using hencode
        have hemptyEncode : encode (.bytes .empty) = .ok (⟨#[0x80]⟩ : ByteArray) := rfl
        have hencodedEmpty : encoded = ⟨#[0x80]⟩ := by
          apply (Except.ok.inj (hemptyEncode.symm.trans hencode')).symm
        exact hne (hrootMem.trans hencodedEmpty)
      obtain ⟨source, hsource⟩ := List.exists_mem_of_ne_nil _ hdata
      obtain ⟨belowSource, hbelowSource⟩ :=
        proofBelow_ok hash ((keyPath hash trie.secured source.1).length + 1) hnode
          (keyPath hash trie.secured source.1)
      have hproofSource := hproof_from_below source.1
        (keyPath hash trie.secured source.1) belowSource rfl hbelowSource
      refine ⟨source, hsource, ?_⟩
      rw [hproofSource, hrootMem]
      change encoded ∈ encoded :: belowSource
      exact List.mem_cons_self
    | inr hbelowMem =>
      obtain ⟨entry, hentry, entryBelow, hentryBelow, hentryMem⟩ :=
        proofBelow_mem_of_mem_exact hash _ hnode hbelow node hbelowMem
      obtain ⟨source, hsource, hentryEq⟩ := List.mem_map.mp hentry
      subst entry
      have hproofSource := hproof_from_below source.1
        (keyPath hash trie.secured source.1) entryBelow rfl (by simpa using hentryBelow)
      refine ⟨source, hsource, ?_⟩
      rw [hproofSource]
      exact List.mem_cons_of_mem _ hentryMem

/-- Membership for a trie with distinct keys follows from the root alone. -/
theorem mem_trieNodes_iff (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    (hroot : root hash trie = .ok r) (_hkeys : (trie.data.map Prod.fst).Nodup) (node : ByteArray) :
    node ∈ trieNodes hash trie ↔ node ≠ ⟨#[0x80]⟩ ∧
      ∃ key proof, getProof hash trie key = .ok proof ∧ node ∈ proof := by
  exact mem_trieNodes_iff_of_root hash hroot node

/-- The entries with each key replaced by its trie path. -/
def witnessPathEntries (hash : ByteArray → Hash32) (secured : Bool)
    (entries : List (ByteArray × ByteArray)) : List (List Nibble × ByteArray) :=
  entries.map fun (key, value) => (keyPath hash secured key, value)

/-- Every encoding in a proof below the root belongs to the trie. -/
theorem witnessPathEntries_proofBelow_mem_trieNodes
    (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup) :
    ∀ budget path below,
      proofBelow hash budget (witnessPathEntries hash trie.secured trie.data) 0 path = .ok below →
      ∀ encoded ∈ below, encoded ∈ trieNodes hash trie := by
  classical
  let obj := witnessPathEntries hash trie.secured trie.data
  obtain ⟨rootNode, encodedRoot, hdata, hnode, hencode, -, -⟩ := prepareProof_of_root hash hroot
  change prepareData hash trie.data trie.secured = .ok obj at hdata
  change patricialize hash obj 0 = .ok rootNode at hnode
  have hproofFromBelow : ∀ key path below,
      keyPath hash trie.secured key = path →
      proofBelow hash (path.length + 1) obj 0 path = .ok below →
      getProof hash trie key = .ok (encodedRoot :: below) := by
    intro key path below hpath hbelow
    rw [getProof_eq]
    simp only [hdata, hnode, hencode, hpath, hbelow,
      Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
  intro budget path below hbelow encoded hencoded
  obtain ⟨entry, hentry, entryBelow, hentryBelow, hentryMem⟩ :=
    proofBelow_mem_of_mem_exact hash budget hnode hbelow encoded hencoded
  obtain ⟨source, hsource, hsourceEq⟩ := List.mem_map.mp hentry
  have hsourceBelow : proofBelow hash ((keyPath hash trie.secured source.1).length + 1)
      obj 0 (keyPath hash trie.secured source.1) = .ok entryBelow := by
    have hpathEq := congrArg Prod.fst hsourceEq
    rw [← hpathEq] at hentryBelow
    exact hentryBelow
  have hsourceProof := hproofFromBelow source.1
    (keyPath hash trie.secured source.1) entryBelow rfl hsourceBelow
  exact (mem_trieNodes_iff hash hroot hkeys encoded).mpr
    ⟨proofBelow_mem_ne_empty hash budget hbelow encoded hencoded,
      source.1, encodedRoot :: entryBelow, hsourceProof, by simp [hentryMem]⟩

/-- A collision-free witness search for the hash of an honest encoding finds that encoding. -/
private theorem find_readSet_eq (hash : ByteArray → Hash32) (root : Hash32)
    (nodes : List ByteArray) (honest : List ByteArray) {encoded : ByteArray}
    {digest : Hash32} {other : ByteArray}
    (hencoded : encoded ∈ honest)
    (hcross : ∀ y ∈ honest, ∀ x ∈ (readSet hash root nodes).map Prod.snd,
      hash x = hash y → x = y)
    (hfind : (readSet hash root nodes).find?
      (fun x => x.1.toList == (hash encoded).toArray.toList) = some (digest, other)) :
    other = encoded := by
  have hmatch := List.find?_some hfind
  have hother : (digest, other) ∈ readSet hash root nodes :=
    List.mem_of_find?_eq_some hfind
  have hother' : (digest, other) ∈
      (if root = emptyTrieRoot hash then ⟨#[0x80]⟩ :: nodes else nodes).map
        (fun encoded => (hash encoded, encoded)) := by
    simpa [readSet] using hother
  obtain ⟨source, hsource, heq⟩ := List.mem_map.mp hother'
  have hsourceEq : source = other := congrArg Prod.snd heq
  have hhash : hash source = digest := congrArg Prod.fst heq
  subst source
  have hsent : other ∈ (readSet hash root nodes).map Prod.snd :=
    List.mem_map.mpr ⟨(digest, other), hother, rfl⟩
  have hsame : hash other = hash encoded := by
    simp only [beq_iff_eq, Vector.toList] at hmatch
    rw [← hhash] at hmatch
    exact Vector.toArray_inj.mp (Array.toList_inj.mp hmatch)
  exact hcross encoded hencoded other hsent hsame

/-- A collision-free witness lookup returns the proof node for its hash. -/
theorem lookupNode_readSet_eq (hash : ByteArray → Hash32) (root : Hash32)
    (nodes : List ByteArray) (honest : List ByteArray) {encoded : ByteArray} {actual : Item}
    (expected : Item)
    (hencoded : encoded ∈ honest)
    (hcross : ∀ y ∈ honest, ∀ x ∈ (readSet hash root nodes).map Prod.snd,
      hash x = hash y → x = y)
    (hdecode : decode encoded = .ok expected)
    (hlookup : lookupNode (readSet hash root nodes)
        (.bytes ⟨(hash encoded).toArray⟩) = .ok actual) :
    actual = expected := by
  simp only [lookupNode, size_hashBytes] at hlookup
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hlookup
  cases hfind : (readSet hash root nodes).find?
      (fun x => x.1.toList == (hash encoded).toArray.toList) with
  | none =>
    simp [hfind] at hlookup
  | some found =>
    obtain ⟨digest, other⟩ := found
    have hotherEq := find_readSet_eq hash root nodes honest hencoded hcross hfind
    simp [hfind] at hlookup
    rw [hotherEq] at hlookup
    rw [hdecode] at hlookup
    simp only [Except.mapError, Except.ok.injEq] at hlookup
    exact hlookup.symm

/-- A collision-free witness lookup finds a node held in the witness. -/
theorem lookupNode_readSet_of_mem (hash : ByteArray → Hash32) (root : Hash32)
    (nodes : List ByteArray) (honest : List ByteArray) {encoded : ByteArray} {expected : Item}
    (hencoded : encoded ∈ honest)
    (hpair : (hash encoded, encoded) ∈ readSet hash root nodes)
    (hcross : ∀ y ∈ honest, ∀ x ∈ (readSet hash root nodes).map Prod.snd,
      hash x = hash y → x = y)
    (hdecode : decode encoded = .ok expected) :
    lookupNode (readSet hash root nodes)
        (.bytes ⟨(hash encoded).toArray⟩) = .ok expected := by
  simp only [lookupNode, size_hashBytes, Nat.succ_ne_zero, ↓reduceIte]
  cases hfind : (readSet hash root nodes).find?
      (fun x => x.1.toList == (hash encoded).toArray.toList) with
  | none =>
    have hnot := List.find?_eq_none.mp hfind (hash encoded, encoded) hpair
    simp only [beq_iff_eq, Vector.toList] at hnot
    exact (hnot True.intro).elim
  | some found =>
    obtain ⟨digest, other⟩ := found
    have hotherEq := find_readSet_eq hash root nodes honest hencoded hcross hfind
    rw [hotherEq] at hfind ⊢
    simp only [hdecode, Except.mapError]

set_option linter.unusedSimpArgs false in
/-- A collision-free witness walk gives the same value as an ordered proof walk. -/
private theorem witnessWalk_binding (hash : ByteArray → Hash32) (root : Hash32)
    (nodes honest : List ByteArray) :
    (fuel : Nat) → ∀ {item path proof v w rest},
      (∀ y ∈ honest, ∀ x ∈ (readSet hash root nodes).map Prod.snd,
        hash x = hash y → x = y) →
      (∀ encoded ∈ proof, encoded ∈ honest) →
      witnessWalk (readSet hash root nodes) fuel item path = .ok v →
      walk hash fuel item path proof = .ok (w, rest) →
      v = w
  | 0, item, path, proof, v, w, rest, hcross, hproof, hwalk, hverify => by
    cases hwalk
  | fuel + 1, item, path, proof, v, w, rest, hcross, hproof, hwalk, hverify => by
    unfold witnessWalk at hwalk
    have hnext (reference child : Item) (remaining : List Nibble)
        (hlookup : lookupNode (readSet hash root nodes) reference = .ok child)
        (hwalk : witnessWalk (readSet hash root nodes) fuel child remaining = .ok v)
        (hverify : follow hash fuel reference remaining proof = .ok (w, rest)) : v = w := by
      rw [follow] at hverify
      cases reference with
      | list childItems =>
        have hchildEq' : (.list childItems : Item) = child := by
          simpa [lookupNode] using hlookup
        have hchildEq : child = .list childItems := hchildEq'.symm
        subst child
        simp only [resolve, Except.ok.injEq, Bind.bind, Except.bind] at hverify
        exact witnessWalk_binding hash root nodes honest fuel hcross hproof hwalk hverify
      | bytes digest =>
        by_cases hzero : digest.size = 0
        · simp only [resolve, hzero, ↓reduceIte, Except.ok.injEq, Bind.bind,
            Except.bind] at hverify
          have hchildEq' : (.bytes digest : Item) = child := by
            simpa [lookupNode, hzero] using hlookup
          have hchildEq : child = .bytes digest := hchildEq'.symm
          subst child
          exact witnessWalk_binding hash root nodes honest fuel hcross hproof hwalk hverify
        · by_cases hsize : digest.size = 32
          · cases proof with
            | nil =>
              simp only [resolve, hsize, Bind.bind, Except.bind, pure,
                Except.pure] at hverify
              cases hverify
            | cons encoded tail =>
              by_cases hhash : (hash encoded).toList = digest.data.toList
              · cases hdecoded : decode encoded with
                | error error =>
                  simp only [resolve, hsize, hhash, hdecoded, Bind.bind, Except.bind,
                    pure, Except.pure] at hverify
                  cases hverify
                | ok decoded =>
                  simp only [resolve, hsize, hhash, hdecoded, Bind.bind,
                    Except.bind, pure, Except.pure, Except.ok.injEq] at hverify
                  have hencoded : encoded ∈ honest := hproof encoded (by simp)
                  have hdigest : digest = ⟨(hash encoded).toArray⟩ := by
                    apply ByteArray.ext
                    apply Array.toList_inj.mp
                    simpa [Vector.toList] using hhash.symm
                  rw [hdigest] at hlookup
                  have hcrossEq := lookupNode_readSet_eq hash root nodes honest decoded
                    hencoded hcross hdecoded hlookup
                  subst child
                  have htail : ∀ encoded ∈ tail, encoded ∈ honest := by
                    intro encoded hmem
                    exact hproof encoded (List.mem_cons_of_mem _ hmem)
                  exact witnessWalk_binding hash root nodes honest fuel hcross htail hwalk
                    hverify
              · simp only [resolve, hsize, hhash, Bind.bind, Except.bind] at hverify
                cases hverify
          · simp only [resolve, hsize, Bind.bind, Except.bind] at hverify
            have hne : digest ≠ .empty := by
              intro heq
              subst digest
              simp at hzero
            simp [hne, hsize] at hverify
    cases item with
    | bytes data =>
      by_cases hsize : data.size = 0
      · rw [witnessWalkWith] at hwalk
        simp only [hsize, ↓reduceIte, Except.ok.injEq] at hwalk
        cases hwalk
        rw [walk] at hverify
        simp only [hsize, ↓reduceIte, Except.ok.injEq] at hverify
        exact congrArg Prod.fst hverify
      · rw [witnessWalkWith] at hwalk
        simp only [hsize, ↓reduceIte] at hwalk
        cases hwalk
    | list items =>
      cases hdecode : decodeNode (.list items) with
      | error error =>
        rw [witnessWalkWith, hdecode] at hwalk
        simp only [Bind.bind, Except.bind] at hwalk
        cases hwalk
      | ok decoded =>
        cases decoded with
        | leaf leafPath value =>
          rw [witnessWalkWith, hdecode] at hwalk
          simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at hwalk
          cases hwalk
          rw [walk_decoded hash fuel hdecode] at hverify
          simp only [Bind.bind, Except.bind, Except.ok.injEq] at hverify
          exact congrArg Prod.fst hverify
        | extension segment subnode =>
          have hdecodedMap : (decodeNode (.list items)).mapError WitnessError.proof =
              .ok (.extension segment subnode) := by
            simpa only [Except.mapError] using
              congrArg (Except.mapError WitnessError.proof) hdecode
          by_cases hfollow : segment = path.take segment.length
          · cases hlookup : lookupNode (readSet hash root nodes) subnode with
            | error error =>
              rw [witnessWalkWith] at hwalk
              rw [hdecodedMap] at hwalk
              simp only [ite_eq_left hfollow, hlookup, Bind.bind, Except.bind] at hwalk
              cases hwalk
            | ok child =>
              rw [witnessWalkWith] at hwalk
              rw [hdecodedMap] at hwalk
              simp only [ite_eq_left hfollow, hlookup, Bind.bind, Except.bind] at hwalk
              rw [walk_decoded hash fuel hdecode] at hverify
              simp only [ite_eq_left hfollow, Bind.bind, Except.bind] at hverify
              exact hnext subnode child (path.drop segment.length) hlookup hwalk hverify

          · rw [witnessWalkWith] at hwalk
            rw [hdecodedMap] at hwalk
            simp only [ite_eq_right hfollow, Bind.bind, Except.bind, Except.ok.injEq] at hwalk
            cases hwalk
            rw [walk_decoded hash fuel hdecode] at hverify
            simp only [ite_eq_right hfollow, Except.ok.injEq] at hverify
            exact congrArg Prod.fst hverify
        | branch subnodes value =>
          have hdecodedMap : (decodeNode (.list items)).mapError WitnessError.proof =
              .ok (.branch subnodes value) := by
            simpa only [Except.mapError] using
              congrArg (Except.mapError WitnessError.proof) hdecode
          cases path with
          | nil =>
            rw [witnessWalkWith] at hwalk
            rw [hdecodedMap] at hwalk
            simp only [Bind.bind, Except.bind, Except.ok.injEq] at hwalk
            cases hwalk
            rw [walk_decoded hash fuel hdecode] at hverify
            simp only [Bind.bind, Except.bind, Except.ok.injEq] at hverify
            exact congrArg Prod.fst hverify
          | cons nibble restPath =>
            cases hlookup : lookupNode (readSet hash root nodes) subnodes[nibble] with
            | error error =>
              rw [witnessWalkWith] at hwalk
              rw [hdecodedMap] at hwalk
              simp only [hlookup, Bind.bind, Except.bind] at hwalk
              cases hwalk
            | ok child =>
              rw [witnessWalkWith] at hwalk
              rw [hdecodedMap] at hwalk
              simp only [hlookup, Bind.bind, Except.bind] at hwalk
              rw [walk_decoded hash fuel hdecode] at hverify
              simp only [Bind.bind, Except.bind] at hverify
              exact hnext subnodes[nibble] child restPath hlookup hwalk hverify

set_option linter.unusedSimpArgs false in
/-- A complete ordered proof walk succeeds in the witness walk. -/
private theorem witnessWalk_complete (hash : ByteArray → Hash32) (root : Hash32)
    (nodes honest : List ByteArray) :
    (fuel : Nat) → ∀ {item path proof w rest},
      (∀ y ∈ honest, ∀ x ∈ (readSet hash root nodes).map Prod.snd,
        hash x = hash y → x = y) →
      (∀ encoded ∈ proof, encoded ∈ honest) →
      (∀ encoded ∈ proof, (hash encoded, encoded) ∈ readSet hash root nodes) →
      walk hash fuel item path proof = .ok (w, rest) →
      witnessWalk (readSet hash root nodes) fuel item path = .ok w
  | 0, item, path, proof, w, rest, hcross, hproof, hpairs, hwalk => by
    cases hwalk
  | fuel + 1, item, path, proof, w, rest, hcross, hproof, hpairs, hwalk => by
    have hnext (reference : Item) (remaining : List Nibble)
        (hverify : follow hash fuel reference remaining proof = .ok (w, rest)) :
        ∃ child, lookupNode (readSet hash root nodes) reference = .ok child ∧
          witnessWalk (readSet hash root nodes) fuel child remaining = .ok w := by
      rw [follow] at hverify
      cases reference with
      | list childItems =>
        simp only [resolve, Except.ok.injEq, Bind.bind, Except.bind] at hverify
        exact ⟨_, rfl,
          witnessWalk_complete hash root nodes honest fuel hcross hproof hpairs hverify⟩
      | bytes digest =>
        by_cases hzero : digest.size = 0
        · simp only [resolve, hzero, ↓reduceIte, Except.ok.injEq, Bind.bind,
            Except.bind] at hverify
          exact ⟨_, by simp [lookupNode, hzero],
            witnessWalk_complete hash root nodes honest fuel hcross hproof hpairs hverify⟩
        · by_cases hsize : digest.size = 32
          · cases proof with
            | nil =>
              simp only [resolve, hzero, hsize, Bind.bind, Except.bind, pure,
                Except.pure] at hverify
              cases hverify
            | cons encoded tail =>
              by_cases hhash : (hash encoded).toList = digest.data.toList
              · cases hdecoded : decode encoded with
                | error error =>
                  simp only [resolve, hzero, hsize, hhash, hdecoded, Bind.bind, Except.bind,
                    pure, Except.pure] at hverify
                  cases hverify
                | ok decoded =>
                  simp only [resolve, hzero, hsize, hhash, hdecoded, Bind.bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq] at hverify
                  have hdigest : digest = ⟨(hash encoded).toArray⟩ := by
                    apply ByteArray.ext
                    apply Array.toList_inj.mp
                    simpa [Vector.toList] using hhash.symm
                  refine ⟨decoded, ?_, witnessWalk_complete hash root nodes honest fuel hcross
                    (fun e hm => hproof e (List.mem_cons_of_mem _ hm))
                    (fun e hm => hpairs e (List.mem_cons_of_mem _ hm)) hverify⟩
                  rw [hdigest]
                  exact lookupNode_readSet_of_mem hash root nodes honest
                    (hproof encoded (by simp)) (hpairs encoded (by simp)) hcross hdecoded
              · simp only [resolve, hzero, hsize, hhash, Bind.bind, Except.bind] at hverify
                cases hverify
          · simp only [resolve, hzero, hsize, Bind.bind, Except.bind] at hverify
            cases hverify
    unfold witnessWalk
    cases item with
    | bytes data =>
      by_cases hsize : data.size = 0
      · rw [walk] at hwalk
        simp only [hsize, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hwalk
        have hw := hwalk.1
        rw [← hw]
        rw [witnessWalkWith]
        simp [hsize]
      · rw [walk] at hwalk
        simp only [hsize, ↓reduceIte] at hwalk
        cases hwalk
    | list items =>
      cases hdecode : decodeNode (.list items) with
      | error error =>
        rw [walk, hdecode] at hwalk
        simp only [Bind.bind, Except.bind] at hwalk
        cases hwalk
      | ok decoded =>
        cases decoded with
        | leaf leafPath value =>
          rw [walk_decoded hash fuel hdecode] at hwalk
          simp only [Bind.bind, Except.bind, Except.ok.injEq] at hwalk
          rw [witnessWalkWith, hdecode]
          simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
          cases hwalk
          rfl
        | extension segment subnode =>
          have hdecodedMap : (decodeNode (.list items)).mapError WitnessError.proof =
              .ok (.extension segment subnode) := by
            simpa only [Except.mapError] using
              congrArg (Except.mapError WitnessError.proof) hdecode
          by_cases hfollow : segment = path.take segment.length
          · rw [walk_decoded hash fuel hdecode] at hwalk
            simp only [ite_eq_left hfollow, Bind.bind, Except.bind] at hwalk
            obtain ⟨child, hlookup, ih⟩ := hnext subnode _ hwalk
            rw [witnessWalkWith, hdecodedMap]
            simp only [ite_eq_left hfollow, Bind.bind, Except.bind]
            rw [hlookup]
            exact ih
          · rw [walk_decoded hash fuel hdecode] at hwalk
            simp only [ite_eq_right hfollow, Except.ok.injEq] at hwalk
            have hw : (none : Option ByteArray) = w :=
              congrArg (fun p : Option ByteArray × List ByteArray => p.1) hwalk
            rw [← hw, witnessWalkWith, hdecodedMap]
            simp [Except.bind, Bind.bind, hfollow]
            rfl
        | branch subnodes value =>
          have hdecodedMap : (decodeNode (.list items)).mapError WitnessError.proof =
              .ok (.branch subnodes value) := by
            simpa only [Except.mapError] using
              congrArg (Except.mapError WitnessError.proof) hdecode
          cases path with
          | nil =>
            rw [walk_decoded hash fuel hdecode] at hwalk
            simp only [Bind.bind, Except.bind, Except.ok.injEq] at hwalk
            rw [witnessWalkWith, hdecodedMap]
            simp only [Bind.bind, Except.bind, Except.ok.injEq]
            cases hwalk
            rfl
          | cons nibble restPath =>
            rw [walk_decoded hash fuel hdecode] at hwalk
            simp only [Bind.bind, Except.bind] at hwalk
            obtain ⟨child, hlookup, ih⟩ := hnext subnodes[nibble] _ hwalk
            rw [witnessWalkWith, hdecodedMap]
            simp only [Bind.bind, Except.bind]
            rw [hlookup]
            exact ih

/-- A read claim holds unless one of the two searches returns a collision. -/
private theorem or_witnessGet_collisions (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    {nodes : List ByteArray} {P : Prop}
    (h : findPathCollision hash trie = none →
      (∀ y ∈ trieNodes hash trie, ∀ x ∈ (readSet hash r nodes).map Prod.snd,
        hash x = hash y → x = y) → P) :
    P ∨
      (∃ pair, findCrossCollision hash (trieNodes hash trie) ((readSet hash r nodes).map Prod.snd)
        = some pair ∧ IsCollision hash pair) ∨
      ∃ pair, findPathCollision hash trie = some pair ∧ IsCollision hash pair := by
  cases hpathFind : findPathCollision hash trie with
  | some pair => exact .inr (.inr ⟨pair, rfl, findPathCollision_valid hash hpathFind⟩)
  | none =>
    cases hcrossFind : findCrossCollision hash (trieNodes hash trie)
        ((readSet hash r nodes).map Prod.snd) with
    | some pair => exact .inr (.inl ⟨pair, rfl, findCrossCollision_valid hash hcrossFind⟩)
    | none => exact .inl (h hpathFind ((findCrossCollision_eq_none_iff hash).mp hcrossFind))

/-- A read under the hash of the empty string encoding returns no value. -/
private theorem witnessGet_emptyRoot (hash : ByteArray → Hash32) (secured : Bool)
    (nodes : List ByteArray) (key : ByteArray) :
    witnessGet hash (hash ⟨#[0x80]⟩) secured nodes key = .ok none := by
  have hlookupEmpty :
      lookupNode (readSet hash (hash (⟨#[0x80]⟩ : ByteArray)) nodes)
          (.bytes ⟨(hash (⟨#[0x80]⟩ : ByteArray)).toArray⟩) =
        .ok (.bytes .empty) := by
    have hdecode : decode (⟨#[0x80]⟩ : ByteArray) =
        .ok (.bytes .empty) := (decode_eq_ok_iff _ _).mpr (by rfl)
    rw [show readSet hash (hash (⟨#[0x80]⟩ : ByteArray)) nodes =
        (⟨#[0x80]⟩ :: nodes).map (fun encoded => (hash encoded, encoded)) by
      simp [readSet, emptyTrieRoot]]
    simp only [lookupNode, size_hashBytes, Nat.succ_ne_zero, ↓reduceIte]
    simp only [List.map_cons, List.find?_cons, Vector.toList, beq_self_eq_true]
    rw [hdecode]
    rfl
  simp only [witnessGet, lookupIndexed_witnessIndex, hlookupEmpty,
    Except.mapError, Bind.bind, Except.bind]
  simp [witnessWalkWith]

/-- An accepted read gives the trie's value, or one of the two searches returns a collision. -/
theorem witnessGet_sound (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    {nodes : List ByteArray} {key : ByteArray} {v : Option ByteArray}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
    (hget : witnessGet hash r trie.secured nodes key = .ok v) :
    v = valueAt hash trie key ∨
      (∃ pair, findCrossCollision hash (trieNodes hash trie) ((readSet hash r nodes).map Prod.snd)
        = some pair ∧ IsCollision hash pair) ∨
      ∃ pair, findPathCollision hash trie = some pair ∧ IsCollision hash pair := by
  refine or_witnessGet_collisions hash fun hpathFind hcross => ?_
  obtain ⟨proof, hproof⟩ := getProof_ok hash hroot key
  have hpaths := keyPath_nodup hash hkeys hpathFind
  obtain ⟨rootNode, encoded, below, hnode, hencode, hrootHash, hproofEq,
    hbelow, honest, hlookup⟩ := honest_root hroot hproof hpaths
  by_cases hencodedEmpty : encoded = ⟨#[0x80]⟩
  · rw [hrootHash, hencodedEmpty, witnessGet_emptyRoot] at hget
    cases hget
    simp [valueAt, data_nil_of_encoded_empty hash hnode hencode hencodedEmpty]
  · have hnodeMem : encoded ∈ trieNodes hash trie :=
      (mem_trieNodes_iff hash hroot hkeys encoded).mpr
        ⟨hencodedEmpty, key, proof, hproof, by simp [hproofEq]⟩
    have hbelowMem : ∀ item ∈ below, item ∈ trieNodes hash trie := by
      intro item hitem
      have hne := proofBelow_mem_ne_empty hash _ hbelow item hitem
      exact (mem_trieNodes_iff hash hroot hkeys item).mpr
        ⟨hne, key, proof, hproof, by simpa [hproofEq] using List.mem_cons_of_mem _ hitem⟩
    have hcross' : ∀ y ∈ trieNodes hash trie,
        ∀ x ∈ (readSet hash (hash encoded) nodes).map Prod.snd,
          hash x = hash y → x = y := by
      simpa [hrootHash] using hcross
    have hget' := hget
    rw [hrootHash] at hget'
    simp only [witnessGet, lookupIndexed_witnessIndex, Bind.bind, Except.bind] at hget'
    cases hrootLookup : lookupNode (readSet hash (hash encoded) nodes)
        (.bytes ⟨(hash encoded).toArray⟩) with
    | error error =>
      simp only [hrootLookup, Except.mapError] at hget'
      cases hget'
    | ok rootItem =>
      simp only [hrootLookup] at hget'
      have hdecodeRoot : decode encoded = .ok (unencoded rootNode) :=
        (decode_eq_ok_iff _ _).mpr hencode
      have hrootItem := lookupNode_readSet_eq hash (hash encoded) nodes
        (trieNodes hash trie) (unencoded rootNode) hnodeMem hcross' hdecodeRoot hrootLookup
      rw [hrootItem] at hget'
      have hwalk := walk_honest hash
        ((keyPath hash trie.secured key).length + 1)
        ((keyPath hash trie.secured key).length + 1)
        honest (Nat.lt_succ_self _) (Nat.lt_succ_self _) hnode hbelow []
      simp only [List.append_nil] at hwalk
      have hvalue := witnessWalk_binding hash (hash encoded) nodes
        (trieNodes hash trie) ((keyPath hash trie.secured key).length + 1)
        hcross' hbelowMem hget' hwalk
      exact hvalue.trans hlookup

/-- A witness containing the key proof gives the trie's value, or a search returns a collision. -/
theorem witnessGet_complete (hash : ByteArray → Hash32) {trie : Trie} {r : Hash32}
    {nodes proof : List ByteArray} {key : ByteArray}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
    (hproof : getProof hash trie key = .ok proof)
    (hmem : ∀ node ∈ proof, node ≠ ⟨#[0x80]⟩ → node ∈ nodes) :
    witnessGet hash r trie.secured nodes key = .ok (valueAt hash trie key) ∨
      (∃ pair, findCrossCollision hash (trieNodes hash trie) ((readSet hash r nodes).map Prod.snd)
        = some pair ∧ IsCollision hash pair) ∨
      ∃ pair, findPathCollision hash trie = some pair ∧ IsCollision hash pair := by
  refine or_witnessGet_collisions hash fun hpathFind hcross => ?_
  have hpaths := keyPath_nodup hash hkeys hpathFind
  obtain ⟨rootNode, encoded, below, hnode, hencode, hrootHash, hproofEq,
    hbelow, honest, hlookup⟩ := honest_root hroot hproof hpaths
  by_cases hencodedEmpty : encoded = ⟨#[0x80]⟩
  · rw [hrootHash, hencodedEmpty, witnessGet_emptyRoot]
    simp [valueAt, data_nil_of_encoded_empty hash hnode hencode hencodedEmpty]
  · have hrootProofMem : encoded ∈ proof := by
      simp [hproofEq]
    have hnodeInNodes : encoded ∈ nodes :=
      hmem encoded hrootProofMem hencodedEmpty
    have hnodeMem : encoded ∈ trieNodes hash trie :=
      (mem_trieNodes_iff hash hroot hkeys encoded).mpr
        ⟨hencodedEmpty, key, proof, hproof, hrootProofMem⟩
    have hbelowMem : ∀ item ∈ below, item ∈ trieNodes hash trie := fun item hitem =>
      (mem_trieNodes_iff hash hroot hkeys item).mpr
        ⟨proofBelow_mem_ne_empty hash _ hbelow item hitem, key, proof, hproof,
          by simpa [hproofEq] using List.mem_cons_of_mem _ hitem⟩
    have hcross' : ∀ y ∈ trieNodes hash trie,
        ∀ x ∈ (readSet hash (hash encoded) nodes).map Prod.snd,
          hash x = hash y → x = y := by
      simpa [hrootHash] using hcross
    have hpair : ∀ item ∈ nodes, (hash item, item) ∈ readSet hash (hash encoded) nodes := by
      intro item hitem
      by_cases hrootEmpty : hash encoded = emptyTrieRoot hash <;> simp [readSet, hrootEmpty, hitem]
    have hnodePair := hpair encoded hnodeInNodes
    have hbelowPair : ∀ item ∈ below, (hash item, item) ∈ readSet hash (hash encoded) nodes :=
      fun item hitem => hpair item (hmem item (by simp [hproofEq, hitem])
        (proofBelow_mem_ne_empty hash _ hbelow item hitem))
    have hdecodeRoot : decode encoded = .ok (unencoded rootNode) :=
      (decode_eq_ok_iff _ _).mpr hencode
    have hrootLookup := lookupNode_readSet_of_mem hash (hash encoded) nodes
      (trieNodes hash trie) hnodeMem hnodePair hcross' hdecodeRoot
    have hwalk := walk_honest hash
      ((keyPath hash trie.secured key).length + 1)
      ((keyPath hash trie.secured key).length + 1)
      honest (Nat.lt_succ_self _) (Nat.lt_succ_self _) hnode hbelow []
    simp only [List.append_nil] at hwalk
    have hvalue := witnessWalk_complete hash (hash encoded) nodes
      (trieNodes hash trie) ((keyPath hash trie.secured key).length + 1)
      hcross' hbelowMem hbelowPair hwalk
    have hvalue' := hvalue.trans (congrArg (fun x => Except.ok x) hlookup)
    rw [hrootHash]
    simpa [witnessGet, lookupIndexed_witnessIndex, hrootLookup, Except.mapError,
      Bind.bind, Except.bind] using hvalue'

end EthLib.Execution.Trie
