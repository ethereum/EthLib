module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete

import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: the block access list is the least cover of the body

From Glamsterdam, the [EIP-7928][eip7928] block access list is the least cover of the block body.

Every account and storage key it names was read or written by a run of the body.

[eip7928]: https://eips.ethereum.org/EIPS/eip-7928
-/

namespace EthLib.Execution

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Blocks EthLib.Execution.Evm
open EthLib.Execution.Transactions
open EthLib.Execution.State (BlockState TransactionState State)

variable {fork : Fork}

/-- The call that ends with `tx` read or wrote the account at `a`, or wrote a key of its storage. -/
private def Touches (tx : TransactionState) (a : Address) : Prop :=
  a ∈ tx.accountReads ∨ a ∈ tx.storageReads ∨ a ∈ tx.accountWrites ∨
    ∃ slots key, tx.storageWrites[a]? = some slots ∧ key ∈ slots

/-- The call that ends with `tx` read or wrote the storage key `k` of the account at `a`. -/
private def TouchesKey (tx : TransactionState) (a : Address) (k : Bytes32) : Prop :=
  (∃ keys, tx.storageReads[a]? = some keys ∧ k ∈ keys) ∨
    ∃ slots, tx.storageWrites[a]? = some slots ∧ k ∈ slots

/-! ## Folds that add accounts only from their inputs -/

/-- A fold reaches a property of its end from its start or from one of its inputs. -/
private theorem foldl_back {β γ : Type} (f : β → γ → β) (P : β → Prop) (Q : γ → Prop)
    (step : ∀ b y, P (f b y) → P b ∨ Q y) :
    ∀ (ys : List γ) (b : β), P (ys.foldl f b) → P b ∨ ∃ y ∈ ys, Q y
  | [], _, h => .inl h
  | y :: ys, b, h => by
    rcases foldl_back f P Q step ys (f b y) h with h | ⟨z, hz, hq⟩
    · rcases step b y h with h | h
      · exact .inl h
      · exact .inr ⟨y, List.mem_cons_self, h⟩
    · exact .inr ⟨z, List.mem_cons_of_mem _ hz, hq⟩

/-- A successful monadic fold reaches a property of its end from its start or from a step. -/
private theorem foldlM_back {β γ ε : Type} {f : β → γ → Except ε β} (P : β → Prop)
    (Q : β → γ → Prop) (step : ∀ b y b', f b y = .ok b' → P b' → P b ∨ Q b y) :
    ∀ (ys : List γ) (b b' : β), ys.foldlM f b = .ok b' → P b' →
      P b ∨ ∃ i, ∃ hi : i < ys.length, ∃ mid, (ys.take i).foldlM f b = .ok mid ∧ Q mid ys[i]
  | [], b, b', h, hp => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .inl hp
  | y :: ys, b, b', h, hp => by
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨mid, h1, h2⟩ := h
    rcases foldlM_back P Q step ys mid b' h2 hp with h | ⟨i, hi, m, hm, hq⟩
    · rcases step b y mid h1 h with h | h
      · exact .inl h
      · exact .inr ⟨0, by simp, b, rfl, h⟩
    · refine .inr ⟨i + 1, by simpa using hi, m, ?_, hq⟩
      rw [List.take_succ_cons, List.foldlM_cons, h1]
      exact hm

/-! ## One call -/

/-- The key of each pair of a map is in the map. -/
private theorem mem_of_mem_toList {β : Type} {t : Std.ExtTreeMap Address β} {p : Address × β}
    (h : p ∈ t.toList) : p.1 ∈ t :=
  Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h]; rfl)

/-- The key of each pair of a map of storage keys is in the map. -/
private theorem mem_of_mem_toList' {β : Type} {t : Std.ExtTreeMap Bytes32 β} {p : Bytes32 × β}
    (h : p ∈ t.toList) : p.1 ∈ t :=
  Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h]; rfl)

namespace AccessListBuilder

private theorem mem_modifyRecord {b : AccessListBuilder} {a x : Address}
    {f : AccountRecord → AccountRecord} (h : x ∈ (b.modifyRecord a f).accounts) :
    x ∈ b.accounts ∨ x = a := by
  rcases Std.ExtTreeMap.mem_insert.mp h with h | h
  · exact .inr (Std.LawfulEqCmp.eq_of_compare h).symm
  · exact .inl h

private theorem mem_modifyExistingRecord {b : AccessListBuilder} {a x : Address}
    {f : AccountRecord → AccountRecord} (h : x ∈ (b.modifyExistingRecord a f).accounts) :
    x ∈ b.accounts :=
  Std.ExtTreeMap.mem_modify.mp h

private theorem mem_setField {α : Type} {b : AccessListBuilder} {a x : Address} {changed : Bool}
    {value : α} {field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α}
    {update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord}
    (h : x ∈ (b.setField a changed value field update).accounts) :
    x ∈ b.accounts ∨ x = a := by
  unfold AccessListBuilder.setField at h
  split at h
  · exact mem_modifyRecord h
  · exact .inl (mem_modifyExistingRecord h)

private theorem mem_recordAccountWrite {b b' : AccessListBuilder} {tx : TransactionState}
    {a x : Address}
    {w : Option State.Account} (h : b.recordAccountWrite tx a w = .ok b')
    (hx : x ∈ b'.accounts) : x ∈ b.accounts ∨ x = a := by
  unfold AccessListBuilder.recordAccountWrite at h
  dsimp only at h
  split at h
  · obtain ⟨code, -, h⟩ := bind_ok_iff.mp h
    cases h
    rcases mem_setField hx with hx | hx
    · rcases mem_setField hx with hx | hx
      · rcases mem_setField hx with hx | hx
        · exact mem_modifyRecord hx
        · exact .inr hx
      · exact .inr hx
    · exact .inr hx
  · obtain ⟨code, -, h⟩ := bind_ok_iff.mp h
    cases h
    rcases mem_setField hx with hx | hx
    · rcases mem_setField hx with hx | hx
      · rcases mem_setField hx with hx | hx
        · exact mem_modifyRecord hx
        · exact .inr hx
      · exact .inr hx
    · exact .inr hx

private theorem mem_recordStorageWrite {b : AccessListBuilder} {a x : Address} {key : Bytes32}
    {value : U256} (h : x ∈ (b.recordStorageWrite a key value).accounts) :
    x ∈ b.accounts ∨ x = a := by
  unfold AccessListBuilder.recordStorageWrite at h
  split at h
  · exact mem_modifyRecord h
  · exact mem_modifyRecord h

/-- After it records a call, the builder holds only the accounts before and those of the call. -/
private theorem mem_recordCall {b b' : AccessListBuilder} {tx : TransactionState} {x : Address}
    (h : b.recordCall tx = .ok b') (hx : x ∈ b'.accounts) : x ∈ b.accounts ∨ Touches tx x := by
  unfold AccessListBuilder.recordCall at h
  obtain ⟨b₃, h₃, h⟩ := bind_ok_iff.mp h
  cases h
  -- The storage keys written.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at hx
  have hb := foldl_back _ (fun c : AccessListBuilder => x ∈ c.accounts)
      (fun p : Address × Std.ExtTreeMap Bytes32 U256 => p.1 = x ∧ ∃ key, key ∈ p.2) ?_ _ b₃ hx
  rotate_left
  · intro c p hc
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at hc
    have hc' := foldl_back _ (fun c : AccessListBuilder => x ∈ c.accounts)
        (fun _ : Bytes32 × U256 => p.1 = x)
        (fun c q hc => (mem_recordStorageWrite hc).imp_right Eq.symm) _ c hc
    rcases hc' with hc | ⟨q, hq, hpx⟩
    · exact .inl hc
    · refine .inr ⟨hpx, q.1, ?_⟩
      exact mem_of_mem_toList' hq
  rcases hb with hx | ⟨p, hp, rfl, key, hkey⟩
  · -- The accounts written.
    rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h₃
    rcases foldlM_back (fun c : AccessListBuilder => x ∈ c.accounts)
        (fun _ (p : Address × Option State.Account) => p.1 = x)
        (fun c p c' hc hx => (mem_recordAccountWrite hc hx).imp_right Eq.symm) _ _ _ h₃ hx with
      hx | ⟨i, hi, -, -, hq⟩
    · -- The storage keys read.
      rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at hx
      rcases foldl_back _ (fun c : AccessListBuilder => x ∈ c.accounts)
          (fun p : Address × Std.ExtTreeSet Bytes32 => p.1 = x)
          (fun c p hc => (mem_modifyRecord hc).imp_right Eq.symm) _ _ hx with
        hx | ⟨p, hp, rfl⟩
      · -- The accounts read.
        rw [Std.ExtTreeSet.foldl_eq_foldl_toList] at hx
        rcases foldl_back _ (fun c : AccessListBuilder => x ∈ c.accounts)
            (fun a : Address => a = x)
            (fun c a hc => (mem_modifyRecord hc).imp_right Eq.symm) _ _ hx with
          hx | ⟨a, ha, rfl⟩
        · exact .inl hx
        · exact .inr (.inl (Std.ExtTreeSet.mem_toList.mp ha))
      · refine .inr (.inr (.inl ?_))
        exact mem_of_mem_toList hp
    · refine .inr (.inr (.inr (.inl ?_)))
      rw [← hq]
      exact mem_of_mem_toList (List.getElem_mem hi)
  · exact .inr (.inr (.inr (.inr
      ⟨p.2, key, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp, hkey⟩)))

/-- An account that the list built from a builder names has a record in the builder. -/
private theorem mem_of_namesAccount_build {b : AccessListBuilder} {x : Address}
    (h : b.build.NamesAccount x) : x ∈ b.accounts := by
  obtain ⟨entry, hentry, rfl⟩ := h
  obtain ⟨⟨a, r⟩, hp, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hentry)
  exact mem_of_mem_toList hp

/-- A builder that covers a call records every account that the call touched. -/
private theorem Covers.mem {b : AccessListBuilder} {tx : TransactionState} {x : Address}
    (h : b.Covers tx) (hx : Touches tx x) : x ∈ b.accounts := by
  rcases hx with hx | hx | hx | ⟨slots, key, hs, hk⟩
  · exact h.accountRead x hx
  · exact h.storageRead x hx
  · exact h.accountWritten x hx
  · obtain ⟨r, hr, -⟩ := h.keyWritten x slots key hs hk
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hr]; rfl)

end AccessListBuilder

private theorem BodyState.mem_joinCall {body body' : BodyState} {tx : TransactionState}
    {x : Address}
    (h : body.joinCall tx = .ok body') (hx : x ∈ body'.accessListBuilder.accounts) :
    x ∈ body.accessListBuilder.accounts ∨ Touches tx x := by
  obtain ⟨b, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  exact AccessListBuilder.mem_recordCall hb hx

/-! ## The storage keys of one call -/

namespace AccessListBuilder

/-- The empty record names no key. -/
private theorem not_namesKey_empty (k : Bytes32) : ¬({} : AccountRecord).NamesKey k := by
  rintro (h | h)
  · simp [Std.ExtTreeMap.getD_empty] at h
  · exact Std.ExtTreeSet.not_mem_empty h

/-- After a change of the record at `a'`, a named key was named before, or the change names it. -/
private theorem namesKey_modifyRecord {b : AccessListBuilder} {a a' : Address} {k : Bytes32}
    {f : AccountRecord → AccountRecord} {E : Prop}
    (hf : ∀ r, (f r).NamesKey k → r.NamesKey k ∨ E)
    (h : (b.modifyRecord a' f).NamesKey a k) : b.NamesKey a k ∨ (a' = a ∧ E) := by
  obtain ⟨r, hr, hk⟩ := h
  simp only [AccessListBuilder.modifyRecord] at hr
  rw [Std.ExtTreeMap.getElem?_insert] at hr
  split at hr
  · rename_i heq
    have ha := Std.LawfulEqCmp.eq_of_compare heq
    obtain rfl := Option.some.inj hr
    rcases hf _ hk with hk | hE
    · rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at hk
      cases hb : b.accounts[a']? with
      | none =>
        simp only [hb, Option.getD_none] at hk
        exact absurd hk (not_namesKey_empty k)
      | some r0 =>
        simp only [hb, Option.getD_some] at hk
        subst ha
        exact .inl ⟨r0, hb, hk⟩
    · exact .inr ⟨ha, hE⟩
  · exact .inl ⟨r, hr, hk⟩

/-- The same for a change of a record that the builder already holds. -/
private theorem namesKey_modifyExistingRecord {b : AccessListBuilder} {a a' : Address} {k : Bytes32}
    {f : AccountRecord → AccountRecord} {E : Prop}
    (hf : ∀ r, (f r).NamesKey k → r.NamesKey k ∨ E)
    (h : (b.modifyExistingRecord a' f).NamesKey a k) : b.NamesKey a k ∨ (a' = a ∧ E) := by
  obtain ⟨r, hr, hk⟩ := h
  simp only [AccessListBuilder.modifyExistingRecord] at hr
  rw [Std.ExtTreeMap.getElem?_modify] at hr
  split at hr
  · rename_i heq
    have ha := Std.LawfulEqCmp.eq_of_compare heq
    cases hb : b.accounts[a']? with
    | none =>
      simp [hb] at hr
    | some r0 =>
      simp only [hb, Option.map_some, Option.some.injEq] at hr
      subst hr
      rcases hf _ hk with hk | hE
      · subst ha
        exact .inl ⟨r0, hb, hk⟩
      · exact .inr ⟨ha, hE⟩
  · exact .inl ⟨r, hr, hk⟩

/-- A field update that keeps the storage of the record names no new key. -/
private theorem namesKey_setField {α : Type} {b : AccessListBuilder} {a a' : Address} {k : Bytes32}
    {changed : Bool} {value : α} {field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α}
    {update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord}
    (hu : ∀ r c, (update r c).NamesKey k → r.NamesKey k)
    (h : (b.setField a' changed value field update).NamesKey a k) : b.NamesKey a k := by
  unfold AccessListBuilder.setField at h
  split at h
  · rcases namesKey_modifyRecord (E := False) (fun r hr => .inl (hu _ _ hr)) h with h | ⟨-, h⟩
    · exact h
    · exact h.elim
  · rcases namesKey_modifyExistingRecord (E := False) (fun r hr => .inl (hu _ _ hr)) h with
      h | ⟨-, h⟩
    · exact h
    · exact h.elim

/-- Recording a written account names no new storage key. -/
private theorem namesKey_recordAccountWrite {b b' : AccessListBuilder} {tx : TransactionState}
    {a a' : Address} {k : Bytes32} {w : Option State.Account}
    (h : b.recordAccountWrite tx a' w = .ok b') (hk : b'.NamesKey a k) : b.NamesKey a k := by
  unfold AccessListBuilder.recordAccountWrite at h
  dsimp only at h
  split at h <;>
  · obtain ⟨code, -, h⟩ := bind_ok_iff.mp h
    cases h
    have h1 := namesKey_setField ?_ hk
    have h2 := namesKey_setField ?_ h1
    have h3 := namesKey_setField ?_ h2
    rotate_left
    · intro r c h
      exact h
    · intro r c h
      exact h
    · intro r c h
      exact h
    have hk := h3
    rcases namesKey_modifyRecord (E := False) (fun r hr => .inl hr) hk with h | ⟨-, h⟩
    · exact h
    · exact h.elim

/-- Recording a storage write names no new key but the key written. -/
private theorem namesKey_recordStorageWrite {b : AccessListBuilder} {a a' : Address}
    {key k : Bytes32}
    {value : U256} (h : (b.recordStorageWrite a' key value).NamesKey a k) :
    b.NamesKey a k ∨ (a' = a ∧ key = k) := by
  unfold AccessListBuilder.recordStorageWrite at h
  split at h
  · refine namesKey_modifyRecord (fun r hr => ?_) h
    by_cases hkk : key = k
    · exact .inr hkk
    · left
      rcases hr with hr | hr
      · left
        rw [Std.ExtTreeMap.getD_insert] at hr
        split at hr
        · rename_i he
          exact absurd (Std.LawfulEqCmp.eq_of_compare he) hkk
        · exact hr
      · exact .inr hr
  · refine namesKey_modifyRecord (fun r hr => ?_) h
    by_cases hkk : key = k
    · exact .inr hkk
    · left
      rcases hr with hr | hr
      · left
        rwa [EthLib.Execution.Blocks.AccessListBuilder.dropSlotChange_getD_of_ne _ _ hkk] at hr
      · right
        exact (Std.ExtTreeSet.mem_insert.mp hr).resolve_left
          (fun he => hkk (Std.LawfulEqCmp.eq_of_compare he))

/-- After it records a call, the builder names only the keys before and those of the call. -/
private theorem namesKey_recordCall {b b' : AccessListBuilder} {tx : TransactionState} {a : Address}
    {k : Bytes32} (h : b.recordCall tx = .ok b') (hk : b'.NamesKey a k) :
    b.NamesKey a k ∨ TouchesKey tx a k := by
  unfold AccessListBuilder.recordCall at h
  obtain ⟨b₃, h₃, h⟩ := bind_ok_iff.mp h
  cases h
  -- The storage keys written.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at hk
  have hb := foldl_back _ (fun c : AccessListBuilder => c.NamesKey a k)
      (fun p : Address × Std.ExtTreeMap Bytes32 U256 => p.1 = a ∧ k ∈ p.2) ?_ _ b₃ hk
  rotate_left
  · intro c p hc
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at hc
    have hc' := foldl_back _ (fun c : AccessListBuilder => c.NamesKey a k)
        (fun q : Bytes32 × U256 => p.1 = a ∧ q.1 = k)
        (fun c q hc => namesKey_recordStorageWrite hc) _ c hc
    rcases hc' with hc | ⟨q, hq, hpa, rfl⟩
    · exact .inl hc
    · exact .inr ⟨hpa, mem_of_mem_toList' hq⟩
  rcases hb with hk | ⟨p, hp, rfl, hkp⟩
  · -- The accounts written.
    rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h₃
    rcases foldlM_back (fun c : AccessListBuilder => c.NamesKey a k) (fun _ _ => False)
        (fun c p c' hc hk => .inl (namesKey_recordAccountWrite hc hk)) _ _ _ h₃ hk with
      hk | ⟨-, -, -, -, hf⟩
    · -- The storage keys read.
      rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at hk
      have hb := foldl_back _ (fun c : AccessListBuilder => c.NamesKey a k)
          (fun p : Address × Std.ExtTreeSet Bytes32 => p.1 = a ∧ k ∈ p.2) ?_ _ _ hk
      rotate_left
      · intro c p hc
        refine namesKey_modifyRecord (fun r hr => ?_) hc
        rcases hr with hr | hr
        · exact .inl (.inl hr)
        · rcases Std.ExtTreeSet.mem_insertMany_list.mp hr with hr | hr
          · exact .inl (.inr hr)
          · exact .inr (Std.ExtTreeSet.mem_toList.mp (List.elem_iff.mp hr))
      rcases hb with hk | ⟨p, hp, rfl, hkp⟩
      · -- The accounts read.
        rw [Std.ExtTreeSet.foldl_eq_foldl_toList] at hk
        rcases foldl_back _ (fun c : AccessListBuilder => c.NamesKey a k) (fun _ : Address => False)
            (fun c a' hc => (namesKey_modifyRecord (E := False) (fun r hr => .inl hr) hc).imp_right
              fun h => h.2) _ _ hk with hk | ⟨-, -, hf⟩
        · exact .inl hk
        · exact hf.elim
      · exact .inr (.inl ⟨p.2, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp, hkp⟩)
    · exact hf.elim
  · exact .inr (.inr ⟨p.2, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp, hkp⟩)

/-- A storage key that the list built from a builder names is named by the builder. -/
private theorem namesKey_of_build {b : AccessListBuilder} {a : Address} {k : Bytes32}
    (h : b.build.NamesKey a k) : b.NamesKey a k := by
  obtain ⟨entry, hentry, rfl, hk⟩ := h
  obtain ⟨⟨a', r⟩, hp, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hentry)
  refine ⟨r, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp, ?_⟩
  simp only [AccountRecord.toChanges] at hk
  rcases hk with hk | hk
  · left
    obtain ⟨sc, hsc, hslot⟩ := List.mem_map.mp hk
    obtain ⟨⟨key, values⟩, hkv, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hsc)
    obtain ⟨hkv, hne⟩ := List.mem_filter.mp hkv
    obtain rfl : key = k := U256.fromBeBytes_injective (by simpa using hslot)
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hkv]
    simpa using hne
  · right
    obtain ⟨key, hkey, heq⟩ := List.mem_map.mp (List.mem_mergeSort.mp hk)
    obtain ⟨hkey, -⟩ := List.mem_filter.mp hkey
    obtain rfl : key = k := U256.fromBeBytes_injective heq
    exact Std.ExtTreeSet.mem_toList.mp hkey

end AccessListBuilder

/-! ## The transactions -/

/-- A transaction that enters the body joins the state that ends its run, which is unique. -/
private theorem applyBodyTransaction_run {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    ∃ s, (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall s =
      .ok after.body ∧ RunCovered env before tx (· = s) := by
  rcases applyBodyTransaction_cases h with ⟨hf, hRun⟩ | ⟨frame, rfl, hHeg, hRun⟩
  · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hRun
    refine ⟨txRun.out.state, txRun.bodyOk,
      fun _ => ⟨txRun.included, txRun.out, txRun.includedOk, txRun.outOk, rfl⟩,
      fun frame hframe => ?_⟩
    subst hframe
    cases hf
  · obtain ⟨included, out, hIncluded, hOut, hJoin, -⟩ := applyFrameTransaction_eq_ok hRun
    refine ⟨out.state, hJoin, fun hreg => ?_, fun frame' hframe => ?_⟩
    · exfalso
      rcases hreg with hlt | hfr
      · exact absurd hHeg (Nat.not_le_of_lt hlt)
      · cases hfr
    · cases hframe
      exact ⟨included, out, hIncluded, hOut, rfl⟩

/-- Two properties of the end state of the same run hold together for that state. -/
private theorem RunCovered.both {env : BlockEnvironment fork} {before : BodyOutput fork}
    {tx : Transaction} {C C' : TransactionState → Prop} (h : RunCovered env before tx C)
    (h' : RunCovered env before tx C') : ∃ s, C s ∧ C' s := by
  by_cases hreg : fork < .hegota ∨ tx.isFrame = false
  · obtain ⟨i1, o1, hi1, ho1, hc1⟩ := h.1 hreg
    obtain ⟨i2, o2, hi2, ho2, hc2⟩ := h'.1 hreg
    rw [hi1] at hi2
    cases hi2
    rw [ho1] at ho2
    cases ho2
    exact ⟨_, hc1, hc2⟩
  · have hfr : tx.isFrame = true := by
      cases hb : tx.isFrame
      · exact absurd (.inr hb) hreg
      · rfl
    obtain ⟨frame, rfl⟩ : ∃ frame, tx = .frame frame := by
      cases tx <;> first | exact ⟨_, rfl⟩ | cases hfr
    obtain ⟨i1, o1, hi1, ho1, hc1⟩ := h.2 frame rfl
    obtain ⟨i2, o2, hi2, ho2, hc2⟩ := h'.2 frame rfl
    rw [hi1] at hi2
    cases hi2
    rw [ho1] at ho2
    cases ho2
    exact ⟨_, hc1, hc2⟩

/-! ## The body, for a property of the builder that only a call brings -/

/-- A property `P` of builders that a call brings only when it meets `T`.

Beginning a position keeps it, and a new builder does not have it. -/
private structure Grows (P : AccessListBuilder → Prop) (T : TransactionState → Prop) : Prop where
  join : ∀ {b b' : AccessListBuilder} {tx : TransactionState}, b.recordCall tx = .ok b' →
    P b' → P b ∨ T tx
  begin : ∀ (b : AccessListBuilder) i s, P (b.beginBlockAccessIndex i s) → P b
  init : ∀ s, ¬P (AccessListBuilder.init s)

section Generic

variable {P : AccessListBuilder → Prop} {T : TransactionState → Prop}

private theorem Grows.joinCall (g : Grows P T) {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (hp : P body'.accessListBuilder) :
    P body.accessListBuilder ∨ T tx := by
  obtain ⟨b, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  exact g.join hb hp

/-- A builder property after transactions held before or came from one of them. -/
private theorem Grows.applyTransactions
    -- Growth rule for the tracked builder property.
    (g : Grows P T) {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    -- The transactions succeed on the body.
    (h : applyTransactions env body transactions = .ok output)
    -- The property holds on the resulting builder.
    (hp : P output.body.accessListBuilder) :
    -- Either it held before, or some transaction brought it.
    P body.accessListBuilder ∨ ∃ i before tx, transactions[i]? = some tx ∧
      applyTransactions env body (transactions.take i) = .ok before ∧
      RunCovered env before tx T := by
  rw [applyTransactions_unfold] at h
  rcases foldlM_back (fun o : BodyOutput fork => P o.body.accessListBuilder)
      (fun mid (p : Transaction × Nat) => RunCovered env mid p.1 T)
      (fun mid p next hstep hp => by
        obtain ⟨s, hJoin, hRun⟩ := applyBodyTransaction_run hstep
        rcases g.joinCall hJoin hp with hp | hp
        · exact .inl (g.begin _ _ _ hp)
        · exact .inr (hRun.mono fun s' hs' => hs' ▸ hp))
      _ _ _ h hp with hp | ⟨i, hi, mid, hmid, hq⟩
  · exact .inl hp
  · have hi' : i < transactions.length := by simpa using hi
    refine .inr ⟨i, mid, transactions[i], List.getElem?_eq_getElem hi', ?_, ?_⟩
    · rw [applyTransactions_unfold, zipIdx_take]
      exact hmid
    · simpa [List.getElem_zipIdx] using hq

/-- A property that the builder has after the system calls at the start, one of them brought. -/
private theorem Grows.startSystemCalls
    -- Growth rule for the tracked builder property.
    (g : Grows P T) {env : BlockEnvironment fork}
    {parentHash : Hash32} {state : BlockState} {body : BodyState}
    -- The start system calls succeed.
    (h : startSystemCalls env parentHash (.init state) = .ok body)
    -- The property holds on the resulting builder.
    (hp : P body.accessListBuilder) :
    -- Either the beacon-roots call or the history-storage call brought it.
    (∃ hDencun : .dencun ≤ fork, ∃ out, systemCall env state BEACON_ROOTS_ADDRESS
        ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧ T out.postState) ∨
      (∃ hDencun : .dencun ≤ fork, .pectra ≤ fork ∧ ∃ out mid out',
        systemCall env state BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        (BodyState.init state).joinCall out.postState = .ok mid ∧
        systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out' ∧
        T out'.postState) := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  have hmid : P mid.accessListBuilder →
      ∃ hDencun : .dencun ≤ fork, ∃ out, systemCall env state BEACON_ROOTS_ADDRESS
        ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        (BodyState.init state).joinCall out.postState = .ok mid ∧ T out.postState := by
    intro hp
    by_cases hD : .dencun ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hFirst hD
      rcases g.joinCall hJoin hp with hp | hp
      · exact absurd hp (g.init state)
      · exact ⟨hD, out, hOut, hJoin, hp⟩
    · rw [hNoFirst hD] at hp
      exact absurd hp (g.init state)
  by_cases hP : .pectra ≤ fork
  · obtain ⟨out', hOut', hJoin'⟩ := hSecond hP
    rcases g.joinCall hJoin' hp with hp | hp
    · obtain ⟨hD, out, hOut, -, hp⟩ := hmid hp
      exact .inl ⟨hD, out, hOut, hp⟩
    · have hD : Fork.dencun ≤ fork := Nat.le_trans (by decide) hP
      obtain ⟨out, hOut, hJoin⟩ := hFirst hD
      exact .inr ⟨hD, hP, out, mid, out', hOut, hJoin, hOut', hp⟩
  · rw [hNoSecond hP] at hp
    obtain ⟨hD, out, hOut, -, hp⟩ := hmid hp
    exact .inl ⟨hD, out, hOut, hp⟩

/-- A builder property after request calls held before or came from a request contract call. -/
private theorem Grows.blockRequests
    -- Growth rule for the tracked builder property.
    (g : Grows P T) {depositContract : Address}
    {env : BlockEnvironment fork} {body body' : BodyState} {logs : List Log}
    {requests : List ByteArray}
    -- The block request calls succeed.
    (h : EthLib.Execution.Blocks.blockRequests depositContract env body logs =
      .ok { body := body', requestLists := requests })
    -- The property holds on the resulting builder.
    (hp : P body'.accessListBuilder) :
    -- Either it held before, or one of the request contract calls brought it.
    P body.accessListBuilder ∨ (.pectra ≤ fork ∧ ∃ j contract mid out,
      (requestContracts fork)[j]? = some contract ∧
      ((requestContracts fork).take j).foldlM (readRequest env)
        { body, requestLists := [] } = .ok mid ∧
      checkedSystemCall env mid.body.blockState contract.address .empty = .ok out ∧
      T out.postState) := by
  obtain ⟨hNo, hYes⟩ := blockRequests_eq_ok h
  by_cases hpe : .pectra ≤ fork
  · obtain ⟨_, ⟨readBody, readLists⟩, -, hRead, hResult⟩ := hYes hpe
    obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj hResult
    rcases foldlM_back (fun r : RequestsOutput => P r.body.accessListBuilder)
        (fun mid (c : RequestContract) => ∃ out,
          checkedSystemCall env mid.body.blockState c.address .empty = .ok out ∧
          T out.postState)
        (fun mid c next hstep hp => by
          obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
          exact (g.joinCall hJoin hp).imp_right fun h => ⟨out, hOut, h⟩)
        _ _ _ hRead hp with hp | ⟨j, hj, mid, hmid, out, hout, htouch⟩
    · exact .inl hp
    · exact .inr ⟨hpe, j, _, mid, out, List.getElem?_eq_getElem hj, hmid, hout, htouch⟩
  · obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj (hNo hpe)
    exact .inl hp

/-- A builder property after a body came from a system call, transaction, withdrawal, or request. -/
private theorem Grows.applyBody
    -- Growth rule for the tracked builder property.
    (g : Grows P T) {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- Executing the block body succeeds.
    (h : EthLib.Execution.Blocks.applyBody config env block start = .ok output)
    -- The property holds on the resulting builder.
    (hp : P output.body.accessListBuilder) :
    -- The body stages succeed and one of their runs brings the property.
    ∃ state body txOutput withdrawn,
      daoTransfer config fork block.header.number start = .ok state ∧
      EthLib.Execution.Blocks.startSystemCalls env block.header.parentHash (.init state) =
        .ok body ∧
      EthLib.Execution.Blocks.applyTransactions env body block.transactions = .ok txOutput ∧
      (∀ hShapella : .shapella ≤ fork, ∃ tx,
        withdrawalState fork txOutput.body.blockState (block.withdrawals hShapella) = .ok tx ∧
        (txOutput.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn) ∧
      ((∃ hDencun : .dencun ≤ fork, ∃ out, systemCall env state BEACON_ROOTS_ADDRESS
            ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧ T out.postState) ∨
          (∃ hDencun : .dencun ≤ fork, .pectra ≤ fork ∧ ∃ out mid out',
            systemCall env state BEACON_ROOTS_ADDRESS
              ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
            (BodyState.init state).joinCall out.postState = .ok mid ∧
            systemCall env mid.blockState HISTORY_STORAGE_ADDRESS
              ⟨block.header.parentHash.toArray⟩ = .ok out' ∧
            T out'.postState) ∨
        (∃ i before tx, block.transactions[i]? = some tx ∧
          EthLib.Execution.Blocks.applyTransactions env body (block.transactions.take i) =
            .ok before ∧
          RunCovered env before tx T) ∨
        (∃ hShapella : .shapella ≤ fork, ∃ tx,
          withdrawalState fork txOutput.body.blockState (block.withdrawals hShapella) = .ok tx ∧
          T tx) ∨
        (.pectra ≤ fork ∧ ∃ j contract mid out,
          (requestContracts fork)[j]? = some contract ∧
          ((requestContracts fork).take j).foldlM (readRequest env)
            { body := withdrawn, requestLists := [] } = .ok mid ∧
          checkedSystemCall env mid.body.blockState contract.address .empty = .ok out ∧
          T out.postState)) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  refine ⟨run.transferred, run.started, run.txs, run.withdrawn, run.transferredOk, run.startedOk,
    run.txsOk, run.withdrawnOk, ?_⟩
  rcases g.blockRequests run.requestedOk hp with hp | hreq
  · have hp : P run.txs.body.accessListBuilder ∨ ∃ hShapella : .shapella ≤ fork,
        ∃ tx, withdrawalState fork run.txs.body.blockState (block.withdrawals hShapella) =
          .ok tx ∧ T tx := by
      by_cases hS : .shapella ≤ fork
      · obtain ⟨tx, htx, hJoin⟩ := run.withdrawnOk hS
        rcases g.joinCall hJoin hp with hp | hp
        · exact .inl (g.begin _ _ _ hp)
        · exact .inr ⟨hS, tx, htx, hp⟩
      · rw [run.withdrawnBefore hS] at hp
        exact .inl (g.begin _ _ _ hp)
    rcases hp with hp | hw
    · rcases g.applyTransactions run.txsOk hp with hp | htx
      · rcases g.startSystemCalls run.startedOk hp with hb | hh
        · exact .inl hb
        · exact .inr (.inl hh)
      · exact .inr (.inr (.inl htx))
    · exact .inr (.inr (.inr (.inl hw)))
  · exact .inr (.inr (.inr (.inr hreq)))

end Generic

/-- Accounts join the builder only through a call that touched them. -/
private theorem grows_accounts (x : Address) :
    Grows (fun b => x ∈ b.accounts) (Touches · x) :=
  ⟨AccessListBuilder.mem_recordCall, fun _ _ _ h => h, fun _ h => Std.ExtTreeMap.not_mem_empty h⟩

/-- Storage keys join the builder only through a call that read or wrote them. -/
private theorem grows_keys (a : Address) (k : Bytes32) :
    Grows (fun b => b.NamesKey a k) (TouchesKey · a k) :=
  ⟨AccessListBuilder.namesKey_recordCall, fun _ _ _ h => h, fun _ ⟨r, hr, _⟩ => by
    simp [AccessListBuilder.init] at hr⟩

/-! ## The transition -/

/-- A covered call meets the account condition at every account it touched. -/
private theorem CoveredBy.touches {account : Address → Prop} {key : Address → Bytes32 → Prop}
    (hka : ∀ a k, key a k → account a) {s : TransactionState} {x : Address}
    (hc : CoveredBy account key s) (ht : Touches s x) : account x := by
  rcases ht with ht | ht | ht | ⟨slots, k, hs, hk⟩
  · exact hc.accountRead x ht
  · exact hc.storageRead x ht
  · exact hc.accountWritten x ht
  · exact hka x k (hc.keyWritten x slots k hs hk)

/-- A call that meets a pair of conditions meets the key condition at each key it touched. -/
private theorem CoveredBy.touchesKey {account : Address → Prop} {key : Address → Bytes32 → Prop}
    {s : TransactionState} {a : Address} {k : Bytes32}
    (hc : CoveredBy account key s) (ht : TouchesKey s a k) : key a k := by
  rcases ht with ⟨keys, hs, hk⟩ | ⟨slots, hs, hk⟩
  · exact hc.keyRead a keys k hs hk
  · exact hc.keyWritten a slots k hs hk

public section

/-- From Glamsterdam, a condition holds on the block access list iff it holds on every body run. -/
theorem stateTransition_accessList_least {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block executes at Glamsterdam or a later fork.
    (hFork : .glamsterdam ≤ fork)
    -- The state transition succeeds on the block.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The body stages and committed block access list exist with the least-cover equivalence.
    ∃ hashes env output out mid out' body txOutput paid withdrawn,
      -- Recent block hashes resolve from the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The block environment matches the chain config and header.
      env = blockEnvironment chain.config hashes block.header none chain.verifiers ∧
      -- Applying the block body produces `output`.
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The built block access list hashes to the header commitment.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The beacon-roots system call succeeds.
      systemCall env ⟨chain.state, ∅, ∅, ∅, ∅⟩ BEACON_ROOTS_ADDRESS
        ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ = .ok out ∧
      -- Joining the beacon-roots call yields `mid`.
      (BodyState.init ⟨chain.state, ∅, ∅, ∅, ∅⟩).joinCall out.postState = .ok mid ∧
      -- The history-storage system call succeeds.
      systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩ =
        .ok out' ∧
      -- The start system calls yield `body`.
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      -- Executing the transactions yields `txOutput`.
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- Processing withdrawals yields `paid`.
      withdrawalState fork txOutput.body.blockState
        (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok paid ∧
      -- Joining the withdrawals yields `withdrawn`.
      (txOutput.body.beginBlockAccessIndex
        (UInt32.ofNat (block.transactions.length + 1))).joinCall paid = .ok withdrawn ∧
      -- Any closed account/key condition holds on the list iff it holds on every body run.
      ∀ (account : Address → Prop) (key : Address → Bytes32 → Prop),
        (∀ a k, key a k → account a) →
        (((∀ a, output.body.accessListBuilder.build.NamesAccount a → account a) ∧
          ∀ a k, output.body.accessListBuilder.build.NamesKey a k → key a k) ↔
        CoveredBy account key out.postState ∧
        CoveredBy account key out'.postState ∧
        (∀ i before tx, block.transactions[i]? = some tx →
          applyTransactions env body (block.transactions.take i) = .ok before →
          RunCovered env before tx (CoveredBy account key)) ∧
        CoveredBy account key paid ∧
        ∀ j contract soFar call, (requestContracts fork)[j]? = some contract →
          ((requestContracts fork).take j).foldlM (readRequest env)
            { body := withdrawn, requestLists := [] } = .ok soFar →
          checkedSystemCall env soFar.body.blockState contract.address .empty = .ok call →
          CoveredBy account key call.postState) := by
  obtain ⟨hashes, env, output, body, txOutput, withdrawn, hHashes, hEnv, hOutput, hHash,
    ⟨out, mid, out', hOut, hMid, hOut', hCovOut, hCovOut'⟩, hBody, hTx, hRuns,
    ⟨paid, hPaid, hJoin, hCovPaid⟩, hReqs⟩ := stateTransition_accessList_covers hFork h
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) hFork
  refine ⟨hashes, env, output, out, mid, out', body, txOutput, paid, withdrawn, hHashes, hEnv,
    hOutput, hHash, hOut, hMid, hOut', hBody, hTx, hPaid, hJoin, fun account key hka => ?_⟩
  subst hEnv
  constructor
  · -- The list covers each run, so each run meets every condition that the list meets.
    rintro ⟨hA, hK⟩
    have m : ∀ s, BlockAccessList.Covers output.body.accessListBuilder.build s →
        CoveredBy account key s := fun s hs => hs.mono hA hK
    refine ⟨m _ hCovOut, m _ hCovOut', fun i before tx hget hfold => ?_, m _ hCovPaid,
      fun j contract soFar call hget hfold hcall => ?_⟩
    · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨before', hb', hrc⟩ := hRuns i hi
      obtain rfl : before' = before := Except.ok.inj (hb'.symm.trans hfold)
      exact hrc.mono m
    · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨soFar', call', hs', hc', hcov⟩ := hReqs j hj
      obtain rfl : soFar' = soFar := Except.ok.inj (hs'.symm.trans hfold)
      obtain rfl : call' = call := Except.ok.inj (hc'.symm.trans hcall)
      exact m _ hcov
  · -- Only the runs of the body bring an account or a key into the list.
    rintro ⟨h1, h2, h3, h4, h5⟩
    have sound : ∀ (P : AccessListBuilder → Prop) (T : TransactionState → Prop) (Q : Prop),
        Grows P T → P output.body.accessListBuilder →
        (∀ s, T s → CoveredBy account key s → Q) → Q := by
      intro P T Q g hp hq
      obtain ⟨state', body', txOutput', withdrawn', hState', hBody', hTx', hW', hdisj⟩ :=
        g.applyBody hOutput hp
      rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) hFork)] at hState'
      cases hState'
      obtain rfl : body = body' := Except.ok.inj (hBody.symm.trans hBody')
      obtain rfl : txOutput = txOutput' := Except.ok.inj (hTx.symm.trans hTx')
      obtain ⟨paid', hPaid', hJoin'⟩ := hW' hShapella
      obtain rfl : paid = paid' := Except.ok.inj (hPaid.symm.trans hPaid')
      obtain rfl : withdrawn = withdrawn' := Except.ok.inj (hJoin.symm.trans hJoin')
      rcases hdisj with ⟨_, o, ho, ht⟩ | ⟨_, _, o, m, o', ho, hm, ho', ht⟩ |
        ⟨i, before, tx, hget, hfold, hrc⟩ | ⟨_, w, hw, ht⟩ |
        ⟨_, j, contract, soFar, call, hget, hfold, hcall, ht⟩
      · obtain rfl : o = out := Except.ok.inj (ho.symm.trans hOut)
        exact hq _ ht h1
      · obtain rfl : o = out := Except.ok.inj (ho.symm.trans hOut)
        obtain rfl : m = mid := Except.ok.inj (hm.symm.trans hMid)
        obtain rfl : o' = out' := Except.ok.inj (ho'.symm.trans hOut')
        exact hq _ ht h2
      · obtain ⟨s, hts, hcs⟩ := RunCovered.both hrc (h3 i before tx hget hfold)
        exact hq s hts hcs
      · obtain rfl : w = paid := Except.ok.inj (hw.symm.trans hPaid)
        exact hq _ ht h4
      · exact hq _ ht (h5 j contract soFar call hget hfold hcall)
    refine ⟨fun a ha => ?_, fun a k hk => ?_⟩
    · exact sound _ _ _ (grows_accounts a) (AccessListBuilder.mem_of_namesAccount_build ha)
        fun s ht hc => CoveredBy.touches hka hc ht
    · exact sound _ _ _ (grows_keys a k) (AccessListBuilder.namesKey_of_build hk)
        fun s ht hc => CoveredBy.touchesKey hc ht


end

end EthLib.Execution
