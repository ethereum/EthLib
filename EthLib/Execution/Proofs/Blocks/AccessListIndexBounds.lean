module

public import EthLib.Execution.Proofs.Blocks.ApplyAccessList
import EthLib.Base.Proofs.ListChain
import EthLib.Execution.Proofs.Blocks.AccessListComplete

/-!
# Proofs: block access indices are at most the transaction count plus one

The list that a block body builds has every index at most the number of transactions plus one.

From Glamsterdam, so has a list with the hash in an accepted header, or it collides with that one.

Source: [EIP-7928, State Transition Function][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#state-transition-function
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (Transaction)

namespace BlockAccessList

/-- Every block access index recorded in a block access list is at most `bound`. -/
def IndicesLe (bound : Nat) (bal : BlockAccessList) : Prop :=
  ∀ a ∈ bal,
    (∀ s ∈ a.storageChanges, ∀ c ∈ s.changes, c.blockAccessIndex.toNat ≤ bound) ∧
    (∀ c ∈ a.balanceChanges, c.blockAccessIndex.toNat ≤ bound) ∧
    (∀ c ∈ a.nonceChanges, c.blockAccessIndex.toNat ≤ bound) ∧
    (∀ c ∈ a.codeChanges, c.blockAccessIndex.toNat ≤ bound)

/-- Every change list of every account in a block access list has length at most `bound`. -/
def ChangesLengthLe (bound : Nat) (bal : BlockAccessList) : Prop :=
  ∀ a ∈ bal,
    (∀ s ∈ a.storageChanges, s.changes.length ≤ bound) ∧
    a.balanceChanges.length ≤ bound ∧
    a.nonceChanges.length ≤ bound ∧
    a.codeChanges.length ≤ bound

/-- A list whose indices strictly ascend and are at most `bound` has at most `bound + 1` items. -/
private theorem length_le_of_isChain_lt_le {α : Type} {l : List α} {index : α → Nat}
    {bound : Nat}
    (hc : isChain (· < ·) (l.map index) = true) (hle : ∀ x ∈ l, index x ≤ bound) :
    l.length ≤ bound + 1 := by
  have hnodup : (l.map index).Nodup :=
    nodup_of_isChain_decide hc (fun _ _ _ => Nat.lt_trans) (fun _ => Nat.lt_irrefl _)
  have hsub : l.map index ⊆ List.range (bound + 1) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le (hle y hy))
  simpa using hnodup.length_le_of_subset hsub

/-- Checked accounts with indices at most `bound` have at most `bound + 1` changes per list. -/
theorem changesLengthLe_of_indicesLe {bal : BlockAccessList} {bound : Nat}
    -- Every account in the list passes the order check of an account.
    (hcheck : ∀ a ∈ bal, checkAccount a = .ok ())
    -- Every block access index in the list is at most `bound`.
    (hidx : bal.IndicesLe bound) :
    -- Every change list in the list has at most `bound + 1` entries.
    bal.ChangesLengthLe (bound + 1) := by
  intro a ha
  obtain ⟨hsto, hbal, hnon, hcod⟩ := hidx a ha
  have hcheck := hcheck a ha
  simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff] at hcheck
  obtain ⟨_, hsc, _, _, hbc, hnc, hcc⟩ := hcheck
  exact ⟨fun s hs => length_le_of_isChain_lt_le (hsc s hs).2 (hsto s hs),
    length_le_of_isChain_lt_le hbc hbal, length_le_of_isChain_lt_le hnc hnon,
    length_le_of_isChain_lt_le hcc hcod⟩

end BlockAccessList

/-! ## Builder invariants -/

/-- The current position and every recorded index in a builder are at most `bound`. -/
private structure BuilderIndicesLe (bound : Nat) (b : AccessListBuilder) : Prop where
  pos : b.blockAccessIndex.toNat ≤ bound
  storage : ∀ address key (j : BlockAccessIndex) v,
    (b.slotChanges address key)[j]? = some v → j.toNat ≤ bound
  balance : ∀ address (j : BlockAccessIndex) v,
    (b.balances address)[j]? = some v → j.toNat ≤ bound
  nonce : ∀ address (j : BlockAccessIndex) v,
    (b.nonces address)[j]? = some v → j.toNat ≤ bound
  code : ∀ address (j : BlockAccessIndex) v,
    (b.codes address)[j]? = some v → j.toNat ≤ bound

/-- An empty builder satisfies any index bound. -/
private theorem BuilderIndicesLe.init (bound : Nat) (state : BlockState) :
    BuilderIndicesLe bound (.init state) := by
  refine { pos := Nat.zero_le _, storage := ?_, balance := ?_, nonce := ?_, code := ?_ } <;>
  intro address <;>
  simp [AccessListBuilder.init, AccessListBuilder.slotChanges, AccessListBuilder.balances,
    AccessListBuilder.nonces, AccessListBuilder.codes]

/-- Starting a new position at most `bound` keeps the builder index bound. -/
private theorem BuilderIndicesLe.begin {bound : Nat} {body : BodyState} {i : BlockAccessIndex}
    (h : BuilderIndicesLe bound body.accessListBuilder) (hi : i.toNat ≤ bound) :
    BuilderIndicesLe bound (body.beginBlockAccessIndex i).accessListBuilder :=
  { h with pos := hi }

/-- Joining any call keeps the builder index bound. -/
private theorem BuilderIndicesLe.join {bound : Nat} {body body' : BodyState}
    {tx : TransactionState} (h : BuilderIndicesLe bound body.accessListBuilder)
    (joined : body.joinCall tx = .ok body') :
    BuilderIndicesLe bound body'.accessListBuilder := by
  obtain ⟨builder, record, rfl⟩ := BodyState.joinCall_eq_ok joined
  obtain ⟨hpos, _⟩ := AccessListBuilder.recordCall_position record
  -- A change is either recorded at the current position or kept from before.
  refine { pos := hpos ▸ h.pos, storage := ?_, balance := ?_, nonce := ?_, code := ?_ }
  · intro address key j v hv
    rw [AccessListBuilder.recordCall_slotChanges record] at hv
    split at hv <;> (try split at hv) <;>
      first | (subst_vars; exact h.pos) | exact h.storage address key j v hv
  · intro address j v hv
    rw [AccessListBuilder.recordCall_balances record] at hv
    split at hv <;> (try split at hv) <;>
      first | (subst_vars; exact h.pos) | exact h.balance address j v hv
  · intro address j v hv
    rw [AccessListBuilder.recordCall_nonces record] at hv
    split at hv <;> (try split at hv) <;>
      first | (subst_vars; exact h.pos) | exact h.nonce address j v hv
  · intro address j v hv
    rw [AccessListBuilder.recordCall_codes record] at hv
    split at hv <;> (try split at hv) <;>
      first | (subst_vars; exact h.pos) | exact h.code address j v hv

/-- Every index in a built list is at most `bound` when every index of the builder is. -/
private theorem BuilderIndicesLe.build {bound : Nat} {b : AccessListBuilder}
    (h : BuilderIndicesLe bound b) : b.build.IndicesLe bound := by
  intro a ha
  obtain ⟨address, record, found, rfl⟩ := AccessListBuilder.mem_build_iff.mp ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs c hc
    obtain ⟨⟨key, values⟩, hkv, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    have hkv' := (List.mem_filter.mp hkv).1
    obtain ⟨⟨j, v⟩, hjv, rfl⟩ := List.mem_map.mp hc
    refine h.storage address key j v ?_
    simp [AccessListBuilder.slotChanges, found,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hkv',
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hjv]
  all_goals
    intro c hc
    obtain ⟨⟨j, v⟩, hjv, rfl⟩ := List.mem_map.mp hc
    have hjv' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hjv
    first
      | exact h.balance address j v (by simp [AccessListBuilder.balances, found, hjv'])
      | exact h.nonce address j v (by simp [AccessListBuilder.nonces, found, hjv'])
      | exact h.code address j v (by simp [AccessListBuilder.codes, found, hjv'])

/-! ## Body and transition bounds -/

variable {fork : Fork}

-- Before the withdrawals, every index is at most the number of transactions.
private theorem indicesLe_txs {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    (run : ApplyBodyRun config env block start overrides) {bound : Nat}
    (enough : block.transactions.length ≤ bound) :
    BuilderIndicesLe bound run.txs.body.accessListBuilder := by
  have hinit : BuilderIndicesLe bound
      (BodyState.init run.transferred).accessListBuilder :=
    BuilderIndicesLe.init _ _
  -- The system calls before the transactions record at position 0.
  obtain ⟨mid, first, noFirst, second, noSecond⟩ := startSystemCalls_eq_ok run.startedOk
  have hmid : BuilderIndicesLe bound mid.accessListBuilder := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨_, _, joined⟩ := first hd
      exact hinit.join joined
    · exact noFirst hd ▸ hinit
  have hstarted : BuilderIndicesLe bound
      run.started.accessListBuilder := by
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, _, joined⟩ := second hp
      exact hmid.join joined
    · exact noSecond hp ▸ hmid
  -- Each transaction records at its own position, at most the number of transactions.
  exact
    foldlM_ok_invariant_of_mem
      (fun out : BodyOutput fork =>
        BuilderIndicesLe bound out.body.accessListBuilder)
      (fun _ ⟨_, index⟩ _ mem hb step => by
        obtain ⟨txRun, rfl⟩ := applyTransaction_steps step
        have hlt := List.mem_zipIdx' mem
        -- The position wraps at `2^32`, which only lowers it.
        have hidx : (UInt32.ofNat (index + 1)).toNat ≤ bound := by
          rw [UInt32.toNat_ofNat']
          exact (Nat.mod_le _ _).trans (by omega)
        exact (hb.begin hidx).join txRun.bodyOk)
      (b := { body := run.started, gas := .zero, cumulativeGasUsed := 0, receipts := []
              logs := [], transactionResults := [] })
      hstarted run.txsOk

/-- The transactions leave no storage change at an index above their number. -/
theorem ApplyBodyRun.slotChanges_txs_eq_none {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    (run : ApplyBodyRun config env block start overrides) (address : Address) (key : Bytes32)
    {j : BlockAccessIndex} (hj : block.transactions.length < j.toNat) :
    (run.txs.body.accessListBuilder.slotChanges address key)[j]? = none := by
  cases h : (run.txs.body.accessListBuilder.slotChanges address key)[j]? with
  | none => rfl
  | some v =>
    exact absurd ((indicesLe_txs run (Nat.le_refl _)).storage address key j v h)
      (Nat.not_le_of_lt hj)

/-- Every index in the list built by a block body is at most the number of transactions plus one. -/
theorem applyBody_accessList_indicesLe {config : ChainConfig} {env : BlockEnvironment fork}
    -- The block, the state before the body, and the output of the body.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body runs from `start` and gives `output`.
    (h : applyBody config env block start = .ok output) :
    -- Every block access index in the built list is at most the number of transactions plus one.
    output.body.accessListBuilder.build.IndicesLe (block.transactions.length + 1) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have htxs := indicesLe_txs run (Nat.le_succ _)
  -- The withdrawals and the requests record at the number of transactions plus one.
  have hpost : (UInt32.ofNat (block.transactions.length + 1)).toNat ≤
      block.transactions.length + 1 := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_le _ _
  have hwithdrawn : BuilderIndicesLe (block.transactions.length + 1)
      run.withdrawn.accessListBuilder := by
    by_cases hs : .shapella ≤ fork
    · obtain ⟨_, _, joined⟩ := run.withdrawnOk hs
      exact (htxs.begin hpost).join joined
    · rw [run.withdrawnBefore hs]
      exact htxs.begin hpost
  obtain ⟨noReq, withReq⟩ := blockRequests_eq_ok run.requestedOk
  have hreq : BuilderIndicesLe (block.transactions.length + 1)
      run.requested.accessListBuilder := by
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, ran, result⟩ := withReq hp
      rw [(RequestsOutput.mk.inj result).1]
      exact foldlM_ok_invariant
        (fun soFar : RequestsOutput =>
          BuilderIndicesLe (block.transactions.length + 1) soFar.body.accessListBuilder)
        (fun _ _ _ hb step => by
          obtain ⟨_, _, joined, -⟩ := readRequest_eq_ok step
          exact hb.join joined)
        (b' := read) hwithdrawn ran
    · rw [(RequestsOutput.mk.inj (noReq hp)).1]
      exact hwithdrawn
  exact hreq.build

/-- Every change list built by a body has at most the number of transactions plus two entries. -/
theorem applyBody_accessList_changesLengthLe {config : ChainConfig} {env : BlockEnvironment fork}
    -- The block, the state before the body, and the output of the body.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body runs from `start` and gives `output`.
    (h : applyBody config env block start = .ok output) :
    -- Every change list in the built list has at most the number of transactions plus two entries.
    output.body.accessListBuilder.build.ChangesLengthLe (block.transactions.length + 2) :=
  BlockAccessList.changesLengthLe_of_indicesLe
    (fun a ha => by
      obtain ⟨address, record, _, rfl⟩ := AccessListBuilder.mem_build_iff.mp ha
      exact checkAccount_toChanges address record)
    (applyBody_accessList_indicesLe h)

/-- From Glamsterdam, a list with the hash in an accepted header obeys both bounds.

Its indices are at most the number of transactions plus one.

Each of its change lists holds at most that number plus two entries.

Otherwise it and the list that the block built are a Keccak-256 collision. -/
theorem stateTransition_accessList_indicesLe_changesLengthLe {chain : BlockChain}
    -- The state after the block, the block, the seal flag, and a block access list.
    {post : State.State} {block : Block fork Transaction} {checkSeal : Bool} {bal : BlockAccessList}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The list has the hash in the header.
    (hbal : BlockAccessList.hash bal = .ok (block.header.blockAccessListHash hFork)) :
    -- Case 1: every index in the list is at most the number of transactions plus one,
    bal.IndicesLe (block.transactions.length + 1) ∧
        -- and every change list in it has at most that number plus two entries.
        bal.ChangesLengthLe (block.transactions.length + 2) ∨
      -- Case 2: the list and the one that the block built are a Keccak-256 collision.
      CollidesWithBuilt chain block bal := by
  obtain ⟨hashes, output, hhashes, hbody, hhash⟩ := stateTransition_accessList hFork h
  rcases BlockAccessList.hash_binding hbal hhash with rfl | ⟨bytes, built, hbytes, hbuilt, hcol⟩
  · exact .inl
      ⟨applyBody_accessList_indicesLe hbody, applyBody_accessList_changesLengthLe hbody⟩
  · exact .inr ⟨hashes, output, bytes, built, hhashes, hbody, hbytes, hbuilt, hcol⟩

end EthLib.Execution.Blocks
