module

public import EthLib.Execution.Proofs.Blocks.AccessListFollow
public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Base.Proofs.ListChain
import EthLib.Execution.Proofs.Blocks.SystemCall

/-!
# Proofs: block access list indices and change-list lengths

EIP-7928 caps every block access index at `len(transactions) + 1`.

So every change list of an account holds at most `len(transactions) + 2` entries.

This holds for every list built by a block body with fewer than `2^32 - 1` transactions.

From Glamsterdam, it holds for every list accepted by a state transition unless Keccak collides.

Source: [EIP-7928, State Transition Function][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#state-transition-function
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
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

/-- A strictly ascending list bounded by `bound` has at most `bound + 1` items. -/
private theorem length_le_of_isChain_lt_le {l : List Nat} {bound : Nat}
    (hc : isChain (· < ·) l = true) (hle : ∀ x ∈ l, x ≤ bound) :
    l.length ≤ bound + 1 := by
  have hnodup : l.Nodup :=
    nodup_of_isChain_decide hc (fun _ _ _ => Nat.lt_trans) (fun _ => Nat.lt_irrefl _)
  have hsub : l ⊆ List.range (bound + 1) := fun x hx =>
    List.mem_range.mpr (Nat.lt_succ_of_le (hle x hx))
  simpa [List.length_range] using hnodup.length_le_of_subset hsub

/-- An account with strictly ascending indices bounded by `bound` has bounded change lists. -/
private theorem changesLengthLe_of_checkAccount {a : AccountChanges} {bound : Nat}
    -- The account entry passes the per-account order check.
    (hcheck : checkAccount a = .ok ())
    -- Every storage change index is at most `bound`.
    (hsto : ∀ s ∈ a.storageChanges, ∀ c ∈ s.changes, c.blockAccessIndex.toNat ≤ bound)
    -- Every balance change index is at most `bound`.
    (hbal : ∀ c ∈ a.balanceChanges, c.blockAccessIndex.toNat ≤ bound)
    -- Every nonce change index is at most `bound`.
    (hnon : ∀ c ∈ a.nonceChanges, c.blockAccessIndex.toNat ≤ bound)
    -- Every code change index is at most `bound`.
    (hcod : ∀ c ∈ a.codeChanges, c.blockAccessIndex.toNat ≤ bound) :
    -- Every storage change list has at most `bound + 1` entries.
    (∀ s ∈ a.storageChanges, s.changes.length ≤ bound + 1) ∧
    -- The balance change list has at most `bound + 1` entries.
    a.balanceChanges.length ≤ bound + 1 ∧
    -- The nonce change list has at most `bound + 1` entries.
    a.nonceChanges.length ≤ bound + 1 ∧
    -- The code change list has at most `bound + 1` entries.
    a.codeChanges.length ≤ bound + 1 := by
  simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff] at hcheck
  obtain ⟨_, hsc, _, _, hbc, hnc, hcc⟩ := hcheck
  refine ⟨fun s hs => ?_, ?_, ?_, ?_⟩
  · simpa [List.length_map] using length_le_of_isChain_lt_le (hsc s hs).2 fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hsto s hs c hc
  · simpa [List.length_map] using length_le_of_isChain_lt_le hbc fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hbal c hc
  · simpa [List.length_map] using length_le_of_isChain_lt_le hnc fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hnon c hc
  · simpa [List.length_map] using length_le_of_isChain_lt_le hcc fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hcod c hc

/-- A checked block access list with indices at most `bound` has bounded change lists. -/
theorem changesLengthLe_of_indicesLe {bal : BlockAccessList} {bound : Nat}
    -- Every account in the list passes the per-account order check.
    (hcheck : ∀ a ∈ bal, checkAccount a = .ok ())
    -- Every block access index in the list is at most `bound`.
    (hidx : bal.IndicesLe bound) :
    -- Every change list in the list has at most `bound + 1` entries.
    bal.ChangesLengthLe (bound + 1) := by
  intro a ha
  obtain ⟨hsto, hbal, hnon, hcod⟩ := hidx a ha
  exact changesLengthLe_of_checkAccount (hcheck a ha) hsto hbal hnon hcod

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
  refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩ <;>
  intro address <;>
  simp [AccessListBuilder.init, AccessListBuilder.slotChanges, AccessListBuilder.balances,
    AccessListBuilder.nonces, AccessListBuilder.codes]

/-- Starting a new position at most `bound` keeps the builder index bound. -/
private theorem BuilderIndicesLe.begin {bound : Nat} {body : BodyState} {i : BlockAccessIndex}
    (h : BuilderIndicesLe bound body.accessListBuilder) (hi : i.toNat ≤ bound) :
    BuilderIndicesLe bound (body.beginBlockAccessIndex i).accessListBuilder :=
  ⟨hi, h.storage, h.balance, h.nonce, h.code⟩

/-- Joining any call keeps the builder index bound. -/
private theorem BuilderIndicesLe.join {bound : Nat} {body body' : BodyState}
    {tx : TransactionState} (h : BuilderIndicesLe bound body.accessListBuilder)
    (joined : body.joinCall tx = .ok body') :
    BuilderIndicesLe bound body'.accessListBuilder := by
  obtain ⟨builder, record, rfl⟩ := BodyState.joinCall_eq_ok joined
  obtain ⟨hpos, _⟩ := AccessListBuilder.recordCall_position record
  refine ⟨by rw [hpos]; exact h.pos, ?_, ?_, ?_, ?_⟩
  · intro address key j v hv
    rw [AccessListBuilder.recordCall_slotChanges record] at hv
    split at hv
    · split at hv
      · subst_vars; exact h.pos
      · exact h.storage address key j v hv
    · exact h.storage address key j v hv
  · intro address j v hv
    rw [AccessListBuilder.recordCall_balances record] at hv
    split at hv
    · split at hv
      · subst_vars; exact h.pos
      · exact h.balance address j v hv
    · exact h.balance address j v hv
  · intro address j v hv
    rw [AccessListBuilder.recordCall_nonces record] at hv
    split at hv
    · split at hv
      · subst_vars; exact h.pos
      · exact h.nonce address j v hv
    · exact h.nonce address j v hv
  · intro address j v hv
    rw [AccessListBuilder.recordCall_codes record] at hv
    split at hv
    · split at hv
      · subst_vars; exact h.pos
      · exact h.code address j v hv
    · exact h.code address j v hv

/-- Running transactions from index `m` keeps all builder indices at most `bound`. -/
private theorem applyTransactions_indicesLe {fork : Fork} {env : BlockEnvironment fork}
    {bound : Nat} :
    -- For any list of transactions starting at index `m`.
    ∀ (l : List Transaction) (m : Nat) (before out : BodyOutput fork),
      -- The builder starts with all indices at most `bound`.
      BuilderIndicesLe bound before.body.accessListBuilder →
      -- Every transaction index stays at most `bound`.
      m + l.length ≤ bound →
      -- The bound fits in 32 bits.
      bound < 2 ^ 32 →
      -- Running the transactions succeeds and yields `out`.
      (l.zipIdx m).foldlM (fun before (tx, index) => applyTransaction env index before tx)
        before = .ok out →
      -- The builder after the transactions keeps all indices at most `bound`.
      BuilderIndicesLe bound out.body.accessListBuilder
  | [], _, before, out, h, _, _, ran => by
    simp only [List.zipIdx_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact h
  | tx :: l, m, before, out, h, hle, hfit, ran => by
    rw [List.zipIdx_cons, List.foldlM_cons, bind_ok_iff] at ran
    obtain ⟨next, first, rest⟩ := ran
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps first
    simp only [List.length_cons] at hle
    have hidx : (UInt32.ofNat (m + 1)).toNat ≤ bound := by
      rw [UInt32.toNat_ofNat_of_lt' (show m + 1 < 2 ^ 32 by omega)]
      omega
    exact applyTransactions_indicesLe l (m + 1) _ out
      ((h.begin hidx).join txRun.bodyOk) (by omega) hfit rest

/-- Every index in a built list is bounded by `bound` when the builder's indices are. -/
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
  · intro c hc
    obtain ⟨⟨j, v⟩, hjv, rfl⟩ := List.mem_map.mp hc
    refine h.balance address j v ?_
    simp [AccessListBuilder.balances, found,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hjv]
  · intro c hc
    obtain ⟨⟨j, v⟩, hjv, rfl⟩ := List.mem_map.mp hc
    refine h.nonce address j v ?_
    simp [AccessListBuilder.nonces, found,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hjv]
  · intro c hc
    obtain ⟨⟨j, v⟩, hjv, rfl⟩ := List.mem_map.mp hc
    refine h.code address j v ?_
    simp [AccessListBuilder.codes, found,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hjv]

/-! ## Body and transition bounds -/

variable {fork : Fork}

/-- Every index in the list built by a block body is at most `transactions.length + 1`.

Requires the post-transaction index `transactions.length + 1` to fit in 32 bits. -/
theorem applyBody_accessList_indicesLe {config : ChainConfig} {env : BlockEnvironment fork}
    -- The block, starting state, and body output.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body runs from `start` and gives `output`.
    (h : applyBody config env block start = .ok output)
    -- The post-transaction index fits in 32 bits.
    (hfit : block.transactions.length + 1 < 2 ^ 32) :
    -- Every block access index in the built list is at most `block.transactions.length + 1`.
    output.body.accessListBuilder.build.IndicesLe (block.transactions.length + 1) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have hinit : BuilderIndicesLe (block.transactions.length + 1)
      (BodyState.init run.transferred).accessListBuilder :=
    BuilderIndicesLe.init _ _
  obtain ⟨mid, first, noFirst, second, noSecond⟩ := startSystemCalls_eq_ok run.startedOk
  have hmid : BuilderIndicesLe (block.transactions.length + 1) mid.accessListBuilder := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨_, _, joined⟩ := first hd
      exact hinit.join joined
    · exact noFirst hd ▸ hinit
  have hstarted : BuilderIndicesLe (block.transactions.length + 1)
      run.started.accessListBuilder := by
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, _, joined⟩ := second hp
      exact hmid.join joined
    · exact noSecond hp ▸ hmid
  have htxs := applyTransactions_indicesLe block.transactions 0
    ⟨run.started, .zero, 0, [], [], []⟩ run.txs hstarted (by omega) hfit run.txsOk
  have hpost : (UInt32.ofNat (block.transactions.length + 1)).toNat ≤
      block.transactions.length + 1 := by
    rw [UInt32.toNat_ofNat_of_lt' hfit]
    exact Nat.le_refl _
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

/-- Every change list in the list built by a body has at most `transactions.length + 2` entries. -/
theorem applyBody_accessList_changesLengthLe {config : ChainConfig} {env : BlockEnvironment fork}
    -- The block, starting state, and body output.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body runs from `start` and gives `output`.
    (h : applyBody config env block start = .ok output)
    -- The post-transaction index fits in 32 bits.
    (hfit : block.transactions.length + 1 < 2 ^ 32) :
    -- Every change list in the built list has at most `block.transactions.length + 2` entries.
    output.body.accessListBuilder.build.ChangesLengthLe (block.transactions.length + 2) :=
  BlockAccessList.changesLengthLe_of_indicesLe
    (fun a ha => by
      obtain ⟨address, record, _, rfl⟩ := AccessListBuilder.mem_build_iff.mp ha
      exact checkAccount_toChanges address record)
    (applyBody_accessList_indicesLe h hfit)

/-- From Glamsterdam, a list accepted by a state transition has indices at most `n + 1`.

Here `n` is the block's transaction count, unless Keccak-256 collides. -/
theorem stateTransition_accessList_indicesLe {chain : BlockChain} {next : State.State}
    -- The block, seal-check flag, and candidate block access list.
    {block : Block fork Transaction} {checkSeal : Bool} {bal : BlockAccessList}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The state transition accepts the block.
    (h : stateTransition chain block checkSeal = .ok next)
    -- The block access list hashes to the header's block access list hash.
    (hbal : BlockAccessList.hash bal = .ok (block.header.blockAccessListHash hFork)) :
    -- Every block access index in the list is at most `block.transactions.length + 1`,
    bal.IndicesLe (block.transactions.length + 1) ∨
      -- or two distinct byte arrays share a Keccak-256 hash.
      ∃ encoded encoded', encoded ≠ encoded' ∧ keccak256 encoded = keccak256 encoded' := by
  obtain ⟨run, _⟩ := stateTransition_steps h
  have hfit : block.transactions.length + 1 < 2 ^ 32 := by
    have hlt := length_transactions_lt_of_checkBlock (Nat.le_trans (by decide) hFork) run.checksOk
    omega
  obtain ⟨_, _, hbody, _⟩ := runBody_eq_ok.mp run.bodyOk
  have hbuiltHash : BlockAccessList.hash run.body.output.body.accessListBuilder.build =
      .ok (block.header.blockAccessListHash hFork) := by
    obtain ⟨value, hopt, hhash⟩ := applyBody_accessListHash hbody hFork
    have heq := accessListHash_of_outputChecks hFork run.outputChecksOk
    rw [hopt] at heq
    exact Option.some.inj heq ▸ hhash
  rcases BlockAccessList.hash_binding hbal hbuiltHash with rfl | ⟨e1, e2, _, _, hne, hcol⟩
  · exact .inl (applyBody_accessList_indicesLe hbody hfit)
  · exact .inr ⟨e1, e2, hne, hcol⟩

/-- From Glamsterdam, an accepted list has change lists of length at most `n + 2`.

Here `n` is the block's transaction count, unless Keccak-256 collides. -/
theorem stateTransition_accessList_changesLengthLe {chain : BlockChain} {next : State.State}
    -- The block, seal-check flag, and candidate block access list.
    {block : Block fork Transaction} {checkSeal : Bool} {bal : BlockAccessList}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The state transition accepts the block.
    (h : stateTransition chain block checkSeal = .ok next)
    -- The block access list hashes to the header's block access list hash.
    (hbal : BlockAccessList.hash bal = .ok (block.header.blockAccessListHash hFork)) :
    -- Every change list in the list has at most `block.transactions.length + 2` entries,
    bal.ChangesLengthLe (block.transactions.length + 2) ∨
      -- or two distinct byte arrays share a Keccak-256 hash.
      ∃ encoded encoded', encoded ≠ encoded' ∧ keccak256 encoded = keccak256 encoded' := by
  obtain ⟨run, _⟩ := stateTransition_steps h
  have hfit : block.transactions.length + 1 < 2 ^ 32 := by
    have hlt := length_transactions_lt_of_checkBlock (Nat.le_trans (by decide) hFork) run.checksOk
    omega
  obtain ⟨_, _, hbody, _⟩ := runBody_eq_ok.mp run.bodyOk
  have hbuiltHash : BlockAccessList.hash run.body.output.body.accessListBuilder.build =
      .ok (block.header.blockAccessListHash hFork) := by
    obtain ⟨value, hopt, hhash⟩ := applyBody_accessListHash hbody hFork
    have heq := accessListHash_of_outputChecks hFork run.outputChecksOk
    rw [hopt] at heq
    exact Option.some.inj heq ▸ hhash
  rcases BlockAccessList.hash_binding hbal hbuiltHash with rfl | ⟨e1, e2, _, _, hne, hcol⟩
  · exact .inl (applyBody_accessList_changesLengthLe hbody hfit)
  · exact .inr ⟨e1, e2, hne, hcol⟩

end EthLib.Execution.Blocks
