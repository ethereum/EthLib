module

public import EthLib.Execution.Proofs.Blocks.AccessListFollow
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: the nonces of an access list entry rise from above the nonce before the block

A list records the nonce after a position when it differs from the nonce before the position.

From Dencun, no step of a block lowers a nonce, so a recorded nonce is above the one before.

Before Dencun, a SELFDESTRUCT deletes its account, whose nonce then goes back to 0.

From Dencun, it deletes only an account created in the same transaction ([EIP-6780][eip6780]).

Source: [EIP-7928, Nonce][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#nonce
[eip6780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-6780.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState EMPTY_ACCOUNT TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- The recorded nonces `changes` of an account are above `base`, and rise if `fits` holds.

The nonce was `base` before the body and `start` when the position `i` began, and it is `now`.

Here `fits` says that each position of the block fits in 32 bits, so that the positions ascend. -/
private structure NoncesRise (fits : Prop) (changes : Std.ExtTreeMap BlockAccessIndex UInt64)
    (i : BlockAccessIndex) (base start now : UInt64) : Prop where
  /-- The nonce did not drop before the position began. -/
  before : base ≤ start
  /-- The nonce did not drop since then. -/
  since : start ≤ now
  /-- A recorded nonce is above `base`, and is at most `now`. -/
  recorded : ∀ (j : BlockAccessIndex) nonce, changes[j]? = some nonce → base < nonce ∧ nonce ≤ now
  /-- No recorded position is later than `i`, and a nonce at an earlier one is at most `start`. -/
  place : fits → ∀ (j : BlockAccessIndex) nonce, changes[j]? = some nonce →
    j ≤ i ∧ (j ≠ i → nonce ≤ start)
  /-- Of two recorded nonces, the one at the later position is larger. -/
  rise : fits → ∀ (j k : BlockAccessIndex) earlier later, j < k →
    changes[j]? = some earlier → changes[k]? = some later → earlier < later

/-- The builder of a body holds nonces of `address` above `base`, which rise if `fits` holds. -/
private def Rises (fits : Prop) (address : Address) (base : UInt64) (body : BodyState) : Prop :=
  NoncesRise fits (body.accessListBuilder.nonces address) body.accessListBuilder.blockAccessIndex
    base (body.accessListBuilder.positionStartAccount address).nonce
    ((TransactionState.ofBlock body.blockState).getAccount address).nonce

/-- A new position keeps the rise, if it is later than the one before. -/
private theorem Rises.begin {fits : Prop} {address : Address} {base : UInt64} {body : BodyState}
    {i : BlockAccessIndex} (h : Rises fits address base body)
    (later : fits → body.accessListBuilder.blockAccessIndex < i) :
    Rises fits address base (body.beginBlockAccessIndex i) := by
  obtain ⟨before, since, recorded, place, rise⟩ := h
  exact ⟨UInt64.le_trans before since, UInt64.le_refl _, recorded, fun fit j nonce held =>
    ⟨UInt32.le_of_lt (UInt32.lt_of_le_of_lt (place fit j nonce held).1 (later fit)),
      fun _ => (recorded j nonce held).2⟩, rise⟩

/-- A call that lowers no nonce joins the body and keeps the rise, at the same position. -/
private theorem Rises.join {fits : Prop} {address : Address} {base : UInt64}
    {body body' : BodyState} {tx : TransactionState} (h : Rises fits address base body)
    (step : NonceLe (.ofBlock body.blockState) tx) (joined : body.joinCall tx = .ok body') :
    Rises fits address base body' ∧
      body'.accessListBuilder.blockAccessIndex = body.accessListBuilder.blockAccessIndex := by
  obtain ⟨before, since, recorded, place, rise⟩ := h
  obtain ⟨builder, record, rfl⟩ := BodyState.joinCall_eq_ok joined
  obtain ⟨index, state⟩ := AccessListBuilder.recordCall_position record
  refine ⟨?_, index⟩
  unfold Rises AccessListBuilder.positionStartAccount
  rw [index, state, TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
  have le := step address
  -- A change after the call is an old one, or the nonce that the call left, which is not `start`.
  have change : ∀ j nonce, (builder.nonces address)[j]? = some nonce →
      (body.accessListBuilder.nonces address)[j]? = some nonce ∨
        j = body.accessListBuilder.blockAccessIndex ∧ nonce = (tx.getAccount address).nonce ∧
          (body.accessListBuilder.positionStartAccount address).nonce ≠ nonce := by
    intro j nonce held
    rw [AccessListBuilder.recordCall_nonces record] at held
    split at held
    · rename_i written hwritten
      rw [show written.getD EMPTY_ACCOUNT = tx.getAccount address by
        simp [TransactionState.getAccount, TransactionState.getAccountOptional, hwritten]] at held
      split at held
      · split at held <;> cases held
        exact .inr ⟨‹_›, rfl, ‹_›⟩
      · exact .inl held
    · exact .inl held
  unfold AccessListBuilder.positionStartAccount at change since place before
  refine ⟨before, UInt64.le_trans since le, fun j nonce held => ?_, fun fit j nonce held => ?_,
    fun fit j k earlier later lt hj hk => ?_⟩
  · have := change j nonce held
    grind
  · have := change j nonce held
    have := place fit
    grind
  · have := change j earlier hj
    have := change k later hk
    have := place fit
    have := rise fit
    grind

/-- From Dencun, a system call lowers no nonce. -/
private theorem nonceLe_systemCall (hfork : .dencun ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (ran : systemCall env block target data = .ok out) : NonceLe (.ofBlock block) out.postState :=
  fun address => UInt64.not_lt.mp fun lower =>
    -- An account above a nonce before the call is above it after the call.
    absurd (systemCall_nonceAbove hfork ran (n := (out.postState.getAccount address).nonce.toNat)
      ⟨UInt64.lt_iff_toNat_lt.mp lower, fun before => absurd hfork (Nat.not_le.mpr before)⟩).1
      (Nat.lt_irrefl _)

/-- The transactions from the index `m` keep the rise. -/
private theorem applyTransactions_rises (hfork : .dencun ≤ fork) {env : BlockEnvironment fork}
    {fits : Prop} {address : Address} {base : UInt64} :
    -- Take transactions `l`, a first index `m`, and the outputs before and after them.
    ∀ (l : List Transaction) (m : Nat) (before out : BodyOutput fork),
      -- The nonces rise in `before`, whose position is at most `m` if `fits` holds.
      Rises fits address base before.body →
      (fits → before.body.accessListBuilder.blockAccessIndex.toNat ≤ m) →
      -- If `fits` holds, the index `m + l.length`, one past the last, is less than 2^32.
      (fits → m + l.length < 2 ^ 32) →
      -- The transactions run in order from `before`, at the indices from `m`, and give `out`.
      (l.zipIdx m).foldlM (fun before (tx, index) => applyBodyTransaction env index before tx)
        before = .ok out →
      -- The nonces rise in `out`, whose position is at most `m + l.length` if `fits` holds.
      Rises fits address base out.body ∧
        (fits → out.body.accessListBuilder.blockAccessIndex.toNat ≤ m + l.length)
  | [], m, before, out, h, place, _, ran => by
    simp only [List.zipIdx_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨h, place⟩
  | tx :: l, m, before, out, h, place, bound, ran => by
    rw [List.zipIdx_cons, List.foldlM_cons, bind_ok_iff] at ran
    obtain ⟨next, first, rest⟩ := ran
    simp only [List.length_cons] at bound ⊢
    have index (fit : fits) : (UInt32.ofNat (m + 1)).toNat = m + 1 :=
      UInt32.toNat_ofNat_of_lt' (show m + 1 < 2 ^ 32 by have := bound fit; omega)
    have begun := h.begin (i := UInt32.ofNat (m + 1)) fun fit => UInt32.lt_iff_toNat_lt.mpr (by
      have := index fit
      have := place fit
      omega)
    -- A transaction with one call, or a frame transaction from Hegotá, lowers no nonce.
    obtain ⟨joined, same⟩ : Rises fits address base next.body ∧
        next.body.accessListBuilder.blockAccessIndex = UInt32.ofNat (m + 1) := by
      rcases applyBodyTransaction_cases first with ⟨-, first⟩ | ⟨frame, -, -, first⟩
      · obtain ⟨txRun, rfl⟩ := applyTransaction_steps first
        exact begun.join
          (fun _ => processTransaction_nonce_le (checkInclusion_type_since_le txRun.includedOk)
            txRun.outOk (checkInclusion_sender_nonce_ne txRun.includedOk)
            fun before => absurd hfork (Nat.not_le.mpr before)) txRun.bodyOk
      · obtain ⟨_, _, checked, ran, joined, -⟩ := applyFrameTransaction_eq_ok first
        exact begun.join (processFrameTransaction_nonceLe checked ran) joined
    obtain ⟨risen, last⟩ := applyTransactions_rises hfork l (m + 1) _ out joined
      (fun fit => Nat.le_of_eq ((congrArg UInt32.toNat same).trans (index fit)))
      (fun fit => by have := bound fit; omega) rest
    exact ⟨risen, fun fit => by have := last fit; omega⟩

variable {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
  {start : BlockState} {output : BlockOutput fork}

/-- From Dencun, the nonces that the builder holds after a body are above the nonce before it.

They rise if the block has fewer than 2^32 - 1 transactions. -/
private theorem applyBody_noncesRise (hfork : .dencun ≤ fork)
    (h : applyBody config env block start = .ok output) (address : Address) :
    ∃ i began now, NoncesRise (block.transactions.length < 2 ^ 32 - 1)
      (output.body.accessListBuilder.nonces address) i
      ((TransactionState.ofBlock start).getAccount address).nonce began now := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  suffices Rises (block.transactions.length < 2 ^ 32 - 1) address
      ((TransactionState.ofBlock start).getAccount address).nonce run.requested from ⟨_, _, _, this⟩
  -- From Paris the DAO transfer keeps the block state at the start.
  have started := run.startedOk
  rw [← Except.ok.inj ((daoTransfer_of_paris_le (Nat.le_trans (by decide) hfork)).symm.trans
    run.transferredOk)] at started
  -- The system calls run at position 0.
  have init : Rises (block.transactions.length < 2 ^ 32 - 1) address
      ((TransactionState.ofBlock start).getAccount address).nonce (.init start) := by
    refine ⟨UInt64.le_refl _, UInt64.le_refl _, fun _ _ held => ?_, fun _ _ _ held => ?_,
      fun _ _ _ _ _ _ held => ?_⟩ <;>
    simp [BodyState.init, AccessListBuilder.init, AccessListBuilder.nonces] at held
  obtain ⟨mid, first, -, second, noSecond⟩ := startSystemCalls_eq_ok started
  obtain ⟨_, ran, joined⟩ := first hfork
  obtain ⟨beacon, zero⟩ := init.join (nonceLe_systemCall hfork ran) joined
  obtain ⟨calls, zero⟩ : Rises (block.transactions.length < 2 ^ 32 - 1) address _ run.started ∧
      run.started.accessListBuilder.blockAccessIndex = 0 := by
    by_cases pectra : .pectra ≤ fork
    · obtain ⟨_, ran, joined⟩ := second pectra
      obtain ⟨history, same⟩ := beacon.join (nonceLe_systemCall hfork ran) joined
      exact ⟨history, same.trans zero⟩
    · exact noSecond pectra ▸ ⟨beacon, zero⟩
  -- The `n` transactions run at the positions 1 to n.
  obtain ⟨txs, last⟩ := applyTransactions_rises hfork block.transactions 0
    ⟨run.started, .zero, 0, [], [], []⟩ run.txs calls
    (fun _ => by rw [zero]; exact Nat.le_refl _) (fun fit => by omega) run.txsOk
  -- The withdrawals and the requests run at position n + 1.
  obtain ⟨_, paid, joined⟩ := run.withdrawnOk (Nat.le_trans (by decide) hfork)
  obtain ⟨withdrawn, -⟩ := (txs.begin fun fit => UInt32.lt_iff_toNat_lt.mpr (by
    rw [UInt32.toNat_ofNat_of_lt' (show block.transactions.length + 1 < 2 ^ 32 by omega)]
    have := last fit
    omega)).join (fun address => UInt64.le_of_eq
      (TransactionState.getAccount_foldlM_createEther _ _ _ paid address).2.1.symm) joined
  obtain ⟨noRequests, requests⟩ := blockRequests_eq_ok run.requestedOk
  by_cases pectra : .pectra ≤ fork
  · obtain ⟨_, read, -, ran, result⟩ := requests pectra
    rw [(RequestsOutput.mk.inj result).1]
    exact foldlM_ok_invariant (fun soFar : RequestsOutput => Rises _ address _ soFar.body)
      (fun _ _ _ rises step => by
        obtain ⟨_, called, joined, -⟩ := readRequest_eq_ok step
        exact (rises.join (nonceLe_systemCall hfork (checkedSystemCall_ok called).2.1) joined).1)
      (b' := read) withdrawn ran
  · rw [(RequestsOutput.mk.inj (noRequests pectra)).1]
    exact withdrawn

/-- Each nonce that an entry of a built list records is held by the builder at its position. -/
private theorem getElem?_nonces_of_mem_build {b : AccessListBuilder} {changes : AccountChanges}
    (listed : changes ∈ b.build) {change : NonceChange} (recorded : change ∈ changes.nonceChanges) :
    (b.nonces changes.address)[change.blockAccessIndex]? = some change.nonce := by
  obtain ⟨address, record, found, rfl⟩ := AccessListBuilder.mem_build_iff.mp listed
  obtain ⟨⟨j, nonce⟩, stored, rfl⟩ := List.mem_map.mp recorded
  change (b.nonces address)[j]? = some nonce
  simpa [AccessListBuilder.nonces, found] using
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp stored

/-- From Dencun, each nonce of an entry is above the nonce of its account before the block. -/
theorem nonce_gt_of_mem_build
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The body of the block runs from the block state `start` and gives `output`.
    (h : applyBody config env block start = .ok output)
    -- Take an entry of the list that its builder gives.
    {changes : AccountChanges} (listed : changes ∈ output.body.accessListBuilder.build)
    -- Take a nonce that the entry records.
    {change : NonceChange} (recorded : change ∈ changes.nonceChanges) :
    -- The nonce is above the nonce of the account before the block.
    ((TransactionState.ofBlock start).getAccount changes.address).nonce < change.nonce := by
  obtain ⟨_, _, _, -, -, above, -, -⟩ := applyBody_noncesRise hfork h changes.address
  exact (above _ _ (getElem?_nonces_of_mem_build listed recorded)).1

/-- From Dencun, the nonces of an entry rise from one position to the next.

The positions must fit in 32 bits, so the block has fewer than 2^32 - 1 transactions.

From Fusaka, the block size cap of [EIP-7934][eip7934] gives that bound to each valid block.

[eip7934]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7934.md#block-size-cap -/
theorem nonces_rise_of_mem_build
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The body of the block runs from the block state `start` and gives `output`.
    (h : applyBody config env block start = .ok output)
    -- The block has fewer than 2^32 - 1 transactions, so that each position fits in 32 bits.
    (fits : block.transactions.length < 2 ^ 32 - 1)
    -- Take an entry of the list that its builder gives.
    {changes : AccountChanges} (listed : changes ∈ output.body.accessListBuilder.build) :
    -- Each nonce that the entry records is above every nonce that it records before it.
    changes.nonceChanges.Pairwise fun earlier later => earlier.nonce < later.nonce := by
  obtain ⟨_, _, _, -, -, -, -, rise⟩ := applyBody_noncesRise hfork h changes.address
  obtain ⟨address, record, -, rfl⟩ := AccessListBuilder.mem_build_iff.mp listed
  exact List.Pairwise.imp_of_mem (fun {_ _} before after lt => rise fits _ _ _ _
    (UInt32.lt_iff_toNat_lt.mpr lt) (getElem?_nonces_of_mem_build listed before)
    (getElem?_nonces_of_mem_build listed after)) (List.pairwise_map.mp
    (pairwise_lt_positions record.nonceChanges (fun i v => (⟨i, v⟩ : NonceChange))
      (·.blockAccessIndex) fun _ _ => rfl))

/-- From Dencun, the access list that a block builds holds no nonce of 0. -/
theorem nonce_ne_zero_of_mem_build (hfork : .dencun ≤ fork)
    (h : applyBody config env block start = .ok output)
    {changes : AccountChanges} (listed : changes ∈ output.body.accessListBuilder.build)
    {change : NonceChange} (recorded : change ∈ changes.nonceChanges) : change.nonce ≠ 0 :=
  fun zero => absurd (zero ▸ nonce_gt_of_mem_build hfork h listed recorded) UInt64.not_lt_zero

end EthLib.Execution.Blocks
