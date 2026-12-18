module

public import EthLib.Execution.Proofs.Blocks.AccessListFollow
public import EthLib.Execution.Proofs.Blocks.Rewards
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: the writes of a block access list rebuild the state after the block

From Glamsterdam, a header commits to the block access list of its body.

For each account in the list, take its last change of balance, nonce and code.

For each key of its storage, take its last change of word.

Applied to the state before the block, these give the state after the block.

A field with no change in the list keeps its value from before the block.

So a client that holds a list with the hash in the header can apply it to the state before.

That needs no run of the transactions, as long as the hash has no known collision.

This holds when the calls of the body keep a property of block states.

Each call fits when a predicate allows each address whose storage it wiped.

Source: [EIP-7928, Recording Semantics by Change Type][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState EMPTY_ACCOUNT State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-! ## One step of the body -/

/-- A call that the builder follows keeps the builder of a body following the block. -/
theorem BodyState.tracks_joinCall {body body' : BodyState} {tx : TransactionState}
    {base : BlockState} (h : body.accessListBuilder.Tracks base body.blockState)
    (hfollow : Followable body.blockState tx) (hjoin : body.joinCall tx = .ok body') :
    body'.accessListBuilder.Tracks base body'.blockState := by
  obtain ⟨builder, hrecord, rfl⟩ := BodyState.joinCall_eq_ok hjoin
  exact h.recordCall hfollow hrecord

/-- A later position keeps the builder of a body following the block. -/
private theorem BodyState.tracks_beginBlockAccessIndex {body : BodyState} {base : BlockState}
    {blockAccessIndex : BlockAccessIndex} (h : body.accessListBuilder.Tracks base body.blockState)
    (hindex : body.accessListBuilder.blockAccessIndex < blockAccessIndex) :
    (body.beginBlockAccessIndex blockAccessIndex).accessListBuilder.Tracks base
      (body.beginBlockAccessIndex blockAccessIndex).blockState :=
  h.beginBlockAccessIndex hindex

/-! ## The body and the block -/

/-- A call that ran on `block` keeps `P`, and the builder follows it if `W` allows its wipes.

A wipe hides the words of storage before it, and the list records none of them. -/
structure KeepsIf (P : BlockState → Prop) (W : Address → Prop) (block : BlockState)
    (tx : TransactionState) : Prop where
  /-- The call ran on the block state. -/
  blockState : tx.blockState = block
  /-- The block state after the call has `P`. -/
  keeps : P tx.incorporateTxIntoBlock.blockState
  /-- The builder follows the call if `W` holds at each address whose storage it wiped. -/
  follows : (∀ address ∈ tx.storageClears, W address) → Followable block tx

/-- The calls of a body at `fork` keep a property `P` of block states.

The builder follows each call whose wipes `W` allows.

A transaction may also need `T` of the block state where it runs.

These are assumptions on the calls, which this file does not prove. -/
structure KeepsFollowable (env : BlockEnvironment fork) (P : BlockState → Prop)
    (W : Address → Prop) (T : BlockState → Transaction → Prop) : Prop where
  /-- Each system call. -/
  systemCall : ∀ block target data out, P block →
    systemCall env block target data = .ok out → KeepsIf P W block out.postState
  /-- Each transaction that enters the block. -/
  transaction : ∀ gas block tx included out, P block → T block tx →
    checkInclusion env.chainId env gas (.ofBlock block) tx = .ok included →
    processTransaction env block included tx = .ok out → KeepsIf P W block out.state
  /-- Each frame transaction that enters the block, from Hegotá. -/
  frameTransaction : ∀ gas block frame included out, P block → T block (.frame frame) →
    checkFrameInclusion env.chainId env gas (.ofBlock block) frame = .ok included →
    processFrameTransaction fork env included.validation (included.env frame) included.fees
      (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out →
    KeepsIf P W block out.state
  /-- The withdrawals. -/
  withdrawals : ∀ block withdrawals tx, P block →
    withdrawalState fork block withdrawals = .ok tx → KeepsIf P W block tx

/-- `W` holds at each address whose storage the block state wiped. -/
private def WipesIn (W : Address → Prop) (block : BlockState) : Prop :=
  ∀ address ∈ block.storageClears, W address

/-- The second block state keeps each wipe of the first. -/
private def ClearsLe (block block' : BlockState) : Prop :=
  ∀ address ∈ block.storageClears, address ∈ block'.storageClears

private theorem ClearsLe.trans {a b c : BlockState} (hab : ClearsLe a b) (hbc : ClearsLe b c) :
    ClearsLe a c :=
  fun address h => hbc address (hab address h)

/-- What `W` allows in a later block state, it allows in an earlier one. -/
private theorem WipesIn.of_clearsLe {W : Address → Prop} {block block' : BlockState}
    (h : WipesIn W block') (hle : ClearsLe block block') : WipesIn W block :=
  fun address hmem => h address (hle address hmem)

/-- The wipes of the block state after a call are those of the call and those of its block. -/
private theorem mem_storageClears_incorporateTxIntoBlock {tx : TransactionState}
    {address : Address} :
    address ∈ tx.incorporateTxIntoBlock.blockState.storageClears ↔
      address ∈ tx.storageClears ∨ address ∈ tx.blockState.storageClears :=
  State.mem_foldl_insert _ _ _

/-- A call that keeps the property joins the body and keeps it, at the same position.

The body keeps each earlier wipe, and follows the block if `W` allows each wipe after the call. -/
private theorem BodyState.joinCall_keeps {P : BlockState → Prop} {W : Address → Prop}
    {body body' : BodyState} {tx : TransactionState} {base : BlockState}
    (hstep : KeepsIf P W body.blockState tx) (hjoin : body.joinCall tx = .ok body') :
    P body'.blockState ∧ ClearsLe body.blockState body'.blockState ∧
      (WipesIn W body'.blockState → body.accessListBuilder.Tracks base body.blockState →
        body'.accessListBuilder.Tracks base body'.blockState) ∧
      body'.accessListBuilder.blockAccessIndex = body.accessListBuilder.blockAccessIndex := by
  obtain ⟨builder, hrecord, rfl⟩ := BodyState.joinCall_eq_ok hjoin
  refine ⟨hstep.keeps, fun address hmem => ?_, fun hwipes h => ?_,
    (AccessListBuilder.recordCall_position hrecord).1⟩
  · rw [← hstep.blockState] at hmem
    exact mem_storageClears_incorporateTxIntoBlock.mpr (.inr hmem)
  · exact h.recordCall (hstep.follows fun address hmem =>
      hwipes address (mem_storageClears_incorporateTxIntoBlock.mpr (.inl hmem))) hrecord

/-- The system calls at the start keep the property and the builder, at the same position. -/
private theorem startSystemCalls_tracks
    -- The environment, the property `P`, the allowed wipes `W`, the bodies and the base state.
    {env : BlockEnvironment fork} {P : BlockState → Prop}
    {W : Address → Prop} {parentHash : Hash32} {body body' : BodyState} {base : BlockState}
    -- The condition `T` that a transaction may need of the block state where it runs.
    {T : BlockState → Transaction → Prop}
    -- The calls of the body keep `P`, and the builder follows each call whose wipes `W` allows.
    (hkeep : KeepsFollowable env P W T)
    -- The block state of `body` has the property `P`.
    (hP : P body.blockState)
    -- The system calls at the start run from `body` and give `body'`.
    (hcalls : startSystemCalls env parentHash body = .ok body') :
    -- The block state of `body'` has the property `P`.
    P body'.blockState ∧
      -- The block state of `body'` keeps each wipe of the block state of `body`.
      ClearsLe body.blockState body'.blockState ∧
      -- If `W` allows each wipe of `body'`, a builder that followed the block still follows it.
      (WipesIn W body'.blockState → body.accessListBuilder.Tracks base body.blockState →
        body'.accessListBuilder.Tracks base body'.blockState) ∧
      -- The position of the builder stays the same.
      body'.accessListBuilder.blockAccessIndex = body.accessListBuilder.blockAccessIndex := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok hcalls
  have hmid : P mid.blockState ∧ ClearsLe body.blockState mid.blockState ∧
      (WipesIn W mid.blockState → body.accessListBuilder.Tracks base body.blockState →
        mid.accessListBuilder.Tracks base mid.blockState) ∧
      mid.accessListBuilder.blockAccessIndex = body.accessListBuilder.blockAccessIndex := by
    by_cases hDencun : .dencun ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
      exact BodyState.joinCall_keeps (hkeep.systemCall _ _ _ _ hP hOut) hJoin
    · obtain rfl := hNoFirst hDencun
      exact ⟨hP, fun _ h => h, fun _ h => h, rfl⟩
  by_cases hPectra : .pectra ≤ fork
  · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      BodyState.joinCall_keeps (hkeep.systemCall _ _ _ _ hmid.1 hOut) hJoin
    exact ⟨h₁, hmid.2.1.trans h₂,
      fun hwipes h => h₃ hwipes (hmid.2.2.1 (hwipes.of_clearsLe h₂) h), h₄.trans hmid.2.2.2⟩
  · rw [hNoSecond hPectra]
    exact hmid

/-- The transactions keep the property and the builder, whose position is at most the last one. -/
private theorem applyTransactions_tracks
    -- The environment, the property `P`, the allowed wipes `W` and the base state.
    {env : BlockEnvironment fork} {P : BlockState → Prop}
    {W : Address → Prop} {T : BlockState → Transaction → Prop} {base : BlockState}
    -- The calls of the body keep `P`, and the builder follows each call whose wipes `W` allows.
    (hkeep : KeepsFollowable env P W T) :
    -- Take transactions `l`, a first index `m`, and the outputs before and after them.
    ∀ (l : List Transaction) (m : Nat) (before out : BodyOutput fork),
      -- The block state of `before` has the property `P`.
      (∀ b item, FoldVisits (fun before (tx, index) => applyBodyTransaction env index before tx)
        before (l.zipIdx m) b item → T b.body.blockState item.1) →
      P before.body.blockState →
      -- The position of the builder of `before` is at most `m`.
      before.body.accessListBuilder.blockAccessIndex.toNat ≤ m →
      -- The index `m + l.length`, one past the last, is less than 2^32.
      m + l.length < 2 ^ 32 →
      -- The transactions run in order from `before`, at the indices from `m`, and give `out`.
      (l.zipIdx m).foldlM (fun before (tx, index) => applyBodyTransaction env index before tx)
        before = .ok out →
      -- The block state of `out` has the property `P`.
      P out.body.blockState ∧
        -- The block state of `out` keeps each wipe of the block state of `before`.
        ClearsLe before.body.blockState out.body.blockState ∧
        -- If `W` allows each wipe of `out`, a builder that followed the block still follows it.
        (WipesIn W out.body.blockState → before.body.accessListBuilder.Tracks base
          before.body.blockState →
          out.body.accessListBuilder.Tracks base out.body.blockState) ∧
        -- The position of the builder of `out` is at most `m + l.length`.
        out.body.accessListBuilder.blockAccessIndex.toNat ≤ m + l.length
  | [], m, before, out, _, hP, hindex, _, hfold => by
    simp only [List.zipIdx_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hfold
    subst hfold
    exact ⟨hP, fun _ h => h, fun _ h => h, by simpa using hindex⟩
  | tx :: l, m, before, out, hT, hP, hindex, hlength, hfold => by
    rw [List.zipIdx_cons, List.foldlM_cons, bind_ok_iff] at hfold
    obtain ⟨next, hnext, hrest⟩ := hfold
    have hstep := hnext
    have hTx := hT before (tx, m) ⟨[], _, rfl, rfl⟩
    have hm : m + 1 < 2 ^ 32 := by simp only [List.length_cons] at hlength; omega
    have hlt : before.body.accessListBuilder.blockAccessIndex < UInt32.ofNat (m + 1) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hm]
      omega
    -- A transaction with one call and a frame transaction both join the body at position m + 1.
    have hjoin : P next.body.blockState ∧
        ClearsLe (before.body.beginBlockAccessIndex (UInt32.ofNat (m + 1))).blockState
          next.body.blockState ∧
        (WipesIn W next.body.blockState →
          (before.body.beginBlockAccessIndex (UInt32.ofNat (m + 1))).accessListBuilder.Tracks base
            (before.body.beginBlockAccessIndex (UInt32.ofNat (m + 1))).blockState →
          next.body.accessListBuilder.Tracks base next.body.blockState) ∧
        next.body.accessListBuilder.blockAccessIndex =
          (before.body.beginBlockAccessIndex
            (UInt32.ofNat (m + 1))).accessListBuilder.blockAccessIndex := by
      rcases applyBodyTransaction_cases hnext with ⟨-, hnext⟩ | ⟨frame, rfl, -, hnext⟩
      · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hnext
        exact BodyState.joinCall_keeps
          (hkeep.transaction _ _ _ _ _ hP hTx txRun.includedOk txRun.outOk) txRun.bodyOk
      · obtain ⟨included, run, hIncluded, hRun, hJoin, -⟩ := applyFrameTransaction_eq_ok hnext
        exact BodyState.joinCall_keeps
          (hkeep.frameTransaction _ _ _ _ _ hP hTx hIncluded hRun) hJoin
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hjoin
    have hnext : next.body.accessListBuilder.blockAccessIndex.toNat ≤ m + 1 := by
      rw [h₄]
      show (UInt32.ofNat (m + 1)).toNat ≤ m + 1
      rw [UInt32.toNat_ofNat_of_lt' hm]
      exact Nat.le_refl _
    obtain ⟨r₁, r₂, r₃, r₄⟩ := applyTransactions_tracks hkeep l (m + 1) next out
      (fun b item ⟨pre, post, hl, hpre⟩ => hT b item ⟨(tx, m) :: pre, post, by
        rw [List.zipIdx_cons, hl]; rfl, by
        rw [List.foldlM_cons, hstep]
        exact hpre⟩) h₁ hnext
      (by simp only [List.length_cons] at hlength; omega) hrest
    simp only [List.length_cons]
    exact ⟨r₁, h₂.trans r₂, fun hwipes h =>
      r₃ hwipes (h₃ (hwipes.of_clearsLe r₂) (BodyState.tracks_beginBlockAccessIndex h hlt)),
        by omega⟩

/-- The calls to the request contracts keep the property and the builder. -/
private theorem readRequests_tracks {env : BlockEnvironment fork} {P : BlockState → Prop}
    {W : Address → Prop} {base : BlockState} {body body' : BodyState}
    {requests : List ByteArray}
    -- The condition `T` that a transaction may need of the block state where it runs.
    {T : BlockState → Transaction → Prop}
    -- The calls of the body keep `P`, and the builder follows each call whose wipes `W` allows.
    (hkeep : KeepsFollowable env P W T)
    -- The block state of `body` has the property `P`.
    (hP : P body.blockState)
    -- The calls to the request contracts run from `body`, give `body'` and the lists `requests`.
    (hread : readRequests env body = .ok { body := body', requestLists := requests }) :
    -- The block state of `body'` has the property `P`.
    P body'.blockState ∧
      -- The block state of `body'` keeps each wipe of the block state of `body`.
      ClearsLe body.blockState body'.blockState ∧
      -- If `W` allows each wipe of `body'`, a builder that followed the block still follows it.
      (WipesIn W body'.blockState → body.accessListBuilder.Tracks base body.blockState →
        body'.accessListBuilder.Tracks base body'.blockState) := by
  by_cases hPectra : .pectra ≤ fork
  · rw [readRequests_of_pectra hPectra] at hread
    refine foldlM_ok_invariant
      (fun s : RequestsOutput => P s.body.blockState ∧ ClearsLe body.blockState
        s.body.blockState ∧
        (WipesIn W s.body.blockState → body.accessListBuilder.Tracks base body.blockState →
          s.body.accessListBuilder.Tracks base s.body.blockState))
      (fun s c s' hs hs' => ?_) ⟨hP, fun _ h => h, fun _ h => h⟩ hread
    obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hs'
    obtain ⟨h₁, h₂, h₃, -⟩ :=
      BodyState.joinCall_keeps (hkeep.systemCall _ _ _ _ hs.1 (checkedSystemCall_ok hOut).2.1) hJoin
    exact ⟨h₁, hs.2.1.trans h₂, fun hwipes h => h₃ hwipes (hs.2.2 (hwipes.of_clearsLe h₂) h)⟩
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hPectra)] at hread
    cases hread
    exact ⟨hP, fun _ h => h, fun _ h => h⟩

/-- A block state reads each account and word as it did after a step that wrote nothing.

It keeps each wipe too. -/
private theorem runAsTransaction_pure {block block' : BlockState}
    (h : runAsTransaction block (fun tx => .ok tx) = .ok block') :
    (∀ address, (TransactionState.ofBlock block').getAccount address =
      (TransactionState.ofBlock block).getAccount address) ∧
    (∀ address key, (TransactionState.ofBlock block').getStorage address key =
      (TransactionState.ofBlock block).getStorage address key) ∧
    ClearsLe block block' := by
  obtain ⟨tx, htx, rfl⟩ := runAsTransaction_eq_ok h
  cases htx
  exact ⟨State.TransactionState.getAccount_ofBlock_incorporateTxIntoBlock _,
    State.TransactionState.getStorage_incorporateTxIntoBlock _,
    fun _ hmem => mem_storageClears_incorporateTxIntoBlock.mpr (.inr hmem)⟩

/-- Each transaction of a body that starts from `start` has `T` of the block state where it runs.

From Paris no DAO transfer runs, so the system calls run first from `start`. -/
def TransactionsMeet (env : BlockEnvironment fork) (block : Block fork Transaction)
    (start : BlockState) (T : BlockState → Transaction → Prop) : Prop :=
  ∀ body, startSystemCalls env block.header.parentHash (.init start) = .ok body →
    ∀ before item, FoldVisits (fun before (tx, index) => applyBodyTransaction env index before tx)
      ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before item →
      T before.body.blockState item.1

/-- From Dencun, the builder at the end of a body follows the block from its start. -/
theorem applyBody_tracks
    -- The chain configuration, the environment, the block, the start state and the output.
    {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The calls of the body keep a property of block states.
    --
    -- The builder follows each call whose wipes `W` allows.
    {P : BlockState → Prop} {W : Address → Prop} {T : BlockState → Transaction → Prop}
    (hDencun : .dencun ≤ fork)
    (hkeep : KeepsFollowable env P W T)
    -- Each transaction has `T` of the block state where the body runs it.
    (htx : TransactionsMeet env block start T)
    -- The start has that property.
    (hstart : P start)
    -- The block has fewer than 2^32 - 1 transactions, so each position fits in 32 bits.
    (hlength : block.transactions.length < 2 ^ 32 - 1)
    -- The body of `block` runs on `start` and gives `output`.
    (h : applyBody config env block start = .ok output)
    -- `W` holds at each address whose storage the body wiped.
    (hwipes : ∀ address ∈ output.block.storageClears, W address) :
    -- The builder of the output follows each field from `start` to the block state of `output`.
    output.body.accessListBuilder.Tracks start output.block := by
  have hParis : Fork.paris ≤ fork := Nat.le_trans (by decide) hDencun
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- From Paris the DAO transfer keeps the block state at the start.
  have hState : run.transferred = start :=
    (Except.ok.inj ((daoTransfer_of_paris_le hParis).symm.trans run.transferredOk)).symm
  have hBody := run.startedOk
  rw [hState] at hBody
  -- The system calls run at position 0.
  obtain ⟨hP₁, -, hT₁, hI₁⟩ := startSystemCalls_tracks (base := start) hkeep hstart hBody
  -- The transactions run at the positions 1 to n.
  obtain ⟨hP₂, hC₂, hT₂, hI₂⟩ := applyTransactions_tracks (base := start) hkeep
    block.transactions 0 ⟨run.started, .zero, 0, [], [], []⟩ run.txs (htx run.started hBody)
    hP₁
    (by rw [hI₁]; exact Nat.le_refl _) (by omega) run.txsOk
  -- The withdrawals and the requests run at position n + 1.
  have hn : block.transactions.length + 1 < 2 ^ 32 := by omega
  have hlt : run.txs.body.accessListBuilder.blockAccessIndex < UInt32.ofNat
    (block.transactions.length + 1) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hn]
    omega
  have hW' : P run.withdrawn.blockState ∧ ClearsLe run.txs.body.blockState run.withdrawn.blockState
    ∧
      (WipesIn W run.withdrawn.blockState →
        (run.txs.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))).accessListBuilder.Tracks start
          (run.txs.body.beginBlockAccessIndex
            (UInt32.ofNat (block.transactions.length + 1))).blockState →
        run.withdrawn.accessListBuilder.Tracks start run.withdrawn.blockState) := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := run.withdrawnOk hShapella
      obtain ⟨h₁, h₂, h₃, -⟩ :=
        BodyState.joinCall_keeps (body := run.txs.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1)))
          (hkeep.withdrawals _ _ _ hP₂ hTx) hJoin
      exact ⟨h₁, h₂, h₃⟩
    · rw [run.withdrawnBefore hShapella]
      exact ⟨hP₂, fun _ h => h, fun _ h => h⟩
  have hR : ClearsLe run.withdrawn.blockState run.requested.blockState ∧
      (WipesIn W run.requested.blockState → run.withdrawn.accessListBuilder.Tracks start
        run.withdrawn.blockState →
        run.requested.accessListBuilder.Tracks start run.requested.blockState) := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok run.requestedOk
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      exact (readRequests_tracks hkeep hW'.1 ((readRequests_of_pectra hp).trans hRead)).2
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact ⟨fun _ h => h, fun _ h => h⟩
  -- From Paris the rewards write nothing.
  have hRewards := run.rewardedOk
  simp only [payRewards_of_paris_le hParis] at hRewards
  obtain ⟨hacc, hsto, hclears⟩ := runAsTransaction_pure hRewards
  -- Each block state of the body has its wipes among those at the end, which `W` allows.
  have w₄ : WipesIn W run.requested.blockState := WipesIn.of_clearsLe hwipes hclears
  have w₃ : WipesIn W run.withdrawn.blockState := w₄.of_clearsLe hR.1
  have w₂ : WipesIn W run.txs.body.blockState := w₃.of_clearsLe hW'.2.1
  have w₁ : WipesIn W run.started.blockState := w₂.of_clearsLe hC₂
  have t₂ := hT₂ w₂ (hT₁ w₁ (AccessListBuilder.Tracks.init start))
  -- The builder of the output is the builder after the requests.
  exact (hR.2 w₄ (hW'.2.2 w₃ (BodyState.tracks_beginBlockAccessIndex t₂ hlt))).congr hacc hsto

/-- From Glamsterdam, the list that a block commits to rebuilds the state after the block. -/
theorem stateTransition_rebuild {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} {P : BlockState → Prop} {W : Address → Prop}
    {T : BlockState → Transaction → Prop}
    (hFork : .glamsterdam ≤ fork)
    -- The calls of the body keep `P`, and the builder follows each call whose wipes `W` allows.
    (hkeep : ∀ hashes, recentHashes chain.recent = .ok hashes →
      KeepsFollowable (blockEnvironment chain.config hashes block.header none
          chain.verifiers) P W T)
    -- Each transaction has `T` of the block state where the body runs it.
    (htx : ∀ hashes, recentHashes chain.recent = .ok hashes →
      TransactionsMeet (blockEnvironment chain.config hashes block.header none
          chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ T)
    -- The state before the block has that property.
    (hstart : P ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- `W` holds at each address whose storage the body wipes, by a creation or a SELFDESTRUCT.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, W address)
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- Take an address; an account missing from a state reads as the empty account.
      ∀ address,
        -- The balance after the block is its last change in the list, or else its balance before.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
          output.body.accessListBuilder.build.balanceAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance ∧
        -- The 64-bit nonce after is its last change in the list, or else its 64-bit nonce before.
        UInt64.ofNat ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          output.body.accessListBuilder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce) ∧
        -- The code hash after is that of its last code change in the list, or else its hash before.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
          output.body.accessListBuilder.build.codeHashAfter address
            ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∧
        -- Each word of storage after is its last change in the list, or else its word before.
        ∀ key, post.getStorage address key =
          output.body.accessListBuilder.build.storageAfter address key
            (chain.state.getStorage address key) := by
  -- The checks of the block bound its transactions, so each position fits in 32 bits.
  have hlength := length_transactions_lt_of_stateTransition (Nat.le_trans (by decide) hFork) h
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hOutput, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨value, hValue, hHash⟩ := applyBody_accessListHash hOutput hFork
  rw [accessListHash_of_outputChecks hFork run.outputChecksOk] at hValue
  -- The state after the block is the state that the output of its body gives.
  dsimp only [StateTransitionRun.result, BodyResult.postState]
  -- Name the output of the body, as the rest of the proof reads it.
  generalize run.body.output = output at hOutput hHash ⊢
  cases hValue
  -- SELFDESTRUCT deletes the account before Glamsterdam, and clears it from then.
  have hT := applyBody_tracks (Nat.le_trans (by decide) hFork) (hkeep hashes hHashes)
    (htx hashes hHashes) hstart hlength hOutput (hwipes hashes output hHashes hOutput)
  refine ⟨hashes, output, hHashes, hOutput, hHash, fun address => ?_⟩
  -- So an empty account counts as none, as a missing account reads as the empty one.
  have hacc : (output.block.applyChanges.getAccountOptional address).getD EMPTY_ACCOUNT =
      (TransactionState.ofBlock output.block).getAccount address := by
    rw [BlockState.getAccountOptional_applyChanges]
    rfl
  refine ⟨?_, ?_, ?_, fun key => ?_⟩
  · rw [hacc]
    exact hT.balance_build address
  -- A corollary drops the 64-bit cast where nonces stay at most 2^64 - 1, a bound the block keeps.
  · rw [hacc]
    exact hT.nonce_build address
  · rw [hacc]
    exact hT.codeHash_build address
  · rw [BlockState.getStorage_applyChanges]
    exact hT.storage_build address key

end EthLib.Execution.Blocks
