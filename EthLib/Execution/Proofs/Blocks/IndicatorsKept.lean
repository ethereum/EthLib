module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Transactions.IndicatorsKept

/-!
# Proofs: a block keeps each account at an indicator of EIP-7851

From Cancun, a block keeps each account that holds an indicator of EIP-7851.

Its system calls are messages, and its withdrawals change only balances.

Each transaction and each frame transaction keeps the indicators.

Each code under the hash of an indicator must be an indicator before the block.

The block keeps that, when no frame outputs a code that collides with an indicator.

No authorization may store a code under the hash of one either.

Then an account that holds an indicator before the block has its key disabled after it.

So does an account whose key is disabled, where its code is under the hash of that code.

SETSELFDELEGATE may change the delegate of such an account, never its marker.

Along a run of blocks, only the state before the first block must hold indicators as such.

So an indicator once held stays held, and the key stays disabled, block after block.

[EIP-7851][eip7851] makes a disabled key final.

[eip7851]: https://github.com/ethereum/EIPs/blob/3e077bf4a72708a04cf0afeb98eabf66eeabe190/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState State StateError TransactionState)
open EthLib.Execution.Transactions (AuthorizationsApart CallAll EcdsaDisabled IndicatorsNotEmpty
  checkFrameInclusion checkInclusion processTransaction
  IndicatorsStored Transaction holdsIndicator_modifyState holdsIndicator_of_eq
  keepsIndicators_ofFrame)

variable {fork : Fork}

/-! ## Steps outside the messages -/

/-- A state that joins its block keeps each indicator. -/
private theorem holdsIndicator_incorporate {tx : TransactionState} {address : Address}
    (holds : HoldsIndicator tx address) :
    HoldsIndicator (.ofBlock tx.incorporateTxIntoBlock.parent) address :=
  holdsIndicator_of_eq (by rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock])
    (TransactionState.getCode_incorporateTxIntoBlock tx) holds

/-- A state that joins a body keeps each indicator. -/
private theorem holdsIndicator_join {body body' : BodyState} {tx : TransactionState}
    {address : Address} (hj : body.join tx = .ok body') (holds : HoldsIndicator tx address) :
    HoldsIndicator (.ofBlock body'.block) address := by
  unfold BodyState.join at hj
  obtain ⟨builder, -, hj⟩ := bind_ok_iff.mp hj
  cases hj
  exact holdsIndicator_incorporate holds

/-! ## The system calls -/

/-- A call with no authorization keeps each indicator.

Its state must have no pending code hash. -/
private theorem holdsIndicator_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (nonempty : IndicatorsNotEmpty) {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {output : Transactions.CallOutput}
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate []
      paid = .ok output) (call : message.target ≠ none)
    (hpending : state.pendingCode = ∅) {address : Address} (holds : HoldsIndicator state address) :
    HoldsIndicator output.state address := by
  rw [Transactions.processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    -- A halt before the first frame only records reads.
    · cases h
      exact holds
  rename_i first hfirst
  have valid1 : Transactions.PendingCodesValid first.state :=
    Transactions.pendingCodesValid_of_pendingCode_eq_empty
      ((Transactions.pendingCode_prepareFirstFrame hfirst).trans hpending)
  cases htgt : message.target with
  | none => exact absurd htgt call
  | some target =>
    rw [htgt] at h
    -- With no authorization, the first frame only records reads.
    have keeps : KeepsIndicators state first.state := by
      obtain ⟨done, hdone, s1, _, code, hs1, -, -, hframe⟩ :=
        Transactions.prepareFirstFrame_call_eq_ok htgt hfirst
      cases hdone
      have h1 : KeepsIndicators state s1 := by
        rw [hs1]
        split
        · exact fun a ha => ha
        · exact .refl _
      rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
      · exact fun a ha => h1 a ha
      · exact fun a ha => h1 a ha
    obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    exact keepsIndicators_ofFrame (keepsIndicators_processMessage nonempty hrun)
      (pendingCodesValid_processMessage hrun valid1) address (keeps address holds)

/-- A system call keeps each indicator. -/
private theorem holdsIndicator_systemCall (nonempty : IndicatorsNotEmpty)
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (h : systemCall env block target data = .ok out)
    {address : Address} (holds : HoldsIndicator (.ofBlock block) address) :
    HoldsIndicator out.state address := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact holdsIndicator_processMessageCall nonempty hcall (by simp [systemMessage]) rfl holds

/-! ## The codes under the hashes of indicators -/

/-- No frame of a system call outputs a code that collides with an indicator of EIP-7851.

It runs with the gas meter of its fork.

It is an assumption on Keccak-256: it fails only for an explicit collision. -/
def SystemCallOutputsApart (env : BlockEnvironment fork) (block : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  (fork < .glamsterdam → CallAll (Meter := Nat) (fun reached => IndicatorsApartFrom reached.output)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅) ∧
  (.glamsterdam ≤ fork →
    CallAll (Meter := StateGasMeter) (fun reached => IndicatorsApartFrom reached.output)
      env.chainId.toNat (systemMessage env target data) (.ofBlock block)
      (systemSubstate env target) [] ∅)

/-- No system call and no transaction of a body outputs or sets a code colliding with an indicator.

Each of them runs from the block state where the body runs it.

No frame outputs a code that collides with an indicator of EIP-7851.

No authorization of EIP-7702 stores a code under the hash of such an indicator.

Each is an assumption on Keccak-256: it fails only for an explicit collision. -/
def BodyOutputsApart (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop :=
  ∀ state, daoTransfer config fork block.header.number start = .ok state →
    -- The calls run after the nonces of EIP-8253.
    ∀ bumped, bumpBody env (.init state) = .ok bumped →
    -- From Dencun, the call to the beacon roots contract.
    (∀ hDencun : .dencun ≤ fork, SystemCallOutputsApart env bumped.block BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩) ∧
    -- From Pectra, the call to the history storage contract, from the body after the first call.
    (∀ mid : BodyState, (∀ hDencun : .dencun ≤ fork, ∃ out,
        systemCall env bumped.block BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
          bumped.join out.state = .ok mid) →
      (¬.dencun ≤ fork → mid = bumped) → .pectra ≤ fork →
      SystemCallOutputsApart env mid.block HISTORY_STORAGE_ADDRESS
        ⟨block.header.parentHash.toArray⟩) ∧
    ∀ body, startSystemCalls env block.header.parentHash (.init state) = .ok body →
      -- Each transaction that is not a frame transaction, from the body before it.
      (∀ before item,
        FoldVisits (fun before (tx, index) => applyBodyTransaction env index before tx)
          ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before item →
        item.1.isFrame = false → ∀ included out,
          checkInclusion env.chainId env before.gas (.ofBlock before.block) item.1 =
            .ok included →
          processTransaction env before.block included item.1 = .ok out →
          AuthorizationsApart item.1.authorizations ∧
            Transactions.TransactionOutputsApart env before.block included item.1 out) ∧
      -- From Hegotá, each frame transaction, from the body before it.
      (∀ before item,
        FoldVisits (fun before (tx, index) => applyBodyTransaction env index before tx)
          ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before item →
        ∀ frame, item.1 = .frame frame → ∀ included,
          checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
            .ok included →
          Transactions.FrameOutputsApart env (included.env frame) included.fees.gasPrice some
            included.state) ∧
      -- From Pectra, each call to a request contract, from the body before it.
      ∀ txs withdrawn, applyTransactions env body block.transactions = .ok txs →
        (∀ hShapella : .shapella ≤ fork, ∃ tx,
          withdrawalState fork txs.body.block (block.withdrawals hShapella) = .ok tx ∧
          (txs.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn) →
        (¬.shapella ≤ fork → withdrawn = txs.body.beginIndex (block.transactions.length + 1)) →
        .pectra ≤ fork → ∀ before contract,
          FoldVisits (readRequest env) (withdrawn, []) (requestContracts fork) before contract →
          SystemCallOutputsApart env before.1.block contract.2 .empty

/-- No system call and no transaction of a block outputs or sets a code colliding with an indicator.

Each of them runs where the block, on top of `chain`, runs it. -/
def BlockOutputsApart (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    BodyOutputsApart chain.config (blockEnvironment chain.config hashes block.header
        chain.parentFork none chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩

/-! ## The steps that keep the indicators stored -/

/-- A state with the same codes keeps the indicators stored. -/
private theorem indicatorsStored_of_getCode {a b : TransactionState}
    (hcode : ∀ codeHash, b.getCode codeHash = a.getCode codeHash)
    (stored : IndicatorsStored a) : IndicatorsStored b :=
  fun delegate code hc => stored delegate code ((hcode _).symm.trans hc)

/-- A state that joins a body keeps the indicators stored. -/
private theorem indicatorsStored_join {body body' : BodyState} {tx : TransactionState}
    (hj : body.join tx = .ok body') (stored : IndicatorsStored tx) :
    IndicatorsStored (.ofBlock body'.block) := by
  unfold BodyState.join at hj
  obtain ⟨builder, -, hj⟩ := bind_ok_iff.mp hj
  cases hj
  exact indicatorsStored_of_getCode (TransactionState.getCode_incorporateTxIntoBlock tx) stored

/-- A system call keeps the indicators stored.

No frame of its run may output a code that collides with an indicator. -/
private theorem indicatorsStored_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out)
    (apart : SystemCallOutputsApart env block target data)
    (stored : IndicatorsStored (.ofBlock block)) : IndicatorsStored out.state := by
  -- It is a call, so it runs the code of an account.
  have creates : (systemMessage env target data).target = none →
      (systemMessage env target data).codeAddress = none := fun hnone => by
    simp [systemMessage] at hnone
  have auths : AuthorizationsApart [] := fun _ hmem => absurd hmem List.not_mem_nil
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact Transactions.indicatorsStored_processMessageCall creates hcall auths (apart.2 hglam)
      stored
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact Transactions.indicatorsStored_processMessageCall creates hcall auths
      (apart.1 (Nat.lt_of_not_le hglam)) stored

/-! ## The body and the block -/

/-- The rewards of a block keep every code. -/
private theorem getCode_payRewards {tx tx' : TransactionState} {coinbase : Address}
    {number : Nat} {ommers : List (Address × Nat)}
    (h : payRewards fork tx coinbase number ommers = .ok tx') : tx'.getCode = tx.getCode := by
  -- The rewards change only balances.
  unfold payRewards at h
  split at h
  · cases h
    rfl
  · obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    refine (foldlM_ok_rel (fun a b : TransactionState => b.getCode = a.getCode) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) (fun _ _ _ hstep => TransactionState.getCode_modifyState hstep)
      h).trans (TransactionState.getCode_modifyState hmid)

/-- The body of a block keeps the indicators stored, and from Cancun each indicator.

No call may output, and no authorization may store, a code under the hash of an indicator. -/
private theorem applyBody_kept {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output)
    (stored : IndicatorsStored (.ofBlock start))
    (apart : BodyOutputsApart config env block start) :
    IndicatorsStored (.ofBlock output.block) ∧
      (.dencun ≤ fork → KeepsIndicators (.ofBlock start) (.ofBlock output.block)) := by
  -- The indicators stored, and from Cancun those of the start kept.
  let Q : TransactionState → Prop := fun tx =>
    IndicatorsStored tx ∧ (.dencun ≤ fork → KeepsIndicators (.ofBlock start) tx)
  let P : BlockState → Prop := fun b => Q (.ofBlock b)
  have join : ∀ {body body' : BodyState} {tx : TransactionState}, body.join tx = .ok body' →
      Q tx → P body'.block := fun hj q =>
    ⟨indicatorsStored_join hj q.1, fun hfork a ha => holdsIndicator_join hj (q.2 hfork a ha)⟩
  have call : ∀ {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput},
      P b → systemCall env b target data = .ok out →
        SystemCallOutputsApart env b target data → Q out.state := fun hb hout hapart =>
    ⟨indicatorsStored_systemCall hout hapart hb.1, fun hfork a ha =>
      holdsIndicator_systemCall hb.1.notEmpty hout (hb.2 hfork a ha)⟩
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  obtain ⟨bumped, mid, hBump, hFirst, hNoFirst, hSecond, hNoSecond⟩ :=
    startSystemCalls_eq_ok hBody
  obtain ⟨hBeacon, hHistory, hRest⟩ := apart state hState bumped hBump
  obtain ⟨hTxApart, hFrameApart, hRequestApart⟩ := hRest body hBody
  -- From Paris, there is no DAO transfer, and before it the transfer moves only ether.
  have h₀ : P state := by
    by_cases hParis : Fork.paris ≤ fork
    · rw [daoTransfer_of_paris_le hParis] at hState
      cases hState
      exact ⟨stored, fun _ => .refl _⟩
    · refine ⟨?_, fun hfork => absurd (Nat.le_trans (by decide) hfork) hParis⟩
      unfold daoTransfer at hState
      split at hState
      · obtain ⟨tx, hdao, rfl⟩ := runAsTransaction_eq_ok hState
        refine indicatorsStored_of_getCode (TransactionState.getCode_incorporateTxIntoBlock tx)
          (indicatorsStored_of_getCode (fun codeHash => ?_) stored)
        unfold applyDaoFork at hdao
        exact congrFun (foldlM_ok_rel (fun a b : TransactionState => b.getCode = a.getCode)
          (fun _ => rfl) (fun hab hbc => hbc.trans hab)
          (fun _ _ _ hstep => TransactionState.getCode_moveEther hstep) hdao) codeHash
      · cases hState
        exact stored
  -- The system calls at the start.
  have h₁ : P body.block := by
    -- The nonces of EIP-8253 keep every code hash and every code.
    have hbumped : P bumped.block := by
      rcases bumpBody_eq_ok hBump with rfl | ⟨tx, htx, hJoin⟩
      · exact h₀
      · exact join hJoin (bumpNonces_induction (P := Q) h₀
          (fun _ _ _ hp hm => ⟨indicatorsStored_of_getCode
            (congrFun (TransactionState.getCode_modifyState hm)) hp.1, fun hfork a ha =>
              holdsIndicator_modifyState hm (fun _ _ hf => by cases hf; rfl) (hp.2 hfork a ha)⟩)
          htx)
    have hmid : P mid.block := by
      by_cases hfork : .dencun ≤ fork
      · obtain ⟨out, hOut, hJoin⟩ := hFirst hfork
        exact join hJoin (call hbumped hOut (hBeacon hfork))
      · rw [hNoFirst hfork]
        exact hbumped
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact join hJoin (call hmid hOut (hHistory mid hFirst hNoFirst hPectra))
    · rw [hNoSecond hPectra]
      exact hmid
  -- The transactions, each from the block state where the body runs it.
  have h₂ : P txs.body.block := by
    rw [applyTransactions_unfold] at hTxs
    refine foldlM_ok_invariant_of_visits (fun before : BodyOutput fork => P before.body.block)
      (fun before item after visits hb hstep => ?_) h₁ hTxs
    obtain ⟨tx, index⟩ := item
    rcases applyBodyTransaction_cases hstep with ⟨plain, hstep⟩ | ⟨frame, rfl, -, hstep⟩
    · obtain ⟨run, rfl⟩ := applyTransaction_steps hstep
      obtain ⟨hauths, houtputs⟩ :=
        hTxApart before (tx, index) visits plain run.included run.out run.includedOk run.outOk
      exact join run.bodyOk
        ⟨Transactions.processTransaction_indicatorsStored run.outOk hauths houtputs hb.1,
          fun hfork a ha => Transactions.processTransaction_holdsIndicator hfork run.outOk hb.1
            hauths (hb.2 hfork a ha)⟩
    · -- A frame transaction runs from the state that its checks read.
      obtain ⟨included, out, hi, ho, hJoin, -⟩ := applyFrameTransaction_eq_ok hstep
      obtain ⟨hw, hp⟩ := Transactions.checkFrameInclusion_sameWrites hi
      exact join hJoin ⟨Transactions.processFrameTransaction_indicatorsStored
        (hFrameApart before (Transaction.frame frame, index) visits frame rfl included hi)
        (indicatorsStored_of_getCode (hw.getCode hp) hb.1) ho, fun hfork a ha =>
          Transactions.processFrameTransaction_holdsIndicator (hb.2 hfork a ha) hb.1.notEmpty hi
            ho⟩
  -- The withdrawals change only balances.
  have h₃ : P withdrawn.block := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
      refine join hJoin (foldlM_ok_rel (fun a b => Q a → Q b) (fun _ h => h)
        (fun hab hbc h => hbc (hab h))
        (fun _ _ _ hstep h => ⟨indicatorsStored_of_getCode
          (congrFun (TransactionState.getCode_modifyState hstep)) h.1, fun hfork a ha =>
            holdsIndicator_modifyState hstep (fun _ _ hc => by rw [Account.credit_frame hc])
              (h.2 hfork a ha)⟩) hTx h₂)
    · rw [hNotW hShapella]
      exact h₂
  -- The requests are system calls.
  have h₄ : P requested.block := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      obtain ⟨rfl, -⟩ := Prod.mk.inj hResult
      refine foldlM_ok_invariant_of_visits (fun s : BodyState × List ByteArray => P s.1.block)
        (fun s contract s' visits hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact join hJoin (call hs (checkedSystemCall_ok hOut).2.1
        (hRequestApart txs withdrawn hTxs hW hNotW hp s contract visits))
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (hNoPectra hp)
      exact h₃
  -- The rewards change only balances, and from Paris they write nothing.
  obtain ⟨tx, htx, hblock⟩ := runAsTransaction_eq_ok hRewards
  rw [hblock]
  refine ⟨indicatorsStored_of_getCode (TransactionState.getCode_incorporateTxIntoBlock _)
    (indicatorsStored_of_getCode (congrFun (getCode_payRewards htx)) h₄.1), fun hfork a ha => ?_⟩
  rw [payRewards_of_paris_le (Nat.le_trans (by decide) hfork)] at htx
  cases htx
  exact holdsIndicator_incorporate (h₄.2 hfork a ha)

/-- From Cancun, the body of a block keeps each account that holds an indicator of EIP-7851.

Each code under the hash of an indicator must be an indicator at the start of the body.

No frame may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem applyBody_holdsIndicator (hfork : .dencun ≤ fork) {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (h : applyBody config env block start = .ok output)
    (stored : IndicatorsStored (.ofBlock start)) (apart : BodyOutputsApart config env block start)
    {address : Address} (holds : HoldsIndicator (.ofBlock start) address) :
    HoldsIndicator (.ofBlock output.block) address :=
  (applyBody_kept h stored apart).2 hfork address holds

/-- The body of a block keeps each code under the hash of an indicator an indicator.

No frame may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem applyBody_indicatorsStored {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (h : applyBody config env block start = .ok output)
    (stored : IndicatorsStored (.ofBlock start))
    (apart : BodyOutputsApart config env block start) :
    IndicatorsStored (.ofBlock output.block) :=
  (applyBody_kept h stored apart).1

/-- The state after a block reads each code as the block state that it applies. -/
private theorem getCode_ofBlock_applyChanges (block : BlockState) (codeHash : Hash32) :
    (TransactionState.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩).getCode codeHash =
      (TransactionState.ofBlock block).getCode codeHash := by
  have e : (TransactionState.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩).getCode codeHash =
      block.applyChanges.getCode codeHash := by
    simp only [TransactionState.getCode, TransactionState.ofBlock]
    split
    · rename_i empty
      simp [State.getCode, empty]
    · rfl
  rw [e]
  exact State.BlockState.getCode_applyChanges _ _

/-- From Cancun, a block keeps each account that holds an indicator of EIP-7851.

Each code under the hash of an indicator must be an indicator before the block.

No frame may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem stateTransition_holdsIndicator (hfork : .dencun ≤ fork) {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post)
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : BlockOutputsApart chain block) {address : Address}
    (holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    HoldsIndicator (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) address := by
  obtain ⟨-, -, hashes, output, _, hhashes, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  obtain ⟨delegate, hhash, code, hcode⟩ :=
    applyBody_holdsIndicator hfork hbody stored (apart hashes hhashes) holds
  refine ⟨delegate, ?_, code, (getCode_ofBlock_applyChanges _ _).trans hcode⟩
  rw [State.BlockState.getAccount_applyChanges output.block address]
  exact hhash

/-- A block keeps each code under the hash of an indicator an indicator.

No frame may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem stateTransition_indicatorsStored {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post)
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : BlockOutputsApart chain block) :
    IndicatorsStored (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) := by
  obtain ⟨-, -, hashes, output, _, hhashes, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  exact indicatorsStored_of_getCode (getCode_ofBlock_applyChanges _)
    (applyBody_indicatorsStored hbody stored (apart hashes hhashes))

/-- From Cancun, an account that holds an indicator before a block has its key disabled after it.

Each code under the hash of an indicator must be an indicator before the block.

No frame may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem stateTransition_ecdsaDisabled (hfork : .dencun ≤ fork) {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post)
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : BlockOutputsApart chain block) {address : Address}
    (holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    EcdsaDisabled (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) address :=
  .of_holdsIndicator (stateTransition_holdsIndicator hfork h stored apart holds)
    (stateTransition_indicatorsStored h stored apart)

/-- A code with the marker of EIP-7851 and 23 bytes is the indicator of some delegate. -/
private theorem eq_ecdsaDisabledIndicator {code : ByteArray}
    (h : isEcdsaDisabledDelegation code = true) :
    ∃ delegate, code = ecdsaDisabledIndicator delegate := by
  simp only [isEcdsaDisabledDelegation, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsize, hmark⟩ := h
  refine ⟨⟨(code.extract 3 23).data, by simp [hsize, DELEGATION_SIZE]⟩, ?_⟩
  -- The code is its marker, then its last 20 bytes.
  have split : code = code.extract 0 3 ++ code.extract 3 23 := by
    rw [ByteArray.extract_append_extract]
    show code = code.extract 0 23
    rw [show (23 : Nat) = code.size by rw [hsize, DELEGATION_SIZE]]
    exact ByteArray.extract_zero_size.symm
  rw [ecdsaDisabledIndicator, ← hmark]
  exact split

/-- From Cancun, a key disabled before a block stays disabled after it.

The state before the block must keep the code of the account under the hash of that code.

Each code under the hash of an indicator must be an indicator before the block.

No frame may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem stateTransition_ecdsaDisabled_of_ecdsaDisabled (hfork : .dencun ≤ fork)
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post)
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : BlockOutputsApart chain block) {address : Address}
    (hashed : ∀ code, (TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getCode
        ((TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getAccount address).codeHash =
          .ok code →
      ((TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getAccount address).codeHash =
        Cryptography.Hash.Keccak.keccak256 code)
    (disabled : EcdsaDisabled (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    EcdsaDisabled (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) address := by
  obtain ⟨code, hcode, hind⟩ := disabled
  obtain ⟨delegate, rfl⟩ := eq_ecdsaDisabledIndicator hind
  -- The account holds the code under its hash, so it holds an indicator.
  have holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address :=
    ⟨delegate, hashed _ hcode, _, hashed _ hcode ▸ hcode⟩
  exact stateTransition_ecdsaDisabled hfork h stored apart holds

/-! ## A run of blocks -/

/-- `P` holds of the chain before each block of `blocks`, and of the chain after the last block.

The chain after a block whose transition passes is the chain with that block added.

Past a block whose transition fails, nothing is claimed. -/
def HoldsAlong (P : BlockChain → Prop) :
    BlockChain → List ((fork : Fork) × Block fork Transaction) → Prop
  | chain, [] => P chain
  | chain, ⟨_, block⟩ :: rest => P chain ∧ ∀ checkSeal post,
      stateTransition chain block checkSeal = .ok post →
        HoldsAlong P (chain.addBlock block post) rest

/-- Two properties along a run of blocks give a third, where each chain with both has it. -/
theorem HoldsAlong.imp₂ {P Q R : BlockChain → Prop} (imp : ∀ chain, P chain → Q chain → R chain) :
    ∀ {chain : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)},
      HoldsAlong P chain blocks → HoldsAlong Q chain blocks → HoldsAlong R chain blocks
  | chain, [], hp, hq => imp chain hp hq
  | _, ⟨_, _⟩ :: _, hp, hq =>
    ⟨imp _ hp.1 hq.1, fun checkSeal post h => HoldsAlong.imp₂ imp (hp.2 checkSeal post h)
      (hq.2 checkSeal post h)⟩

/-- No block of a run outputs or sets a code colliding with an indicator, on the chain before it.

The chain before each later block is the chain after the block before it.

Past a block whose transition fails, nothing is asked. -/
def RunOutputsApart : BlockChain → List ((fork : Fork) × Block fork Transaction) → Prop
  | _, [] => True
  | chain, ⟨_, block⟩ :: rest => BlockOutputsApart chain block ∧ ∀ checkSeal post,
      stateTransition chain block checkSeal = .ok post →
        RunOutputsApart (chain.addBlock block post) rest

/-- A run of blocks keeps each code under the hash of an indicator an indicator.

No frame of a block may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem holdsAlong_indicatorsStored {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : RunOutputsApart chain blocks) :
    HoldsAlong (fun chain => IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) chain
      blocks := by
  induction blocks generalizing chain with
  | nil => exact stored
  | cons entry rest ih =>
    obtain ⟨fork, block⟩ := entry
    obtain ⟨here, later⟩ := apart
    exact ⟨stored, fun checkSeal post h =>
      ih (stateTransition_indicatorsStored h stored here) (later checkSeal post h)⟩

/-- From Cancun, a run of blocks keeps each account that holds an indicator of EIP-7851.

Each code under the hash of an indicator must be an indicator before the first block.

No frame of a block may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem holdsAlong_holdsIndicator {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    (cancun : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : RunOutputsApart chain blocks) {address : Address}
    (holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    HoldsAlong (fun chain => HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) chain
      blocks := by
  induction blocks generalizing chain with
  | nil => exact holds
  | cons entry rest ih =>
    obtain ⟨fork, block⟩ := entry
    obtain ⟨here, later⟩ := apart
    have hfork : .dencun ≤ fork := cancun _ List.mem_cons_self
    exact ⟨holds, fun checkSeal post h =>
      ih (fun e he => cancun e (List.mem_cons_of_mem _ he))
        (stateTransition_indicatorsStored h stored here) (later checkSeal post h)
        (stateTransition_holdsIndicator hfork h stored here holds)⟩

/-- From Cancun, an account that holds an indicator keeps its key disabled along a run of blocks.

Each code under the hash of an indicator must be an indicator before the first block.

No frame of a block may output a code that collides with an indicator.

No authorization may store a code under the hash of one. -/
theorem holdsAlong_ecdsaDisabled {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    (cancun : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    (stored : IndicatorsStored (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩))
    (apart : RunOutputsApart chain blocks) {address : Address}
    (holds : HoldsIndicator (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    HoldsAlong (fun chain => EcdsaDisabled (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) chain
      blocks :=
  HoldsAlong.imp₂ (fun _ held kept => .of_holdsIndicator held kept)
    (holdsAlong_holdsIndicator cancun stored apart holds) (holdsAlong_indicatorsStored stored apart)

end EthLib.Execution.Blocks
