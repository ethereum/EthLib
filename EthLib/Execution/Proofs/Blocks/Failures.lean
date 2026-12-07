module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the errors with which a block fails

A result meets a property on its errors when each error that it fails with has the property.

The transition of a block fails only with errors of a property when its body does.

The property must also hold for the other errors of the block, and for the abort from Hegotá on.

The steps outside the transactions fail only with the state errors that their parts give.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions (Transaction baseFeeOf blobGasPriceOf checkInclusion
  checkFrameInclusion processTransaction processFrameTransaction)

variable {fork : Fork}

/-! ## Results whose errors meet a property -/

/-- An abort meets the property when each of its errors does, as an abort. -/
theorem ErrorsMeet.aborted {α : Type} {P : BlockError → Prop} {x : Except EvmError α}
    (h : ∀ e, x = .error e → P (.aborted e)) : ErrorsMeet P (x.mapError .aborted) :=
  ErrorsMeet.mapError h

/-- A step on a block state meets the property when each of its errors does, as a state error. -/
theorem ErrorsMeet.onBlock {P : BlockError → Prop} {block : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (h : ∀ e, step (.ofBlock block) = .error e → P (.state e)) :
    ErrorsMeet P (onBlock block step) :=
  ErrorsMeet.bind (ErrorsMeet.mapError h) fun _ _ => ErrorsMeet.pure _

/-- The first failure of a list of checks is one of their errors. -/
theorem errorsMeet_firstFailure {P : BlockError → Prop} :
    ∀ (l : List (Bool × BlockError)), (∀ x ∈ l, P x.2) → ErrorsMeet P (firstFailure l)
  | [], _ => ErrorsMeet.ok _
  | (b, e) :: rest, h => by
    unfold firstFailure
    split
    · exact errorsMeet_firstFailure rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    · exact ErrorsMeet.error (h (b, e) List.mem_cons_self)

/-! ## The checks of a block -/

/-- Whether an error of a block is no abort, no state error and no failed system call.

Nor is it a transaction kept out of the block. -/
private def Plain (e : BlockError) : Prop :=
  (∀ error, e ≠ .aborted error) ∧ (∀ error, e ≠ .state error) ∧
    (∀ address error, e ≠ .systemCallFailed address error) ∧
    ∀ index error, e ≠ .invalidTransaction index error

/-- The checks of a header against its parent fail with no abort, state error or failed call.

Nor do they keep a transaction out. -/
private theorem plain_headerChecks {parentFork : Fork} (hFork : parentFork ≤ fork)
    (parent : Header parentFork) (header : Header fork)
    (schedule : Since .dencun fork BlobSchedule) :
    ∀ x ∈ headerChecks hFork parent header schedule, Plain x.2 := by
  unfold headerChecks
  dsimp only
  simp only [List.forall_mem_append, List.forall_mem_cons]
  and_intros
  all_goals repeat' split
  all_goals simp [Plain]

/-- A check of a header against its parent fails with no abort, state error or failed call.

Nor does it keep a transaction out. -/
private theorem plain_validateHeader {parentFork : Fork} (hFork : parentFork ≤ fork)
    (parent : Header parentFork) (header : Header fork)
    (schedule : Since .dencun fork BlobSchedule) :
    ErrorsMeet Plain (validateHeader hFork parent header schedule) := by
  unfold validateHeader
  refine ErrorsMeet.bind
    (errorsMeet_firstFailure _ (plain_headerChecks hFork parent header schedule)) fun _ _ => ?_
  split
  · exact ErrorsMeet.mapError fun _ _ => ⟨nofun, nofun, nofun, nofun⟩
  · exact ErrorsMeet.pure _

/-- The checks of a block before its body fail with no abort, state error or failed call.

Nor do they keep a transaction out. -/
private theorem plain_checkBlock {config : ChainConfig} {checkSeal : Bool}
    {recent : List RecentBlock} {block : Block fork Transaction} :
    ErrorsMeet Plain (checkBlock config checkSeal recent block) := by
  unfold checkBlock
  refine ErrorsMeet.bind ?_ fun items _ => ?_
  · unfold bodyItems
    exact ErrorsMeet.bind (ErrorsMeet.mapError fun _ _ => ⟨nofun, nofun, nofun, nofun⟩)
      fun _ _ => ErrorsMeet.pure _
  refine ErrorsMeet.bind ?_ fun _ _ => ?_
  · unfold validateBlockSize
    split
    · refine ErrorsMeet.bind (ErrorsMeet.mapError fun _ _ => ⟨nofun, nofun, nofun, nofun⟩)
        fun _ _ => errorsMeet_firstFailure _ ?_
      simp [Plain]
    · exact ErrorsMeet.ok _
  have ommers : ErrorsMeet Plain (if fork < .paris then
      (validateOmmers config checkSeal recent block.header block.ommers).mapError .ommers
    else if block.ommers.isEmpty = true then pure ()
    else throw (.ommersAfterParis block.ommers.length)) := by
    split
    · exact ErrorsMeet.mapError fun _ _ => ⟨nofun, nofun, nofun, nofun⟩
    · split
      · exact ErrorsMeet.pure _
      · exact ErrorsMeet.throw ⟨nofun, nofun, nofun, nofun⟩
  split
  · dsimp only
    split
    · split
      · refine ErrorsMeet.bind (plain_validateHeader _ _ _ _) fun _ _ => ?_
        split
        · exact ommers
        · exact ErrorsMeet.bind (ErrorsMeet.throw ⟨nofun, nofun, nofun, nofun⟩)
            fun _ _ => ommers
      · refine ErrorsMeet.bind (errorsMeet_firstFailure _ (plain_headerChecks _ _ _ _))
          fun _ _ => ?_
        split
        · exact ommers
        · exact ErrorsMeet.bind (ErrorsMeet.throw ⟨nofun, nofun, nofun, nofun⟩)
            fun _ _ => ommers
    · refine ErrorsMeet.bind (ErrorsMeet.throw ⟨nofun, nofun, nofun, nofun⟩) fun _ _ => ?_
      split
      · exact ommers
      · exact ErrorsMeet.bind (ErrorsMeet.throw ⟨nofun, nofun, nofun, nofun⟩)
          fun _ _ => ommers
  · exact ErrorsMeet.throw ⟨nofun, nofun, nofun, nofun⟩

/-- The checks of a block before its body never fail with an abort or an error of the state. -/
theorem checkBlock_eq_error {config : ChainConfig} {checkSeal : Bool} {recent : List RecentBlock}
    {block : Block fork Transaction} {e : BlockError}
    (h : checkBlock config checkSeal recent block = .error e) :
    (∀ error, e ≠ .aborted error) ∧ ∀ error, e ≠ .state error :=
  ⟨(plain_checkBlock e h).1, (plain_checkBlock e h).2.1⟩

/-! ## The body of a block

The body of a block meets a property when each of its leaves does, on states that keep invariants.
-/

/-- The facts at the leaves of the body of a block that keep its errors in a property.

An invariant that always holds needs no proof that the steps keep it. -/
structure BodyLeaves (config : ChainConfig) (env : BlockEnvironment fork)
    -- A first invariant holds on the block state before the withdrawals.
    --
    -- A second one holds on the block state after them.
    (block : Block fork Transaction) (P : BlockError → Prop) (Inv Inv' : BlockState → Prop)
    -- A third one holds on the state that each call, transaction and withdrawal ends on.
    --
    -- Any failure of its join to the body then meets the property.
    (Out : TransactionState → Prop) : Prop where
  /-- An error that is no abort, state error, failed call or excluded transaction meets it. -/
  plain : ∀ e, (∀ x, e ≠ .aborted x) → (∀ x, e ≠ .state x) →
    (∀ a x, e ≠ .systemCallFailed a x) → (∀ i x, e ≠ .invalidTransaction i x) → P e
  /-- The DAO transfer fails in the property. -/
  dao : ∀ s, Inv s → ∀ e, applyDaoFork fork (.ofBlock s) = .error e → P (.state e)
  /-- The DAO transfer keeps the first invariant. -/
  dao_inv : ∀ s s', Inv s → daoTransfer config fork block.header.number s = .ok s' → Inv s' := by
    intros; trivial
  /-- The system calls at the start fail in the property. -/
  start : ∀ b : BodyState, Inv b.block →
    ∀ e, startSystemCalls env block.header.parentHash b = .error e → P (.aborted e)
  /-- The system calls at the start keep the first invariant. -/
  start_inv : ∀ b b' : BodyState, Inv b.block →
    startSystemCalls env block.header.parentHash b = .ok b' → Inv b'.block := by
    intros; trivial
  /-- The inclusion check of a transaction fails in the property. -/
  inclusion : ∀ (before : BodyOutput fork) index tx, Inv before.block → ∀ e,
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .error e →
      P (.invalidTransaction index e)
  /-- A transaction that passes its inclusion check aborts in the property. -/
  process : ∀ (before : BodyOutput fork) tx included, Inv before.block →
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included →
      ∀ e, processTransaction env before.block included tx = .error e → P (.aborted e)
  /-- A transaction that passes its inclusion check ends on a state of the third invariant. -/
  process_out : ∀ (before : BodyOutput fork) tx included out, Inv before.block →
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included →
      processTransaction env before.block included tx = .ok out → Out out.state := by
    intros; trivial
  /-- A frame transaction before Hegotá, whose type does not exist, fails in the property. -/
  frameRejected : ∀ index, P (.invalidTransaction index
    (.transaction (.unsupportedType FrameTransactions.FRAME_TX_TYPE)))
  /-- A transaction keeps the first invariant. -/
  transaction_inv : ∀ (before after : BodyOutput fork) index tx, Inv before.block →
    applyTransaction env index before tx = .ok after → Inv after.block := by
    intros; trivial
  /-- The join of a state of the third invariant to the body fails in the property. -/
  join : ∀ (b : BodyState) tx, Out tx → ∀ e, b.join tx = .error e → P (.state e)
  /-- The withdrawals fail in the property. -/
  withdraw : ∀ (h : .shapella ≤ fork) s, Inv s →
    ∀ e, withdrawalState fork s (block.withdrawals h) = .error e → P (.state e)
  /-- The withdrawals end on a state of the third invariant. -/
  withdraw_out : ∀ (h : .shapella ≤ fork) s tx, Inv s →
    withdrawalState fork s (block.withdrawals h) = .ok tx → Out tx := by
    intros; trivial
  /-- The withdrawals, once they join the body, pass from the first invariant to the second. -/
  withdraw_inv : ∀ (h : .shapella ≤ fork) (b b' : BodyState) tx, Inv b.block →
    withdrawalState fork b.block (block.withdrawals h) = .ok tx → b.join tx = .ok b' →
      Inv' b'.block := by
    intros; trivial
  /-- With no withdrawals, the first invariant gives the second. -/
  skip_inv : ¬.shapella ≤ fork → ∀ s, Inv s → Inv' s := by
    intros; trivial
  /-- The read of the code of a request contract aborts in the property. -/
  code : ∀ s target, Inv' s → ∀ e, codeAt s target = .error e → P (.aborted e)
  /-- A call to a request contract aborts in the property. -/
  call : ∀ s created target data, Inv' s →
    ∀ e, systemCall env s created target data = .error e → P (.aborted e)
  /-- A call to a request contract that stops with an error fails in the property. -/
  call_failed : ∀ s created target data out, Inv' s →
    systemCall env s created target data = .ok out →
    ∀ e, out.error = some e → P (.systemCallFailed target e)
  /-- A call to a request contract ends on a state of the third invariant. -/
  call_out : ∀ s created target data out, Inv' s →
    systemCall env s created target data = .ok out → Out out.state := by
    intros; trivial
  /-- A call to a request contract, once it joins the body, keeps the second invariant. -/
  call_inv : ∀ (b b' : BodyState) target data out, Inv' b.block →
    systemCall env b.block b.created target data = .ok out → b.join out.state = .ok b' →
      Inv' b'.block := by
    intros; trivial
  /-- The rewards fail in the property. -/
  rewards : ∀ s, Inv' s → ∀ e,
    payRewards fork (.ofBlock s) block.header.coinbase block.header.number
      (block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number)) = .error e →
      P (.state e)

/-- The facts at the frame transactions of a block that keep its errors in a property.

Only the frame transactions of the block from Hegotá need them.

They start from a block state of `Inv` and end on a state of `Out`, as in the body leaves. -/
structure FrameLeaves (env : BlockEnvironment fork) (block : Block fork Transaction)
    (P : BlockError → Prop) (Inv : BlockState → Prop) (Out : TransactionState → Prop) :
    Prop where
  /-- The checks of a frame transaction fail in the property. -/
  inclusion : .hegota ≤ fork → ∀ frame, .frame frame ∈ block.transactions →
    ∀ (before : BodyOutput fork) index, Inv before.block → ∀ e,
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame = .error e →
        P (.invalidTransaction index e)
  /-- A frame transaction that passes its checks, then turns out invalid, fails in the property. -/
  invalid : .hegota ≤ fork → ∀ frame, .frame frame ∈ block.transactions →
    ∀ (before : BodyOutput fork) index included, Inv before.block →
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
        .ok included → ∀ reason,
      processFrameTransaction fork env included.validation (included.env frame) included.fees
        (baseFeeOf env) (blobGasPriceOf env) included.state = .error (.invalid reason) →
        P (.invalidTransaction index (.transaction (.frameExecution reason)))
  /-- A frame transaction that passes its checks aborts in the property. -/
  aborted : .hegota ≤ fork → ∀ frame, .frame frame ∈ block.transactions →
    ∀ (before : BodyOutput fork) included, Inv before.block →
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
        .ok included → ∀ e,
      processFrameTransaction fork env included.validation (included.env frame) included.fees
        (baseFeeOf env) (blobGasPriceOf env) included.state = .error (.aborted e) → P (.aborted e)
  /-- A frame transaction that passes its checks ends on a state of `Out`. -/
  out : .hegota ≤ fork → ∀ frame, .frame frame ∈ block.transactions →
    ∀ (before : BodyOutput fork) included out, Inv before.block →
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
        .ok included →
      processFrameTransaction fork env included.validation (included.env frame) included.fees
        (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out → Out out.state
  /-- A frame transaction keeps `Inv`. -/
  inv : .hegota ≤ fork → ∀ frame, .frame frame ∈ block.transactions →
    ∀ (before after : BodyOutput fork) index, Inv before.block →
      applyFrameTransaction (N := Except BlockError) env index before frame = .ok after →
        Inv after.block

/-- Before Hegotá, or in a block with no frame transaction, the frame leaves say nothing. -/
theorem FrameLeaves.of_regular {env : BlockEnvironment fork} {block : Block fork Transaction}
    {P : BlockError → Prop} {Inv : BlockState → Prop} {Out : TransactionState → Prop}
    (regular : fork < .hegota ∨ ∀ tx ∈ block.transactions, tx.isFrame = false) :
    FrameLeaves env block P Inv Out :=
  have none : .hegota ≤ fork → ∀ frame, .frame frame ∈ block.transactions → False :=
    fun hf frame hmem => regular.elim (fun hlt => Nat.not_le_of_lt hlt hf)
      (fun hall => by cases hall _ hmem)
  { inclusion := fun hf frame hmem => (none hf frame hmem).elim
    invalid := fun hf frame hmem => (none hf frame hmem).elim
    aborted := fun hf frame hmem => (none hf frame hmem).elim
    out := fun hf frame hmem => (none hf frame hmem).elim
    inv := fun hf frame hmem => (none hf frame hmem).elim }

namespace BodyLeaves

variable {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
  {P : BlockError → Prop} {Inv Inv' : BlockState → Prop} {Out : TransactionState → Prop}

/-- A step whose errors are no abort, no state error, no failed call and no excluded one. -/
private theorem plain_mapError {ε α : Type} (leaves : BodyLeaves config env block P Inv Inv' Out)
    {x : Except ε α} {f : ε → BlockError} (hf : ∀ e, (∀ y, f e ≠ .aborted y) ∧
      (∀ y, f e ≠ .state y) ∧ (∀ a y, f e ≠ .systemCallFailed a y) ∧
        ∀ i y, f e ≠ .invalidTransaction i y) :
    ErrorsMeet P (x.mapError f) :=
  ErrorsMeet.mapError fun e _ => leaves.plain _ (hf e).1 (hf e).2.1 (hf e).2.2.1 (hf e).2.2.2

/-- A join of a state of the third invariant meets the property. -/
private theorem errorsMeet_join (leaves : BodyLeaves config env block P Inv Inv' Out)
    (b : BodyState) {tx : TransactionState} (out : Out tx) :
    ErrorsMeet P ((b.join tx).mapError .state) :=
  ErrorsMeet.mapError (leaves.join b tx out)

/-- A transaction of the body meets the property. -/
private theorem errorsMeet_applyTransaction (leaves : BodyLeaves config env block P Inv Inv' Out)
    {index : Nat} {before : BodyOutput fork} (tx : Transaction) (inv : Inv before.block) :
    ErrorsMeet P (applyTransaction env index before tx) := by
  rw [applyTransaction_unfold]
  refine ErrorsMeet.bind (ErrorsMeet.mapError (leaves.inclusion before index tx inv))
    fun included hincl => ?_
  refine ErrorsMeet.bind (ErrorsMeet.aborted
    (leaves.process before tx included inv (mapError_ok_iff.mp hincl))) fun out hout => ?_
  refine ErrorsMeet.bind (leaves.errorsMeet_join _
    (leaves.process_out before tx included out inv (mapError_ok_iff.mp hincl)
      (mapError_ok_iff.mp hout))) fun _ _ => ?_
  dsimp only
  split
  · exact ErrorsMeet.bind (ErrorsMeet.pure _) fun _ _ => ErrorsMeet.pure _
  · exact ErrorsMeet.bind (ErrorsMeet.map _ (leaves.plain_mapError fun _ =>
      ⟨nofun, nofun, nofun, nofun⟩)) fun _ _ => ErrorsMeet.pure _

/-- A frame transaction of the body meets the property, from Hegotá. -/
private theorem errorsMeet_applyFrameTransaction
    (leaves : BodyLeaves config env block P Inv Inv' Out) (frames : FrameLeaves env block P Inv Out)
    (hf : .hegota ≤ fork) {frame : FrameTransactions.FrameTransaction}
    (hmem : .frame frame ∈ block.transactions) {index : Nat} {before : BodyOutput fork}
    (inv : Inv before.block) :
    ErrorsMeet P (applyFrameTransaction (N := Except BlockError) env index before frame) := by
  rw [applyFrameTransaction_unfold]
  refine ErrorsMeet.bind (ErrorsMeet.mapError (frames.inclusion hf frame hmem before index inv))
    fun included hincl => ?_
  have hcheck := mapError_ok_iff.mp hincl
  refine ErrorsMeet.bind (fun e he => ?_) fun out hout => ?_
  · obtain ⟨e', he', rfl⟩ := mapError_eq_error he
    cases e' with
    | invalid reason => exact frames.invalid hf frame hmem before index included inv hcheck _ he'
    | aborted e => exact frames.aborted hf frame hmem before included inv hcheck _ he'
  refine ErrorsMeet.bind (leaves.errorsMeet_join _
    (frames.out hf frame hmem before included out inv hcheck (mapError_ok_iff.mp hout)))
    fun _ _ => ?_
  exact ErrorsMeet.pure _

/-- A transaction of the body keeps the first invariant, whether it has one call or frames. -/
private theorem bodyTransaction_inv (leaves : BodyLeaves config env block P Inv Inv' Out)
    (frames : FrameLeaves env block P Inv Out) {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} (hmem : tx ∈ block.transactions) (inv : Inv before.block)
    (h : applyBodyTransaction env index before tx = .ok after) : Inv after.block := by
  rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨frame, rfl, hf, h⟩
  · exact leaves.transaction_inv _ _ _ _ inv h
  · exact frames.inv hf frame hmem _ _ _ inv h

/-- The transactions of the body meet the property. -/
private theorem errorsMeet_applyTransactions
    (leaves : BodyLeaves config env block P Inv Inv' Out) (frames : FrameLeaves env block P Inv Out)
    {body : BodyState} (inv : Inv body.block) :
    ErrorsMeet P (applyTransactions env body block.transactions) := fun _ h => by
  rw [applyTransactions_unfold] at h
  refine foldlM_error_of_step_of_mem (fun before : BodyOutput fork => Inv before.block) P
    (fun _ _ _ mem hb hstep =>
      leaves.bodyTransaction_inv frames (List.fst_mem_of_mem_zipIdx mem) hb hstep) ?_
    (b := ⟨body, .zero, 0, [], [], []⟩) inv h
  rintro b ⟨tx, index⟩ e mem hb he
  have hmem := List.fst_mem_of_mem_zipIdx mem
  dsimp only at he hmem
  cases hframe : tx.isFrame
  · rw [applyBodyTransaction_of_not_frame _ _ _ _ hframe] at he
    exact leaves.errorsMeet_applyTransaction _ hb e he
  · cases tx with
    | frame frame =>
      rw [applyBodyTransaction_unfold] at he
      dsimp only at he
      by_cases hf : Fork.hegota ≤ fork
      · exact leaves.errorsMeet_applyFrameTransaction frames hf hmem hb e he
      -- Before Hegotá, a frame transaction fails because its type does not exist.
      · rw [applyFrameTransaction_of_lt_hegota (Nat.lt_of_not_le hf)] at he
        cases he
        exact leaves.frameRejected index
    | _ => cases hframe

/-- A checked call to a request contract meets the property. -/
private theorem errorsMeet_checkedSystemCall
    (leaves : BodyLeaves config env block P Inv Inv' Out) {s : BlockState}
    (created : Std.ExtTreeSet Address) (target : Address) (data : ByteArray) (inv : Inv' s) :
    ErrorsMeet P (checkedSystemCall env s created target data) := by
  rw [checkedSystemCall_unfold]
  refine ErrorsMeet.bind (ErrorsMeet.aborted (leaves.code s target inv)) fun _ _ => ?_
  have rest : ErrorsMeet P (do
      let out ← (systemCall env s created target data).mapError BlockError.aborted
      match out.error with
      | some error => throw (BlockError.systemCallFailed target error)
      | none => pure out) := by
    refine ErrorsMeet.bind (ErrorsMeet.aborted (leaves.call s created target data inv))
      fun out hout => ?_
    split
    · rename_i e he
      exact ErrorsMeet.throw
        (leaves.call_failed s created target data out inv (mapError_ok_iff.mp hout) e he)
    · exact ErrorsMeet.pure _
  dsimp only
  split
  · exact ErrorsMeet.bind (ErrorsMeet.throw (leaves.plain _ nofun nofun nofun nofun))
      fun _ _ => rest
  · exact rest

/-- A read of a request contract keeps the second invariant. -/
private theorem readRequest_inv (leaves : BodyLeaves config env block P Inv Inv' Out)
    {state state' : BodyState × List ByteArray} {contract : UInt8 × Address}
    (inv : Inv' state.1.block) (h : readRequest env state contract = .ok state') :
    Inv' state'.1.block := by
  obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok h
  exact leaves.call_inv _ _ _ _ out inv (checkedSystemCall_ok hout).2.1 hjoin

/-- A read of a request contract meets the property. -/
private theorem errorsMeet_readRequest (leaves : BodyLeaves config env block P Inv Inv' Out)
    {state : BodyState × List ByteArray} (contract : UInt8 × Address) (inv : Inv' state.1.block) :
    ErrorsMeet P (readRequest env state contract) := by
  rw [readRequest_unfold]
  refine ErrorsMeet.bind (leaves.errorsMeet_checkedSystemCall _ _ _ inv) fun out hout => ?_
  exact ErrorsMeet.bind (leaves.errorsMeet_join _
    (leaves.call_out _ _ _ _ out inv (checkedSystemCall_ok hout).2.1)) fun _ _ => ErrorsMeet.pure _

/-- The reads of the request contracts meet the property, and keep the second invariant. -/
private theorem errorsMeet_readRequests (leaves : BodyLeaves config env block P Inv Inv' Out)
    {body : BodyState} (inv : Inv' body.block) :
    ErrorsMeet P (readRequests env body) ∧
      ∀ result, readRequests env body = .ok result → Inv' result.1.block := by
  exact ⟨fun _ h => foldlM_error_of_step (fun st : BodyState × List ByteArray => Inv' st.1.block)
    P (fun _ _ _ hb hstep => leaves.readRequest_inv hb hstep)
    (fun _ c e hb h => leaves.errorsMeet_readRequest c hb e h) inv h,
    fun _ h => foldlM_ok_invariant (fun st : BodyState × List ByteArray => Inv' st.1.block)
      (fun _ _ _ hb hstep => leaves.readRequest_inv hb hstep) inv h⟩

/-- The requests of the body meet the property, and keep the second invariant. -/
private theorem errorsMeet_blockRequests (leaves : BodyLeaves config env block P Inv Inv' Out)
    {depositContract : Address} {body : BodyState} (logs : List Log) (inv : Inv' body.block) :
    ErrorsMeet P (blockRequests depositContract env body logs) ∧
      ∀ result, blockRequests depositContract env body logs = .ok result →
        Inv' result.1.block := by
  have reads := leaves.errorsMeet_readRequests (env := env) inv
  rw [blockRequests_unfold]
  split
  · refine ⟨ErrorsMeet.bind (leaves.plain_mapError fun _ => ⟨nofun, nofun, nofun, nofun⟩)
      fun _ _ => ErrorsMeet.bind reads.1 fun _ _ => ErrorsMeet.pure _, fun result h => ?_⟩
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨read, hread, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact reads.2 read hread
  · exact ⟨ErrorsMeet.pure _, fun result h => by cases h; exact inv⟩

/-- The hash of the block access list meets the property. -/
private theorem errorsMeet_accessListHashOf (leaves : BodyLeaves config env block P Inv Inv' Out)
    (body : BodyState) (gasLimit : Nat) : ErrorsMeet P (accessListHashOf fork body gasLimit) := by
  unfold accessListHashOf
  split
  · refine ErrorsMeet.bind (leaves.plain_mapError fun _ => ⟨nofun, nofun, nofun, nofun⟩)
      fun _ _ => ?_
    exact ErrorsMeet.map _ (leaves.plain_mapError fun _ => ⟨nofun, nofun, nofun, nofun⟩)
  · exact ErrorsMeet.pure _

/-- The body of a block fails only in the property, from a block state of the first invariant.

From Hegotá, its frame transactions must meet it too. -/
theorem errorsMeet_applyBody (leaves : BodyLeaves config env block P Inv Inv' Out)
    (frames : FrameLeaves env block P Inv Out)
    {start : BlockState} (inv : Inv start) : ErrorsMeet P (applyBody config env block start) := by
  rw [applyBody_unfold]
  refine ErrorsMeet.bind ?_ fun state hstate => ?_
  · unfold daoTransfer
    split
    · exact ErrorsMeet.onBlock (leaves.dao start inv)
    · exact ErrorsMeet.pure _
  have i1 := leaves.dao_inv _ _ inv hstate
  refine ErrorsMeet.bind (ErrorsMeet.aborted (leaves.start (.init state) i1)) fun body hbody => ?_
  have i2 := leaves.start_inv _ _ i1 (mapError_ok_iff.mp hbody)
  refine ErrorsMeet.bind (leaves.errorsMeet_applyTransactions frames i2)
    fun output houtput => ?_
  have i3 : Inv output.block := applyTransactions_invariant
    (fun before : BodyOutput fork => Inv before.block)
    (fun mem hb hstep => leaves.bodyTransaction_inv frames mem hb hstep) i2 houtput
  dsimp only
  have rest : ∀ b : BodyState, Inv' b.block → ErrorsMeet P (do
      let (body, requests) ← blockRequests config.depositContractAddress env b output.logs
      let ommers := block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number)
      let state ← onBlock body.block fun tx =>
        payRewards fork tx block.header.coinbase block.header.number ommers
      let accessListHash ← accessListHashOf fork body block.header.gasLimit
      return ({ output with body := { body with block := state }, requests, accessListHash } :
        BlockOutput fork)) := by
    intro b hb
    have requests := leaves.errorsMeet_blockRequests (depositContract :=
      config.depositContractAddress) output.logs hb
    refine ErrorsMeet.bind requests.1 fun r hr => ?_
    have kept := requests.2 r hr
    obtain ⟨requested, requests⟩ := r
    refine ErrorsMeet.bind (ErrorsMeet.onBlock (leaves.rewards _ kept)) fun _ _ => ?_
    exact ErrorsMeet.bind (leaves.errorsMeet_accessListHashOf _ _) fun _ _ => ErrorsMeet.pure _
  split
  · rename_i hS
    refine ErrorsMeet.bind (ErrorsMeet.mapError (leaves.withdraw hS _ i3)) fun tx htx => ?_
    refine ErrorsMeet.bind (leaves.errorsMeet_join _
      (leaves.withdraw_out hS _ _ i3 (mapError_ok_iff.mp htx))) fun b hb => rest b ?_
    exact leaves.withdraw_inv hS (output.body.beginIndex _) _ _ i3 (mapError_ok_iff.mp htx)
      (mapError_ok_iff.mp hb)
  · rename_i hS
    exact ErrorsMeet.bind (ErrorsMeet.pure _) fun b hb => by
      cases hb
      exact rest _ (leaves.skip_inv hS _ i3)

end BodyLeaves

/-! ## The transition -/

/-- The transition of a block fails only with errors of a property when its body does. -/
theorem errorsMeet_stateTransition_of_plain {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {P : BlockError → Prop}
    -- The property must hold for every error that is no abort, no state error and no failed call.
    (plain : ∀ e, (∀ x, e ≠ .aborted x) → (∀ x, e ≠ .state x) →
      -- It need not hold for a failed system call or a transaction kept out of the block.
      --
      -- The checks never give one, so only the body must meet it there.
      (∀ a x, e ≠ .systemCallFailed a x) → (∀ i x, e ≠ .invalidTransaction i x) → P e)
    -- The body must meet it in the environment from the header and each list of recent hashes.
    (body : ∀ hashes, ErrorsMeet P (applyBody chain.config
      (blockEnvironment chain.config hashes block.header
          chain.parentFork) block ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    ErrorsMeet P (stateTransition chain block checkSeal) := by
  have other : ∀ {β : Type} {x : Except BlockError β}, ErrorsMeet Plain x → ErrorsMeet P x :=
    fun hx e h => plain e (hx e h).1 (hx e h).2.1 (hx e h).2.2.1 (hx e h).2.2.2
  have trie : ∀ {β : Type} (x : Except Trie.TrieError β), ErrorsMeet P (x.mapError .trie) :=
    fun _ => other (ErrorsMeet.mapError fun _ _ => ⟨nofun, nofun, nofun, nofun⟩)
  -- The checks of a block before its body fail with no abort and no error of the state.
  --
  -- Nor do they fail for a system call or for a transaction kept out of the block.
  --
  -- Nor do the recent hashes, the roots and the checks of its output.
  have rest : ErrorsMeet P (do
      checkBlock chain.config checkSeal chain.recent block
      let result ← runBody chain block
      firstFailure (outputChecks block.header result.output result.roots)
      pure result.post : Except BlockError State) := by
    refine ErrorsMeet.bind (other plain_checkBlock) fun _ _ => ?_
    refine ErrorsMeet.bind ?_ fun result _ => ?_
    · rw [runBody_unfold]
      refine ErrorsMeet.bind ?_ fun hashes _ => ?_
      · unfold recentHashes
        dsimp only
        split
        · exact ErrorsMeet.pure _
        · exact ErrorsMeet.bind
            (other (ErrorsMeet.mapError fun _ _ => ⟨nofun, nofun, nofun, nofun⟩))
            fun _ _ => ErrorsMeet.pure _
      refine ErrorsMeet.bind (body hashes) fun output _ => ?_
      refine ErrorsMeet.bind ?_ fun _ _ => ErrorsMeet.pure _
      rw [outputRoots_unfold]
      refine ErrorsMeet.bind (trie _) fun _ _ => ?_
      refine ErrorsMeet.bind (trie _) fun _ _ => ?_
      refine ErrorsMeet.bind (trie _) fun _ _ => ?_
      refine ErrorsMeet.bind ?_ fun _ _ => ErrorsMeet.pure _
      unfold withdrawalsRootOf
      split
      · exact ErrorsMeet.map _ (trie _)
      · exact ErrorsMeet.ok _
    refine ErrorsMeet.bind (other (errorsMeet_firstFailure _ ?_)) fun _ _ => ErrorsMeet.pure _
    unfold outputChecks
    dsimp only
    simp only [List.forall_mem_append, List.forall_mem_cons]
    and_intros
    all_goals repeat' split
    all_goals simp [Plain]
  rw [stateTransition_unfold]
  dsimp only
  split
  · exact rest
  · exact ErrorsMeet.bind (ErrorsMeet.throw (plain _ nofun nofun nofun nofun)) fun _ _ => rest

/-- The transition of a block fails only with errors of a property when its body does.

The body must meet it in the environment that the header gives with each list of recent hashes.

The property must hold for every error that is neither an abort nor an error of the state. -/
theorem errorsMeet_stateTransition {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {P : BlockError → Prop}
    (plain : ∀ e, (∀ x, e ≠ .aborted x) → (∀ x, e ≠ .state x) → P e)
    (body : ∀ hashes, ErrorsMeet P (applyBody chain.config
      (blockEnvironment chain.config hashes block.header
          chain.parentFork) block ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    ErrorsMeet P (stateTransition chain block checkSeal) :=
  errorsMeet_stateTransition_of_plain (fun e ha hs _ _ => plain e ha hs) body

/-! ## Errors of the state of one kind -/

/-- Whether an error of a block is a state error of one kind, in a call or outside one. -/
def StateErrorOf {κ : Type} (kind : κ → State.StateError) (e : BlockError) : Prop :=
  ∃ a, e = .aborted (.state (kind a)) ∨ e = .state (kind a)

namespace StateErrorOf

variable {κ : Type} {kind : κ → State.StateError}

/-- A state step that never fails with an error of the kind gives none to the block. -/
theorem not_state {α : Type} {x : Except State.StateError α} (h : ∀ a, x ≠ .error (kind a)) :
    ∀ e, x = .error e → ¬StateErrorOf kind (.state e) :=
  fun e he ⟨a, hc⟩ => by
    rcases hc with hc | hc
    · cases hc
    · cases hc
      exact h a he

/-- A call that never aborts with an error of the kind gives none to the block. -/
theorem not_aborted {α : Type} {x : Except EvmError α}
    (h : ∀ a, x ≠ .error (.state (kind a))) : ∀ e, x = .error e → ¬StateErrorOf kind (.aborted e) :=
  fun e he ⟨a, hc⟩ => by
    rcases hc with hc | hc
    · cases hc
      exact h a he
    · cases hc

/-- An error that is neither an abort nor an error of the state is of no kind. -/
theorem not_plain {e : BlockError} (ha : ∀ x, e ≠ .aborted x) (hs : ∀ x, e ≠ .state x) :
    ¬StateErrorOf kind e :=
  fun ⟨_, h⟩ => h.elim (ha _) (hs _)

end StateErrorOf

/-- The join of a state to the body fails with an error only when a read of a code fails with it. -/
theorem BodyState.join_ne_error (body : BodyState) {tx : TransactionState} {e : State.StateError}
    (code : ∀ hash, tx.getCode hash ≠ .error e) : body.join tx ≠ .error e := by
  have write : ∀ (b : AccessListBuilder) address written,
      b.recordAccountWrite tx address written ≠ .error e := by
    intro b address written h
    unfold AccessListBuilder.recordAccountWrite at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact code _ h
      · cases h
    · cases h
  have record : ∀ b : AccessListBuilder, b.recordTransaction tx ≠ .error e := by
    intro b h
    unfold AccessListBuilder.recordTransaction at h
    simp only [bind, Except.bind] at h
    split at h
    · rename_i he
      cases h
      rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at he
      exact foldlM_ne_error_of_step
        (g := fun a (x : Address × Option State.Account) => a.recordAccountWrite tx x.1 x.2)
        (fun a x => write a x.1 x.2) _ _ he
    · cases h
  intro h
  unfold BodyState.join at h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact record _ h
  · cases h

/-- The rewards fail with no error other than a balance that would overflow. -/
theorem payRewards_ne_error {tx : TransactionState} {coinbase : Address} {number : Nat}
    {ommers : List (Address × Nat)} {e : State.StateError} (ne : ∀ a, e ≠ .balanceOverflow a) :
    payRewards fork tx coinbase number ommers ≠ .error e := by
  have create : ∀ (tx : TransactionState) a v, tx.createEther fork a v ≠ .error e :=
    fun _ _ _ h => ne _ (TransactionState.error_createEther h)
  unfold payRewards
  split
  · nofun
  · intro h
    rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact create _ _ _ h
    · exact foldlM_ne_error_of_step (fun _ _ => create _ _ _) _ _ h

/-- The withdrawals fail with no error other than a balance that would overflow. -/
theorem withdrawalState_ne_error {block : BlockState} {withdrawals : List Withdrawal}
    {e : State.StateError} (ne : ∀ a, e ≠ .balanceOverflow a) :
    withdrawalState fork block withdrawals ≠ .error e :=
  foldlM_ne_error_of_step (fun _ _ h => ne _ (TransactionState.error_createEther h)) _ _

/-- The system calls at the start of a block never fail with a given error of the state.

No call and no join may fail with it, from a block state that holds an invariant.

Each call, followed by its join, must keep the invariant, and so must the nonces of EIP-8253. -/
theorem startSystemCalls_ne_error {env : BlockEnvironment fork} {parentHash : Hash32}
    {body : BodyState} {e : State.StateError} (Inv : BlockState → Prop)
    (call : ∀ block created target data, Inv block →
      systemCall env block created target data ≠ .error (.state e))
    (join : ∀ (b : BodyState) target data out, Inv b.block →
      systemCall env b.block b.created target data = .ok out → b.join out.state ≠ .error e)
    (keep : ∀ (b b' : BodyState) target data out, Inv b.block →
      systemCall env b.block b.created target data = .ok out → b.join out.state = .ok b' →
        Inv b'.block)
    (bumpJoin : ∀ tx, Inv body.block →
      bumpNonces fork body.block env.zeroNonceAccounts = .ok tx → body.join tx ≠ .error e)
    (bumpKeep : ∀ tx b, Inv body.block →
      bumpNonces fork body.block env.zeroNonceAccounts = .ok tx → body.join tx = .ok b →
        Inv b.block)
    (start0 : Inv body.block) :
    startSystemCalls env parentHash body ≠ .error (.state e) := by
  -- The second call, from the body that the first one leaves.
  have second : ∀ mid : BodyState, Inv mid.block →
      (if Fork.pectra ≤ fork then do
        let out ← systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
          ⟨parentHash.toArray⟩
        Except.mapError EvmError.state (mid.join out.state)
      else pure mid) ≠ .error (.state e) := by
    intro mid hm h
    split at h
    · rcases Base.bind_eq_error h with h | ⟨out, hout, h⟩
      · exact call _ _ _ _ hm h
      · obtain ⟨_, h, ⟨⟩⟩ := mapError_eq_error h
        exact join _ _ _ _ hm hout h
    · cases h
  intro h
  rw [startSystemCalls_unfold] at h
  -- The nonces of EIP-8253 fail only in their join, and keep the invariant.
  rcases Base.bind_eq_error h with h | ⟨body1, hBump, h⟩
  · obtain ⟨e', hb, he⟩ := mapError_eq_error h
    cases he
    unfold bumpBody at hb
    split at hb
    · cases hb
    · rcases Base.bind_eq_error hb with hb | ⟨tx, htx, hb⟩
      · exact bumpNonces_ne_error hb
      · exact bumpJoin tx start0 htx hb
  have start : Inv body1.block := by
    have hBump := mapError_ok_iff.mp hBump
    unfold bumpBody at hBump
    split at hBump
    · cases hBump
      exact start0
    · obtain ⟨tx, htx, hJoin⟩ := bind_ok_iff.mp hBump
      exact bumpKeep tx body1 start0 htx hJoin
  dsimp only at h
  split at h
  · rcases Base.bind_eq_error h with h | ⟨out, hout, h⟩
    · exact call _ _ _ _ start h
    · rcases Base.bind_eq_error h with h | ⟨mid, hmid, h⟩
      · obtain ⟨_, h, ⟨⟩⟩ := mapError_eq_error h
        exact join _ _ _ _ start hout h
      · exact second mid (keep _ _ _ _ _ start hout (mapError_ok_iff.mp hmid)) h
  · rcases Base.bind_eq_error h with h | ⟨mid, hmid, h⟩
    · cases h
    · cases hmid
      exact second _ start h

end EthLib.Execution.Blocks
