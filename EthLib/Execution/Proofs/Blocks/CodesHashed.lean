module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
public import EthLib.Execution.Proofs.State.CodeAvailability
import EthLib.Execution.Proofs.Blocks.BodyInvariant
import EthLib.Execution.Proofs.Blocks.IndicatorsKept
import EthLib.Execution.Proofs.Transactions.CodeRules
import EthLib.Execution.Proofs.Transactions.FirstFrameRel

/-!
# Proofs: code tables stay keyed by their Keccak-256 hash

The state keeps each code under its Keccak-256 hash, by §4.1 of the [Yellow Paper][yp].

Each step of execution keeps every code table keyed so.

On such a state, a code under the hash of an indicator of [EIP-7851][eip7851] is an indicator.

The only exception is an explicit collision of Keccak-256 with that indicator.

A block transition fails from Hegotá, so the statements over blocks cover only earlier forks.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution EthLib.Execution.State EthLib.Execution.Evm
open EthLib.Execution.Transactions EthLib.Execution.FrameTransactions
open EthLib.Cryptography.Hash
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {f : Fork} {M : Type} [GasMeter M] {s t : TransactionState}

/-- Every entry in a code map is keyed by the Keccak-256 hash of its bytecode. -/
def CodesHashed (m : Std.ExtTreeMap Hash32 ByteArray) : Prop :=
  ∀ (k : Hash32) (c : ByteArray), m[k]? = some c → k = keccak256 c

/-- Both the block code writes and the pre-state code map are keyed by bytecode hash. -/
def BlockCodesHashed (b : BlockState) : Prop :=
  CodesHashed b.codeWrites ∧ CodesHashed b.preState.code

/-- All three layered code tables of a transaction state are keyed by bytecode hash. -/
def TxCodesHashed (x : TransactionState) : Prop :=
  CodesHashed x.codeWrites ∧ BlockCodesHashed x.blockState

/-- Every readable non-indicator code in the state has a hash distinct from every indicator. -/
def IndicatorsApartFromState (x : TransactionState) : Prop :=
  ∀ k c, x.getCode k = .ok c → isEcdsaDisabledDelegation c = false → IndicatorsApartFrom c

/-- A step keeps all three code tables keyed by hash. -/
private def Pres (a b : TransactionState) : Prop := TxCodesHashed a → TxCodesHashed b

private theorem empty : CodesHashed ∅ := by
  intro k c h
  simp at h

private theorem insertCode {m : Std.ExtTreeMap Hash32 ByteArray} (ok : CodesHashed m)
    (v : ByteArray) :
    CodesHashed (m.insert (keccak256 v) v) := by
  intro k c h
  obtain ⟨i, hi⟩ : ∃ i : Hash32, i = keccak256 v := ⟨_, rfl⟩
  rw [← hi, Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · rename_i eq
    cases h
    exact (Std.LawfulEqCmp.compare_eq_iff_eq.mp eq).symm.trans hi
  · exact ok k c h

private theorem overlay {m n : Std.ExtTreeMap Hash32 ByteArray} (a : CodesHashed m)
    (b : CodesHashed n) :
    CodesHashed (m.foldl (fun acc k v => acc.insert k v) n) := by
  intro k c h
  rw [State.getElem?_foldl_of_step (F := fun _ v _ => some v)] at h
  · cases hm : m[k]? with
    | none => rw [hm] at h; exact b k c h
    | some v => rw [hm] at h; cases h; exact a k _ hm
  · intro acc i v j
    simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]

private theorem same (w : t.codeWrites = s.codeWrites) (p : t.blockState = s.blockState) :
    Pres s t := fun ok => ⟨w.symm ▸ ok.1, p.symm ▸ ok.2⟩

private theorem change {a : Address} {g : Account → Except StateError Account}
    (h : s.modifyState f a g = .ok t) : Pres s t :=
  same (codeWrites_modifyState h) (TransactionState.blockState_modifyState h)

private theorem store (c : ByteArray) : Pres s (s.storeCode c) := by
  intro ok
  unfold TransactionState.storeCode
  dsimp only
  split
  · exact ok
  · exact ⟨insertCode ok.1 c, ok.2⟩

private theorem install {a : Address} {c : ByteArray} (h : s.setCode f a c = .ok t) :
    Pres s t := by
  unfold TransactionState.setCode at h
  exact fun ok => change h (store c ok)

private theorem pending : Pres s (s.writePendingCode f) :=
  same (TransactionState.writePendingCode_fields f s).2.2.1
    (TransactionState.blockState_writePendingCode f s)

private theorem rules : StepRules f (fun a b : Evm f M => Pres a.state b.state) where
  trans h g x := g (h x)
  static h := by rw [h.tracker.rest]; exact id
  sstore _ _ _ _ h _ := same (codeWrites_setStorage h) (TransactionState.blockState_setStorage h)
  tstore _ _ _ := id
  log _ h _ _ _ := by rw [h]; exact id
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact same (codeWrites_selfdestructTransfer run.stateOk)
      (blockState_selfdestructTransfer run.stateOk)
  incrementNonce _ _ _ h := change h
  selfDelegate _ _ d _ _ _ _ := store (ecdsaDisabledIndicator d)
  incorporate h := by rw [state_incorporateChild]; exact h

private theorem approval {x y : Evm f M} (h : approveStep x = .ok y) : Pres x.state y.state :=
  rel_approveStep (P := Pres) (fun _ => id) (fun a b x => b (a x))
    (fun h => change h) (fun h => change h) h

private theorem enter {m : Message f} {u v : Substate} (e : Entered f m s u t v) : Pres s t := by
  have start : Pres s (startState f m s) := by
    rcases startState_cases m s with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact same (codeWrites_touchAccount _ _) (TransactionState.blockState_touchAccount _ _)
    · exact id
  rcases e with ⟨-, rfl, -⟩ | ⟨-, h, -⟩
  · exact start
  · exact fun ok => same (codeWrites_moveEther h) (TransactionState.blockState_moveEther h)
      (start ok)

private theorem messages [LawfulGasMeter M] (m : Message f) (x : TransactionState)
    (u : Substate) (gas : M) (held : GasMeter.gasHeld gas ≤ m.gas) :
    (∀ y, processMessage f m x u gas held = .ok y → Pres x y.val.state) ∧
    (∀ y, processCreateMessage f m x u gas held = .ok y → Pres x y.val.state) := by
  have call : ∀ {z : Message f} {a b : TransactionState} {v w : Substate}
      {y : Evm f M}, Entered f z a v b w → Pres b y.state →
      Pres a (rollbackOnError a y).state := by
    intro z a b v w y e run ok
    have last := run (enter e ok)
    rcases rollbackOnError_cases a y with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    -- On error, the writes come from the snapshot and the block from the running frame.
    · exact ⟨ok.1, last.2⟩
    · exact last
  have create : ∀ {a b : TransactionState} {addr : Address} {y z : Evm f M},
      prepareCreation f a addr = .ok b → Pres b y.state → depositCode f a y = .ok z →
      Pres a z.state := by
    intro a b addr y z prep run dep ok
    have last : TxCodesHashed y.state := by
      apply run
      rcases prepareCreation_eq_ok prep with ⟨-, hn⟩ | ⟨-, rfl⟩
      · exact change hn ok
      · exact ok
    rcases (depositCode_cases dep).2.2 with h | h | h | ⟨k, -, h⟩
    · rw [h]; exact ⟨ok.1, last.2⟩
    · rw [h]; exact last
    · exact install h last
    · rw [h]
      exact same (codeWrites_adoptCode _ _ _) (TransactionState.blockState_adoptCode _ _ _) last
  have both := (rules (f := f) (M := M)).processMessage_of_approve approval
    (M := fun _ a _ _ y => Pres a y.state)
    (fun {z a b v w g y} e run => call (y := y) e run)
    (fun h r d => create h r d) (fun h => h) m.gas
  exact ⟨both.1 m x u gas held rfl, both.2 m x u gas held rfl⟩

private theorem finish {y : Evm f M} {n : Nat} {a : Std.ExtTreeSet Address}
    (ok : TxCodesHashed y.state) : TxCodesHashed (CallOutput.ofFrame y n a).state := by
  rw [state_ofFrame]
  split
  · exact ok
  · exact pending ok

private theorem messageCall [LawfulGasMeter M] {idn : Nat} {m : Message f} {u : Substate}
    {as : List Authorization} {p : Std.ExtTreeSet Address} {out : CallOutput}
    (h : processMessageCall (Meter := M) idn m s u as p = .ok out) : Pres s out.state := by
  intro ok
  rw [processMessageCall_unfold] at h
  rcases hp : prepareFirstFrame (Meter := M) idn m s u as p with ⟨e, read⟩ | first
  · rw [hp] at h
    dsimp only at h
    split at h <;> cases h
    exact ok
  rw [hp] at h
  dsimp only at h
  have init := rel_prepareFirstFrame (R := Pres) (fun _ => id) (fun a b x => b (a x))
    (fun _ _ => id) change install hp ok
  have both := messages first.message first.state first.substate first.meter first.held
  cases ht : m.target <;> rw [ht] at h <;>
    obtain ⟨⟨y, _⟩, run, h⟩ := bind_ok_iff.mp h <;> cases h
  · exact finish (both.2 _ run init)
  · exact finish (both.1 _ run init)

private theorem runTx [LawfulGasMeter M] {env : BlockEnvironment f} {b : BlockState}
    {inc : Included} {tx : Transaction} {out : TransactionOutput}
    {pc : Address → Option Address} {lift : LiftedRules}
    (h : runTransaction M env b inc tx pc lift = .ok out) (ok : BlockCodesHashed b) :
    TxCodesHashed out.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, buy, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨call, hc, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hs, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hd, h⟩ := bind_ok_iff.mp h
  cases h
  have del := mapError_ok_iff.mp hd
  apply same (codeWrites_deleteAccounts del) (blockState_deleteAccounts del)
  obtain ⟨_, debit, bump⟩ := bind_ok_iff.mp (mapError_ok_iff.mp buy)
  have paid : TxCodesHashed bought := change bump (change debit ⟨empty, ok⟩)
  obtain ⟨mid, credit, fee, -⟩ := settleGas_eq_ok_iff.mp (mapError_ok_iff.mp hs)
  have refunded : TxCodesHashed mid := change (creditEther_eq_ok credit).2 (messageCall hc paid)
  rcases payBeneficiary_eq_ok_iff.mp fee with ⟨-, -, -, rfl⟩ | ⟨-, pay⟩
  · split <;> exact refunded
  · exact change (creditEther_eq_ok pay).2 refunded

private theorem plainTx {env : BlockEnvironment f} {b : BlockState} {inc : Included}
    {tx : Transaction} {pc : Address → Option Address} {lift : LiftedRules}
    {out : TransactionOutput} (h : processTransaction env b inc tx pc lift = .ok out) :
    BlockCodesHashed b → TxCodesHashed out.state := by
  rw [processTransaction_unfold] at h
  split at h <;> exact runTx h

private theorem frames {env : BlockEnvironment f} {view : FrameTxEnv} {price : Nat}
    {pc : Address → Option Address} : FrameSteps f env view price pc TxCodesHashed where
  read _ ok := ok
  clearTransient ok := ok
  withReads ok _ := ok
  claim ok h := by rw [(proveClaim_readsMore h).rest]; exact ok
  approve _ ok h := rel_of_approved (P := Pres) (fun _ => id) (fun a b x => b (a x))
    (fun h => change h) (fun h => change h) h ok
  call ok hp hr := by
    have init := framePrepare_rel (R := Pres) (fun _ => id) (fun a b x => b (a x))
      (fun _ _ => id) hp ok
    exact (messages _ _ _ _ _).1 _ hr init
  writePending _ _ _ _ last := pending last
  setDelegate _ _ ok h := install h ok
  restore last snap _ := ⟨snap.1, last.2⟩

private theorem frameTx {env : BlockEnvironment f} {v : FrameValidation} {view : FrameTxEnv}
    {fees : FrameFees} {a b : Nat} {pc : Address → Option Address} {out : FrameTxOutput}
    (h : processFrameTransaction f env v view fees a b s pc = .ok out) : Pres s out.state :=
  frames.processFrameTransaction (fun ok h => change h ok) h

-- The writes of the transaction overlay the block as the writes of the block overlay the state.
private theorem merge (ok : TxCodesHashed s) :
    BlockCodesHashed s.incorporateTxIntoBlock.blockState :=
  ⟨overlay ok.1 ok.2.1, ok.2.2⟩

private theorem joinBody {a b : BodyState} (h : a.joinCall s = .ok b) (ok : TxCodesHashed s) :
    BlockCodesHashed b.blockState := by
  unfold BodyState.joinCall at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact merge ok

private theorem system {env : BlockEnvironment f} {b : BlockState} {a : Address} {c : ByteArray}
    {out : SystemCallOutput} (h : systemCall env b a c = .ok out) (ok : BlockCodesHashed b) :
    TxCodesHashed out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h <;>
  · obtain ⟨_, run, h⟩ := bind_ok_iff.mp h
    cases h
    exact messageCall run ⟨empty, ok⟩

private theorem bodyRules : BodyInvariant f (fun b => BlockCodesHashed b.blockState) Pres where
  refl _ := id
  trans h g x := g (h x)
  move step := same (codeWrites_moveEther step) (TransactionState.blockState_moveEther step)
  create step := change step
  reset _ ok := ok
  index _ _ ok := ok
  incorporate ok step := merge (step ⟨empty, ok⟩)
  join ok step h := joinBody h (step ⟨empty, ok⟩)
  system h ok := system h ok.2
  transaction _ h ok := plainTx h ok.2
  frame check h ok := by
    obtain ⟨writes, parent⟩ := checkFrameInclusion_sameWrites check
    exact frameTx h (same writes.codeWrites parent ok)

private theorem transition {ch : BlockChain} {b : Block f Transaction} {check : Bool} {w : State}
    (h : stateTransition ch b check = .ok w) (ok : CodesHashed ch.state.code) :
    CodesHashed w.code := by
  obtain ⟨-, -, _, _, _, -, run, -, -, rfl⟩ := stateTransition_eq_ok h
  have last := bodyRules.applyBody (by exact ⟨empty, ok⟩) run
  exact overlay last.1 last.2

-- The empty code reads under its hash even when no table holds it.
private theorem lookup (ok : TxCodesHashed s) (k : Hash32) (c : ByteArray)
    (h : s.getCode k = .ok c) :
    k = keccak256 c := by
  unfold TransactionState.getCode at h
  by_cases e : k = EMPTY_CODE_HASH
  · rw [ite_eq_left e] at h
    cases h
    exact e
  rw [ite_eq_right e] at h
  cases hw : s.codeWrites[k]? with
  | some v => rw [hw] at h; cases h; exact ok.1 k _ hw
  | none =>
    rw [hw] at h
    cases hb : s.blockState.codeWrites[k]? with
    | some v => rw [hb] at h; cases h; exact ok.2.1 k _ hb
    | none =>
      rw [hb] at h
      dsimp only [State.getCode] at h
      rw [ite_eq_right e] at h
      cases hp : s.blockState.preState.code[k]? <;> rw [hp] at h <;> cases h
      exact ok.2.2 k _ hp

/-- The state before a block, with no write, has its code tables keyed by hash when its own is. -/
theorem txCodesHashed_ofBlock {w : State}
    -- The code table of the state is keyed by hash.
    (hashed : CodesHashed w.code) :
    -- The three code tables of the state with no write are keyed by hash.
    TxCodesHashed (.ofBlock
      { preState := w, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }) :=
  ⟨empty, empty, hashed⟩

/-- A code that a hash-keyed state reads under a key has that key as its Keccak-256 hash. -/
theorem eq_keccak256_of_getCode {x : TransactionState}
    -- All three code tables are keyed by hash.
    (hashed : TxCodesHashed x) {k : Hash32} {c : ByteArray}
    -- Looking up `k` succeeds with bytecode `c`.
    (h : x.getCode k = .ok c) :
    -- The key equals the Keccak-256 hash of `c`.
    k = keccak256 c :=
  lookup hashed k c h

/-- A code that a hash-keyed state reads under the hash of an indicator collides with it.

That holds unless the code is itself an indicator. -/
theorem isCollision_of_getCode_indicator {x : TransactionState}
    -- All three code tables are keyed by hash.
    (hashed : TxCodesHashed x) {d : Address} {c : ByteArray}
    -- The state reads `c` under the hash of the indicator of `d`.
    (read : x.getCode (keccak256 (ecdsaDisabledIndicator d)) = .ok c)
    -- The code `c` is not an indicator.
    (plain : isEcdsaDisabledDelegation c = false) :
    -- The indicator of `d` and `c` collide under Keccak-256.
    IsCollision keccak256 (ecdsaDisabledIndicator d, c) := by
  refine ⟨?_, lookup hashed _ c read⟩
  intro eq
  change ecdsaDisabledIndicator d = c at eq
  exact Bool.false_ne_true (plain.symm.trans
    (eq ▸ isEcdsaDisabledDelegation_ecdsaDisabledIndicator d))

/-- On a hash-keyed state, each code under an indicator hash is an indicator iff none collides. -/
theorem indicatorsStored_iff_indicatorsApartFromState {x : TransactionState}
    -- All three code tables are keyed by hash.
    (hashed : TxCodesHashed x) :
    -- Every code stored under an indicator hash is an indicator.
    IndicatorsStored x ↔
      -- Every readable non-indicator has a hash distinct from every indicator.
      IndicatorsApartFromState x := by
  constructor
  · intro stored k c read plain d pair
    have eq := pair.2.trans (lookup hashed k c read).symm
    rw [← eq] at read
    exact Bool.false_ne_true (plain.symm.trans (stored d c read))
  · intro apart d c read
    cases mark : isEcdsaDisabledDelegation c with
    | true => rfl
    | false =>
      refine False.elim (apart _ c read mark d ⟨?_, lookup hashed _ c read⟩)
      rintro rfl
      exact Bool.false_ne_true
        (mark.symm.trans (isEcdsaDisabledDelegation_ecdsaDisabledIndicator d))

/-- A call message keeps all three code tables keyed by hash. -/
theorem txCodesHashed_processMessage [LawfulGasMeter M] {m : Message f}
    {x : TransactionState} {u : Substate} {g : M}
    -- The meter holds no more gas than the message.
    {held : GasMeter.gasHeld g ≤ m.gas}
    {y : { evm : Evm f M // GasMeter.gasHeld evm.gas ≤ m.gas }}
    -- The message succeeds.
    (h : processMessage f m x u g held = .ok y)
    -- All three code tables start keyed by hash.
    (hashed : TxCodesHashed x) :
    -- All three code tables end keyed by hash.
    TxCodesHashed y.val.state :=
  (messages m x u g held).1 y h hashed

/-- A create message keeps all three code tables keyed by hash. -/
theorem txCodesHashed_processCreateMessage [LawfulGasMeter M] {m : Message f}
    {x : TransactionState} {u : Substate} {g : M}
    -- The meter holds no more gas than the message.
    {held : GasMeter.gasHeld g ≤ m.gas}
    {y : { evm : Evm f M // GasMeter.gasHeld evm.gas ≤ m.gas }}
    -- The creation message succeeds.
    (h : processCreateMessage f m x u g held = .ok y)
    -- All three code tables start keyed by hash.
    (hashed : TxCodesHashed x) :
    -- All three code tables end keyed by hash.
    TxCodesHashed y.val.state :=
  (messages m x u g held).2 y h hashed

/-- A transaction from a hash-keyed block state ends with all three code tables keyed by hash. -/
theorem txCodesHashed_processTransaction {env : BlockEnvironment f} {b : BlockState}
    {inc : Included} {tx : Transaction} {pc : Address → Option Address} {lift : LiftedRules}
    {out : TransactionOutput}
    -- The transaction succeeds.
    (h : processTransaction env b inc tx pc lift = .ok out)
    -- Both block code tables start keyed by hash.
    (hashed : BlockCodesHashed b) :
    -- All three transaction code tables end keyed by hash.
    TxCodesHashed out.state :=
  plainTx h hashed

/-- A frame transaction keeps all three code tables keyed by hash. -/
theorem txCodesHashed_processFrameTransaction {env : BlockEnvironment f} {v : FrameValidation}
    {view : FrameTxEnv} {fees : FrameFees} {base blob : Nat} {x : TransactionState}
    {pc : Address → Option Address} {out : FrameTxOutput}
    -- The frame transaction succeeds.
    (h : processFrameTransaction f env v view fees base blob x pc = .ok out)
    -- All three code tables start keyed by hash.
    (hashed : TxCodesHashed x) :
    -- All three code tables end keyed by hash.
    TxCodesHashed out.state :=
  frameTx h hashed

/-- A successful block transition keeps the code table of the state keyed by hash. -/
theorem codesHashed_stateTransition {ch : BlockChain} {b : Block f Transaction}
    {check : Bool} {post : State}
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition ch b check = .ok post)
    -- The pre-block code table is keyed by hash.
    (hashed : CodesHashed ch.state.code) :
    -- The post-block code table is keyed by hash.
    CodesHashed post.code :=
  transition h hashed

/-- Every chain that a hash-keyed chain reaches keeps its code table keyed by hash. -/
theorem codesHashed_reaches {allowed : BlockChain → (f : Fork) → Block f Transaction → Prop}
    {ch last : BlockChain}
    -- The chain reaches `last` through allowed blocks, each before Hegotá.
    (run : ch.Reaches allowed last)
    -- The initial code table is keyed by hash.
    (hashed : CodesHashed ch.state.code) :
    -- The final code table is keyed by hash.
    CodesHashed last.state.code :=
  run.invariant (P := fun w => CodesHashed w.code) (fun _ h => transition h) hashed

end EthLib.Execution.Blocks
