module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Execution.Proofs.Blocks.IndicatorsKept
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.State.Alloc
import EthLib.Base.Proofs.Address
import EthLib.Execution.Proofs.Transactions.CodeRules
import EthLib.Execution.Proofs.Transactions.FirstFrameRel

/-!
# Proofs: code tables stay keyed by their Keccak-256 hash

Every code table built from allocation stays keyed by hash through execution.

Indicator storage then fails only for an explicit Keccak-256 collision.

Source: [EIP-7851][eip7851].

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

/-- Preservation of layered code-table hash integrity across a state step. -/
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

private theorem allocation {es : List AllocEntry} {w : State} (h : ofAllocEntries es = .ok w) :
    CodesHashed w.code := by
  unfold ofAllocEntries at h
  refine foldlM_ok_invariant_of_mem (fun w : State => CodesHashed w.code) ?_ empty h
  intro a e b _ ok he
  unfold addAllocEntry at he
  split at he
  · cases he
  · cases he
    exact insertCode ok e.code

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

-- A rollback takes its writes from the snapshot but its block from the running frame.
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

-- The transaction overlays the block in exactly the same way as the block overlays the state.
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

private theorem body {cfg : ChainConfig} {env : BlockEnvironment f} {block : Block f Transaction}
    {b : BlockState} {out : BlockOutput f} (h : applyBody cfg env block b = .ok out)
    (ok : BlockCodesHashed b) : BlockCodesHashed out.block := by
  obtain ⟨dao, start, txs, wd, req, hd, hs, ht, hw, hn, hq, hr, -⟩ := applyBody_eq_ok h
  have d : BlockCodesHashed dao := by
    unfold daoTransfer at hd
    split at hd
    · obtain ⟨tx, run, rfl⟩ := runAsTransaction_eq_ok hd
      unfold applyDaoFork at run
      exact merge (foldlM_ok_invariant_of_mem TxCodesHashed (fun _ _ _ _ x step =>
        same (codeWrites_moveEther step) (TransactionState.blockState_moveEther step) x)
        ⟨empty, ok⟩ run)
    · cases hd; exact ok
  have initial : BlockCodesHashed start.blockState := by
    obtain ⟨mid, beacon, noBeacon, history, noHistory⟩ := startSystemCalls_eq_ok hs
    have middle : BlockCodesHashed mid.blockState := by
      by_cases hf : .dencun ≤ f
      · obtain ⟨_, run, hj⟩ := beacon hf
        exact joinBody hj (system run d)
      · rw [noBeacon hf]; exact d
    by_cases hf : .pectra ≤ f
    · obtain ⟨_, run, hj⟩ := history hf
      exact joinBody hj (system run middle)
    · rw [noHistory hf]; exact middle
  have paid : BlockCodesHashed txs.body.blockState := by
    refine applyTransactions_invariant (fun o : BodyOutput f => BlockCodesHashed o.body.blockState)
      (fun _ prev step => ?_) initial ht
    rcases applyBodyTransaction_cases step with ⟨-, plain⟩ | ⟨_, -, -, frame⟩
    · obtain ⟨run, rfl⟩ := applyTransaction_steps plain
      exact joinBody run.bodyOk (plainTx run.outOk prev)
    · obtain ⟨_, _, check, run, hj, -⟩ := applyFrameTransaction_eq_ok frame
      obtain ⟨writes, parent⟩ := checkFrameInclusion_sameWrites check
      exact joinBody hj (frameTx run (same writes.codeWrites parent ⟨empty, prev⟩))
  have drawn : BlockCodesHashed wd.blockState := by
    by_cases hf : .shapella ≤ f
    · obtain ⟨_, run, hj⟩ := hw hf
      unfold withdrawalState at run
      exact joinBody hj (foldlM_ok_invariant_of_mem TxCodesHashed
        (fun _ _ _ _ x step => change step x) ⟨empty, paid⟩ run)
    · rw [hn hf]; exact paid
  have requested : BlockCodesHashed req.blockState := by
    obtain ⟨skip, calls⟩ := blockRequests_eq_ok hq
    by_cases hf : .pectra ≤ f
    · obtain ⟨_, _, -, run, e⟩ := calls hf
      rw [(RequestsOutput.mk.inj e).1]
      refine foldlM_ok_invariant_of_mem
        (fun o : RequestsOutput => BlockCodesHashed o.body.blockState)
        (fun _ _ _ _ prev step => ?_) drawn run
      obtain ⟨_, checked, hj, -⟩ := readRequest_eq_ok step
      exact joinBody hj (system (checkedSystemCall_ok checked).2.1 prev)
    · rw [(RequestsOutput.mk.inj (skip hf)).1]; exact drawn
  obtain ⟨_, run, e⟩ := runAsTransaction_eq_ok hr
  rw [e]
  apply merge
  unfold payRewards at run
  split at run
  · cases run; exact ⟨empty, requested⟩
  · obtain ⟨_, miner, rest⟩ := bind_ok_iff.mp run
    exact foldlM_ok_invariant_of_mem TxCodesHashed (fun _ _ _ _ x step => change step x)
      (change miner ⟨empty, requested⟩) rest

private theorem transition {ch : BlockChain} {b : Block f Transaction} {check : Bool} {w : State}
    (h : stateTransition ch b check = .ok w) (ok : CodesHashed ch.state.code) :
    CodesHashed w.code := by
  obtain ⟨-, -, _, _, _, -, run, -, -, rfl⟩ := stateTransition_eq_ok h
  have last := body run ⟨empty, ok⟩
  exact overlay last.1 last.2

-- Empty code is implicit, even if no table contains its key.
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

private def Apart (x : TransactionState) : Prop :=
  ∀ k c, x.getCode k = .ok c → isEcdsaDisabledDelegation c = false → IndicatorsApartFrom c

private theorem marked (ok : TxCodesHashed s) : IndicatorsStored s ↔ Apart s := by
  constructor
  · intro stored k c read plain d pair
    have eq := pair.2.trans (lookup ok k c read).symm
    rw [← eq] at read
    exact Bool.false_ne_true (plain.symm.trans (stored d c read))
  · intro apart d c read
    cases mark : isEcdsaDisabledDelegation c with
    | true => rfl
    | false =>
      refine False.elim (apart _ c read mark d ⟨?_, lookup ok _ c read⟩)
      rintro rfl
      exact Bool.false_ne_true
        (mark.symm.trans (isEcdsaDisabledDelegation_ecdsaDisabledIndicator d))

-- Finite case distinction for any Boolean property of an address.
private theorem addressCases (p : Address → Bool) :
    (∀ a, p a = true) ∨ ∃ a, p a = false := by
  rcases Decidable.em (∃ i : Fin (256 ^ 20), p (Address.ofNat i.val) = false) with ⟨i, h⟩ | h
  · exact .inr ⟨_, h⟩
  · refine .inl fun a => ?_
    cases bad : p a
    · apply False.elim
      apply h
      have bound := ByteOrder.ofBE_lt a.toList
      rw [Vector.length_toList] at bound
      refine ⟨⟨_, bound⟩, ?_⟩
      change p (ByteOrder.toBE 20 (ByteOrder.ofBE a.toList)) = false
      rw [ByteOrder.toBE_ofBE, bad]
    · rfl

private theorem failure (ok : TxCodesHashed s) (bad : ¬IndicatorsStored s) :
    ∃ d c, s.getCode (keccak256 (ecdsaDisabledIndicator d)) = .ok c ∧
      isEcdsaDisabledDelegation c = false ∧
      IsCollision keccak256 (ecdsaDisabledIndicator d, c) := by
  rcases addressCases (fun d => ((s.getCode (keccak256 (ecdsaDisabledIndicator d))).toOption.map
      isEcdsaDisabledDelegation).getD true) with all | ⟨d, hit⟩
  · apply False.elim
    apply bad
    intro d c read
    specialize all d
    rw [read] at all
    exact all
  · cases read : s.getCode (keccak256 (ecdsaDisabledIndicator d)) with
    | error e => rw [read] at hit; cases hit
    | ok c =>
      rw [read] at hit
      have plain : isEcdsaDisabledDelegation c = false := hit
      refine ⟨d, c, read, plain, ?_, lookup ok _ c read⟩
      intro eq
      change ecdsaDisabledIndicator d = c at eq
      exact Bool.false_ne_true (plain.symm.trans
        (eq ▸ isEcdsaDisabledDelegation_ecdsaDisabledIndicator d))

private def initial (w : State) := TransactionState.ofBlock ⟨w, ∅, ∅, ∅, ∅⟩


/-- Genesis state allocation produces a code table keyed by bytecode hash. -/
theorem codesHashed_ofAllocEntries {es : List AllocEntry} {w : State}
    -- The allocation succeeds with world state `w`.
    (h : ofAllocEntries es = .ok w) :
    -- Every code entry in `w` is keyed by its Keccak-256 hash.
    CodesHashed w.code :=
  allocation h

/-- Reading code from a hash-keyed transaction state returns bytecode matching the lookup key. -/
theorem getCode_hash_eq {x : TransactionState}
    -- All three code tables are keyed by hash.
    (ok : TxCodesHashed x) {k : Hash32} {c : ByteArray}
    -- Looking up `k` succeeds with bytecode `c`.
    (h : x.getCode k = .ok c) :
    -- The key equals the Keccak-256 hash of `c`.
    k = keccak256 c :=
  lookup ok k c h

/-- On a hash-keyed state, indicator storage holds exactly when readable non-indicators stay apart.
-/
theorem indicatorsStored_iff_apart {x : TransactionState}
    -- All three code tables are keyed by hash.
    (ok : TxCodesHashed x) :
    -- Every code stored under an indicator hash is an indicator.
    IndicatorsStored x ↔
      -- Every readable non-indicator has a hash distinct from every indicator.
      IndicatorsApartFromState x :=
  marked ok

/-- A failure of indicator storage on a hash-keyed state yields a Keccak-256 collision. -/
theorem exists_collision_of_not_indicatorsStored {x : TransactionState}
    -- All three code tables are keyed by hash.
    (ok : TxCodesHashed x)
    -- The indicator storage premise fails.
    (bad : ¬IndicatorsStored x) :
    -- Some delegate and readable non-indicator collide under Keccak-256.
    ∃ d c, x.getCode (keccak256 (ecdsaDisabledIndicator d)) = .ok c ∧
      isEcdsaDisabledDelegation c = false ∧
      IsCollision keccak256 (ecdsaDisabledIndicator d, c) :=
  failure ok bad

/-- A call message preserves layered code-table hash integrity. -/
theorem txCodesHashed_processMessage [LawfulGasMeter M] {m : Message f}
    {x : TransactionState} {u : Substate} {g : M}
    -- The meter holds no more gas than the message.
    {held : GasMeter.gasHeld g ≤ m.gas}
    {y : { evm : Evm f M // GasMeter.gasHeld evm.gas ≤ m.gas }}
    -- The message succeeds.
    (h : processMessage f m x u g held = .ok y)
    -- All three code tables start keyed by hash.
    (ok : TxCodesHashed x) :
    -- All three code tables end keyed by hash.
    TxCodesHashed y.val.state :=
  (messages m x u g held).1 y h ok

/-- A create message preserves layered code-table hash integrity. -/
theorem txCodesHashed_processCreateMessage [LawfulGasMeter M] {m : Message f}
    {x : TransactionState} {u : Substate} {g : M}
    -- The meter holds no more gas than the message.
    {held : GasMeter.gasHeld g ≤ m.gas}
    {y : { evm : Evm f M // GasMeter.gasHeld evm.gas ≤ m.gas }}
    -- The creation message succeeds.
    (h : processCreateMessage f m x u g held = .ok y)
    -- All three code tables start keyed by hash.
    (ok : TxCodesHashed x) :
    -- All three code tables end keyed by hash.
    TxCodesHashed y.val.state :=
  (messages m x u g held).2 y h ok

/-- A plain transaction preserves code-table hash integrity. -/
theorem txCodesHashed_processTransaction {env : BlockEnvironment f} {b : BlockState}
    {inc : Included} {tx : Transaction} {pc lift} {out : TransactionOutput}
    -- The transaction succeeds.
    (h : processTransaction env b inc tx pc lift = .ok out)
    -- Both block code tables start keyed by hash.
    (ok : BlockCodesHashed b) :
    -- All three transaction code tables end keyed by hash.
    TxCodesHashed out.state :=
  plainTx h ok

/-- A frame transaction preserves layered code-table hash integrity. -/
theorem txCodesHashed_processFrameTransaction {env : BlockEnvironment f}
    {v view fees base blob} {x : TransactionState} {pc out}
    -- The frame transaction succeeds.
    (h : processFrameTransaction f env v view fees base blob x pc = .ok out)
    -- All three code tables start keyed by hash.
    (ok : TxCodesHashed x) :
    -- All three code tables end keyed by hash.
    TxCodesHashed out.state :=
  frameTx h ok

/-- A valid block transition preserves world-state code-table hash integrity. -/
theorem codesHashed_stateTransition {ch : BlockChain} {b : Block f Transaction}
    {check} {post : State}
    -- The block transition succeeds.
    (h : stateTransition ch b check = .ok post)
    -- The pre-block code table is keyed by hash.
    (ok : CodesHashed ch.state.code) :
    -- The post-block code table is keyed by hash.
    CodesHashed post.code :=
  transition h ok

/-- Every reachable chain from a hash-keyed world state keeps its code table keyed by hash. -/
theorem codesHashed_reaches {allowed : BlockChain → (f : Fork) → Block f Transaction → Prop}
    {ch last : BlockChain}
    -- The chain reaches `last` through allowed blocks.
    (run : ch.Reaches allowed last)
    -- The initial code table is keyed by hash.
    (ok : CodesHashed ch.state.code) :
    -- The final code table is keyed by hash.
    CodesHashed last.state.code :=
  run.invariant (P := fun w => CodesHashed w.code) (fun _ h => transition h) ok

end EthLib.Execution.Blocks
