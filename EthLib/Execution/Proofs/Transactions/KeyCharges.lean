module

public import EthLib.Execution.Proofs.Transactions.FrameKey
import EthLib.Execution.Proofs.Evm.Instructions.SlotOwners
import EthLib.Base.Proofs.U256

/-!
# Outstanding charges for the words of an account key

[Set-key][set] writes distinct slots, so only an earlier frame can own a slot it clears.

The [refill][refill] reduces that owner's charge by the [price of one slot][price].

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
[refill]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#state-gas-attribution-and-refills
[price]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State

/-- The surviving words and the indices of the frames that paid for them and the indicator. -/
structure KeyCharges where
  /-- The first successful installation pays for the indicator. -/
  indicator : Option Nat := none
  /-- The last value written to each key slot, initially zero. -/
  word : Bytes32 → U256 := fun _ => 0
  /-- A nonzero word keeps its first payer until a write clears it. -/
  owner : Bytes32 → Option Nat := fun _ => none

namespace KeyCharges

/-- A key occupies the first two slots and can also occupy the third. -/
def slots : List Bytes32 :=
  [KEY_SLOT.toBeBytes, (KEY_SLOT + 1).toBeBytes, (KEY_SLOT + 2).toBeBytes]

/-- The state gas still due from frame `i` for the indicator and the words it owns. -/
def charge (q : KeyCharges) (i : Nat) : Nat :=
  (if q.indicator = some i then AUTH_BASE_STATE_GAS else 0) +
    (slots.map fun s => if q.owner s = some i then STORAGE_SET_STATE_GAS else 0).sum

/-- The indicator is charged only once. -/
def install (q : KeyCharges) (i : Nat) : KeyCharges :=
  { q with indicator := some (q.indicator.getD i) }

/-- A new nonzero word belongs to the frame that filled the empty slot. -/
def write (i : Nat) (q : KeyCharges) (item : Bytes32 × U256) : KeyCharges :=
  { q with
    word := fun s => if s = item.1 then item.2 else q.word s
    owner := fun s => if s = item.1 then
      if item.2 = 0 then none else some ((q.owner s).getD i)
      else q.owner s }

/-- Each live word has a payer, and all payers precede the next frame. -/
structure Valid (q : KeyCharges) (i : Nat) : Prop where
  /-- Any installation precedes this frame. -/
  installed : ∀ j, q.indicator = some j → j < i
  /-- Every slot owner has already run. -/
  earlier : ∀ s j, q.owner s = some j → j < i
  /-- Exactly the zero words have no owner. -/
  empty : ∀ s, q.owner s = none ↔ q.word s = 0

variable {q : KeyCharges} {i : Nat}

theorem Valid.no_charge (v : q.Valid i) : q.charge i = 0 := by
  have code : q.indicator ≠ some i := fun h => Nat.lt_irrefl i (v.installed i h)
  have words (s) : q.owner s ≠ some i := fun h => Nat.lt_irrefl i (v.earlier s i h)
  simp [charge, code, words, slots]

theorem Valid.next (v : q.Valid i) : q.Valid (i + 1) :=
  ⟨fun j h => Nat.lt_succ_of_lt (v.installed j h),
    fun s j h => Nat.lt_succ_of_lt (v.earlier s j h), v.empty⟩

theorem Valid.install (v : q.Valid i) : (q.install i).Valid (i + 1) := by
  refine ⟨fun j h => ?_, v.next.earlier, v.empty⟩
  cases hi : q.indicator with
  | none => simp [KeyCharges.install, hi] at h; omega
  | some k =>
    have := v.installed k hi
    simp [KeyCharges.install, hi] at h
    omega

private theorem Valid.write (v : q.Valid (i + 1)) (item : Bytes32 × U256) :
    (KeyCharges.write i q item).Valid (i + 1) := by
  refine ⟨v.installed, fun s j h => ?_, fun s => ?_⟩
  · by_cases eq : s = item.1
    · simp only [KeyCharges.write, eq, ↓reduceIte] at h
      split at h
      · cases h
      cases ho : q.owner item.1 with
      | none => simp [ho] at h; omega
      | some k =>
        have := v.earlier _ _ ho
        simp [ho] at h
        omega
    · exact v.earlier s j (by simpa [KeyCharges.write, eq] using h)
  · by_cases eq : s = item.1
    · by_cases zero : item.2 = 0 <;> simp [KeyCharges.write, eq, zero]
    · simpa [KeyCharges.write, eq] using v.empty s

theorem Valid.writes (v : q.Valid (i + 1)) (words : List (Bytes32 × U256)) :
    (words.foldl (write i) q).Valid (i + 1) := by
  induction words generalizing q with
  | nil => exact v
  | cons item rest ih => exact ih (v.write item)

private theorem distinct : slots.Nodup := by
  have a : KEY_SLOT.toBeBytes ≠ (KEY_SLOT + 1).toBeBytes :=
    fun eq => (by decide : KEY_SLOT ≠ KEY_SLOT + 1) (U256.toBeBytes_inj eq)
  have b : KEY_SLOT.toBeBytes ≠ (KEY_SLOT + 2).toBeBytes :=
    fun eq => (by decide : KEY_SLOT ≠ KEY_SLOT + 2) (U256.toBeBytes_inj eq)
  have c : (KEY_SLOT + 1).toBeBytes ≠ (KEY_SLOT + 2).toBeBytes :=
    fun eq => (by decide : KEY_SLOT + 1 ≠ KEY_SLOT + 2) (U256.toBeBytes_inj eq)
  simp only [slots, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨a, b⟩, c⟩

/-- Replacing one word changes only its own contribution to each frame's charge. -/
private theorem charge_write {s : Bytes32} (mem : s ∈ slots) (new : U256) (j : Nat) :
    (write i q (s, new)).charge j +
        (if q.owner s = some j then STORAGE_SET_STATE_GAS else 0) =
      q.charge j + (if (write i q (s, new)).owner s = some j then STORAGE_SET_STATE_GAS
        else 0) := by
  have nd := distinct
  simp only [slots, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at nd mem
  obtain ⟨⟨a, b⟩, c, _⟩ := nd
  rcases mem with rfl | rfl | rfl <;>
    simp only [charge, slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      write, a, b, c, Ne.symm a, Ne.symm b, Ne.symm c, ↓reduceIte] <;> omega

variable {sender : Address} {p paid : KeyPayment}

/-- Each new charge comes from the current pool and each refund from an earlier receipt. -/
private def Balanced (sender : Address) (i : Nat) (q : KeyCharges) (p : KeyPayment)
    (next : KeyCharges) (paid : KeyPayment) : Prop :=
  (∀ s, paid.st.owner? sender s = next.owner s) ∧
    paid.pool + next.charge i = p.pool + q.charge i ∧
    ∀ j, j ≠ i → next.charge j + paid.st.refunds.getD j 0 =
      q.charge j + p.st.refunds.getD j 0

private theorem pay_word {s : Bytes32} {new : U256} {access : AccessKind}
    -- The slot belongs to the key and has its entry owner.
    (mem : s ∈ slots) (owners : ∀ k, p.st.owner? sender k = q.owner k)
    -- The current word is zero exactly when no earlier frame owns it.
    (empty : q.owner s = none ↔ q.word s = 0) (old : q.owner s ≠ some i)
    -- This payment succeeded.
    (ok : payKeyWord .hegota sender i s 0 (q.word s) new access p = some paid) :
    -- The owner, pool and earlier refunds all account for this write.
    Balanced sender i q p (write i q (s, new)) paid := by
  have active : Fork.hegota ≥ .glamsterdam := by decide
  have pos : STORAGE_SET_STATE_GAS ≠ 0 := by decide
  have delta := charge_write (q := q) (i := i) mem new
  have now := delta i
  unfold payKeyWord at ok
  dsimp only at ok
  split at ok
  · cases ok
  rename_i enough
  cases ok
  simp only [sstoreStateRefill_eq, sstoreStateGas_eq, Balanced] at enough ⊢
  refine ⟨fun k => ?_, ?_, fun j ne => ?_⟩
  · cases h : q.owner s with
    | none =>
      have zero : q.word s = 0#256 := empty.mp h
      by_cases hn : new = 0#256 <;> by_cases eq : k = s <;>
        simp [active, zero, hn, pos, FrameTxState.refillSlot, FrameTxState.owner?_setOwner,
          owners, write, eq, h]
    | some owner =>
      have nz : q.word s ≠ 0#256 := fun e => by rw [empty.mpr e] at h; cases h
      have ne : owner ≠ i := fun eq => old (eq ▸ h)
      have erase (st : FrameTxState) (k : Bytes32) :
          (st.addRefund owner STORAGE_SET_STATE_GAS).owner? sender k =
            st.owner? sender k := rfl
      by_cases hn : new = 0#256 <;> by_cases eq : k = s <;>
        simp [active, nz, hn, pos, FrameTxState.refillSlot, owners, h, ne, erase,
          FrameTxState.owner?_eraseOwner, write, eq]
  · -- A clear never credits this frame. A fill must fit its remaining pool.
    cases h : q.owner s with
    | none =>
      have zero : q.word s = 0#256 := empty.mp h
      by_cases hn : new = 0#256 <;>
        simp [active, zero, hn, FrameTxState.refillSlot, write, h] at enough now ⊢ <;> omega
    | some owner =>
      have nz : q.word s ≠ 0#256 := fun e => by rw [empty.mpr e] at h; cases h
      have ne : owner ≠ i := fun eq => old (eq ▸ h)
      by_cases hn : new = 0#256 <;>
        simp [active, nz, hn, pos, FrameTxState.refillSlot, owners, write, h, ne] at now ⊢ <;>
        omega
  · -- The refund map adds the whole slot price only at the old owner's index.
    have d := delta j
    cases h : q.owner s with
    | none =>
      have zero : q.word s = 0#256 := empty.mp h
      by_cases hn : new = 0#256 <;>
        simp [active, zero, hn, pos, FrameTxState.refillSlot, FrameTxState.setOwner,
          write, h, Ne.symm ne] at d ⊢ <;> omega
    | some owner =>
      have nz : q.word s ≠ 0#256 := fun e => by rw [empty.mpr e] at h; cases h
      have prev : owner ≠ i := fun eq => old (eq ▸ h)
      by_cases hn : new = 0#256 <;> by_cases eq : owner = j <;>
        simp [active, nz, hn, pos, FrameTxState.refillSlot, owners, h, prev, eq, ne,
          FrameTxState.addRefund, FrameTxState.eraseOwner, Std.ExtTreeMap.getD_insert,
          write] at d ⊢ <;> omega

private theorem price_words {state : TransactionState} {words : List (Bytes32 × U256)}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    -- Each remaining slot still has its entry value and owner.
    (ready : ∀ s ∈ words.map Prod.fst, s ∈ slots ∧ state.getStorageOriginal sender s = 0 ∧
      state.getStorage sender s = q.word s ∧ (q.owner s = none ↔ q.word s = 0) ∧
      q.owner s ≠ some i)
    -- The writes do not revisit a slot.
    (distinctKeys : (words.map Prod.fst).Nodup)
    -- The journal agrees with the owners.
    (owners : ∀ s, p.st.owner? sender s = q.owner s)
    -- Pricing succeeds for all remaining words.
    (ok : (priceKeyWords .hegota state sender i warm p words).paid = some paid) :
    -- The individual word equations add up.
    Balanced sender i q p (words.foldl (write i) q) paid := by
  induction words generalizing p q with
  | nil =>
    rw [priceKeyWords] at ok
    cases ok
    exact ⟨owners, rfl, fun _ _ => rfl⟩
  | cons item rest ih =>
    obtain ⟨s, new⟩ := item
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinctKeys
    obtain ⟨mem, original, current, empty, old⟩ := ready s List.mem_cons_self
    rw [priceKeyWords] at ok
    split at ok
    · cases ok
    dsimp only at ok
    split at ok
    · cases ok
    rename_i next one
    rw [original, current] at one
    obtain ⟨own, pool, earlier⟩ := pay_word mem owners empty old one
    have remaining (k) (hk : k ∈ rest.map Prod.fst) :=
      ready k (List.mem_cons_of_mem _ hk)
    have later := ih (q := write i q (s, new)) (p := next) (by
      intro k hk
      have ne : k ≠ s := fun eq => fresh (eq ▸ hk)
      simpa only [write, ne, ↓reduceIte] using remaining k hk) tail own ok
    rw [List.foldl_cons]
    refine ⟨later.1, ?_, fun j hj => ?_⟩
    · have := later.2.1
      omega
    · exact (later.2.2 j hj).trans (earlier j hj)

/-- A successful operation pays for exactly its remaining words and installation. -/
theorem price {state : TransactionState} {env : FrameTxEnv} {pool : Nat} {st : FrameTxState}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)} {check : KeyCheck}
    {verifier : Address} {key : ByteArray} {words : List (Bytes32 × U256)}
    -- The sender needs no new account.
    (alive : state.isAccountAlive env.tx.sender = true)
    -- Only the first installation writes the indicator.
    (code : (state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH ↔ q.indicator = none)
    -- Storage and the journal agree with the earlier writes.
    (v : q.Valid i) (owners : ∀ s, st.owner? env.tx.sender s = q.owner s)
    -- Each key slot began at zero.
    (original : ∀ s ∈ slots, state.getStorageOriginal env.tx.sender s = 0)
    -- The current words are those that earlier frames left.
    (current : ∀ s ∈ slots, state.getStorage env.tx.sender s = q.word s)
    -- There are no pending refunds at entry.
    (clear : st.refunds = ∅)
    -- Pricing succeeded for this key.
    (ok : (priceSetKey .hegota state env i pool st warm check (keyWords verifier key)).writes =
      some (paid, words)) :
    -- The result uses the proposed words.
    let next := (keyWords verifier key).foldl (write i) (q.install i)
    words = keyWords verifier key ∧
      -- The journal records the surviving owners.
      (∀ s, paid.st.owner? env.tx.sender s = next.owner s) ∧
      -- No earlier refund adds to this frame's budget.
      paid.pool + next.charge i = pool ∧
      -- The refund at each earlier index is exactly the charge that disappeared.
      ∀ j, j ≠ i → next.charge j + paid.st.refunds.getD j 0 = q.charge j := by
  have shape : (keyWords verifier key).map Prod.fst = slots ∨
      (keyWords verifier key).map Prod.fst = slots.take 2 := by
    by_cases long : 43 < key.size
    · left; simp only [keyWords, long, ↓reduceIte]; rfl
    · right; simp only [keyWords, long, ↓reduceIte]; rfl
  have nd : ((keyWords verifier key).map Prod.fst).Nodup := by
    rcases shape with h | h <;> rw [h]
    · exact distinct
    · exact distinct.take
  have sub (s) (hs : s ∈ (keyWords verifier key).map Prod.fst) : s ∈ slots := by
    rcases shape with h | h <;> rw [h] at hs
    · exact hs
    · exact List.mem_of_mem_take hs
  have start : (q.install i).charge i = if q.indicator = none then AUTH_BASE_STATE_GAS else 0 := by
    have none := v.no_charge
    cases h : q.indicator with
    | none => simp [charge, install, h] at none ⊢; exact none
    | some j =>
      have ne := Nat.ne_of_lt (v.installed j h)
      simpa [charge, install, h, ne] using none
  have earlier (j) (ne : j ≠ i) : (q.install i).charge j = q.charge j := by
    cases h : q.indicator <;> simp [charge, install, h, Ne.symm ne]
  unfold priceSetKey at ok
  dsimp only at ok
  simp only [nonceStateGas, alive, ↓reduceIte, Nat.zero_add, code] at ok
  generalize (if q.indicator = none then SETSELFDELEGATE_WRITE_GAS else 0) = cost at ok
  rw [← start] at ok
  split at ok
  · cases ok
  rename_i enough
  split at ok
  · cases ok
  rename_i final bill
  cases ok
  have result := price_words (q := q.install i) (fun s hs => by
    have mem := sub s hs
    exact ⟨mem, original s mem, current s mem, v.empty s,
      fun eq => Nat.lt_irrefl i (v.earlier s i eq)⟩) nd owners bill
  dsimp only [Balanced] at result
  refine ⟨rfl, result.1, ?_, fun j ne => ?_⟩
  · rw [result.2.1, Nat.sub_add_cancel (by omega)]
  · rw [result.2.2 j ne, earlier j ne, clear]
    simp

end KeyCharges

end EthLib.Execution.Transactions
