module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
public import EthLib.Execution.Proofs.Evm.Logic.LessGas

/-!
# Proofs: the history storage contract of EIP-2935 keeps its ring in every reachable state

The contract keeps the hashes in its first 8191 slots, so every other slot reads 0.

Each call that runs its code keeps that, whoever calls it and whatever its gas.

So every state that a chain reaches from Cancun to BPO5 keeps it.

The chain must start where the contract holds its code and its storage meets the ring.

No block on the way may output or set another code with the Keccak-256 hash of the code.

Source: [EIP-2935][eip-2935-contract].

[eip-2935-contract]: https://eips.ethereum.org/EIPS/eip-2935#block-hash-history-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Blocks.SystemContract

/-- Every slot of the storage at or above 8191 reads 0. -/
def Ring (storage : Bytes32 → U256) : Prop :=
  ∀ slot : U256, HISTORY_SERVE_WINDOW ≤ slot.toNat → storage (U256.toBeBytes slot) = 0

/-- The empty storage is a ring. -/
theorem ring_empty : Ring fun _ => 0 := fun _ _ => rfl

variable {fork : Fork}

/-- A state that reads as a state where the contract keeps its ring keeps it too. -/
theorem goodAt_of_readsAs {tx S : TransactionState}
    (h : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring S) (reads : TransactionState.ReadsAs tx S) :
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring tx :=
  h.of_keepsAt (.of_eq (by simp only [TransactionState.getAccount,
      (reads.1 HISTORY_STORAGE_ADDRESS List.not_mem_nil).1])
    reads.2 (funext (reads.1 HISTORY_STORAGE_ADDRESS List.not_mem_nil).2.1))

/-- The write of a call from the system address keeps the ring. -/
theorem goodAt_of_writesStorage {S tx : TransactionState} {number : Nat} {word : U256}
    (h : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring S)
    (writes : WritesStorage HISTORY_STORAGE_ADDRESS
      (fun s => if s = setKey number then word else storageOf S HISTORY_STORAGE_ADDRESS s) S tx) :
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring tx := by
  obtain ⟨⟨hhash, hcode⟩, hring⟩ := h
  obtain ⟨hstore, -, hacc, hcodes⟩ := writes
  refine ⟨⟨by simp only [TransactionState.getAccount, hacc]; exact hhash,
    (hcodes _).trans hcode⟩, fun slot hslot => ?_⟩
  -- The written slot is below 8191.
  have hne : slot ≠ setKey number := fun e => by
    have := toNat_setKey_lt number
    rw [← e] at this
    omega
  have := hstore slot
  simp only [storageOf, hne, ↓reduceIte] at this
  rw [this]
  exact hring slot hslot

/-- The frame of a call that runs the code, from the system address or not, at any gas. -/
private theorem hoare_frame (hyp : CodeHyp CODE) (hfork : .shapella ≤ fork)
    {message : Message fork}
    {state : TransactionState} {substate : Substate}
    (good : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring state)
    (hat : message.currentTarget = HISTORY_STORAGE_ADDRESS) {g : Nat}
    (hg : 30000 * storageGasScale fork ≤ g) :
    HoareG fork (At CODE message 0 [] .empty g state substate .empty) fun z =>
      (z.running = false ∧ GoodAt HISTORY_STORAGE_ADDRESS CODE Ring z.state) ∨ Stuck z := by
  have hscale := one_le_storageGasScale fork
  -- The account of the contract exists, since it holds code.
  have hacc : (state.getAccountOptional message.currentTarget).isSome = true := by
    rw [hat]
    cases h : state.getAccountOptional HISTORY_STORAGE_ADDRESS with
    | some _ => rfl
    | none =>
      have := good.1.1
      simp [TransactionState.getAccount, h, State.EMPTY_ACCOUNT] at this
      exact absurd this.symm hyp.hash_ne
  by_cases hbound : message.blockEnv.number < 2 ^ 256
  · by_cases hcaller : message.caller = SYSTEM_ADDRESS
    · cases hstatic : message.isStatic
      · -- A call from the system address writes the slot of the parent number.
        refine Triple.consequence (specG_set hfork hcaller hstatic hacc hbound hg) (fun _ h => h)
          fun _ h => .inl ⟨h.1, goodAt_of_writesStorage good (hat ▸ h.2.2.2)⟩
      · -- A static call from the system address is stuck at SSTORE.
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        rw [hcaller, equal_SYSTEM_ADDRESS_self]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        exact Triple.consequence (sstore_stuck (by evm_code [CODE, CODE_NUMBER])
          (by evm_code [CODE, CODE_NUMBER]) (.inl hstatic)) (fun _ h => h) fun _ h => .inr h
    · -- Any other call only reads.
      exact Triple.consequence (specG_reads hfork hcaller hbound (by omega)) (fun _ h => h)
        fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2⟩
  · -- A block number that does not fit a word makes NUMBER fail.
    have hbig : 2 ^ 256 ≤ message.blockEnv.number := Nat.le_of_not_lt hbound
    have stuck : ∀ {pc : Nat} {stack : List U256} {g' : Nat}, (hlt : pc < CODE.size) →
        CODE[pc] = 0x43 →
        HoareG fork (At CODE message pc stack .empty g' state substate .empty) fun z =>
          (z.running = false ∧ GoodAt HISTORY_STORAGE_ADDRESS CODE Ring z.state) ∨ Stuck z :=
      fun hlt hbyte => Triple.consequence (number_stuck hlt hbyte hbig) (fun _ h => h)
        fun _ h => .inr h
    by_cases hcaller : message.caller = SYSTEM_ADDRESS
    · -- A call from the system address reads the number before it writes.
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      rw [hcaller, equal_SYSTEM_ADDRESS_self]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      exact stuck (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    · have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      by_cases hs : sub (BitVec.ofNat 256 message.data.size) 32#256 = 0
      · -- An input of 32 bytes reads the number.
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        evm_stepG [CODE, CODE_NUMBER]
        exact stuck (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
      · -- Any other input reverts first.
        evm_stepG [CODE, CODE_NUMBER]
        exact Triple.consequence (get_revertG hfork (by simp) (by omega)) (fun _ h => h)
          fun _ h => .inl ⟨h.1, goodAt_of_readsAs good h.2.1⟩

/-- The code of the contract meets what the proofs ask of it. -/
theorem codeHyp_CODE : CodeHyp CODE where
  -- The two hashes differ in their first byte, which the kernel computes.
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := delegatedAddress_CODE

/-- From Shapella, each call that runs the code keeps the ring, with one counter of gas. -/
theorem framesKeepCode (hyp : CodeHyp CODE) (hfork : .shapella ≤ fork) :
    FramesKeepCode HISTORY_STORAGE_ADDRESS CODE fork Nat Ring := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good _ hrun herr
  have start : At CODE message 0 [] .empty meter state substate .empty
      (startFrame message state substate meter) := by
    refine ⟨hcode, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← hcode]
    rfl
  exact low_of_halts_or_stuck (B := 30000 * storageGasScale fork)
    (fun _ hg => hoare_frame hyp hfork good hat hg) start within hrun herr

/-- From Cancun to BPO5, the ring holds in every state that a chain reaches.

The chain must start where the contract holds its code and its storage meets the ring.

No block on the way may output or set a code that collides with the code of the contract. -/
theorem ring_of_reaches {chain chain' : BlockChain}
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧ fork < .glamsterdam ∧
      BlockApart CODE chain block) chain')
    (start : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring (.ofBlock ⟨chain'.state, ∅, ∅, ∅, ∅⟩) :=
  reaches.goodAt codeHyp_CODE (fun _ _ _ h => h.1)
    (fun _ _ _ h _ => framesKeepCode codeHyp_CODE (Nat.le_trans (by decide) h.1))
    (fun _ _ _ h hg => absurd h.2.1 (Nat.not_lt.mpr hg)) (fun _ _ _ h => h.2.2) start

/-! ## Committed system calls -/

open EthLib.Base (Hash32)

private theorem inputWord_hash (hash : Hash32) :
    inputWord ⟨hash.toArray⟩ = U256.fromBeBytes hash := by
  have h := loadWord_wordBytes (U256.fromBeBytes hash)
  rw [wordBytes, U256.toBeBytes_fromBeBytes] at h
  exact h

private theorem restart_storage (tx : TransactionState) (a : Address) (key : Bytes32) :
    (TransactionState.ofBlock
      ⟨tx.incorporateTxIntoBlock.parent.applyChanges, ∅, ∅, ∅, ∅⟩).getStorage a key =
      tx.getStorage a key := by
  refine Eq.trans (b := tx.incorporateTxIntoBlock.parent.applyChanges.getStorage a key) ?_ ?_
  · simp [TransactionState.ofBlock, TransactionState.getStorage, State.StorageMap.slot]
  · rw [BlockState.getStorage_applyChanges]
    exact tx.getStorage_incorporateTxIntoBlock a key

private theorem restart_account (tx : TransactionState) (a : Address) :
    (TransactionState.ofBlock
      ⟨tx.incorporateTxIntoBlock.parent.applyChanges, ∅, ∅, ∅, ∅⟩).getAccountOptional
        a = tx.getAccountOptional a := by
  refine Eq.trans
    (b := tx.incorporateTxIntoBlock.parent.applyChanges.getAccountOptional a) ?_ ?_
  · simp [TransactionState.ofBlock, TransactionState.getAccountOptional]
  · rw [BlockState.getAccountOptional_applyChanges]
    exact tx.getAccountOptional_incorporateTxIntoBlock a

private theorem restart_code (tx : TransactionState) (hash : Hash32) :
    (TransactionState.ofBlock
      ⟨tx.incorporateTxIntoBlock.parent.applyChanges, ∅, ∅, ∅, ∅⟩).getCode hash =
      tx.getCode hash := by
  refine Eq.trans (b := tx.incorporateTxIntoBlock.parent.applyChanges.getCode hash) ?_ ?_
  · by_cases h : hash = State.EMPTY_CODE_HASH <;>
      simp [TransactionState.ofBlock, TransactionState.getCode, State.State.getCode, h]
  · rw [BlockState.getCode_applyChanges]
    exact tx.getCode_incorporateTxIntoBlock hash

/-- From Pectra, committing a history system call keeps its write and the deployed code. -/
theorem systemCall_commit_parent (hfork : .pectra ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} (hcode : codeAt block HISTORY_STORAGE_ADDRESS = .ok CODE)
    (hash : Hash32) (hnumber : 1 ≤ env.number) (hbound : env.number < 2 ^ 256) :
    ∃ out, systemCall env block HISTORY_STORAGE_ADDRESS ⟨hash.toArray⟩ = .ok out ∧
      out.error = none ∧ out.output = .empty ∧
      let fresh : BlockState := ⟨out.block.applyChanges, ∅, ∅, ∅, ∅⟩
      codeAt fresh HISTORY_STORAGE_ADDRESS = .ok CODE ∧
      WritesStorage HISTORY_STORAGE_ADDRESS
        (fun s => if s = slot (env.number - 1) then U256.fromBeBytes hash
          else storageOf (.ofBlock block) HISTORY_STORAGE_ADDRESS s)
        (.ofBlock block) (.ofBlock fresh) := by
  obtain ⟨out, hrun, herr, houtput, hwrites⟩ :=
    systemCall_set (data := ⟨hash.toArray⟩) hfork hcode hnumber hbound
  refine ⟨out, hrun, herr, houtput, ?_⟩
  intro fresh
  have hacc : ∀ a, (TransactionState.ofBlock fresh).getAccountOptional a =
      (TransactionState.ofBlock block).getAccountOptional a :=
    fun a => (restart_account out.state a).trans (hwrites.2.2.1 a)
  have hcodes : ∀ h, (TransactionState.ofBlock fresh).getCode h =
      (TransactionState.ofBlock block).getCode h :=
    fun h => (restart_code out.state h).trans (hwrites.2.2.2 h)
  constructor
  · simp only [codeAt, TransactionState.getAccount] at hcode ⊢
    rw [hacc, hcodes]
    exact hcode
  · refine ⟨fun s => ?_, fun a key ha => (restart_storage out.state a key).trans
      (hwrites.2.1 a key ha), hacc, hcodes⟩
    refine (restart_storage out.state _ _).trans ((hwrites.1 s).trans ?_)
    rw [setHash, inputWord_hash]

/-- Consecutive history system calls from a deployed state each commit one parent hash. -/
theorem exists_committed_trace (hfork : .pectra ≤ fork)
    {initial : BlockState} (hcode : codeAt initial HISTORY_STORAGE_ADDRESS = .ok CODE)
    {base count : Nat} (hash : Nat → Hash32) (env : Nat → BlockEnvironment fork)
    (hnumber : ∀ i, i < count → (env i).number = base + i + 1)
    (hbound : base + count < 2 ^ 256) :
    ∃ blocks : Nat → BlockState, blocks 0 = initial ∧
      (∀ i, i ≤ count → codeAt (blocks i) HISTORY_STORAGE_ADDRESS = .ok CODE) ∧
      ∀ i, i < count →
        (∃ out, systemCall (env i) (blocks i) HISTORY_STORAGE_ADDRESS
            ⟨(hash (base + i)).toArray⟩ = .ok out ∧
          out.error = none ∧ out.output = .empty ∧
          blocks (i + 1) = ⟨out.block.applyChanges, ∅, ∅, ∅, ∅⟩) ∧
        WritesStorage HISTORY_STORAGE_ADDRESS
          (fun s => if s = slot (base + i) then U256.fromBeBytes (hash (base + i))
            else storageOf (.ofBlock (blocks i)) HISTORY_STORAGE_ADDRESS s)
          (.ofBlock (blocks i)) (.ofBlock (blocks (i + 1))) := by
  -- The fallback makes the sequence total beyond the requested prefix.
  let advance (i : Nat) (block : BlockState) : BlockState :=
    match systemCall (env i) block HISTORY_STORAGE_ADDRESS
        ⟨(hash (base + i)).toArray⟩ with
    | .error _ => block
    | .ok out => ⟨out.block.applyChanges, ∅, ∅, ∅, ∅⟩
  let blocks : Nat → BlockState := Nat.rec initial advance
  have hcall (i : Nat) (hi : i < count)
      (deployed : codeAt (blocks i) HISTORY_STORAGE_ADDRESS = .ok CODE) :=
    systemCall_commit_parent hfork (env := env i) deployed (hash (base + i))
      (by rw [hnumber i hi]; omega) (by rw [hnumber i hi]; omega)
  have hnext (i : Nat) {out : SystemCallOutput}
      (hrun : systemCall (env i) (blocks i) HISTORY_STORAGE_ADDRESS
        ⟨(hash (base + i)).toArray⟩ = .ok out) :
      blocks (i + 1) = ⟨out.block.applyChanges, ∅, ∅, ∅, ∅⟩ := by
    change advance i (blocks i) = _
    simp only [advance, hrun]
  have hdeployed : ∀ i, i ≤ count → codeAt (blocks i) HISTORY_STORAGE_ADDRESS = .ok CODE := by
    intro i
    induction i with
    | zero => exact fun _ => hcode
    | succ i ih =>
      intro hi
      obtain ⟨out, hrun, -, -, hcode', -⟩ := hcall i (by omega) (ih (by omega))
      rw [hnext i hrun]
      exact hcode'
  refine ⟨blocks, rfl, hdeployed, ?_⟩
  intro i hi
  obtain ⟨out, hrun, herr, houtput, -, hwrites⟩ := hcall i hi (hdeployed i (Nat.le_of_lt hi))
  refine ⟨⟨out, hrun, herr, houtput, hnext i hrun⟩, ?_⟩
  rw [hnext i hrun]
  simpa only [hnumber i hi, Nat.add_sub_cancel] using hwrites

/-- The ring invariant survives each commit in a trace that starts with the invariant. -/
theorem goodAt_of_committed_trace {base count : Nat} {blocks : Nat → BlockState}
    (hash : Nat → Hash32)
    (hstart : GoodAt HISTORY_STORAGE_ADDRESS CODE Ring (.ofBlock (blocks 0)))
    (hbound : base + count < 2 ^ 256)
    (hwrites : ∀ i, i < count → WritesStorage HISTORY_STORAGE_ADDRESS
      (fun s => if s = slot (base + i) then U256.fromBeBytes (hash (base + i))
        else storageOf (.ofBlock (blocks i)) HISTORY_STORAGE_ADDRESS s)
      (.ofBlock (blocks i)) (.ofBlock (blocks (i + 1)))) :
    GoodAt HISTORY_STORAGE_ADDRESS CODE Ring (.ofBlock (blocks count)) := by
  induction count with
  | zero => exact hstart
  | succ i ih =>
    have hgood := ih (by omega) (fun j hj => hwrites j (by omega))
    have hkey : setKey (base + i + 1) = slot (base + i) := by
      have h := mod_sub_eq_slot (number := base + i + 1) (by omega) (by omega)
      rw [setKey, h, Nat.add_sub_cancel]
    apply goodAt_of_writesStorage (number := base + i + 1) hgood
    simpa only [hkey] using hwrites i (Nat.lt_succ_self i)

/-! ## Reads and eviction -/

/-- Two heights less than one window apart use distinct slots. -/
theorem slot_ne_of_lt {height parent : Nat}
    (hlt : height < parent) (hwindow : parent < height + HISTORY_SERVE_WINDOW) :
    slot height ≠ slot parent := by
  intro heq
  have h := congrArg BitVec.toNat heq
  have hmod (n : Nat) : (slot n).toNat = n % 8191 := by
    have hlt : n % 8191 < 8191 := Nat.mod_lt _ (by decide)
    simp only [slot, HISTORY_SERVE_WINDOW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (show n % 8191 < 2 ^ 256 by omega)]
  rw [hmod, hmod] at h
  simp only [HISTORY_SERVE_WINDOW] at hwindow
  omega

/-- One complete turn of the ring returns to the same slot. -/
theorem slot_eq_sub_window {parent : Nat} (hfull : HISTORY_SERVE_WINDOW ≤ parent) :
    slot parent = slot (parent - HISTORY_SERVE_WINDOW) := by
  simp only [HISTORY_SERVE_WINDOW] at hfull
  unfold slot HISTORY_SERVE_WINDOW
  rw [show parent % 8191 = (parent - 8191) % 8191 by omega]

/-- A write keeps the slot of each earlier height less than one window old. -/
theorem storage_unchanged_of_lt {height parent : Nat} {before after : U256 → U256} {word : U256}
    (hwrite : ∀ s, after s = if s = slot parent then word else before s)
    (hlt : height < parent) (hwindow : parent < height + HISTORY_SERVE_WINDOW) :
    after (slot height) = before (slot height) :=
  (hwrite _).trans (ite_eq_right (slot_ne_of_lt hlt hwindow))

/-- Each served height has its written hash or, before the trace, its initial word. -/
theorem storage_at_height {base count : Nat} (hash : Nat → Hash32) (read : Nat → U256 → U256)
    (hwrite : ∀ i, i < count → ∀ s, read (i + 1) s =
      if s = slot (base + i) then U256.fromBeBytes (hash (base + i)) else read i s)
    {height : Nat} (hlt : height < base + count)
    (hwindow : base + count ≤ height + HISTORY_SERVE_WINDOW) :
    read count (slot height) =
      if base ≤ height then U256.fromBeBytes (hash height) else read 0 (slot height) := by
  induction count with
  | zero =>
    exact (ite_eq_right (show ¬base ≤ height by omega)).symm
  | succ i ih =>
    by_cases heq : height = base + i
    · subst height
      rw [hwrite i (Nat.lt_succ_self i), ite_eq_left rfl,
        ite_eq_left (Nat.le_add_right _ _)]
    · rw [storage_unchanged_of_lt (hwrite i (Nat.lt_succ_self i)) (by omega) (by omega)]
      exact ih (fun j hj => hwrite j (by omega)) (by omega) (by omega)

/-- A full prefix holds the hash that the next parent write will evict at its slot. -/
theorem storage_before_eviction {base count : Nat} (hash : Nat → Hash32)
    (read : Nat → U256 → U256)
    (hwrite : ∀ i, i < count → ∀ s, read (i + 1) s =
      if s = slot (base + i) then U256.fromBeBytes (hash (base + i)) else read i s)
    (hfull : HISTORY_SERVE_WINDOW ≤ count) :
    read count (slot (base + count)) =
      U256.fromBeBytes (hash (base + count - HISTORY_SERVE_WINDOW)) := by
  have hpositive : 0 < HISTORY_SERVE_WINDOW := by decide
  rw [slot_eq_sub_window (by omega), storage_at_height hash read hwrite (by omega) (by omega),
    ite_eq_left (show base ≤ base + count - HISTORY_SERVE_WINDOW by omega)]

/-- The next parent hash replaces the word at the slot of the height one window earlier. -/
theorem storage_after_eviction {parent : Nat} {before after : U256 → U256} {word : U256}
    (hwrite : ∀ s, after s = if s = slot parent then word else before s)
    (hfull : HISTORY_SERVE_WINDOW ≤ parent) :
    after (slot (parent - HISTORY_SERVE_WINDOW)) = word := by
  rw [← slot_eq_sub_window hfull, hwrite, ite_eq_left rfl]

private theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hnodup : xs.Nodup) (hsubset : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnodup
    have hx : x ∈ ys := hsubset List.mem_cons_self
    -- Each tail entry belongs to the target list after the head's match is erased.
    have hrest : xs ⊆ ys.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnot (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (hsubset (List.mem_cons_of_mem _ hy))
    have hle := ih htail hrest
    rw [List.length_erase_of_mem hx] at hle
    have hpositive : 0 < ys.length := List.length_pos_of_mem hx
    simpa only [List.length_cons] using (show xs.length + 1 ≤ ys.length by omega)

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b h heq => h (Fin.succ_inj.mp heq)) ih⟩
    intro hmem
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hmem
    exact Fin.succ_ne_zero i hi

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have hi : i.val < (List.finRange n).length := by
    rw [List.length_finRange]
    exact i.isLt
  exact List.mem_of_getElem (List.getElem_finRange hi)

private theorem exists_slot_collision {n : Nat} (place : Fin (n + 1) → Fin n) :
    ∃ i j, i ≠ j ∧ place i = place j := by
  classical
  by_cases h : ∃ i j, i ≠ j ∧ place i = place j
  · exact h
  · have hinj : ∀ a b, place a = place b → a = b := by
      intro a b hab
      by_cases heq : a = b
      · exact heq
      · exact (h ⟨a, b, heq, hab⟩).elim
    have hn : ((List.finRange (n + 1)).map place).Nodup :=
      List.Pairwise.map _ (fun a b hab heq => hab (hinj a b heq)) (finRange_nodup _)
    have hle := length_le_of_nodup_subset (ys := List.finRange n) hn (fun {x} _ => mem_finRange x)
    simp only [List.length_map, List.length_finRange] at hle
    exact (Nat.not_succ_le_self n hle).elim

/-- A direct layout with one word per slot loses a value among a window plus one distinct hashes. -/
theorem exists_layout_loss (values : Fin (HISTORY_SERVE_WINDOW + 1) → Hash32)
    (hdistinct : Function.Injective values) (place : Fin (HISTORY_SERVE_WINDOW + 1) →
      Fin HISTORY_SERVE_WINDOW) (table : Fin HISTORY_SERVE_WINDOW → Hash32) :
    ∃ i j, i ≠ j ∧ place i = place j ∧
      (table (place i) ≠ values i ∨ table (place j) ≠ values j) := by
  obtain ⟨i, j, hne, hslot⟩ := exists_slot_collision place
  refine ⟨i, j, hne, hslot, ?_⟩
  by_cases hvalue : table (place i) = values i
  · exact .inr fun hj => hne (hdistinct (hvalue.symm.trans ((congrArg table hslot).trans hj)))
  · exact .inl hvalue

/-! ## Calls under the state gas meter -/

private theorem processMessage_history_answer {message : Message fork} {state : TransactionState}
    {substate : Substate} {result : Option U256} (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = CODE) (hpre : precompileAddress fork message = none)
    (hvalue : message.value = 0) (hfits : message.gas < 2 ^ 256)
    (hspec : Spec fork (At CODE message 0 [] .empty message.gas state substate .empty)
      (Answer state result)) :
    ∃ ended, processMessage fork message state substate
        (StateGasMeter.start message.gas message.reservoir) (Nat.le_refl _) = .ok ended ∧
      TransactionState.ReadsAs ended.val.state state ∧
      match result with
      | some word => ended.val.error = none ∧ ended.val.output = wordBytes word
      | none => ended.val.error = some .revert ∧ ended.val.output = .empty := by
  -- Both outcomes of the history lookup carry from the one-counter proof.
  have hcovered := hspec.covered (fun _ hat =>
    hat.ready supportedCode_CODE (zero_boundary CODE)) (by
      intro low answer
      cases result with
      | none => exact .inr answer.2.1
      | some _ => exact .inl answer.2.1)
  let meter := StateGasMeter.start message.gas message.reservoir
  have hstart : Covered (At CODE message 0 [] .empty message.gas state substate .empty)
      (startFrame message state substate meter) :=
    ⟨_, at_startFrame hcode _ _, ⟨meter, Nat.le_refl _, rfl⟩, hfits⟩
  obtain ⟨stopped, hrun, low, answer, follows, -⟩ := hcovered.runFrame
    (bound := message.gas) (runChild := processRunner fork message.gas) hstart (Nat.le_refl _)
  have hparis : ¬ fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  have hstate : startState fork message state = state := by simp [startState, hparis]
  have hmap := processMessage_map_val (Meter := StateGasMeter) (state := state)
    (substate := substate) (meter := meter) (held := Nat.le_refl _)
    (by simp [hvalue]) hpre (by simpa only [hstate] using hrun)
  change ∃ ended,
    processMessage fork message state substate meter (Nat.le_refl _) = .ok ended ∧ _
  cases hok : processMessage fork message state substate meter (Nat.le_refl _) with
  | error _ =>
    rw [hok] at hmap
    exact nomatch hmap
  | ok ended =>
    rw [hok] at hmap
    have heq : ended.val = rollbackOnError state stopped := Except.ok.inj hmap
    rcases follows with ⟨last, -, rfl⟩
    refine ⟨ended, rfl, ?_⟩
    obtain ⟨hreads, houtcome⟩ := answer
    cases result with
    | none =>
      have herr : ended.val.error = some .revert := by
        rw [heq]
        simp [rollbackOnError, houtcome.1]
      refine ⟨processMessage_reads_of_error hok (by simp [herr]), herr, ?_⟩
      rw [heq]
      simp [rollbackOnError, houtcome.1, houtcome.2]
    | some word =>
      have herr : low.error = none := houtcome.1
      have hrollback : rollbackOnError state (withStateGas low last) = withStateGas low last := by
        simp [rollbackOnError, herr]
      rw [heq, hrollback]
      exact ⟨hreads, houtcome⟩

section MeteredRead

variable {message : Message fork} {substate : Substate}

/-- A valid lookup after committed writes returns the exact hash or the initial slot bytes. -/
theorem processMessage_get_of_committed {base count : Nat} {blocks : Nat → BlockState}
    (hash : Nat → Hash32)
    (hwrites : ∀ i, i < count → WritesStorage HISTORY_STORAGE_ADDRESS
      (fun s => if s = slot (base + i) then U256.fromBeBytes (hash (base + i))
        else storageOf (.ofBlock (blocks i)) HISTORY_STORAGE_ADDRESS s)
      (.ofBlock (blocks i)) (.ofBlock (blocks (i + 1))))
    (hfork : .glamsterdam ≤ fork) (hcode : message.code = CODE)
    (htarget : message.currentTarget = HISTORY_STORAGE_ADDRESS)
    (hpre : precompileAddress fork message = none) (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hvalue : message.value = 0) (hgas : 5000 ≤ message.gas) (hfits : message.gas < 2 ^ 256)
    (hnumber : message.blockEnv.number = base + count) (hbound : base + count < 2 ^ 256)
    (hsize : message.data.size = 32) {height : Nat}
    (hinput : (inputWord message.data).toNat = height) (hlt : height < base + count)
    (hwindow : base + count ≤ height + HISTORY_SERVE_WINDOW) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message
        (.ofBlock (blocks count)) substate = .ok ended ∧
      TransactionState.ReadsAs ended.val.state (.ofBlock (blocks count)) ∧
      ended.val.error = none ∧ ended.val.output =
        if base ≤ height then ⟨(hash height).toArray⟩ else wordBytes
          (storageOf (.ofBlock (blocks 0)) HISTORY_STORAGE_ADDRESS (slot height)) := by
  let read (i : Nat) := storageOf (.ofBlock (blocks i)) HISTORY_STORAGE_ADDRESS
  have hshap : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hspec := spec_get (message := message)
    (state := TransactionState.ofBlock (blocks count))
    (substate := substate) (returnData := .empty) hshap hcaller
    (by omega) (by omega) (by rw [hsize]; decide) hgas
  have hget : getHash message.blockEnv.number
      (storageOf (.ofBlock (blocks count)) message.currentTarget) message.data =
      some (read count (slot height)) := by
    simp [getHash, hnumber, htarget, hinput, hsize, hlt, hwindow, read]
  rw [hget] at hspec
  obtain ⟨ended, hrun, hreads, herr, houtput⟩ :=
    processMessage_history_answer hfork hcode hpre hvalue hfits hspec
  refine ⟨ended, hrun, hreads, herr, houtput.trans ?_⟩
  rw [storage_at_height hash read (fun i hi => (hwrites i hi).1) hlt hwindow]
  split
  · rw [wordBytes, U256.toBeBytes_fromBeBytes]
  · rfl

/-- A malformed or out-of-window lookup reverts with empty output and preserves state reads. -/
theorem processMessage_revert_of_invalid {state : TransactionState}
    (hfork : .glamsterdam ≤ fork) (hcode : message.code = CODE)
    (hpre : precompileAddress fork message = none) (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hvalue : message.value = 0) (hgas : 5000 ≤ message.gas) (hfits : message.gas < 2 ^ 256)
    (hnumber : 1 ≤ message.blockEnv.number) (hbound : message.blockEnv.number < 2 ^ 256)
    (hsize : message.data.size < 2 ^ 256)
    (hinvalid : ¬(message.data.size = 32 ∧
      (inputWord message.data).toNat < message.blockEnv.number ∧
      message.blockEnv.number ≤ (inputWord message.data).toNat + HISTORY_SERVE_WINDOW)) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      TransactionState.ReadsAs ended.val.state state ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty := by
  have hshap : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hspec := spec_get (message := message) (state := state) (substate := substate)
    (returnData := .empty)
    hshap hcaller hnumber hbound hsize hgas
  have hget : getHash message.blockEnv.number (storageOf state message.currentTarget)
      message.data = none := by simp [getHash, hinvalid]
  rw [hget] at hspec
  exact processMessage_history_answer hfork hcode hpre hvalue hfits hspec

end MeteredRead

end EthLib.Execution.Blocks.HistoryStorage
