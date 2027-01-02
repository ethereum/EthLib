module

public import EthLib.Execution.Network.Pool
public import EthLib.Execution.Proofs.Blocks.ApplyAccessList
public import EthLib.Execution.Proofs.Blocks.CodesHashed
public import EthLib.Execution.Proofs.State.Credited
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabled
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.FrameTransactions.Codec

/-!
# Proofs: the pool of transactions

A node keeps exactly the transactions that pass alone, have a nonce not too low, and are funded.

From Hegotá, the sender's code must also be readable and not be an indicator of EIP-7851.

So the pool keeps each transaction that the next block could include.

It also keeps a transaction whose nonce is ahead of its sender's, which no block can include yet.

No transaction that a node may broadcast whole carries blobs, not even a frame transaction.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {chainId : UInt64} {state : TransactionState} {tx : Transaction}

/-- The pool keeps a transaction exactly when the transaction alone passes and names the sender.

Its nonce must be at least the sender's, and the balance must cover its maximum fees and value.

From Hegotá, the sender's code must be readable and must not be an indicator of EIP-7851. -/
theorem admitToPool_eq_ok_iff {sender : Address} :
    admitToPool fork chainId state tx = .ok sender ↔
      ∃ gas, checkTransaction fork chainId tx = .ok (sender, gas) ∧
        (state.getAccount sender).nonce.toNat ≤ tx.nonce.toNat ∧
        tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat ∧
        (.hegota ≤ fork → ∃ code, state.getCode (state.getAccount sender).codeHash = .ok code ∧
          Evm.isEcdsaDisabledDelegation code = false) := by
  by_cases h : .hegota ≤ fork <;>
    simp [admitToPool, h, bind_ok_iff, mapError_ok_iff, failIf_ok_iff,
      decide_eq_false_iff_not, Prod.exists]

/-- From Hegotá, once the transaction, nonce and balance pass, only the sender's code remains.

The pool refuses the sender exactly when its code is an indicator of EIP-7851. -/
theorem admitToPool_eq_of_getCode {sender : Address} {gas : Nat} {code : ByteArray}
    (hf : .hegota ≤ fork) (ht : checkTransaction fork chainId tx = .ok (sender, gas))
    (hn : (state.getAccount sender).nonce.toNat ≤ tx.nonce.toNat)
    (hb : tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat)
    (hc : state.getCode (state.getAccount sender).codeHash = .ok code) :
    admitToPool fork chainId state tx =
      if Evm.isEcdsaDisabledDelegation code then .error (.senderNotEoa sender) else .ok sender := by
  cases h : Evm.isEcdsaDisabledDelegation code <;>
    simp [admitToPool, ht, Nat.not_lt.mpr hn, Nat.not_lt.mpr hb, hf, hc, failIf, Except.mapError,
      bind, Except.bind, pure, Except.pure, h]

/-- From Hegotá, if the earlier checks pass, a failed code read reports the sender's code hash. -/
theorem admitToPool_eq_missingCode {sender : Address} {gas : Nat} {error : State.StateError}
    (hf : .hegota ≤ fork) (ht : checkTransaction fork chainId tx = .ok (sender, gas))
    (hn : (state.getAccount sender).nonce.toNat ≤ tx.nonce.toNat)
    (hb : tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat)
    (hc : state.getCode (state.getAccount sender).codeHash = .error error) :
    admitToPool fork chainId state tx =
      .error (.missingCode (state.getAccount sender).codeHash) := by
  simp [admitToPool, ht, Nat.not_lt.mpr hn, Nat.not_lt.mpr hb, hf, hc, failIf, Except.mapError,
    bind, Except.bind]

/-- A transaction that a pool keeps at a state is kept at any state that only credits its sender.

The two states are read at the same fork and for the same chain.

From Hegotá, the later state must also read the sender's code hash to the same code. -/
theorem admitToPool_of_onlyCredited {later : TransactionState} {sender : Address}
    -- The pool keeps the transaction at `state`, for `sender`.
    (h : admitToPool fork chainId state tx = .ok sender)
    -- The later state only credits the sender.
    (credited : (state.getAccount sender).OnlyCredited (later.getAccount sender))
    -- From Hegotá, the later state reads the sender's code hash to the same code.
    (code : .hegota ≤ fork → later.getCode (state.getAccount sender).codeHash =
      state.getCode (state.getAccount sender).codeHash) :
    -- The pool keeps the transaction at `later` too.
    admitToPool fork chainId later tx = .ok sender := by
  obtain ⟨gas, alone, fresh, funds, eoa⟩ := admitToPool_eq_ok_iff.mp h
  refine admitToPool_eq_ok_iff.mpr ⟨gas, alone, credited.nonce ▸ fresh,
    Nat.le_trans funds (BitVec.le_def.mp credited.balance), fun hf => ?_⟩
  obtain ⟨read, hread, plain⟩ := eoa hf
  exact ⟨read, by rw [credited.codeHash, code hf, hread], plain⟩

/-- A transaction that may enter the next block at a state is kept by a pool at that state.

So a pool never refuses what the next block could include. -/
theorem admitToPool_of_checkInclusion {env : Evm.BlockEnvironment fork} {used : BlockGas}
    {included : Included} (h : checkInclusion chainId env used state tx = .ok included) :
    admitToPool fork chainId state tx = .ok included.sender := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  -- The transaction alone passes, with the sender and the intrinsic gas of the block's check.
  have alone : checkTransaction fork chainId tx = .ok (run.sender, run.intrinsicGas) :=
    checkTransaction_eq_ok_iff.mpr ⟨run.chainOk, run.senderOk, run.intrinsicGasOk, run.contentsOk⟩
  -- The result holds the sender of the run.
  dsimp only [CheckInclusionRun.result]
  refine admitToPool_eq_ok_iff.mpr ⟨_, alone, Nat.le_of_eq run.nonceOk.symm, run.balanceOk, fun _ =>
    ⟨run.code, run.codeOk, ?_⟩⟩
  -- A disabled key would have failed the block's check of the sender.
  exact Bool.eq_false_iff.mpr fun hd =>
    checkSender_ne_ok_of_isEcdsaDisabledDelegation run.codeOk hd false run.checkSender_ok

/-- A transaction that the pool keeps, with a nonce ahead of its sender's, enters no block yet.

A block needs the nonce of the sender at that state, while the pool takes any nonce from it on. -/
theorem admitToPool_future_nonce {sender : Address}
    (h : admitToPool fork chainId state tx = .ok sender)
    (ahead : (state.getAccount sender).nonce.toNat < tx.nonce.toNat)
    (env : Evm.BlockEnvironment fork) (used : BlockGas) (included : Included) :
    checkInclusion chainId env used state tx ≠ .ok included := by
  intro hIncluded
  -- The pool names the sender that the block's check names.
  have same := admitToPool_of_checkInclusion hIncluded
  rw [h] at same
  cases same
  obtain ⟨run, rfl⟩ := checkInclusion_steps hIncluded
  have hNonce := run.nonceOk
  -- The result holds the sender of the run.
  dsimp only [CheckInclusionRun.result] at ahead
  omega

/-! ## Admission after a block

[EIP-7851, Validation][key] recommends eviction when the sender disables its ECDSA key.

Use the last change of each field in the [block access list][list] at the cached sender.

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7851.md#validation
[list]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#recording-semantics-by-change-type
-/

open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks

/-- A field that passed before needs a check only if the list gives it a new value. -/
private theorem lastChange_iff {α β : Type} (last : Option α) (value : α → β)
    {base : β} (test : β → Prop) (passed : test base) :
    test ((last.map value).getD base) ↔ ∀ change ∈ last, test (value change) := by
  cases last <;> simp [passed]

/-- From Hegotá, the last changes at the cached sender decide admission after a block. -/
theorem admitToPool_eq_ok_iff_of_stateTransition
    -- The chain, the block, the seal check, the resulting state, the list and the cached sender.
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool}
    {post : State.State} {bal : BlockAccessList} {sender : Address}
    -- The pool checks the sender's raw code from Hegotá.
    (hf : .hegota ≤ fork)
    -- The pool admitted this transaction at the parent, at the same fork and chain ID.
    (prior : admitToPool fork chain.config.chainId (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }) tx = .ok sender)
    -- The block passes the transition.
    (run : stateTransition chain block checkSeal = .ok post)
    -- The list has the hash in the header.
    (listed : BlockAccessList.hash bal =
      .ok (block.header.blockAccessListHash (Nat.le_trans (by decide) hf)))
    -- Its encoding does not collide with that of the list the body built.
    (bound : ¬ CollidesWithBuilt chain block bal)
    -- The parent state holds every account's code.
    (available : chain.state.HasCodes)
    -- The parent stores each code under its hash.
    (hashed : CodesHashed chain.state.code)
    -- No code a transaction finds collides with an indicator in its authorizations.
    (apart : IndicatorsApartIn chain block)
    -- No EIP-7851 indicator has the hash of empty code.
    (nonempty : IndicatorsNotEmpty)
    -- No account with nonce zero holds an EIP-7702 delegation in the parent state.
    (delegations : Evm.DelegationsHaveNonce fork (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage.
    (wipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
        none chain.verifiers) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
      ∀ address ∈ output.block.storageClears, Evm.WipeAllowed chain.state address)
    -- The sender's last listed code, or its former code, does not collide with its code after.
    (codes : ∀ old actual,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getAccountCode sender = .ok old →
      (TransactionState.ofBlock
        { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getAccountCode sender = .ok actual →
      ¬ IsCollision keccak256
        ((((bal.entry? sender).bind (·.codeChanges.getLast?)).map (·.code)).getD old, actual)) :
    -- The same transaction passes after the block exactly when all three tests pass.
    admitToPool fork chain.config.chainId (.ofBlock
      { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }) tx = .ok sender ↔
      -- The last listed nonce may equal the transaction nonce or fall below it.
      (∀ c ∈ (bal.entry? sender).bind (·.nonceChanges.getLast?), c.nonce.toNat ≤ tx.nonce.toNat) ∧
      -- The last listed balance covers the maximum fees and value.
      (∀ c ∈ (bal.entry? sender).bind (·.balanceChanges.getLast?),
        tx.maxGasFee + tx.value.toNat ≤ c.balance.toNat) ∧
      -- The last listed code does not disable the key.
      (∀ c ∈ (bal.entry? sender).bind (·.codeChanges.getLast?),
        Evm.isEcdsaDisabledDelegation c.code = false) := by
  have before := txCodesHashed_ofBlock hashed
  obtain ⟨hashes, output, recent, body, digest, rebuilt⟩ :=
    stateTransition_rebuild_of_wipeAllowed (Nat.le_trans (by decide) hf) apart (fun _ => nonempty)
      (fun _ _ read => (eq_keccak256_of_getCode before read).symm) delegations wipes run
  -- Use the list the successful transition built, even when the caller received it from a peer.
  rcases BlockAccessList.hash_binding listed digest with rfl | ⟨x, y, hx, hy, collision⟩
  · obtain ⟨balance, nonce, codeHash, -⟩ := rebuilt sender
    obtain ⟨gas, alone, fresh, funds, readable⟩ := admitToPool_eq_ok_iff.mp prior
    obtain ⟨old, readOld, enabled⟩ := readable hf
    -- The transition preserves both code availability and the keys of the code table.
    obtain ⟨actual, read⟩ :=
      (State.State.hasCodes_ofState_iff post).mpr (stateTransition_hasCodes available run) sender
    have after := txCodesHashed_ofBlock (codesHashed_stateTransition run hashed)
    let entry := output.body.accessListBuilder.build.entry? sender
    -- The rebuild gives a hash. Bind the bytes even when the list gives no code change.
    have same : ((entry.bind (·.codeChanges.getLast?)).map (·.code)).getD old = actual := by
      by_contra different
      apply codes old actual readOld read
      refine ⟨different, ?_⟩
      have oldHash := eq_keccak256_of_getCode before readOld
      have newHash := eq_keccak256_of_getCode after read
      simp only [TransactionState.getAccount, TransactionState.getAccountOptional,
        TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty] at oldHash newHash
      rw [codeHash, oldHash] at newHash
      refine Eq.trans ?_ newHash
      unfold BlockAccessList.codeHashAfter
      dsimp only [entry]
      cases entry.bind (·.codeChanges.getLast?) <;> rfl
    -- Reuse the successful check of the transaction alone, including sender recovery.
    simp only [admitToPool_eq_ok_iff, alone, hf, forall_const, read, Except.ok.injEq,
      Prod.mk.injEq, true_and, exists_eq_left']
    simp only [TransactionState.getAccount, TransactionState.getAccountOptional,
      TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty] at fresh funds ⊢
    rw [nonce, balance, ← same]
    exact and_congr (lastChange_iff _ _ (fun n : UInt64 => n.toNat ≤ tx.nonce.toNat) fresh)
      (and_congr (lastChange_iff _ _ (fun b : U256 => tx.maxGasFee + tx.value.toNat ≤ b.toNat)
        funds) (lastChange_iff _ _ (fun c => Evm.isEcdsaDisabledDelegation c = false) enabled))
  · exact absurd ⟨hashes, output, x, y, recent, body, hx, hy, collision⟩ bound

/-! ## Peer actions and broadcasts -/

/-- A node disconnects a peer only for a type byte that no fork defines: 0, or no type's byte. -/
theorem peerAction_eq_disconnect_iff {error : InclusionError} :
    peerAction error = .disconnect ↔
      ∃ type, error = .transaction (.unsupportedType type) ∧
        (type = 0 ∨ TxType.ofByte? type = none) := by
  cases error with
  | transaction e =>
    cases e with
    | unsupportedType type =>
      cases h : TxType.ofByte? type with
      | none => simp [peerAction, h]
      | some t =>
        obtain rfl := TxType.ofByte?_eq_some_iff.mp h
        cases t <;> simp [peerAction, TxType.ofByte?_toByte] <;> decide
    | _ => simp [peerAction]
  | _ => simp [peerAction]

/-- The transactions that a node may send whole hold no blob transaction. -/
theorem transactions_no_blob (txs : List Transaction) :
    ∀ tx ∈ txs.filter mayBroadcastWhole, ∀ blob, tx ≠ .blob blob := by
  intro tx member blob same
  subst same
  simp [mayBroadcastWhole, mayBroadcastType, Transaction.type] at member

/-- The transactions that a node may send whole carry no blobs. -/
theorem blobHashes_of_mayBroadcastWhole {tx : Transaction} (h : mayBroadcastWhole tx = true) :
    tx.blobHashes = [] := by
  cases tx <;> simp_all [mayBroadcastWhole, mayBroadcastType, Transaction.type,
    Transaction.blobHashes, List.isEmpty_iff]

/-- The wire form of a transaction may go whole exactly when the transaction may.

The fork must have the kind of the transaction. -/
theorem mayBroadcastWire_of_encodeTransaction {fork : Fork} {t : Transaction}
    {bytes raw : ByteArray} (h : encodeTransaction t = .ok bytes) (hFork : t.typeAddedAt ≤ fork) :
    mayBroadcastWire fork ⟨.bytes bytes, raw⟩ = mayBroadcastWhole t := by
  -- A frame transaction: the payload after its type decodes back to it at the fork.
  by_cases hf : ∃ f, t = .frame f
  · obtain ⟨f, rfl⟩ := hf
    simp only [encodeTransaction, map_ok_iff] at h
    obtain ⟨payload, hp, rfl⟩ := h
    have hget : (typedBytes .frame payload).data[0]? = some FRAME_TX_TYPE := by
      simp only [typedBytes, ByteArray.data_append]
      rw [Array.getElem?_append_left (by simp)]
      rfl
    have hegota : Fork.hegota ≤ fork := by
      simpa [Transaction.typeAddedAt, Transaction.type, TxType.since] using hFork
    have hd : FrameTransactions.FrameTransaction.decode payload = .ok f :=
      FrameTransactions.FrameTransaction.decode_encode hp
    simp only [mayBroadcastWire, hget, hegota, true_and, ↓reduceIte, extract_typedBytes,
      mayBroadcastFrame, hd, mayBroadcastWhole]
  obtain ⟨h0, hLegacy, hTyped⟩ := encodeTransaction_head h
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  -- A transaction of another kind is no frame transaction, and `mayBroadcastWhole` reads its type.
  have htf : t.type ≠ .frame := fun e => hf (by cases t <;> simp_all [Transaction.type])
  have hw : mayBroadcastWhole t = mayBroadcastType t.type := by
    cases t <;> simp_all [mayBroadcastWhole]
  -- The first byte is not the frame type: a legacy one is at least `0xc0`, a typed one below 6.
  have hne : bytes[0] ≠ FRAME_TX_TYPE := by
    by_cases hl : t.type = .legacy
    · intro e
      have := hLegacy.mp hl
      rw [e] at this
      exact absurd this (by decide)
    · intro e
      have hb : TxType.ofByte? FRAME_TX_TYPE = some t.type :=
        TxType.ofByte?_eq_some_iff.mpr ((hTyped hl).symm.trans e)
      have h6 : TxType.ofByte? FRAME_TX_TYPE = some .frame := by decide
      exact htf (Option.some.inj (h6.symm.trans hb)).symm
  simp only [mayBroadcastWire, hget, hne, and_false, ↓reduceIte, hw]
  by_cases hl : t.type = .legacy
  · -- A legacy transaction starts with a byte of no type, and it is no blob transaction.
    have hNone := TxType.ofByte?_eq_none_of_le
      (UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xc0) (hLegacy.mp hl))
    rw [hNone, hl]
    rfl
  · -- A typed transaction starts with the byte of its type.
    rw [hTyped hl, TxType.ofByte?_toByte]
    rfl

end EthLib.Execution.Network
