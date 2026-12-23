module

public import EthLib.Base.Proofs.MapM
public import EthLib.Engine.Block
public import EthLib.Execution.Proofs.Blocks.TypedRoots
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Cryptography.Proofs.Hash.Sha256
import EthLib.Base.Proofs.U256
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: a payload and its block determine each other

A payload whose block hash is the hash of its header is the payload of its block.

A block of the shape that a payload gives comes back from its payload.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork}

/-! ## Pieces -/

/-- A timestamp of 64 bits keeps its value in the 256-bit field of a header. -/
theorem toNat_ofNat_timestamp (t : UInt64) : (BitVec.ofNat 256 t.toNat).toNat = t.toNat := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans t.toNat_lt (by decide))

/-- Decoded transactions encode back to their bytes, and the fork has their kinds. -/
theorem encode_of_decodeTransactions {index : Nat} {bytes : List ByteArray}
    {txs : List Transaction} (h : decodeTransactions fork index bytes = .ok txs) :
    txs.mapM encodeTransaction = .ok bytes ∧ ∀ tx ∈ txs, tx.typeAddedAt ≤ fork := by
  induction bytes generalizing index txs with
  | nil =>
    simp only [decodeTransactions, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [pure, Except.pure]
  | cons b rest ih =>
    simp only [decodeTransactions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i tx hTx
      split at h
      · cases h
      · rename_i txs' hRest
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hTx' : decodeTransaction fork b = .ok tx := by
          unfold Except.mapError at hTx
          split at hTx <;> simp_all
        obtain ⟨hEnc, hFork⟩ := encodeTransaction_of_decodeTransaction hTx'
        obtain ⟨ihEnc, ihFork⟩ := ih hRest
        refine ⟨?_, ?_⟩
        · simp [List.mapM_cons, hEnc, ihEnc, bind, Except.bind, pure, Except.pure]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hFork
          · exact ihFork t ht

/-- Transactions of the fork's kinds decode from their bytes. -/
theorem decodeTransactions_of_encode {index : Nat} {bytes : List ByteArray}
    {txs : List Transaction} (h : txs.mapM encodeTransaction = .ok bytes)
    (hFork : ∀ tx ∈ txs, tx.typeAddedAt ≤ fork) :
    decodeTransactions fork index bytes = .ok txs := by
  induction txs generalizing index bytes with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | cons tx rest ih =>
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hB
      split at h
      · cases h
      · rename_i bs hBs
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hDec := decodeTransaction_encodeTransaction hB (hFork tx (List.mem_cons_self ..))
        have hRest := ih (index := index + 1) hBs fun t ht => hFork t (List.mem_cons_of_mem _ ht)
        simp [decodeTransactions, hDec, hRest, Except.mapError, bind, Except.bind, pure,
          Except.pure]

/-! ## Payload to block to payload -/

namespace ExecutionPayload

/-- The block of a payload has the payload's block hash, no ommers, and the fields of EIP-3675.

Its mix digest is the RANDAO mix of the payload, as EIP-4399 asks. -/
theorem toBlock_shape {p : ExecutionPayload fork}
    {beacon : Since .dencun fork Hash32} {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction} (h : p.toBlock beacon requests accessList slot = .ok b) :
    b.header.hash = .ok p.blockHash ∧ b.ommers = [] ∧ b.header.ommersHash = EMPTY_OMMER_HASH ∧
      b.header.difficulty = 0 ∧ b.header.nonce = Vector.replicate 8 0 ∧
      b.header.prevRandao = p.prevRandao := by
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, bind_ok_iff,
    Base.pure_eq_ok, Except.ok.injEq, mapError_ok_iff] at h
  obtain ⟨_, ⟨txs, -, root, -, _, -, _, ⟨wr, -, rfl⟩, rfl⟩, _, ⟨computed, hHash, hCheck⟩, rfl⟩ :=
    h
  have hComputed : computed = p.blockHash := by
    split at hCheck
    · assumption
    · cases hCheck
  subst hComputed
  exact ⟨hHash, rfl, rfl, rfl, rfl, rfl⟩

/-- A payload whose block hash is the hash of its header is the payload of its block. -/
theorem ofBlock_toBlock (hParis : .paris ≤ fork)
    {p : ExecutionPayload fork} {beacon : Since .dencun fork Hash32}
    {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction}
    (h : p.toBlock beacon requests accessList slot = .ok b) : ofBlock hParis b = some p := by
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, bind_ok_iff,
    Base.pure_eq_ok, Except.ok.injEq, mapError_ok_iff] at h
  obtain ⟨_, ⟨txs, hTxs, root, -, _, -, _, ⟨wr, -, rfl⟩, rfl⟩, _, ⟨computed, hHash, hCheck⟩, rfl⟩ :=
    h
  have hComputed : computed = p.blockHash := by
    split at hCheck
    · assumption
    · cases hCheck
  subst hComputed
  obtain ⟨hEnc, -⟩ := encode_of_decodeTransactions hTxs
  simp only [ofBlock, hEnc, hHash, Except.toOption, Option.bind_eq_bind, Option.bind_some,
    toNat_ofNat_timestamp, Uint64.ofNat?_toNat, U256.ofNat?_toNat]
  cases p
  simp [pure]

/-- A block comes back from its payload when it has the shape that a payload gives. -/
theorem toBlock_ofBlock
    -- The fork is Paris or later.
    (hParis : .paris ≤ fork)
    -- The block and its payload.
    {b : Block fork Transaction} {p : ExecutionPayload fork}
    -- From Pectra, the request lists given.
    (requests : Since .pectra fork (List ByteArray))
    -- From Glamsterdam, the bytes of the block access list and the slot number given.
    (accessList : Since .glamsterdam fork ByteArray) (slot : Since .glamsterdam fork UInt64)
    -- The payload of the block is `p`.
    (h : ofBlock hParis b = some p)
    -- The block has no ommers.
    (hOmmers : b.ommers = [])
    -- Its ommers hash is the one of EIP-3675.
    (hOmmersHash : b.header.ommersHash = EMPTY_OMMER_HASH)
    -- Its difficulty is 0, as EIP-3675 sets it.
    (hDifficulty : b.header.difficulty = 0)
    -- Its nonce is eight zero bytes, as EIP-3675 sets it.
    (hNonce : b.header.nonce = Vector.replicate 8 0)
    -- The fork has the kind of each transaction.
    (hForks : ∀ tx ∈ b.transactions, tx.typeAddedAt ≤ fork)
    -- Its transactions root is that of its transactions.
    (hTransactionsRoot : transactionsRoot b.transactions = .ok b.header.transactionsRoot)
    -- From Shapella, its withdrawals root is that of its withdrawals.
    (hWithdrawalsRoot :
      ∀ hf, withdrawalsRoot (b.withdrawals hf) = .ok (b.header.withdrawalsRoot hf))
    -- From Pectra, its requests hash is that of the request lists given.
    (hRequests : ∀ hf, b.header.requestsHash hf = requestsHash (requests hf))
    -- From Glamsterdam, its access list hash is that of the bytes given.
    (hAccessList :
      ∀ hf, blockAccessListHashOf (accessList hf) = .ok (b.header.blockAccessListHash hf))
    -- From Glamsterdam, its slot number is the one given.
    (hSlot : ∀ hf, slot hf = b.header.slotNumber hf) :
    -- The block of the payload, with the parent beacon block root of `b`, is `b`.
    p.toBlock b.header.parentBeaconBlockRoot requests accessList slot = .ok b := by
  simp only [ofBlock, Except.toOption, Option.bind_eq_bind] at h
  cases hBytes : b.transactions.mapM encodeTransaction with
  | error => simp [hBytes] at h
  | ok bytes =>
  cases hHash : b.header.hash with
  | error => simp [hBytes, hHash] at h
  | ok blockHash =>
  simp only [hBytes, hHash, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨number, hN, gasLimit, hG, gasUsed, hU, time, hT, base, hB, h⟩ := h
  simp only [pure, Option.some.injEq] at h
  subst h
  replace hN := Uint64.ofNat?_eq_some_iff.mp hN
  replace hG := Uint64.ofNat?_eq_some_iff.mp hG
  replace hU := Uint64.ofNat?_eq_some_iff.mp hU
  replace hT := Uint64.ofNat?_eq_some_iff.mp hT
  replace hB := U256.ofNat?_eq_some_iff.mp hB
  have hDec := decodeTransactions_of_encode (index := 0) hBytes hForks
  obtain ⟨_, hBytes', hRoot⟩ := transactionsRoot_eq_ok_iff.mp hTransactionsRoot
  cases hBytes.symm.trans hBytes'
  have hWr : Since.sequence (fork := fork) (fun hf => (withdrawalsRoot (b.withdrawals hf)).mapError
      fun _ => PayloadError.noEncoding) = .ok b.header.withdrawalsRoot :=
    Since.sequence_eq_ok_iff.mpr fun hf => by simp [hWithdrawalsRoot hf, Except.mapError]
  simp only [Except.mapError] at hWr
  have hAl : Since.sequence (fork := fork) (fun hf => blockAccessListHashOf (accessList hf)) =
      .ok b.header.blockAccessListHash := Since.sequence_eq_ok_iff.mpr hAccessList
  have hSl : slot = b.header.slotNumber := funext hSlot
  subst hSl
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, hDec, hRoot, bind,
    Except.bind, Except.mapError, pure, Except.pure, hWr, hAl]
  -- Each number of the payload has the value of the field of the header that it came from.
  have hTime : BitVec.ofNat 256 time.toNat = b.header.timestamp := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_timestamp, hT]
  have hHeader : ({ b.header with
      ommersHash := EMPTY_OMMER_HASH, difficulty := 0,
      number := number.toNat, gasLimit := gasLimit.toNat, gasUsed := gasUsed.toNat,
      timestamp := BitVec.ofNat 256 time.toNat,
      nonce := Vector.replicate 8 0,
      baseFeePerGas := fun _ => base.toNat,
      requestsHash := fun hf => requestsHash (requests hf) } :
      Header fork) = b.header := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      txs, ommers, ws⟩ := b
    dsimp only at *
    subst hOmmersHash hDifficulty hNonce
    simp only [← hN, ← hG, ← hU, hTime, ← hB, ← hRequests]
  dsimp only at hHeader
  rw [hHeader]
  simp only [hHash, ite_true]
  obtain ⟨header, txs, ommers, ws⟩ := b
  dsimp only at hOmmers
  subst hOmmers
  rfl

/-! ## The block access list, from Glamsterdam -/

/-- Bytes give the hash of a block access list exactly when they are the RLP form of one.

The hash is then the Keccak-256 hash of the bytes, as EIP-7928 writes. -/
theorem blockAccessListHashOf_eq_ok_iff (bytes : ByteArray) (hash : Hash32) :
    blockAccessListHashOf bytes = .ok hash ↔
      (∃ bal : BlockAccessList, Serialization.Rlp.Codec.decode bytes = .ok bal) ∧
        hash = keccak256 bytes := by
  unfold blockAccessListHashOf
  split
  · rename_i bal hbal
    constructor
    · intro h
      cases h
      exact ⟨⟨bal, hbal⟩, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl
  · rename_i e he
    simp only [reduceCtorEq, false_iff, not_and, he]
    rintro ⟨_, hbal⟩
    cases hbal

/-- Bytes that are not the RLP form of a block access list fail with the reason that names it. -/
theorem blockAccessListHashOf_eq_error_iff (bytes : ByteArray) (e : PayloadError) :
    blockAccessListHashOf bytes = .error e ↔
      (∀ bal : BlockAccessList, Serialization.Rlp.Codec.decode bytes ≠ .ok bal) ∧
        e = .invalidBlockAccessList := by
  unfold blockAccessListHashOf
  split
  · rename_i bal hbal
    simp only [reduceCtorEq, false_iff, not_and, hbal]
    exact fun h => absurd rfl (h bal)
  · rename_i err he
    constructor
    · intro h
      cases h
      exact ⟨fun _ hbal => (by rw [he] at hbal; cases hbal), rfl⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- From Glamsterdam, the access list of a payload with a block is the RLP form of one.

Its hash is the hash in the header of the block. -/
theorem toBlock_accessList {p : ExecutionPayload fork} {beacon : Since .dencun fork Hash32}
    {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction} (h : p.toBlock beacon requests accessList slot = .ok b)
    (hf : .glamsterdam ≤ fork) :
    (∃ bal : BlockAccessList, Serialization.Rlp.Codec.decode (accessList hf) = .ok bal) ∧
      b.header.blockAccessListHash hf = keccak256 (accessList hf) := by
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, bind_ok_iff,
    Base.pure_eq_ok, Except.ok.injEq, mapError_ok_iff] at h
  obtain ⟨_, ⟨txs, -, root, -, accessHash, hAccess, _, ⟨wr, -, rfl⟩, rfl⟩, -, -, rfl⟩ := h
  exact (blockAccessListHashOf_eq_ok_iff _ _).mp (Since.sequence_eq_ok_iff.mp hAccess hf)

/-- From Glamsterdam, the block of a payload holds the slot that it is given. -/
theorem toBlock_slotNumber {p : ExecutionPayload fork} {beacon : Since .dencun fork Hash32}
    {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction} (h : p.toBlock beacon requests accessList slot = .ok b)
    (hf : .glamsterdam ≤ fork) : b.header.slotNumber hf = slot hf := by
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, bind_ok_iff,
    Base.pure_eq_ok, Except.ok.injEq, mapError_ok_iff] at h
  obtain ⟨_, ⟨txs, -, root, -, accessHash, -, _, ⟨wr, -, rfl⟩, rfl⟩, -, -, rfl⟩ := h
  rfl

/-- From Pectra, the block of a payload commits to the requests that it is given. -/
theorem toBlock_requestsHash {p : ExecutionPayload fork} {beacon : Since .dencun fork Hash32}
    {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction} (h : p.toBlock beacon requests accessList slot = .ok b)
    (hf : .pectra ≤ fork) : b.header.requestsHash hf = requestsHash (requests hf) := by
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, bind_ok_iff,
    Base.pure_eq_ok, Except.ok.injEq, mapError_ok_iff] at h
  obtain ⟨_, ⟨txs, -, root, -, accessHash, -, _, ⟨wr, -, rfl⟩, rfl⟩, -, -, rfl⟩ := h
  rfl

/-- The block of a payload has the number and the timestamp of the payload. -/
theorem toBlock_number_timestamp {p : ExecutionPayload fork} {beacon : Since .dencun fork Hash32}
    {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    {b : Block fork Transaction} (h : p.toBlock beacon requests accessList slot = .ok b) :
    b.header.number = p.blockNumber.toNat ∧ b.header.timestamp.toNat = p.timestamp.toNat := by
  simp only [toBlock, toBlockUnchecked, toHeader, checkBlockHash, bind_ok_iff,
    Base.pure_eq_ok, Except.ok.injEq, mapError_ok_iff] at h
  obtain ⟨_, ⟨txs, -, root, -, accessHash, -, _, ⟨wr, -, rfl⟩, rfl⟩, -, -, rfl⟩ := h
  exact ⟨rfl, toNat_ofNat_timestamp _⟩

/-- From Glamsterdam, a payload whose access list is not the RLP form of one gives no block. -/
theorem toBlock_ne_ok_of_not_decode {p : ExecutionPayload fork}
    {beacon : Since .dencun fork Hash32} {requests : Since .pectra fork (List ByteArray)}
    {accessList : Since .glamsterdam fork ByteArray} {slot : Since .glamsterdam fork UInt64}
    (hf : .glamsterdam ≤ fork)
    (hbad : ∀ bal : BlockAccessList, Serialization.Rlp.Codec.decode (accessList hf) ≠ .ok bal)
    (b : Block fork Transaction) : p.toBlock beacon requests accessList slot ≠ .ok b := by
  intro h
  obtain ⟨⟨bal, hbal⟩, -⟩ := toBlock_accessList h hf
  exact hbad bal hbal

end ExecutionPayload

end EthLib.Engine
