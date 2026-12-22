module

public import EthLib.Consensus.Containers.Execution
public import EthLib.Consensus.Containers.PowBlock
public import EthLib.Consensus.Proofs.Types
public import EthLib.Serialization.Proofs.Ssz.Typed.Basic
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
public import EthLib.Serialization.Proofs.Ssz.Typed.Since
public import EthLib.Serialization.Proofs.Ssz.Type.Legality
import EthLib.Serialization.Proofs.Ssz.Codec.Bounds
public import EthLib.Serialization.Proofs.Ssz.Codec.RootUnfold
public import EthLib.Serialization.Proofs.Ssz.Codec.Summary

/-!
# Proofs: the execution payload encodes as the fields of its fork

At every fork, the payload is a lawful SSZ container, so its bytes decode back to it.

Its SSZ type holds the fields that exist at that fork, in their order.

So its bytes and its root are those of that plain list of fields.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz SszType

-- A withdrawal and a block of proof of work are lawful SSZ containers.
instance : LawfulSszType Withdrawal :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType PowBlock :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

namespace ExecutionPayload

variable {preset : Preset} {fork : Fork}

/-- The SSZ types of the fields that exist at a fork, in their order.

Before Gloas the lists have the limits of the preset, and from Gloas they are progressive.

From Gloas the transactions and the withdrawals keep their limits, and a transaction has none. -/
def fieldDescs (preset : Preset) (fork : Fork) : List Desc :=
  [desc Hash32, desc ExecutionAddress, desc Bytes32, desc Bytes32,
    desc (Vector UInt8 preset.BYTES_PER_LOGS_BLOOM.toNat), desc Bytes32, desc UInt64,
    desc UInt64, desc UInt64, desc UInt64, desc (SszList UInt8 preset.MAX_EXTRA_DATA_BYTES.toNat),
    desc U256, desc Hash32,
    if .glamsterdam ≤ fork then
      desc (LimitedProgressiveList (ProgressiveList UInt8)
        preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat)
    else desc (SszList (SszList UInt8 preset.MAX_BYTES_PER_TRANSACTION.toNat)
      preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat)] ++
  (if .shapella ≤ fork then
    [if .glamsterdam ≤ fork then
        desc (LimitedProgressiveList Withdrawal preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
      else desc (SszList Withdrawal preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)]
    else []) ++
  (if .dencun ≤ fork then [desc UInt64, desc UInt64] else []) ++
  (if .glamsterdam ≤ fork then [desc BlockAccessList, desc UInt64] else [])

/-- The untyped values of the fields that exist at a fork, in their order. -/
def fieldValues (payload : ExecutionPayload preset fork) : List Value :=
  [toValue payload.parentHash, toValue payload.feeRecipient, toValue payload.stateRoot,
    toValue payload.receiptsRoot, toValue payload.logsBloom, toValue payload.prevRandao,
    toValue payload.blockNumber, toValue payload.gasLimit, toValue payload.gasUsed,
    toValue payload.timestamp, toValue payload.extraData, toValue payload.baseFeePerGas,
    toValue payload.blockHash, toValue payload.transactions] ++
  (if present : .shapella ≤ fork then [toValue (payload.withdrawals present)] else []) ++
  (if present : .dencun ≤ fork then
    [toValue (payload.blobGasUsed present), toValue (payload.excessBlobGas present)] else []) ++
  (if present : .glamsterdam ≤ fork then
    [toValue (payload.blockAccessList present), toValue (payload.slotNumber present)] else [])

/-- The SSZ type of a payload at a fork: the container of its fields, progressive from Gloas. -/
def fieldsDesc (preset : Preset) (fork : Fork) : Desc :=
  if .glamsterdam ≤ fork then
    .progressiveContainer activeFields (names fork) (fieldDescs preset fork)
  else .container (names fork) (fieldDescs preset fork)

/-- Before Gloas, the SSZ type of a payload is the container of the fields of that fork.

Its field types are those of Fulu, so Gloas changes nothing before it. -/
theorem fieldsDesc_of_lt (before : fork < .glamsterdam) :
    fieldsDesc preset fork = .container (names fork) (fieldDescs preset fork) := by
  simp [fieldsDesc, not_switch_of_lt before]

/-- At every fork, the SSZ type of a payload is the type of the fields of that fork. -/
theorem desc_eq : desc (ExecutionPayload preset fork) = fieldsDesc preset fork := by
  unfold desc instSszType SszType.forkContainer
  by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    by_cases gloas : Fork.glamsterdam ≤ fork <;>
    simp [desc, SszType.progressiveContainer, SszType.container, SszFields.descs, fieldDescs,
      fieldsDesc, capella, deneb,
      gloas]

/-- At every fork, a payload stands for the values of the fields of that fork, in their order. -/
theorem toValue_eq (payload : ExecutionPayload preset fork) :
    toValue payload = .seq (fieldValues payload) := by
  unfold toValue instSszType SszType.forkContainer
  by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    by_cases gloas : Fork.glamsterdam ≤ fork <;>
    simp [toValue, SszType.progressiveContainer, SszType.container, SszFields.toValues,
      fieldValues, capella, deneb, gloas]

/-- The field names of a payload are distinct at every fork. -/
theorem names_nodup : (names fork).Nodup := by
  have all : (["parent_hash", "fee_recipient", "state_root", "receipts_root", "logs_bloom",
      "prev_randao", "block_number", "gas_limit", "gas_used", "timestamp", "extra_data",
      "base_fee_per_gas", "block_hash", "transactions", "withdrawals", "blob_gas_used",
      "excess_blob_gas", "block_access_list", "slot_number"] : List String).Nodup := by decide
  refine all.sublist ?_
  unfold names
  exact ((((List.Sublist.refl _).append (sinceNames_sublist _)).append
    (sinceNames_sublist _)).append (sinceNames_sublist _))

/-- At every fork, the payload is a lawful SSZ container, when its logs bloom has a byte. -/
instance [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] :
    LawfulSszType (ExecutionPayload preset fork) :=
  .forkContainer
    (fun gloas => by
      have deneb : Fork.dencun ≤ fork := Nat.le_trans (by decide) gloas
      have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
      exact ⟨rfl, by decide, by simp [activeFields, SszFields.descs, capella, deneb, gloas]⟩)
    ⟨by
      by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
        by_cases gloas : Fork.glamsterdam ≤ fork <;>
        simp [names, sinceNames, SszFields.descs, capella, deneb, gloas],
     by simp [names],
     names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

/--
At every fork, the root of a payload is the root of the plain list of its fields.

The logs bloom must have a byte, as for the payload's laws.
-/
theorem hashTreeRoot_eq [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (payload : ExecutionPayload preset fork) :
    SszType.hashTreeRoot payload = (do
      toChunk (← Serialization.Ssz.hashTreeRoot (fieldsDesc preset fork)
        (.seq (fieldValues payload)))) := by
  rw [SszType.hashTreeRoot_eq, desc_eq, toValue_eq]

/--
At every fork, the bytes of a payload are those of the plain list of its fields.

The logs bloom must have a byte, as for the payload's laws.
-/
theorem serialize_eq [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (payload : ExecutionPayload preset fork) :
    SszType.serialize payload =
      Serialization.Ssz.serialize (fieldsDesc preset fork) (.seq (fieldValues payload)) := by
  rw [SszType.serialize_eq, desc_eq, toValue_eq]

/-- At every fork, the bytes of a payload decode back to it. -/
theorem deserialize_serialize [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {payload : ExecutionPayload preset fork} {data : ByteArray}
    (wrote : SszType.serialize payload = .ok data) :
    SszType.deserialize (ExecutionPayload preset fork) data = .ok payload :=
  SszType.deserialize_serialize wrote

end ExecutionPayload

namespace ExecutionPayloadHeader

variable {preset : Preset} {fork : Fork}

/-- The field names of a header are distinct at every fork. -/
theorem names_nodup : (names fork).Nodup := by
  have all : (["parent_hash", "fee_recipient", "state_root", "receipts_root", "logs_bloom",
      "prev_randao", "block_number", "gas_limit", "gas_used", "timestamp", "extra_data",
      "base_fee_per_gas", "block_hash", "transactions_root", "withdrawals_root",
      "blob_gas_used", "excess_blob_gas"] : List String).Nodup := by decide
  refine all.sublist ?_
  unfold names
  exact (((List.Sublist.refl _).append (sinceNames_sublist _)).append
    (sinceNames_sublist _))

/-- At every fork, the header is a lawful SSZ container, when its logs bloom has a byte. -/
instance [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] :
    LawfulSszType (ExecutionPayloadHeader preset fork) :=
  .container
    ⟨by
      by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
        simp [names, sinceNames, SszFields.descs, capella, deneb],
     by simp [names],
     names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

/-- A header is sized, since the preset bounds the one list it holds, its extra data. -/
theorem sized [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (header : ExecutionPayloadHeader preset fork) : Sized header := by
  apply sized_of_countsBounded
  have extra : (desc (SszList UInt8 preset.MAX_EXTRA_DATA_BYTES.toNat)).countsBounded = true := by
    show Desc.countsBounded (.byteList _) = true
    simpa [Desc.countsBounded] using Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide)
  unfold SszType.desc instSszType
  by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    simp [SszType.container, SszFields.descs, Desc.countsBounded, Desc.allCountsBounded, capella,
      deneb, extra] <;> decide

end ExecutionPayloadHeader

/-- Before Gloas, the transactions have the SSZ type of Fulu: lists of bytes, with limits. -/
theorem desc_transactions_of_lt {preset : Preset} {fork : Fork} (before : fork < .glamsterdam) :
    desc (Transactions preset fork) =
      desc (SszList (SszList UInt8 preset.MAX_BYTES_PER_TRANSACTION.toNat)
        preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat) := by
  rw [desc_forkList before]
  show Desc.list (desc (Transaction preset fork)) _ = Desc.list (desc (SszList UInt8 _)) _
  rw [desc_forkList_uint8 before]

/-- Before Gloas, the withdrawals have the SSZ type of Fulu: a list with a limit. -/
theorem desc_withdrawals_of_lt {preset : Preset} {fork : Fork} (before : fork < .glamsterdam) :
    desc (Withdrawals preset fork) =
      desc (SszList Withdrawal preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) :=
  desc_forkList before

/-- Before Gloas, the transactions are sized, since the preset bounds their counts. -/
theorem Transactions.sized_of_lt {preset : Preset} {fork : Fork} (before : fork < .glamsterdam)
    (transactions : Transactions preset fork) : Sized transactions := by
  apply sized_of_countsBounded
  rw [desc_transactions_of_lt before]
  simp only [desc, Desc.countsBounded, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide),
    Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide)⟩

/-- Before Gloas, the withdrawals are sized, since the preset bounds their count. -/
theorem Withdrawals.sized_of_lt {preset : Preset} {fork : Fork} (before : fork < .glamsterdam)
    (withdrawals : Withdrawals preset fork) : Sized withdrawals := by
  apply sized_of_countsBounded
  rw [desc_withdrawals_of_lt before]
  simp only [desc, Desc.countsBounded, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide), by decide⟩

/-- Before Gloas, the preset bounds every count in a payload. -/
theorem ExecutionPayload.countsBounded_of_lt {preset : Preset} {fork : Fork}
    (before : fork < .glamsterdam) :
    (desc (ExecutionPayload preset fork)).countsBounded = true := by
  have bound : ∀ x : UInt64, x.toNat < 2 ^ 256 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  rw [ExecutionPayload.desc_eq, ExecutionPayload.fieldsDesc_of_lt before]
  have gloas : ¬Fork.glamsterdam ≤ fork := not_switch_of_lt before
  by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    simp [Desc.countsBounded, Desc.allCountsBounded, ExecutionPayload.fieldDescs, desc, gloas,
      capella, deneb, bound] <;>
    decide

/-- Before Gloas, a payload is sized, since the preset bounds every count in it. -/
theorem ExecutionPayload.sized_of_lt {preset : Preset} {fork : Fork}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] (before : fork < .glamsterdam)
    (payload : ExecutionPayload preset fork) : Sized payload :=
  sized_of_countsBounded (ExecutionPayload.countsBounded_of_lt before) payload

/-- A payload has a header, when from Gloas its transactions and withdrawals are sized. -/
theorem ExecutionPayload.header_total {preset : Preset} {fork : Fork}
    (payload : ExecutionPayload preset fork)
    (transactionsSized : .glamsterdam ≤ fork → Sized payload.transactions)
    (withdrawalsSized : .glamsterdam ≤ fork → ∀ capella, Sized (payload.withdrawals capella)) :
    ∃ header, payload.header = .ok header := by
  -- Before Gloas the preset bounds both lists.
  have transactions : Sized payload.transactions :=
    if before : fork < .glamsterdam then Transactions.sized_of_lt before _
    else transactionsSized (Nat.le_of_not_lt before)
  have withdrawals : ∀ capella, Sized (payload.withdrawals capella) := fun capella =>
    if before : fork < .glamsterdam then Withdrawals.sized_of_lt before _
    else withdrawalsSized (Nat.le_of_not_lt before) capella
  obtain ⟨txRoot, tx⟩ := SszType.hashTreeRoot_total transactions
  by_cases capella : Fork.shapella ≤ fork
  · obtain ⟨wRoot, w⟩ := SszType.hashTreeRoot_total (withdrawals capella)
    simp [ExecutionPayload.header, tx, w, capella, bind, Except.bind, pure, Except.pure]
  · simp [ExecutionPayload.header, tx, capella, bind, Except.bind, pure, Except.pure]

/-- The header of a payload keeps the parent hash and the fee recipient of the payload. -/
theorem ExecutionPayload.header_parentHash_feeRecipient {preset : Preset} {fork : Fork}
    {payload : ExecutionPayload preset fork} {header : ExecutionPayloadHeader preset fork}
    (made : payload.header = .ok header) :
    header.parentHash = payload.parentHash ∧ header.feeRecipient = payload.feeRecipient := by
  unfold ExecutionPayload.header at made
  obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp made
  dsimp only at rest
  split at rest
  · obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp rest
    cases rest
    exact ⟨rfl, rfl⟩
  · cases rest
    exact ⟨rfl, rfl⟩

/-- Before Gloas, the header of a payload has the root of the payload.

Each list of the payload gives way to its root, which leaves the root of the payload unchanged.

The logs bloom must have a byte, as for the payload's laws. -/
theorem ExecutionPayload.hashTreeRoot_header {preset : Preset} {fork : Fork}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] (before : fork < .glamsterdam)
    {payload : ExecutionPayload preset fork} {header : ExecutionPayloadHeader preset fork}
    (made : payload.header = .ok header) :
    SszType.hashTreeRoot header = SszType.hashTreeRoot payload := by
  have gloas : ¬Fork.glamsterdam ≤ fork := not_switch_of_lt before
  obtain ⟨txRoot, tx⟩ : ∃ r, SszType.hashTreeRoot payload.transactions = .ok r := by
    cases h : SszType.hashTreeRoot payload.transactions with
    | error e => simp [ExecutionPayload.header, h, bind, Except.bind] at made
    | ok r => exact ⟨r, rfl⟩
  -- The transactions sit at position 13, and from Capella the withdrawals at position 14.
  --
  -- Bellatrix and Capella beacon chain specifications, §ExecutionPayload.
  by_cases capella : Fork.shapella ≤ fork
  · obtain ⟨wRoot, w⟩ : ∃ r, SszType.hashTreeRoot (payload.withdrawals capella) = .ok r := by
      cases h : SszType.hashTreeRoot (payload.withdrawals capella) with
      | error e => simp [ExecutionPayload.header, tx, h, capella, bind, Except.bind] at made
      | ok r => exact ⟨r, rfl⟩
    simp [ExecutionPayload.header, tx, w, capella, bind, Except.bind, pure, Except.pure] at made
    subst made
    rw [SszType.hashTreeRoot_ok_iff] at tx w
    rw [SszType.hashTreeRoot_eq, SszType.hashTreeRoot_eq]
    rw [ExecutionPayload.desc_eq, ExecutionPayload.fieldsDesc_of_lt before,
      ExecutionPayload.toValue_eq]
    have one := hashTreeRoot_summary (names := ExecutionPayload.names fork) (position := 13)
      (fields := ExecutionPayload.fieldDescs preset fork)
      (values := ExecutionPayload.fieldValues payload)
      (by by_cases deneb : Fork.dencun ≤ fork <;>
        simp [ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, capella, deneb,
          gloas])
      (by simpa [ExecutionPayload.fieldDescs, gloas] using
        (desc_transactions_of_lt before).symm) (by simp [ExecutionPayload.fieldValues]) tx
    have two := hashTreeRoot_summary (names := ExecutionPayload.names fork) (position := 14)
      (fields := (ExecutionPayload.fieldDescs preset fork).set 13 (.byteVector bytesPerChunk))
      (values := (ExecutionPayload.fieldValues payload).set 13 (.bytes ⟨txRoot.toArray⟩))
      (by by_cases deneb : Fork.dencun ≤ fork <;>
        simp [ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, capella, deneb,
          gloas])
      (by simpa [ExecutionPayload.fieldDescs, capella, gloas] using
        (desc_withdrawals_of_lt before).symm)
      (by simp [ExecutionPayload.fieldValues, capella]) w
    rw [← one, ← two, hashTreeRoot_container_names (ExecutionPayload.names fork)
      (ExecutionPayloadHeader.names fork)]
    by_cases deneb : Fork.dencun ≤ fork <;>
      simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues,
        ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, capella, deneb,
          gloas]
  · have deneb : ¬Fork.dencun ≤ fork := fun later => capella (Nat.le_trans (by decide) later)
    simp [ExecutionPayload.header, tx, capella, bind, Except.bind, pure, Except.pure] at made
    subst made
    rw [SszType.hashTreeRoot_ok_iff] at tx
    rw [SszType.hashTreeRoot_eq, SszType.hashTreeRoot_eq]
    rw [ExecutionPayload.desc_eq, ExecutionPayload.fieldsDesc_of_lt before,
      ExecutionPayload.toValue_eq]
    have one := hashTreeRoot_summary (names := ExecutionPayload.names fork) (position := 13)
      (fields := ExecutionPayload.fieldDescs preset fork)
      (values := ExecutionPayload.fieldValues payload)
      (by simp [ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, capella, deneb,
          gloas])
      (by simpa [ExecutionPayload.fieldDescs, gloas] using
        (desc_transactions_of_lt before).symm) (by simp [ExecutionPayload.fieldValues]) tx
    rw [← one, hashTreeRoot_container_names (ExecutionPayload.names fork)
      (ExecutionPayloadHeader.names fork)]
    simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues,
      ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, capella, deneb,
          gloas]


/-- Any fixed-size SSZ type contributes its static width to a container. -/
private theorem staticFieldSize {α : Type} [SszType α] [LawfulSszType α]
    {a : α} {n w : Nat} (hw : (desc α).fixedSize = some w)
    (h : Representable (desc α) (toValue a) n) : fieldSize (desc α) n = w := by
  have bounds := withinBounds_of_representable h (LawfulSszType.fits a)
  have eq := bounds_of_fixedSize (desc α) hw
  have lo := bounds.1
  have hi := bounds.2 w eq.2
  rw [eq.1] at lo
  simp only [fieldSize, offsetWidth_of_fixedSize hw, Nat.add_zero]
  exact Nat.le_antisymm hi lo

/-- A progressive list's encoded size is the sum of its element field sizes. -/
private theorem progressiveList_size {α : Type} [SszType α] {limit : Option Nat}
    {xs : List α} {n : Nat} (f : α → Nat)
    (hn : Representable (.progressiveList (desc α) limit) (.seq (xs.map toValue)) n)
    (he : ∀ (a : α) (k : Nat), Representable (desc α) (toValue a) k →
      fieldSize (desc α) k = f a) :
    n = (xs.map f).sum := by
  cases hn with
  | @progressiveList _ _ _ sizes each _ =>
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact he a _ (each _ (List.mem_map_of_mem ha))

/-- Summing a constant over a list multiplies by its length. -/
private theorem sum_map_const {α : Type} (xs : List α) (w : Nat) :
    (xs.map (fun _ => w)).sum = w * xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.mul_succ, Nat.add_comm]

/-- A bounded byte list occupies its byte count plus its 4-byte container offset. -/
private theorem byteListFieldSize {bound n : Nat} {a : SszList UInt8 bound}
    (h : Representable (desc (SszList UInt8 bound)) (toValue a) n) :
    fieldSize (desc (SszList UInt8 bound)) n = a.data.size + 4 := by
  change Representable (.byteList bound) (.bytes ⟨a.data⟩) n at h
  cases h
  rfl

/-- A progressive byte list occupies its byte count plus its 4-byte container offset. -/
private theorem progressiveBytesFieldSize {a : ProgressiveList UInt8} {n : Nat}
    (h : Representable (desc (ProgressiveList UInt8)) (toValue a) n) :
    fieldSize (desc (ProgressiveList UInt8)) n = a.data.size + 4 := by
  have he := progressiveList_size (α := UInt8) (xs := a.data.toList) (fun _ => 1) h
    (fun _ _ hv => staticFieldSize (by decide) hv)
  rw [sum_map_const] at he
  change n + 4 = _
  simpa using he

/-- A fixed-width byte vector occupies its declared length in a container. -/
private theorem byteVectorFieldSize {m n : Nat} [NeZero m] {v : Vector UInt8 m}
    (h : Representable (desc (Vector UInt8 m)) (toValue v) n) :
    fieldSize (desc (Vector UInt8 m)) n = m := by
  have hw : (desc (Vector UInt8 m)).fixedSize = some m := by
    simp [desc, Desc.fixedSize]
  exact staticFieldSize hw h

/-- From Gloas, a payload's transaction list occupies 4 bytes plus raw bytes per transaction. -/
private theorem transactionsSize_of_ge {preset : Preset} {fork : Fork}
    (glam : .glamsterdam ≤ fork) {payload : ExecutionPayload preset fork} {n : Nat}
    (h : Representable
      (desc (LimitedProgressiveList (ProgressiveList UInt8)
        preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat))
      (toValue payload.transactions) n) :
    n = ((payload.transactions.data.toList).map (fun a => a.data.size + 4)).sum := by
  have hval : toValue payload.transactions =
      .seq ((payload.transactions.data.toList.map fun a => (⟨a.data⟩ : ProgressiveList UInt8)).map
        toValue) := by
    simp only [toValue, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [Function.comp, glam]
  rw [hval] at h
  have he := progressiveList_size (α := ProgressiveList UInt8)
    (xs := payload.transactions.data.toList.map fun a => (⟨a.data⟩ : ProgressiveList UInt8))
    (fun a => a.data.size + 4) h (fun a _ ha => progressiveBytesFieldSize ha)
  rw [List.map_map] at he
  exact he

/-- From Gloas, a payload's withdrawal list occupies 44 bytes per withdrawal. -/
private theorem withdrawalsSize_of_ge {preset : Preset} {fork : Fork}
    (glam : .glamsterdam ≤ fork) {payload : ExecutionPayload preset fork} {n : Nat}
    (h : Representable
      (desc (LimitedProgressiveList Withdrawal preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat))
      (toValue (payload.withdrawals (Nat.le_trans (by decide) glam))) n) :
    n = 44 * (payload.withdrawals (Nat.le_trans (by decide) glam)).data.size := by
  have he := progressiveList_size (α := Withdrawal)
    (xs := (payload.withdrawals (Nat.le_trans (by decide) glam)).data.toList)
    (fun _ => 44) h (fun _ _ hw => staticFieldSize (by decide) hw)
  simpa [sum_map_const] using he

/-- Unpack a progressive container representation into per-field sizes summing to `n`. -/
private theorem unpackProgressiveContainer {active : List Bool} {names : List String}
    {fields : List Desc} {values : List Value} {n : Nat}
    (h : Representable (.progressiveContainer active names fields) (.seq values) n) :
    ∃ sizes : Desc → Value → Nat,
      (∀ pair ∈ fields.zip values, Representable pair.1 pair.2 (sizes pair.1 pair.2)) ∧
      n = ((fields.zip values).map fun pair => fieldSize pair.1 (sizes pair.1 pair.2)).sum := by
  cases h with
  | progressiveContainer each _ => exact ⟨_, each, rfl⟩

/-- Normalize the sum of the nineteen Gloas execution-payload field widths. -/
private theorem normalizePayloadWidth (bloom extra txCount txBody wd bal : Nat) :
    32 + (20 + (32 + (32 + (bloom + (32 + (8 + (8 + (8 + (8 + (extra + 4 + (32 + (32 +
      (txBody + 4 * txCount + 4 + (44 * wd + 4 + (8 + (8 + (bal + 4 + (8 + 0)))))))))))))))))) =
    284 + bloom + extra + 4 * txCount + txBody + 44 * wd + bal := by omega

/-- Exact SSZ serialized byte length of an execution payload from Gloas on.

Every transaction contributes its raw bytes plus a 4-byte list offset, even when empty. -/
theorem ExecutionPayload.serialize_size_of_ge_glamsterdam {preset : Preset} {fork : Fork}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    -- The fork is Gloas (Glamsterdam) or later.
    (glam : .glamsterdam ≤ fork)
    -- Take any execution payload and byte array.
    {payload : ExecutionPayload preset fork} {bytes : ByteArray}
    -- The payload serializes to `bytes`.
    (serialized : SszType.serialize payload = .ok bytes) :
    -- The serialized size is 284 bytes plus the bloom width and all four variable fields.
    bytes.size = 284 + preset.BYTES_PER_LOGS_BLOOM.toNat + payload.extraData.data.size +
      4 * payload.transactions.data.size +
      (payload.transactions.data.toList.map (fun a => a.data.size)).sum +
      44 * (payload.withdrawals (Nat.le_trans (by decide) glam)).data.size +
      (payload.blockAccessList glam).data.size := by
  rw [ExecutionPayload.serialize_eq payload] at serialized
  have hr := representable_of_serialize _ _ _ serialized
  have hf : ExecutionPayload.fieldsDesc preset fork =
      .progressiveContainer ExecutionPayload.activeFields (ExecutionPayload.names fork)
        (ExecutionPayload.fieldDescs preset fork) := by
    simp [ExecutionPayload.fieldsDesc, glam]
  rw [hf] at hr
  obtain ⟨sizes, each, hs⟩ := unpackProgressiveContainer hr
  rw [hs]
  have d : Fork.dencun ≤ fork := Nat.le_trans (by decide) glam
  have c : Fork.shapella ≤ fork := Nat.le_trans (by decide) glam
  simp only [ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, glam, d, c, ite_true,
    dite_eq_left, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
    List.forall_mem_cons, List.not_mem_nil] at each
  simp only [ExecutionPayload.fieldDescs, ExecutionPayload.fieldValues, glam, d, c, ite_true,
    dite_eq_left, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases each with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16,
    v17, v18, _⟩
  have h0 := staticFieldSize (w := 32) (by decide) v0
  have h1 := staticFieldSize (w := 20) (by decide) v1
  have h2 := staticFieldSize (w := 32) (by decide) v2
  have h3 := staticFieldSize (w := 32) (by decide) v3
  have h4 := byteVectorFieldSize v4
  have h5 := staticFieldSize (w := 32) (by decide) v5
  have h6 := staticFieldSize (w := 8) (by decide) v6
  have h7 := staticFieldSize (w := 8) (by decide) v7
  have h8 := staticFieldSize (w := 8) (by decide) v8
  have h9 := staticFieldSize (w := 8) (by decide) v9
  have h10 := byteListFieldSize v10
  have h11 := staticFieldSize (w := 32) (by decide) v11
  have h12 := staticFieldSize (w := 32) (by decide) v12
  have h13 := transactionsSize_of_ge glam (payload := payload) v13
  have h14 := withdrawalsSize_of_ge glam (payload := payload) v14
  have h15 := staticFieldSize (w := 8) (by decide) v15
  have h16 := staticFieldSize (w := 8) (by decide) v16
  have h17 := progressiveBytesFieldSize v17
  have h18 := staticFieldSize (w := 8) (by decide) v18
  have ot : offsetWidth (desc (LimitedProgressiveList (ProgressiveList UInt8)
      preset.MAX_TRANSACTIONS_PER_PAYLOAD.toNat)) = 4 := rfl
  have ow : offsetWidth (desc (LimitedProgressiveList Withdrawal
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)) = 4 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, h16, h17, h18]
  simp only [fieldSize, h13, h14, ot, ow, Base.sum_map_add, sum_map_const, Array.length_toList]
  exact normalizePayloadWidth _ _ _ _ _ _

/-- From Gloas on, a payload has minimum serialized length iff all variable fields are empty. -/
theorem ExecutionPayload.serialize_size_eq_min_iff_of_ge_glamsterdam {preset : Preset} {fork : Fork}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    -- The fork is Gloas (Glamsterdam) or later.
    (glam : .glamsterdam ≤ fork)
    -- Take any execution payload and byte array.
    {payload : ExecutionPayload preset fork} {bytes : ByteArray}
    -- The payload serializes to `bytes`.
    (serialized : SszType.serialize payload = .ok bytes) :
    -- The serialized size equals the minimum `284 + BYTES_PER_LOGS_BLOOM`.
    bytes.size = 284 + preset.BYTES_PER_LOGS_BLOOM.toNat ↔
      -- Exactly when extra data, transactions, withdrawals, and the access list are all empty.
      payload.extraData.data.size = 0 ∧ payload.transactions.data.size = 0 ∧
      (payload.withdrawals (Nat.le_trans (by decide) glam)).data.size = 0 ∧
      (payload.blockAccessList glam).data.size = 0 := by
  rw [ExecutionPayload.serialize_size_of_ge_glamsterdam glam serialized]
  constructor
  · intro he
    omega
  · rintro ⟨he, ht, hw, hb⟩
    have empty : payload.transactions.data.toList = [] :=
      List.length_eq_zero_iff.mp (by simpa using ht)
    simp [he, ht, hw, hb, empty]

end EthLib.Consensus
