module

public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Blocks.Validity

/-!
# Proofs: the checks of a header

A header passes exactly when every one of its checks holds.

So a valid header meets these rules:

- it uses at most its gas limit, and the gas limit rule accepts its gas limit;
- from London, it has the base fee that its parent gives, or the initial one at the first block;
- from Dencun, it has the excess blob gas that its parent gives under its blob schedule;
- before Paris, it has the difficulty that its parent gives, and a valid proof of work.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees

/-- The hash of no ommers is the Keccak-256 hash of the RLP form of the empty list. -/
theorem keccak256_encode_nil :
    (Serialization.Rlp.encode (.list [])).map Cryptography.Hash.Keccak.keccak256 =
      .ok EMPTY_OMMER_HASH :=
  rfl

variable {parentFork fork : Fork} {hFork : parentFork ≤ fork} {parent : Header parentFork}
  {header : Header fork} {blobSchedule : Since .dencun fork BlobSchedule}

/-- A valid header passes every check but the proof of work. -/
theorem checkHeaderWithoutSeal_of_validateHeader
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    checkHeaderWithoutSeal hFork parent header blobSchedule = .ok () := by
  unfold validateHeader at hv
  cases hc : checkHeaderWithoutSeal hFork parent header blobSchedule with
  | error e => simp [hc, bind, Except.bind] at hv
  | ok u => rfl

/-- A valid header passes each of its checks. -/
theorem check_of_validateHeader (hv : validateHeader hFork parent header blobSchedule = .ok ())
    {c : Bool × BlockError} (hc : c ∈ headerChecks hFork parent header blobSchedule) : c.1 = true :=
  (firstFailure_eq_ok_iff _).mp (checkHeaderWithoutSeal_of_validateHeader hv) c hc

/-- A valid header uses at most its gas limit. -/
theorem gasUsed_le_of_validateHeader
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    header.gasUsed ≤ header.gasLimit := by
  have := check_of_validateHeader hv (c := (decide (header.gasUsed ≤ header.gasLimit),
    .gasUsedAboveLimit header.gasUsed header.gasLimit)) (by simp [headerChecks])
  simpa using this

/-- A valid header has a gas limit that the rule accepts, across a London transition too. -/
theorem checkGasLimitAcross_of_validateHeader
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    GasLimit.checkGasLimitAcross parentFork fork header.gasLimit parent.gasLimit = true :=
  check_of_validateHeader hv (c := (GasLimit.checkGasLimitAcross parentFork fork header.gasLimit
    parent.gasLimit, .invalidGasLimit header.gasLimit parent.gasLimit)) (by simp [headerChecks])

/-- With a parent from London on, a valid header has a gas limit that the plain rule accepts. -/
theorem checkGasLimit_of_validateHeader (hLondon : .london ≤ parentFork)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    GasLimit.checkGasLimit header.gasLimit parent.gasLimit = true := by
  have h := checkGasLimitAcross_of_validateHeader hv
  have hnot : ¬ (parentFork < .london ∧ .london ≤ fork) := fun ⟨hlt, _⟩ =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hLondon)
  simpa [GasLimit.checkGasLimitAcross, GasLimit.parentGasLimitForCheck, hnot] using h

/-- From London on, a valid header has the base fee that the rule across forks gives. -/
theorem baseFeeAcross_of_validateHeader (h : .london ≤ fork)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    header.baseFeePerGas h = expectedBaseFeeAcross parent := by
  have := check_of_validateHeader hv
    (c := (decide (header.baseFeePerGas h = expectedBaseFeeAcross parent),
      .wrongBaseFee (expectedBaseFeeAcross parent) (header.baseFeePerGas h)))
    (by simp [headerChecks, h])
  exact of_decide_eq_true this

/-- With a parent from London on, a valid header has the base fee that its parent gives. -/
theorem baseFee_of_validateHeader (hLondon : .london ≤ parentFork)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    header.baseFeePerGas (Nat.le_trans hLondon hFork) =
      BaseFee.calculateBaseFeePerGas parent.gasLimit parent.gasUsed
        (parent.baseFeePerGas hLondon) := by
  rw [baseFeeAcross_of_validateHeader _ hv]
  simp [expectedBaseFeeAcross, hLondon, expectedBaseFee]

/-- The first London block, whose parent is before London, has the initial base fee. -/
theorem baseFee_of_validateHeader_first (h : .london ≤ fork) (hParent : ¬ .london ≤ parentFork)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    header.baseFeePerGas h = INITIAL_BASE_FEE := by
  rw [baseFeeAcross_of_validateHeader h hv]
  simp [expectedBaseFeeAcross, hParent]

/-- From Dencun, a header that passes the checks has the excess blob gas its parent gives.

Its parent must be from London on. -/
theorem excessBlobGas_of_checkHeaderWithoutSeal (hLondon : .london ≤ parentFork)
    (h : .dencun ≤ fork)
    (hc : checkHeaderWithoutSeal hFork parent header blobSchedule = .ok ()) :
    (header.excessBlobGas h).toNat = expectedExcessBlobGas hLondon h parent blobSchedule := by
  have := (firstFailure_eq_ok_iff _).mp hc
    (decide ((header.excessBlobGas h).toNat =
        expectedExcessBlobGas hLondon h parent blobSchedule),
      .wrongExcessBlobGas (expectedExcessBlobGas hLondon h parent blobSchedule)
        (header.excessBlobGas h).toNat)
    (by simp [headerChecks, h, hLondon])
  simpa using this

/-- From Dencun, with a parent from London on, a header has the excess blob gas its parent gives. -/
theorem excessBlobGas_of_validateHeader (hLondon : .london ≤ parentFork) (h : .dencun ≤ fork)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    -- The parent gives it under the blob schedule of the header.
    (header.excessBlobGas h).toNat = expectedExcessBlobGas hLondon h parent blobSchedule :=
  excessBlobGas_of_checkHeaderWithoutSeal hLondon h (checkHeaderWithoutSeal_of_validateHeader hv)

/-- From Paris on, a valid header has a parent from London on. -/
theorem london_le_of_validateHeader (h : .paris ≤ fork)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) : .london ≤ parentFork := by
  have := check_of_validateHeader hv
    (c := (decide (.london ≤ parentFork), .parentBeforeLondon parentFork))
    (by simp [headerChecks, h])
  simpa using this

/-- A valid header follows its parent: one number higher, and later in time. -/
theorem number_timestamp_of_validateHeader
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    header.number = parent.number + 1 ∧ parent.timestamp.toNat < header.timestamp.toNat := by
  constructor
  · simpa using check_of_validateHeader hv
      (c := (decide (header.number = parent.number + 1),
        .wrongNumber (parent.number + 1) header.number)) (by simp [headerChecks])
  · simpa using check_of_validateHeader hv
      (c := (decide (parent.timestamp.toNat < header.timestamp.toNat),
        .timestampNotAfterParent header.timestamp.toNat parent.timestamp.toNat))
      (by simp [headerChecks])

/-- Before Paris, a valid header has the difficulty that its parent gives. -/
theorem difficulty_of_validateHeader (h : fork < .paris)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    header.difficulty = expectedDifficulty parent header := by
  have := check_of_validateHeader hv
    (c := (decide (header.difficulty = expectedDifficulty parent header),
      .wrongDifficulty (expectedDifficulty parent header) header.difficulty))
    (by simp [headerChecks, h])
  simpa using this

/-- Before Paris, a valid header carries a valid proof of work. -/
theorem checkProofOfWork_of_validateHeader (h : fork < .paris)
    (hv : validateHeader hFork parent header blobSchedule = .ok ()) :
    checkProofOfWork header = .ok () := by
  unfold validateHeader at hv
  rw [checkHeaderWithoutSeal_of_validateHeader hv] at hv
  simp only [h, ↓reduceIte, bind, Except.bind] at hv
  cases hp : checkProofOfWork header with
  | error e => simp [hp, Except.mapError] at hv
  | ok u => rfl

/-- A header passes every check but the proof of work exactly when each rule holds. -/
theorem checkHeaderWithoutSeal_eq_ok_iff :
    -- The rules read only the header and its parent, not the body of the block or the state.
    checkHeaderWithoutSeal hFork parent header blobSchedule = .ok () ↔
      -- From Paris, the parent is at London or later.
      (.paris ≤ fork → .london ≤ parentFork) ∧
      -- The number is at least 1.
      1 ≤ header.number ∧
      -- From Dencun, with a parent from London, the excess blob gas is the expected one.
      (∀ (h : .dencun ≤ fork) (hLondon : .london ≤ parentFork),
        (header.excessBlobGas h).toNat = expectedExcessBlobGas hLondon h parent blobSchedule) ∧
      -- The gas used is at most the gas limit.
      header.gasUsed ≤ header.gasLimit ∧
      -- The gas limit passes its check against the parent's.
      GasLimit.checkGasLimitAcross parentFork fork header.gasLimit parent.gasLimit = true ∧
      -- From London, the base fee is the expected one.
      (∀ h : .london ≤ fork, header.baseFeePerGas h = expectedBaseFeeAcross parent) ∧
      -- The timestamp is after the parent's, and the number is the parent's plus one.
      parent.timestamp.toNat < header.timestamp.toNat ∧ header.number = parent.number + 1 ∧
      -- The extra data has at most 32 bytes.
      header.extraData.size ≤ MAX_EXTRA_DATA_BYTES ∧
      -- Before Paris, the difficulty is the expected one.
      (fork < .paris → header.difficulty = expectedDifficulty parent header) ∧
      -- From Paris, the difficulty and the nonce are 0, and the ommers hash is that of no ommers.
      (¬fork < .paris → header.difficulty = 0 ∧ header.nonce = Vector.replicate 8 0 ∧
        header.ommersHash = EMPTY_OMMER_HASH) ∧
      -- The parent hash is the hash of the parent.
      parent.hash = .ok header.parentHash := by
  rw [checkHeaderWithoutSeal, firstFailure_eq_ok_iff]
  cases hh : parent.hash with
  | error e =>
    simp only [headerChecks, hh, reduceCtorEq, and_false, iff_false]
    intro h
    exact Bool.false_ne_true (h _ (List.mem_append_right _ (List.mem_singleton_self _)))
  | ok parentHash =>
    have hlt : fork < .paris ↔ ¬.paris ≤ fork := Nat.not_le.symm
    by_cases hp : .paris ≤ fork <;> by_cases hd : .dencun ≤ fork <;>
      by_cases hl : .london ≤ fork <;> by_cases hpl : .london ≤ parentFork <;>
      simp only [headerChecks, hh, hp, hd, hl, hpl, hlt, ↓reduceIte, ↓reduceDIte,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
        decide_eq_true_eq, true_implies, implies_true, true_and, and_true, decide_true,
        decide_false, Bool.false_eq_true, false_implies, and_assoc, not_true_eq_false, imp_false,
        not_false_eq_true, Except.ok.injEq, eq_comm (a := parentHash), forall_false,
        forall_prop_of_true trivial]

/-- A header passes validation exactly when it passes every check of its header.

Before Paris it must also pass the check of its proof of work. -/
theorem validateHeader_eq_ok_iff :
    validateHeader hFork parent header blobSchedule = .ok () ↔
      checkHeaderWithoutSeal hFork parent header blobSchedule = .ok () ∧
        (fork < .paris → checkProofOfWork header = .ok ()) := by
  constructor
  · intro hv
    exact ⟨checkHeaderWithoutSeal_of_validateHeader hv,
      fun h => checkProofOfWork_of_validateHeader h hv⟩
  · rintro ⟨hc, hp⟩
    unfold validateHeader
    rw [hc]
    by_cases h : fork < .paris
    · simp [h, hp h, Except.mapError, bind, Except.bind]
    · simp [h, bind, Except.bind, pure, Except.pure]

end EthLib.Execution.Blocks
