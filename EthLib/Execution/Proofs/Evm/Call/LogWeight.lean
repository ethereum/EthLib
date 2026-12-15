module

public import EthLib.Execution.Evm.TransferLog
public import EthLib.Serialization.Proofs.Rlp.Bound

/-!
# Proofs: a weight of logs that bounds their RLP encoding

The weight of a log is an upper bound on the length of its RLP encoding.

A LOG instruction pays at least four times the weight of its log, which sets the factor four.

From Glamsterdam, a transfer log of EIP-7708 weighs 179, and no LOG instruction pays for it.

So a message may write that much weight beyond what its own gas pays.

A price pairs such a weight with its factor; a second weight, paid 8 times over, also bounds it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Blocks (Log)
open EthLib.Serialization.Rlp (Codec)

/-- An upper bound on the length of the RLP encoding of a log. -/
def logWeight (l : Log) : Nat :=
  -- The constant 48 is 21 bytes for the address, and at most 9 bytes for each of three prefixes.
  --
  -- Those prefixes are of the list of topics, of the data and of the log itself.
  --
  -- A prefix of a payload below `2^64` bytes has at most 9 bytes.
  --
  -- That is one byte, then at most 8 bytes of length.
  --
  -- Each topic takes 33 bytes: one prefix byte, then the 32 bytes of the topic.
  --
  -- Each byte of data takes one byte.
  48 + 33 * l.topics.length + l.data.size

/-- The total weight of a list of logs. -/
def logsWeight (ls : List Log) : Nat :=
  (ls.map logWeight).sum

/-- The gas that a message may count beyond its own, to pay for one transfer log at `fork`.

From Glamsterdam, it is four times the weight of a transfer log: 4 * 179 = 716.

Before, it is 0. -/
def transferAllowance (fork : Fork) : Nat :=
  if fork ≥ .glamsterdam then 716 else 0

/-- A list of no logs weighs 0. -/
theorem logsWeight_nil : logsWeight [] = 0 :=
  rfl

/-- The weight of a list with one more log at the end adds the weight of that log. -/
theorem logsWeight_concat (ls : List Log) (l : Log) :
    logsWeight (ls ++ [l]) = logsWeight ls + logWeight l := by
  simp [logsWeight, List.map_append, List.sum_append]

/-- The weight of two lists of logs joined is the sum of their weights. -/
theorem logsWeight_append (ls ls' : List Log) :
    logsWeight (ls ++ ls') = logsWeight ls + logsWeight ls' := by
  simp [logsWeight, List.map_append, List.sum_append]

/-- A transfer log has three topics and 32 bytes of data, so it weighs 179. -/
theorem logWeight_transferLog (sender recipient : Address) (amount : U256) :
    logWeight (transferLog sender recipient amount) = 179 := by
  simp [logWeight, transferLog, ByteArray.size]

/-- From Glamsterdam, the allowance is four times the weight of a transfer log. -/
theorem transferAllowance_of_glamsterdam_le {fork : Fork} (h : .glamsterdam ≤ fork)
    (sender recipient : Address) (amount : U256) :
    transferAllowance fork = 4 * logWeight (transferLog sender recipient amount) := by
  rw [logWeight_transferLog]
  simp [transferAllowance, h]

/-- Before Glamsterdam, the allowance is 0. -/
theorem transferAllowance_of_lt {fork : Fork} (h : fork < .glamsterdam) :
    transferAllowance fork = 0 := by
  have hn : ¬ (Fork.glamsterdam ≤ fork) := Nat.not_le.mpr h
  simp [transferAllowance, hn]

/-! ## A price of logs -/

/-- A weight of each log, and a factor that a LOG instruction pays per unit of weight.

From Glamsterdam, an instruction that sends ether pays an allowance for its transfer log. -/
structure LogPrice where
  /-- The weight of a log. -/
  weight : Log → Nat
  /-- The gas that a LOG instruction pays per unit of weight of its log. -/
  factor : Nat
  /-- The gas that pays for a transfer log beyond the gas of a message. -/
  transfer : Nat
  /-- A LOG instruction pays `375 + 375 n + 8 d` for `n` topics and `d` bytes of data. -/
  logPaid : ∀ l : Log, factor * weight l ≤ 375 + 375 * l.topics.length + 8 * l.data.size
  /-- The allowance covers each transfer log. -/
  transferPaid : ∀ sender recipient amount,
    factor * weight (transferLog sender recipient amount) ≤ transfer
  /-- Each instruction that sends ether pays at least 5000 gas toward its transfer log. -/
  transfer_le : transfer ≤ 5000

namespace LogPrice

/-- The total weight of a list of logs. -/
def weightOf (p : LogPrice) (ls : List Log) : Nat :=
  (ls.map p.weight).sum

/-- The gas that a message may count beyond its own, to pay for one transfer log at `fork`.

From Glamsterdam it is the allowance of the price, and before it is 0. -/
def allowance (p : LogPrice) (fork : Fork) : Nat :=
  if fork ≥ .glamsterdam then p.transfer else 0

/-- The price of the weight above, with the factor four. -/
def four : LogPrice where
  weight := logWeight
  factor := 4
  transfer := 716
  logPaid l := by
    simp only [logWeight]
    omega
  transferPaid _ _ _ := by simp [logWeight, transferLog, ByteArray.size]
  transfer_le := by decide

variable (p : LogPrice)

/-- A list of no logs weighs 0. -/
theorem weightOf_nil : p.weightOf [] = 0 :=
  rfl

/-- The weight of two lists of logs joined is the sum of their weights. -/
theorem weightOf_append (ls ls' : List Log) :
    p.weightOf (ls ++ ls') = p.weightOf ls + p.weightOf ls' := by
  simp [weightOf, List.map_append, List.sum_append]

/-- The weight of a list with one more log at the end adds the weight of that log. -/
theorem weightOf_concat (ls : List Log) (l : Log) :
    p.weightOf (ls ++ [l]) = p.weightOf ls + p.weight l := by
  simp [weightOf, List.map_append, List.sum_append]

/-- From Glamsterdam, the allowance covers the factor times the weight of a transfer log. -/
theorem factor_mul_weight_transferLog_le {fork : Fork} (h : .glamsterdam ≤ fork)
    (sender recipient : Address) (amount : U256) :
    p.factor * p.weight (transferLog sender recipient amount) ≤ p.allowance fork := by
  simp only [allowance, h, ↓reduceIte]
  exact p.transferPaid sender recipient amount

end LogPrice

/-- An upper bound on the length of the RLP encoding of a log, which LOG pays 8 times over.

Each topic weighs 37: its 33 bytes, and 4 bytes toward the prefix of the list of topics. -/
def logBytes (l : Log) : Nat :=
  -- The constant 40 is 21 bytes for the address, and 1 for the prefix of at most one topic.
  --
  -- It also holds 9 bytes for each of the prefixes of the data and of the log.
  40 + 37 * l.topics.length + l.data.size

/-- The price of the weight above, with the factor eight.

A transfer log weighs 183, so its allowance is `8 * 183 = 1464`. -/
def LogPrice.eight : LogPrice where
  weight := logBytes
  factor := 8
  transfer := 1464
  logPaid l := by
    simp only [logBytes]
    omega
  transferPaid _ _ _ := by simp [logBytes, transferLog, ByteArray.size]
  transfer_le := by decide

open EthLib.Serialization in
/-- A log that encodes takes at most its weight above in bytes. -/
theorem encode_log_size_le_logBytes (l : Log) (e : ByteArray) (h : Codec.encode l = .ok e) :
    e.size ≤ logBytes l := by
  have h' : Rlp.encode (.list [Codec.toItem l.address, Codec.toItem l.topics,
      Codec.toItem l.data]) = .ok e := h
  obtain ⟨payload, pre, hJoin, hPre, rfl⟩ := Rlp.encode_list_ok _ e h'
  obtain ⟨ea, r1, hea, hr1, rfl⟩ := Rlp.joinEncodings_cons_ok _ _ _ hJoin
  obtain ⟨et, r2, het, hr2, rfl⟩ := Rlp.joinEncodings_cons_ok _ _ _ hr1
  obtain ⟨ed, r3, hed, hr3, rfl⟩ := Rlp.joinEncodings_cons_ok _ _ _ hr2
  have hr3' : r3 = .empty := by
    simp only [Rlp.joinEncodings, Except.ok.injEq] at hr3
    exact hr3.symm
  subst hr3'
  -- The address, of 20 bytes, takes 21.
  have hsa : (ByteArray.mk l.address.toArray).size = 20 := by simp [ByteArray.size]
  have hea1 := (Rlp.encode_bytes_size_le ⟨l.address.toArray⟩ ea hea).2 (by omega)
  -- The data takes at most 9 bytes more than itself.
  have hed9 := (Rlp.encode_bytes_size_le l.data ed hed).1
  -- Each topic takes 33 bytes, and the list of topics a prefix of 1 byte below 56 bytes.
  have ht : Codec.toItem l.topics =
      Rlp.Item.list (l.topics.map (Codec.toItem (α := EthLib.Base.Hash32))) := rfl
  rw [ht] at het
  obtain ⟨pt, ppre, hpt, hppre, rfl⟩ := Rlp.encode_list_ok _ et het
  have hptSize := Rlp.joinEncodings_size_le 33 _ pt
    (fun i hi e he => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hi
      have hst : (ByteArray.mk t.toArray).size = 32 := by simp [ByteArray.size]
      have := (Rlp.encode_bytes_size_le ⟨t.toArray⟩ e he).2 (by omega)
      omega) hpt
  rw [List.length_map] at hptSize
  obtain ⟨hppre9, hppre1⟩ := Rlp.lengthPrefix_size_le _ _ _ hppre
  have hpre9 := (Rlp.lengthPrefix_size_le _ _ _ hPre).1
  have hempty : (ByteArray.empty).size = 0 := rfl
  simp only [ByteArray.size_append, hempty]
  unfold logBytes
  by_cases hshort : pt.size < 56
  · have := hppre1 hshort
    omega
  · omega

open EthLib.Serialization in
/-- A log whose weight is below `2^64` encodes, to at most its weight in bytes. -/
theorem encode_log_size_le (l : Log) (h : logWeight l < 2 ^ 64) :
    ∃ e, Codec.encode l = .ok e ∧ e.size ≤ logWeight l := by
  have bytesOk : ∀ d : ByteArray, d.size < 2 ^ 64 →
      ∃ e, Rlp.encode (.bytes d) = .ok e ∧ e.size ≤ d.size + 9 ∧
        (d.size < 56 → e.size ≤ d.size + 1) := fun d hd => by
    obtain ⟨e, he⟩ := (Rlp.encode_bytes_succeeds_iff d).mpr hd
    exact ⟨e, he, Rlp.encode_bytes_size_le d e he⟩
  unfold logWeight at h ⊢
  -- The address, of 20 bytes.
  have hsa : (ByteArray.mk l.address.toArray).size = 20 := by simp [ByteArray.size]
  obtain ⟨ea, hea, -, hea1⟩ := bytesOk ⟨l.address.toArray⟩ (by omega)
  have hea1 := hea1 (by omega)
  -- The data.
  obtain ⟨ed, hed, hed9, -⟩ := bytesOk l.data (by omega)
  -- Each topic, of 32 bytes.
  have topicOk : ∀ i ∈ l.topics.map (Codec.toItem (α := EthLib.Base.Hash32)),
      ∃ e, Rlp.encode i = .ok e ∧ e.size ≤ 33 := by
    intro i hi
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hi
    have hst : (ByteArray.mk t.toArray).size = 32 := by simp [ByteArray.size]
    obtain ⟨e, he, -, he1⟩ := bytesOk ⟨t.toArray⟩ (by omega)
    have := he1 (by omega)
    exact ⟨e, he, by omega⟩
  obtain ⟨pt, hpt⟩ := Rlp.joinEncodings_ok _ (fun i hi => by
    obtain ⟨e, he, -⟩ := topicOk i hi
    exact ⟨e, he⟩)
  have hptSize := Rlp.joinEncodings_size_le 33 _ pt
    (fun i hi e he => by
      obtain ⟨e', he', hs⟩ := topicOk i hi
      rw [he] at he'
      cases he'
      exact hs) hpt
  rw [List.length_map] at hptSize
  obtain ⟨et, het⟩ := (Rlp.encode_list_succeeds_iff _ pt hpt).mpr (by omega)
  have het9 := Rlp.encode_list_size_le _ pt et hpt het
  -- The payload of the log.
  have hJoin : Rlp.joinEncodings [Codec.toItem l.address, Codec.toItem l.topics,
      Codec.toItem l.data] = .ok (ea ++ (et ++ (ed ++ .empty))) := by
    have ht : Codec.toItem l.topics =
        Rlp.Item.list (l.topics.map (Codec.toItem (α := EthLib.Base.Hash32))) :=
      rfl
    have ha : Codec.toItem l.address = Rlp.Item.bytes ⟨l.address.toArray⟩ := rfl
    have hd : Codec.toItem l.data = Rlp.Item.bytes l.data := rfl
    rw [ht, ha, hd]
    simp only [Rlp.joinEncodings_cons, hea, hed, het, bind, Except.bind, pure, Except.pure]
    rfl
  have hsz : (ea ++ (et ++ (ed ++ .empty))).size ≤ 21 + (33 * l.topics.length + 9) +
      (l.data.size + 9) := by
    simp only [ByteArray.size_append]
    have : (ByteArray.empty).size = 0 := rfl
    omega
  obtain ⟨e, he⟩ := (Rlp.encode_list_succeeds_iff _ _ hJoin).mpr (by omega)
  refine ⟨e, he, ?_⟩
  have := Rlp.encode_list_size_le _ _ e hJoin he
  omega

end EthLib.Execution.Evm
