module

public import EthLib.Base.Proofs.MapM
public import EthLib.Networking.Enr.Consensus
public import EthLib.Serialization.Proofs.Rlp.Codec
public import EthLib.Serialization.Proofs.Ssz.Typed.Basic
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Container
import EthLib.Base.Proofs.CodeInjective

/-!
# `Networking.Proofs.Enr.Consensus`

Properties of the consensus entries of a node record, at each fork.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Enr.Consensus

open EthLib.Base (Fork bind_ok_iff)
open EthLib.Networking.Enr
open EthLib.Serialization
open EthLib.Serialization.Ssz

/-- The `eth2` value is a lawful SSZ container, so it round-trips. -/
instance : LawfulSszType EnrForkId :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- The SSZ bytes of an `eth2` value are 16 bytes long. -/
theorem serialize_size {e : EnrForkId} {data : ByteArray} (h : SszType.serialize e = .ok data) :
    data.size = 16 :=
  SszType.serialize_size (by decide) h

/-- A key that exists at a fork exists at every later fork before its removal. -/
theorem keysAt_mono {f g : Fork} {k : ConsensusKey} (hfg : f ≤ g)
    (kept : ∀ last ∈ k.removedAt?, g < last) (hk : k ∈ keysAt f) : k ∈ keysAt g := by
  simp only [keysAt, ConsensusKey.existsAt, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Option.all_eq_true] at hk ⊢
  exact ⟨hk.1, Nat.le_trans hk.2.1 hfg, kept⟩

/-- A key that does not exist at the fork reads as absent. -/
theorem readAt_absent {α : Type} {fork : Fork} {key : ConsensusKey}
    {read : Except EntryError (Option α)} {v : Option α} (h : readAt fork key read = .ok v)
    (absent : key.existsAt fork = false) : v = none := by
  simp only [readAt, absent, Bool.false_eq_true, ite_false, pure, Except.pure,
    Except.ok.injEq] at h
  exact h.symm

/-- A key that the fork does not know reads as absent. -/
theorem readAt_before {α : Type} {fork : Fork} {key : ConsensusKey}
    {read : Except EntryError (Option α)} {v : Option α} (h : readAt fork key read = .ok v)
    (hf : fork < key.since) : v = none :=
  have early : ¬ key.since ≤ fork := Nat.not_le.mpr hf
  readAt_absent h (by simp [ConsensusKey.existsAt, early])

/-- A key that the fork removes reads as absent, at that fork and after it. -/
theorem readAt_removed {α : Type} {fork last : Fork} {key : ConsensusKey}
    {read : Except EntryError (Option α)} {v : Option α} (h : readAt fork key read = .ok v)
    (removed : key.removedAt? = some last) (hf : last ≤ fork) : v = none :=
  have late : ¬ fork < last := Nat.not_lt.mpr hf
  readAt_absent h (by simp [ConsensusKey.existsAt, removed, late])

/-- A key that the fork requires reads as present. -/
theorem readRequiredAt_isSome {α : Type} {fork : Fork} {key : ConsensusKey}
    {read : Except EntryError (Option α)} {v : Option α} (h : readRequiredAt fork key read = .ok v)
    (hf : key.since ≤ fork) : v.isSome := by
  simp only [readRequiredAt, hf, ite_true] at h
  obtain ⟨a, _, ha⟩ := bind_ok_iff.mp h
  cases a with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at ha
  | some x =>
    simp only [pure, Except.pure, Except.ok.injEq] at ha
    simp [← ha]

/-- A node accepts a record exactly when each entry reads at the fork as the value it gets. -/
theorem readConsensusEntries_eq_ok_iff
    -- The count of attestation subnets, the fork of the node, the record and its entries.
    {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count} :
    -- The node reads the record at the fork as the entries `e` exactly when the parts below hold.
    readConsensusEntries count fork r = .ok e ↔
      -- The `eth2` entry is present and reads as the one of `e`.
      readSsz EnrForkId r .eth2 = .ok (some e.eth2) ∧
        -- The attestation subnets read as those of `e`, absent or not.
        readSsz (Attnets count) r .attnets = .ok e.attnets ∧
        -- From Altair, the sync committee subnets read as those of `e`; before, `e` holds none.
        readAt fork .syncnets (readSsz Syncnets r .syncnets) = .ok e.syncnets ∧
        -- From Fulu, the record carries the custody group count of `e`; before, `e` holds none.
        readRequiredAt fork .cgc (readCgc r) = .ok e.cgc ∧
        -- From Fulu, the record carries the next fork digest of `e`; before, `e` holds none.
        readRequiredAt fork .nfd (readSsz (Vector UInt8 4) r .nfd) = .ok e.nfd := by
  constructor
  · intro h
    simp only [readConsensusEntries] at h
    obtain ⟨eth2?, he, h⟩ := bind_ok_iff.mp h
    cases eth2? with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at h
    | some eth2 =>
      obtain ⟨attnets, ha, h⟩ := bind_ok_iff.mp h
      obtain ⟨syncnets, hs, h⟩ := bind_ok_iff.mp h
      obtain ⟨cgc, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨nfd, hn, h⟩ := bind_ok_iff.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨he, ha, hs, hc, hn⟩
  · rintro ⟨he, ha, hs, hc, hn⟩
    simp only [readConsensusEntries, he, ha, hs, hc, hn, bind, Except.bind, pure, Except.pure]

/-- The entries that a node reads, from the values of each step. -/
theorem readConsensusEntries_ok {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count}
    (h : readConsensusEntries count fork r = .ok e) :
    readAt fork .syncnets (readSsz Syncnets r .syncnets) = .ok e.syncnets ∧
      readRequiredAt fork .cgc (readCgc r) = .ok e.cgc ∧
      readRequiredAt fork .nfd (readSsz (Vector UInt8 4) r .nfd) = .ok e.nfd :=
  (readConsensusEntries_eq_ok_iff.mp h).2.2

/-- Before Altair, a node reads no sync committee subnets. -/
theorem readConsensusEntries_syncnets {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count}
    (h : readConsensusEntries count fork r = .ok e) (hf : fork < .altair) : e.syncnets = none :=
  readAt_before (readConsensusEntries_ok h).1 hf

/-- From PQ, a node reads no sync committee subnets. -/
theorem readConsensusEntries_syncnets_of_pq {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count}
    (h : readConsensusEntries count fork r = .ok e) (hf : .pq ≤ fork) : e.syncnets = none :=
  readAt_removed (readConsensusEntries_ok h).1 rfl hf

/-- From Fulu on, a record that a node accepts has a custody group count and a next fork digest.

A record without them is rejected. -/
theorem readConsensusEntries_fulu {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count}
    (h : readConsensusEntries count fork r = .ok e) (hf : .fusaka ≤ fork) :
    e.cgc.isSome ∧ e.nfd.isSome :=
  ⟨readRequiredAt_isSome (readConsensusEntries_ok h).2.1 hf,
    readRequiredAt_isSome (readConsensusEntries_ok h).2.2 hf⟩

/-- A key that the fork does not require yet reads as absent. -/
theorem readRequiredAt_before {α : Type} {fork : Fork} {key : ConsensusKey}
    {read : Except EntryError (Option α)} {v : Option α} (h : readRequiredAt fork key read = .ok v)
    (hf : fork < key.since) : v = none := by
  have : ¬ key.since ≤ fork := Nat.not_le.mpr hf
  simp only [readRequiredAt, this, ite_false, pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

/-- A required key reads a value exactly when the fork has the key and the read gives that value. -/
theorem readRequiredAt_eq_ok_some_iff {α : Type} {fork : Fork} {key : ConsensusKey}
    {read : Except EntryError (Option α)} {a : α} :
    readRequiredAt fork key read = .ok (some a) ↔ key.since ≤ fork ∧ read = .ok (some a) := by
  by_cases hf : key.since ≤ fork
  · simp only [readRequiredAt, hf, ite_true, true_and]
    cases read with
    | error e => simp [bind, Except.bind]
    | ok v =>
      cases v <;> simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [readRequiredAt, hf, pure, Except.pure]

/-- A record has the SSZ value `a` at a key exactly when the key holds the SSZ bytes of `a`. -/
theorem readSsz_eq_ok_some_iff {α : Type} [SszType α] [LawfulSszType α] {r : Enr}
    {key : ConsensusKey} {a : α} :
    readSsz α r key = .ok (some a) ↔
      ∃ b, lookup r key = some (.bytes b) ∧ SszType.serialize a = .ok b := by
  simp only [readSsz, lookupBytes]
  cases lookup r key with
  | none => simp [bind, Except.bind, pure, Except.pure]
  | some item =>
    cases item with
    | list _ => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | bytes b =>
      simp only [bind, Except.bind, pure, Except.pure, Option.some.injEq, Rlp.Item.bytes.injEq,
        exists_eq_left']
      cases hd : SszType.deserialize α b with
      | error e =>
        simp only [Except.mapError, reduceCtorEq, false_iff]
        intro hs
        rw [SszType.deserialize_serialize hs] at hd
        cases hd
      | ok a' =>
        simp only [Except.mapError, Except.ok.injEq, Option.some.injEq]
        constructor
        · rintro rfl
          exact SszType.serialize_deserialize hd
        · intro hs
          rw [SszType.deserialize_serialize hs] at hd
          cases hd
          rfl

/--
A record has the custody group count `n` exactly when its `cgc` entry is the RLP scalar of `n`.

That scalar is the big-endian bytes of `n` with no leading zero byte, so zero is the empty string.
-/
theorem readCgc_eq_ok_some_iff {r : Enr} {n : UInt64} :
    readCgc r = .ok (some n) ↔ lookup r .cgc = some (.scalar n.toNat) := by
  simp only [readCgc, lookupBytes]
  cases lookup r .cgc with
  | none => simp [bind, Except.bind, pure, Except.pure]
  | some item =>
    cases item with
    | list _ => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Rlp.Item.scalar]
    | bytes b =>
      have spec := Rlp.Codec.ofItem_eq_ok_iff (item := .bytes b) (x := n)
      simp only [Rlp.Codec.toItem] at spec
      rw [Option.some.injEq, eq_comm (a := Rlp.Item.bytes b), ← spec]
      cases hd : (Rlp.Codec.ofItem (.bytes b) : Except _ UInt64) <;>
        simp [hd, bind, Except.bind, Except.mapError, pure, Except.pure, eq_comm]

/-- A record has the fork digest `d` at a key exactly when the key holds the four bytes of `d`. -/
theorem readSsz_digest_eq_ok_some_iff {r : Enr} {key : ConsensusKey} {d : Vector UInt8 4} :
    readSsz (Vector UInt8 4) r key = .ok (some d) ↔ lookup r key = some (.bytes ⟨d.toArray⟩) := by
  have hs : SszType.serialize d = .ok ⟨d.toArray⟩ := rfl
  rw [readSsz_eq_ok_some_iff, hs]
  simp [eq_comm]

/--
In a record that a node accepts, it reads a custody group count exactly from Fulu on.

The count is the number whose RLP scalar the `cgc` entry holds.
-/
theorem readConsensusEntries_cgc_eq_some_iff {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count} (h : readConsensusEntries count fork r = .ok e) {n : UInt64} :
    e.cgc = some n ↔ .fusaka ≤ fork ∧ lookup r .cgc = some (.scalar n.toNat) := by
  have hc := (readConsensusEntries_ok h).2.1
  constructor
  · intro hn
    rw [hn] at hc
    obtain ⟨hf, hr⟩ := readRequiredAt_eq_ok_some_iff.mp hc
    exact ⟨hf, readCgc_eq_ok_some_iff.mp hr⟩
  · rintro ⟨hf, hb⟩
    have hr : readRequiredAt fork .cgc (readCgc r) = .ok (some n) :=
      readRequiredAt_eq_ok_some_iff.mpr ⟨hf, readCgc_eq_ok_some_iff.mpr hb⟩
    rw [hc] at hr
    exact Except.ok.inj hr

/--
In a record that a node accepts, it reads a next fork digest exactly from Fulu on.

The digest is the four bytes of the `nfd` entry.
-/
theorem readConsensusEntries_nfd_eq_some_iff {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count} (h : readConsensusEntries count fork r = .ok e)
    {d : Vector UInt8 4} :
    e.nfd = some d ↔ .fusaka ≤ fork ∧ lookup r .nfd = some (.bytes ⟨d.toArray⟩) := by
  have hn := (readConsensusEntries_ok h).2.2
  constructor
  · intro hd
    rw [hd] at hn
    obtain ⟨hf, hr⟩ := readRequiredAt_eq_ok_some_iff.mp hn
    exact ⟨hf, readSsz_digest_eq_ok_some_iff.mp hr⟩
  · rintro ⟨hf, hb⟩
    have hr : readRequiredAt fork .nfd (readSsz (Vector UInt8 4) r .nfd) = .ok (some d) :=
      readRequiredAt_eq_ok_some_iff.mpr ⟨hf, readSsz_digest_eq_ok_some_iff.mpr hb⟩
    rw [hn] at hr
    exact Except.ok.inj hr

/-- Before Fulu, a record that a node accepts has no custody group count and no next fork digest. -/
theorem readConsensusEntries_before_fulu {count : UInt64} {fork : Fork} {r : Enr}
    {e : ConsensusEntries count} (h : readConsensusEntries count fork r = .ok e)
    (hf : fork < .fusaka) :
    e.cgc = none ∧ e.nfd = none :=
  ⟨readRequiredAt_before (readConsensusEntries_ok h).2.1 hf,
    readRequiredAt_before (readConsensusEntries_ok h).2.2 hf⟩

/-! ## Error codes -/

/-- Two entry errors with one code come from one constructor. -/
theorem EntryError.code_injective (e₁ e₂ : EntryError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EntryError.code

/-- An entry error never has the code of a record error, so one Python class carries both. -/
theorem EntryError.code_ne_record (e : EntryError) (r : EnrError) : e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [EntryError.code, EnrError.code] <;> decide

end EthLib.Networking.Proofs.Enr.Consensus
