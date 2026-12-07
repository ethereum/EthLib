module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.HonestBuilder
public import EthLib.Consensus.Proofs.HonestValidator

/-!
# Proofs: the leaves of an honest leanXMSS signer

From PQ a validator signs each message at a leaf of its leanXMSS key, which it chooses.

A leaf that signs two messages exposes the key at that leaf, so an honest signer uses it once.

A counter of leaves is one way: each draw takes the leaf of the counter, and moves the counter past.

Between draws the signer may move the counter on, as when it restores a later record, never back.

A signer that releases only leaves its persisted counter covers never repeats one across crashes.

There its persisted counter never moves back, as a restored old backup would, and steps are atomic.

Two instances of one key that draw from one counter repeat a leaf.

[EIP-8530][eip-8530] states the risk of a leaf used twice.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#leaf-reuse
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The counter -/

/-- A draw gives the leaf of the counter, and moves the counter one leaf on. -/
theorem getNextXmssLeafIndex_ok_iff {counter next : XMSSLeafCounter} {leaf : UInt64} :
    getNextXmssLeafIndex counter = .ok (leaf, next) ↔
      counter.nextLeafIndex.toNat + 1 < 2 ^ 64 ∧ leaf = counter.nextLeafIndex ∧
        next.nextLeafIndex.toNat = counter.nextLeafIndex.toNat + 1 := by
  unfold getNextXmssLeafIndex
  cases moved : addChecked counter.nextLeafIndex 1 with
  | error error =>
    have overflow : ¬counter.nextLeafIndex.toNat + 1 < 2 ^ 64 := by
      intro fits
      rw [addChecked_of_lt (by simpa using fits)] at moved
      cases moved
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_and]
    exact fun fits => absurd fits overflow
  | ok value =>
    obtain ⟨fits, value⟩ := addChecked_ok_iff.mp moved
    simp only [UInt64.toNat_one] at fits value
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fits, rfl, value⟩
    · rintro ⟨-, rfl, moved⟩
      refine ⟨rfl, ?_⟩
      cases next
      congr
      exact UInt64.toNat_inj.mp (by simp only at moved; omega)

/-- A draw has a value whenever the counter is below the last 64-bit leaf. -/
theorem getNextXmssLeafIndex_ok_of_lt {counter : XMSSLeafCounter}
    (room : counter.nextLeafIndex.toNat + 1 < 2 ^ 64) :
    getNextXmssLeafIndex counter =
      .ok (counter.nextLeafIndex, { nextLeafIndex := counter.nextLeafIndex + 1 }) := by
  have moved := addChecked_of_lt (a := counter.nextLeafIndex) (b := 1) (by simpa using room)
  simp [getNextXmssLeafIndex, moved, bind, Except.bind, pure, Except.pure]

/-! ## The leaves that a counter draws -/

/-- The leaves that an honest signer draws from a counter, from a first counter to a last one.

Each draw takes the leaf of the counter and moves the counter past it.

Between draws the counter may move on, never back. -/
inductive XmssLeafHistory : XMSSLeafCounter → List UInt64 → XMSSLeafCounter → Prop where
  /-- No draw: the counter stays where it is. -/
  | done (counter : XMSSLeafCounter) : XmssLeafHistory counter [] counter
  /-- A draw of the leaf of the counter, then the draws from the counter that it leaves. -/
  | draw {counter next last : XMSSLeafCounter} {leaf : UInt64} {leaves : List UInt64}
      (drawn : getNextXmssLeafIndex counter = .ok (leaf, next))
      (rest : XmssLeafHistory next leaves last) : XmssLeafHistory counter (leaf :: leaves) last
  /-- A move of the counter to the same leaf or a later one, then the draws from there. -/
  | skip {counter later last : XMSSLeafCounter} {leaves : List UInt64}
      (forward : counter.nextLeafIndex ≤ later.nextLeafIndex)
      (rest : XmssLeafHistory later leaves last) : XmssLeafHistory counter leaves last

namespace XmssLeafHistory

/-- Every leaf drawn lies between the first counter and the last one, which only moves on. -/
theorem bounds {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) :
    counter.nextLeafIndex ≤ last.nextLeafIndex ∧
      ∀ leaf ∈ leaves, counter.nextLeafIndex ≤ leaf ∧ leaf < last.nextLeafIndex := by
  induction history with
  | done counter => exact ⟨UInt64.le_refl _, by simp⟩
  | draw drawn rest ih =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    obtain ⟨le, inside⟩ := ih
    rw [UInt64.le_iff_toNat_le] at le
    refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
    intro leaf member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨UInt64.le_refl _, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
    · obtain ⟨low, high⟩ := inside leaf member
      rw [UInt64.le_iff_toNat_le] at low
      exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), high⟩
  | skip forward rest ih =>
    obtain ⟨le, inside⟩ := ih
    exact ⟨UInt64.le_trans forward le, fun leaf member =>
      ⟨UInt64.le_trans forward (inside leaf member).1, (inside leaf member).2⟩⟩

/-- The leaves drawn strictly increase, in the order of the draws. -/
theorem increasing {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) : leaves.Pairwise (· < ·) := by
  induction history with
  | done counter => exact List.Pairwise.nil
  | draw drawn rest ih =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    refine List.Pairwise.cons (fun later member => ?_) ih
    -- Each later leaf is at least the moved counter, one past this leaf.
    have low := ((bounds rest).2 later member).1
    rw [UInt64.le_iff_toNat_le] at low
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  | skip _ _ ih => exact ih

/-- No leaf is drawn twice. -/
theorem nodup {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) : leaves.Nodup :=
  history.increasing.imp fun lt => UInt64.ne_of_lt lt

/-- Two draws at different places of a history give different leaves. -/
theorem getElem_ne {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) {i j : Nat} (hi : i < leaves.length)
    (hj : j < leaves.length) (apart : i ≠ j) : leaves[i] ≠ leaves[j] := fun same =>
  apart ((List.Nodup.getElem_inj_iff history.nodup).mp same)

/-- A history continued by another history from its last counter is a history. -/
theorem append {counter middle last : XMSSLeafCounter} {first second : List UInt64}
    (history : XmssLeafHistory counter first middle)
    (more : XmssLeafHistory middle second last) :
    XmssLeafHistory counter (first ++ second) last := by
  induction history with
  | done counter => exact more
  | draw drawn _ ih => exact .draw drawn (ih more)
  | skip forward _ ih => exact .skip forward (ih more)

/-- Two signatures made at two different draws of a history sign at two different leaves.

Each signature is a signature of some root by the key, at the leaf of its draw. -/
theorem signs_ne {counter last : XMSSLeafCounter} {leaves : List UInt64}
    (history : XmssLeafHistory counter leaves last) {prover : XMSSProver} {key : Bytes32}
    {signatures : List XMSSSignature}
    (signed : List.Forall₂ (fun leaf signature => ∃ root, signature = prover.sign key leaf root)
      leaves signatures)
    {i j : Nat} (hi : i < signatures.length) (hj : j < signatures.length) (apart : i ≠ j) :
    ∃ leaf other rootLeaf rootOther, leaf ≠ other ∧
      signatures[i] = prover.sign key leaf rootLeaf ∧
        signatures[j] = prover.sign key other rootOther := by
  have length := signed.length_eq
  obtain ⟨rootLeaf, atLeaf⟩ := List.forall₂_iff_get.mp signed |>.2 i (by omega) hi
  obtain ⟨rootOther, atOther⟩ := List.forall₂_iff_get.mp signed |>.2 j (by omega) hj
  exact ⟨_, _, rootLeaf, rootOther, history.getElem_ne (by omega) (by omega) apart, atLeaf,
    atOther⟩

/-- Two histories of one key share no leaf if the second starts where the first ends, or later.

A restart, a migration or a key import that resumes from such a counter is a second history. -/
theorem nodup_append_of_le {counter middle start last : XMSSLeafCounter}
    {first second : List UInt64} (history : XmssLeafHistory counter first middle)
    (more : XmssLeafHistory start second last)
    (above : middle.nextLeafIndex ≤ start.nextLeafIndex) : (first ++ second).Nodup :=
  -- The second history is a move of the counter on, then draws, so the two make one history.
  (history.append (.skip above more)).nodup

end XmssLeafHistory

/-! ## A signer that persists its counter -/

/-- A signer of one leanXMSS key: a persisted counter, and a counter in memory while it runs. -/
structure XmssSigner where
  /-- The persisted counter, which survives a crash and moves with the key. -/
  record : XMSSLeafCounter
  /-- The counter in memory while the signer runs, lost on a crash. -/
  memory : Option XMSSLeafCounter

/-- A leaf lies below the persisted counter, and below the counter in memory if there is one. -/
def XmssSigner.Below (signer : XmssSigner) (leaf : UInt64) : Prop :=
  leaf < signer.record.nextLeafIndex ∧ ∀ counter ∈ signer.memory, leaf < counter.nextLeafIndex

/-- One step of a signer, with the leaves whose signatures it releases. -/
inductive XmssSignerStep : XmssSigner → List UInt64 → XmssSigner → Prop where
  /-- The signer persists a counter at the same leaf or a later one. -/
  | persist {signer : XmssSigner} {record : XMSSLeafCounter}
      (forward : signer.record.nextLeafIndex ≤ record.nextLeafIndex) :
      XmssSignerStep signer [] { signer with record }
  /-- The running signer draws a leaf below its persisted counter, and releases its signature. -/
  | sign {signer : XmssSigner} {counter next : XMSSLeafCounter} {leaf : UInt64}
      (running : signer.memory = some counter)
      (drawn : getNextXmssLeafIndex counter = .ok (leaf, next))
      (covered : leaf < signer.record.nextLeafIndex) :
      XmssSignerStep signer [leaf] { signer with memory := some next }
  /-- The signer crashes, and loses its counter in memory. -/
  | crash (signer : XmssSigner) : XmssSignerStep signer [] { signer with memory := none }
  /-- The signer restarts from its persisted counter, at any time. -/
  | restart (signer : XmssSigner) :
      XmssSignerStep signer [] { signer with memory := some signer.record }

/-- The steps of a signer, from a first state to a last one, with the leaves released in order. -/
inductive XmssSignerRun : XmssSigner → List UInt64 → XmssSigner → Prop where
  /-- No step: the signer stays where it is. -/
  | done (signer : XmssSigner) : XmssSignerRun signer [] signer
  /-- One step, then the steps from the state that it leaves. -/
  | step {first middle last : XmssSigner} {released more : List UInt64}
      (step : XmssSignerStep first released middle) (rest : XmssSignerRun middle more last) :
      XmssSignerRun first (released ++ more) last

namespace XmssSignerStep

/-- The running signer can sign whenever its persisted counter is ahead of the one in memory. -/
theorem sign_of_lt {signer : XmssSigner} {counter : XMSSLeafCounter}
    (running : signer.memory = some counter)
    (ahead : counter.nextLeafIndex < signer.record.nextLeafIndex) :
    XmssSignerStep signer [counter.nextLeafIndex]
      { signer with memory := some { nextLeafIndex := counter.nextLeafIndex + 1 } } := by
  -- The persisted counter is a 64-bit leaf, so the counter in memory has room for one more.
  have room : counter.nextLeafIndex.toNat + 1 < 2 ^ 64 := by
    have := UInt64.lt_iff_toNat_lt.mp ahead
    have := signer.record.nextLeafIndex.toNat_lt
    omega
  exact .sign running (getNextXmssLeafIndex_ok_of_lt room) ahead

/-- A step keeps every used leaf below the signer, and releases only leaves not used before. -/
theorem nodup_append {signer next : XmssSigner} {released used : List UInt64}
    (step : XmssSignerStep signer released next) (nodup : used.Nodup)
    (below : ∀ leaf ∈ used, signer.Below leaf) :
    (used ++ released).Nodup ∧ ∀ leaf ∈ used ++ released, next.Below leaf := by
  cases step with
  | persist forward =>
    refine ⟨by simpa using nodup, fun leaf member => ?_⟩
    obtain ⟨low, inMemory⟩ := below leaf (by simpa using member)
    exact ⟨UInt64.lt_of_lt_of_le low forward, inMemory⟩
  | @sign counter next leaf running drawn covered =>
    obtain ⟨-, rfl, moved⟩ := getNextXmssLeafIndex_ok_iff.mp drawn
    -- Every used leaf is below the counter in memory, which is the leaf drawn.
    have lt : ∀ used' ∈ used, used' < counter.nextLeafIndex := fun used' member =>
      (below used' member).2 counter running
    refine ⟨List.nodup_append.mpr ⟨nodup, List.nodup_singleton _, ?_⟩, fun leaf' member => ?_⟩
    · intro a member b same
      rw [List.mem_singleton] at same
      subst same
      exact UInt64.ne_of_lt (lt a member)
    · -- The counter moves one past the leaf drawn, and the record already covers it.
      refine ⟨?_, fun counter' inMemory => ?_⟩
      · rcases List.mem_append.mp member with member | member
        · exact (below leaf' member).1
        · rw [List.mem_singleton] at member
          subst member
          exact covered
      · simp only [Option.mem_def, Option.some.injEq] at inMemory
        subst inMemory
        rw [UInt64.lt_iff_toNat_lt, moved]
        rcases List.mem_append.mp member with member | member
        · have := UInt64.lt_iff_toNat_lt.mp (lt leaf' member)
          omega
        · rw [List.mem_singleton] at member
          subst member
          omega
  | crash =>
    refine ⟨by simpa using nodup, fun leaf member => ?_⟩
    exact ⟨(below leaf (by simpa using member)).1, by simp⟩
  | restart =>
    refine ⟨by simpa using nodup, fun leaf member => ?_⟩
    -- A restarted signer counts from the persisted counter, which is above every used leaf.
    have low := (below leaf (by simpa using member)).1
    exact ⟨low, fun counter inMemory => by
      simp only [Option.mem_def, Option.some.injEq] at inMemory
      exact inMemory ▸ low⟩

/-- A step that releases one leaf releases the leaf of its counter in memory. -/
theorem eq_of_memory {signer next : XmssSigner} {counter : XMSSLeafCounter} {leaf : UInt64}
    (start : signer.memory = some counter) (step : XmssSignerStep signer [leaf] next) :
    leaf = counter.nextLeafIndex := by
  -- Only a draw releases a leaf, and a draw gives the leaf of its counter.
  cases step with
  | sign running drawn _ =>
    rw [start, Option.some.injEq] at running
    subst running
    exact (getNextXmssLeafIndex_ok_iff.mp drawn).2.1

/-- Two signers that draw first from one counter in memory sign at one leaf.

Two instances restarted from one record draw from one counter.

So do two signing requests that read one counter before either moves it. -/
theorem eq_of_shared_counter {first second firstNext secondNext : XmssSigner}
    {counter : XMSSLeafCounter} {leaf other : UInt64}
    (firstStart : first.memory = some counter) (secondStart : second.memory = some counter)
    (firstSigns : XmssSignerStep first [leaf] firstNext)
    (secondSigns : XmssSignerStep second [other] secondNext) : leaf = other :=
  (eq_of_memory firstStart firstSigns).trans (eq_of_memory secondStart secondSigns).symm

/-- Two instances of one key that draw first from one counter repeat a leaf, whatever comes next.

So instances of one key need a lock, or disjoint ranges of leaves. -/
theorem not_nodup_of_shared_start {first second firstNext secondNext : XmssSigner}
    {counter : XMSSLeafCounter} {leaf other : UInt64} {more rest : List UInt64}
    (firstStart : first.memory = some counter) (secondStart : second.memory = some counter)
    (firstSigns : XmssSignerStep first [leaf] firstNext)
    (secondSigns : XmssSignerStep second [other] secondNext) :
    ¬((leaf :: more) ++ (other :: rest)).Nodup := fun nodup =>
  List.nodup_append.mp nodup |>.2.2 leaf (by simp) other (by simp)
    (eq_of_shared_counter firstStart secondStart firstSigns secondSigns)

end XmssSignerStep

namespace XmssSignerRun

/-- A run releases no leaf twice, nor any leaf used before that lies below the signer.

A key imported with a record above every leaf it used is such a signer. -/
theorem nodup_append {signer last : XmssSigner} {released used : List UInt64}
    (run : XmssSignerRun signer released last) (nodup : used.Nodup)
    (below : ∀ leaf ∈ used, signer.Below leaf) :
    (used ++ released).Nodup ∧ ∀ leaf ∈ used ++ released, last.Below leaf := by
  induction run generalizing used with
  | done => exact ⟨by simpa using nodup, by simpa using below⟩
  | step step _ ih =>
    obtain ⟨nodup, below⟩ := step.nodup_append nodup below
    rw [← List.append_assoc]
    exact ih nodup below

/-- Across any steps of sign, crash, restart and persist, a signer releases no leaf twice. -/
theorem nodup {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) : released.Nodup := by
  simpa using (run.nodup_append List.nodup_nil (by simp)).1

/-- Two signatures at two different places of a run sign at two different leaves.

Each signature is that of some duty, by the key at the leaf released for it. -/
theorem signs_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {prover : XMSSProver} {key : Bytes32}
    {signatures : List XMSSSignature}
    (signed : List.Forall₂ (fun leaf signature => ∃ root, signature = prover.sign key leaf root)
      released signatures)
    {i j : Nat} (hi : i < signatures.length) (hj : j < signatures.length) (apart : i ≠ j) :
    ∃ (hi' : i < released.length) (hj' : j < released.length), released[i] ≠ released[j] ∧
      (∃ root, signatures[i] = prover.sign key released[i] root) ∧
        ∃ root, signatures[j] = prover.sign key released[j] root := by
  have length := signed.length_eq
  obtain ⟨rootLeaf, atLeaf⟩ := List.forall₂_iff_get.mp signed |>.2 i (by omega) hi
  obtain ⟨rootOther, atOther⟩ := List.forall₂_iff_get.mp signed |>.2 j (by omega) hj
  exact ⟨by omega, by omega, fun same =>
    apart ((List.Nodup.getElem_inj_iff run.nodup).mp same), ⟨rootLeaf, atLeaf⟩,
    rootOther, atOther⟩

/-- Two different items whose leaves a run releases, in order, get two different leaves.

The items may be duties of any kind, so long as each draws its leaf from the one run. -/
theorem leaf_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {α : Type} {leafOf : α → UInt64} {items : List α}
    (drawn : (items.map leafOf).Sublist released) {item other : α} (listed : item ∈ items)
    (otherListed : other ∈ items) (apart : item ≠ other) : leafOf item ≠ leafOf other :=
  fun same => apart (List.inj_on_of_nodup_map (run.nodup.sublist drawn) listed otherListed same)

end XmssSignerRun

/-! ## The duties sign at the leaves given -/

/-- From PQ a block signature signs the root of the block at the leaf given.

The root is under the proposer domain at the epoch of the slot. -/
theorem getBlockXmssSignature_signsAt {state : BeaconState preset fork} {prover : XMSSProver}
    {block : BeaconBlock preset fork} {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature}
    (signed : getBlockXmssSignature config state prover block key leaf = .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
      computeSigningRoot block domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ an aggregate and proof signature signs its root at the leaf given.

The root is under the aggregate and proof domain at the epoch of the slot of the aggregate. -/
theorem getAggregateAndProofXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : AggregateAndProof preset fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature}
    (signed : getAggregateAndProofXmssSignature config state prover message key leaf =
      .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_AGGREGATE_AND_PROOF
        (some (computeEpochAtSlot preset message.aggregate.data.slot)) = .ok domain ∧
      computeSigningRoot message domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ a payload attestation signature signs the root of its data at the leaf given.

The root is under the PTC attester domain at the epoch of the slot. -/
theorem getPayloadAttestationMessageXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {message : PayloadAttestationMessage fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature}
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_PTC_ATTESTER
        (some (computeEpochAtSlot preset message.data.slot)) = .ok domain ∧
      computeSigningRoot message.data domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-- From PQ a signature of preferences signs their root at the leaf given.

The root is under the preferences domain, at the fork version of the proposal epoch. -/
theorem getProposerPreferencesXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {preferences : ProposerPreferences} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature}
    (signed : getProposerPreferencesXmssSignature config state prover preferences key leaf =
      .ok signature) :
    ∃ root, proposerPreferencesSigningRoot config state preferences = .ok root ∧
      signature = prover.sign key leaf root := by
  unfold getProposerPreferencesXmssSignature at signed
  obtain ⟨root, rooted, signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at rooted
  simp only [pure, Except.pure, Except.ok.injEq] at signed
  exact ⟨root, rooted, signed.symm⟩

/-- From PQ an attestation signature signs the root of its data at the leaf given.

The root is under the attester domain at the target epoch. -/
theorem getAttestationXmssSignature_signsAt {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {key : Bytes32} {leaf : UInt64}
    {signature : XMSSSignature}
    (signed : getAttestationXmssSignature config state prover data key leaf = .ok signature) :
    ∃ domain root, getDomain config state DOMAIN_BEACON_ATTESTER
        (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧ signature = prover.sign key leaf root :=
  xmssSignAtEpoch_ok signed

/-! ## One run for every duty -/

/-- A duty for which a validator signs with its leanXMSS key, from PQ.

The theorems below give each duty its own leaf.

A leaf then signs one message only if the validator signs one message per duty, not proved here. -/
inductive XmssDuty where
  /-- A vote for a target epoch. -/
  | attestation (target : Epoch)
  /-- A block at a slot. -/
  | proposal (slot : Slot)
  /-- An aggregate and proof, for an aggregate at a slot. -/
  | aggregate (slot : Slot)
  /-- A payload attestation at a slot, as a member of its PTC. -/
  | payloadAttestation (slot : Slot)
  /-- The preferences of a proposer for a proposal slot. -/
  | preferences (proposalSlot : Slot)
  /-- The envelope of the payload of a block that its proposer builds itself, by the block root. -/
  | envelope (beaconBlockRoot : Root)
  deriving DecidableEq

/-- A signature made for a duty by the signer of that duty, with a key at a leaf.

Each signer signs a message of the duty, for its target epoch or its slot.

For an envelope, it signs a message for the root of its self-built block. -/
def XmssDuty.SignedAt (config : Config) (state : BeaconState preset fork) (prover : XMSSProver)
    (key : Bytes32) (leaf : UInt64) (signature : XMSSSignature) : XmssDuty → Prop
  | .attestation target => ∃ data : AttestationData, data.target.epoch = target ∧
      getAttestationXmssSignature config state prover data key leaf = .ok signature
  | .proposal slot => ∃ block : BeaconBlock preset fork, block.slot = slot ∧
      getBlockXmssSignature config state prover block key leaf = .ok signature
  | .aggregate slot => ∃ message : AggregateAndProof preset fork,
      message.aggregate.data.slot = slot ∧
      getAggregateAndProofXmssSignature config state prover message key leaf = .ok signature
  | .payloadAttestation slot => ∃ message : PayloadAttestationMessage fork,
      message.data.slot = slot ∧
      getPayloadAttestationMessageXmssSignature config state prover message key leaf =
        .ok signature
  | .preferences proposalSlot => ∃ preferences : ProposerPreferences,
      preferences.proposalSlot = proposalSlot ∧
      getProposerPreferencesXmssSignature config state prover preferences key leaf = .ok signature
  | .envelope beaconBlockRoot => ∃ envelope : ExecutionPayloadEnvelope preset fork,
      envelope.beaconBlockRoot = beaconBlockRoot ∧
      envelope.builderIndex = BUILDER_INDEX_SELF_BUILD ∧
      getExecutionPayloadEnvelopeXmssSignature config state prover envelope key leaf =
        .ok signature

/-- The signature of a duty is a signature of some root by the key, at its leaf. -/
theorem XmssDuty.SignedAt.signs {state : BeaconState preset fork} {prover : XMSSProver}
    {key : Bytes32} {leaf : UInt64} {signature : XMSSSignature} {duty : XmssDuty}
    (signed : duty.SignedAt config state prover key leaf signature) :
    ∃ root, signature = prover.sign key leaf root := by
  cases duty with
  | attestation =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getAttestationXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | proposal =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getBlockXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | aggregate =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getAggregateAndProofXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | payloadAttestation =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨-, root, -, -, signs⟩ := getPayloadAttestationMessageXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | preferences =>
    obtain ⟨_, -, made⟩ := signed
    obtain ⟨root, -, signs⟩ := getProposerPreferencesXmssSignature_signsAt made
    exact ⟨root, signs⟩
  | envelope =>
    obtain ⟨_, -, -, made⟩ := signed
    unfold getExecutionPayloadEnvelopeXmssSignature at made
    obtain ⟨root, -, made⟩ := bind_ok_iff.mp made
    simp only [pure, Except.pure, Except.ok.injEq] at made
    exact ⟨root, made.symm⟩

/-- A validator that draws the leaves of all its duties from one signer run reuses none.

The duties may be of every kind, from votes and blocks to preferences and envelopes.

The leaves of the duties, in the order of their draws, are among those that one run releases.

The run may crash, restart and persist its counter between the draws.

A leaf then signs one message only if the validator signs one message per duty, not proved here. -/
theorem XmssDuty.leaf_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {duty other : XmssDuty} (listed : duty ∈ duties) (otherListed : other ∈ duties)
    (apart : duty ≠ other) : leafOf duty ≠ leafOf other :=
  run.leaf_ne drawn listed otherListed apart

/-- Two different duties drawn from one signer run are signed by their signers at two leaves.

Each duty has its signature, made by its signer at its leaf, on a state of its own.

This covers only signatures made at one fork.

A leaf then signs one message only if the validator signs one message per duty, not proved here. -/
theorem XmssDuty.signsAt_ne {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {stateOf : XmssDuty → BeaconState preset fork} {prover : XMSSProver} {key : Bytes32}
    {signatureOf : XmssDuty → XMSSSignature}
    (signed : ∀ duty ∈ duties,
      duty.SignedAt config (stateOf duty) prover key (leafOf duty) (signatureOf duty))
    {duty other : XmssDuty} (listed : duty ∈ duties) (otherListed : other ∈ duties)
    (apart : duty ≠ other) :
    leafOf duty ≠ leafOf other ∧
      (∃ root, signatureOf duty = prover.sign key (leafOf duty) root) ∧
      ∃ root, signatureOf other = prover.sign key (leafOf other) root :=
  ⟨XmssDuty.leaf_ne run drawn listed otherListed apart, (signed duty listed).signs,
    (signed other otherListed).signs⟩

end EthLib.Consensus
