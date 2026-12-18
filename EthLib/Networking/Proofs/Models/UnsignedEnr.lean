module

public import EthLib.Base.Bytes
public import EthLib.Networking.Discv5.Node

/-!
# Unsigned records in the draft PQ discovery design

An abstract provenance model of network-specs issue 294, not an ENR identity scheme.

Source: [issue 294], Removing the signature and Record updates only from source.

[issue 294]: https://github.com/ethereum/network-specs/issues/294
-/

@[expose] public section

namespace EthLib.Networking.Models.UnsignedEnr

open EthLib.Base EthLib.Serialization.Rlp

/-- The draft's public-key commitment, sequence number and unauthenticated claims. -/
structure Record where
  /-- The proposed 32-byte hash of a PQ public key; no hash algorithm is selected. -/
  keyHash : Bytes32
  /-- An advertised version, with no authority from its magnitude. -/
  seq : UInt64
  /-- Endpoint and metadata claims, using the existing ENR pair representation. -/
  pairs : List (ByteArray × Item)
  deriving DecidableEq

/-- Abstract checks supplied by a future authenticated transport, not by a record sender. -/
structure Primitives (Key Evidence : Type) where
  /-- Hash the complete public key, with its scheme and encoding fixed by the caller. -/
  hashKey : Key → Bytes32
  /-- Check fresh, direct contact with this key at this exact IP address and UDP port. -/
  verifyContact : Evidence → Key → Discv5.Endpoint → Bool
  /-- Check direct confirmation by this key of the whole record, including its sequence. -/
  verifyRecord : Evidence → Key → Record → Bool

variable {Key Evidence : Type}

/-- Hash equality binds a presented key to a commitment; it proves no key possession. -/
def binds (p : Primitives Key Evidence) (commitment : Bytes32) (key : Key) : Bool :=
  decide (p.hashKey key = commitment)

/-- The claimed content of a record is outside its public-key commitment. -/
theorem binds_update (p : Primitives Key Evidence) (r : Record) (key : Key)
    (seq : UInt64) (pairs : List (ByteArray × Item)) :
    binds p ({ r with seq, pairs } : Record).keyHash key = binds p r.keyHash key := rfl

/-- Key uniqueness requires exclusion of a second preimage for the designated key. -/
theorem key_eq_of_binds (p : Primitives Key Evidence) (expected actual : Key)
    (hsecond : ∀ key, p.hashKey key = p.hashKey expected → key = expected)
    (hbind : binds p (p.hashKey expected) actual = true) : actual = expected := by
  exact hsecond actual (of_decide_eq_true hbind)

/-- Evidence accumulated by an observer, with receipt separate from authentication. -/
structure State where
  /-- Untrusted discovery hints, including arbitrary sequence numbers and metadata. -/
  received : List Record := []
  /-- Directly authenticated endpoints, indexed by their public-key commitments. -/
  endpoints : List (Bytes32 × Discv5.Endpoint) := []
  /-- Complete records confirmed directly by their committed keys. -/
  records : List Record := []
  deriving DecidableEq

/-- Observations, not messages or a wire protocol. -/
inductive Event (Key Evidence : Type) where
  /-- An intermediary supplies an unsigned record. -/
  | receipt (record : Record)
  /-- A local transport checks evidence for a key at an observed endpoint. -/
  | contact (expected : Bytes32) (key : Key) (endpoint : Discv5.Endpoint) (evidence : Evidence)
  /-- A local transport checks evidence confirming the exact record contents. -/
  | confirmation (record : Record) (key : Key) (evidence : Evidence)

/-- Apply one observation, without trusting an intermediary's contents or sequence number. -/
def step (p : Primitives Key Evidence) (s : State) : Event Key Evidence → State
  -- Removing the signature: a relayed record provides only malleable claims.
  | .receipt r => { s with received := r :: s.received }
  -- Model assumption: contact evidence authenticates only the observed endpoint.
  | .contact expected key endpoint evidence =>
    if binds p expected key && p.verifyContact evidence key endpoint then
      { s with endpoints := (expected, endpoint) :: s.endpoints }
    else s
  -- Record updates only from source: confirmation covers the whole record.
  | .confirmation r key evidence =>
    if binds p r.keyHash key && p.verifyRecord evidence key r then
      { s with records := r :: s.records }
    else s

/-- Apply a finite observation history in order. -/
def run (p : Primitives Key Evidence) (s : State) (events : List (Event Key Evidence)) : State :=
  events.foldl (step p) s

/-- Any number of relayed records preserves all authenticated endpoint and record facts. -/
theorem receipt_history_preserves (p : Primitives Key Evidence) (s : State) (rs : List Record) :
    (run p s (rs.map Event.receipt)).endpoints = s.endpoints ∧
      (run p s (rs.map Event.receipt)).records = s.records := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih => exact ih (step p s (.receipt r))

/-- Third-party receipt alone, starting without evidence, authenticates nothing. -/
theorem receipt_history_unauthenticated (p : Primitives Key Evidence) (rs : List Record) :
    (run p {} (rs.map Event.receipt)).endpoints = [] ∧
      (run p {} (rs.map Event.receipt)).records = [] :=
  receipt_history_preserves p {} rs

/-- Direct endpoint authentication does not authenticate advertised metadata. -/
theorem contact_preserves_records (p : Primitives Key Evidence) (s : State)
    (expected : Bytes32) (key : Key) (endpoint : Discv5.Endpoint) (evidence : Evidence) :
    (step p s (.contact expected key endpoint evidence)).records = s.records := by
  simp only [step]
  split <;> rfl

/-- Confirmation of record contents does not authenticate any advertised endpoint. -/
theorem confirmation_preserves_endpoints (p : Primitives Key Evidence) (s : State)
    (r : Record) (key : Key) (evidence : Evidence) :
    (step p s (.confirmation r key evidence)).endpoints = s.endpoints := by
  simp only [step]
  split <;> rfl

/-- Without a matching key commitment, an observation creates no authenticated fact. -/
theorem contact_rejected_of_not_binds (p : Primitives Key Evidence) (s : State)
    (expected : Bytes32) (key : Key) (endpoint : Discv5.Endpoint) (evidence : Evidence)
    (h : binds p expected key = false) :
    step p s (.contact expected key endpoint evidence) = s := by simp [step, h]

/-- A mismatched key cannot confirm a record, even if its evidence checker returns true. -/
theorem confirmation_rejected_of_not_binds (p : Primitives Key Evidence) (s : State)
    (r : Record) (key : Key) (evidence : Evidence) (h : binds p r.keyHash key = false) :
    step p s (.confirmation r key evidence) = s := by simp [step, h]

/-- The interpretation of authenticated facts, supplied independently of the checkers. -/
structure Semantics (Key : Type) where
  /-- The observer has authenticated this key at this endpoint in the modeled history. -/
  Contact : Key → Discv5.Endpoint → Prop
  /-- This key directly confirmed these complete record contents in the modeled history. -/
  Confirmed : Key → Record → Prop

/-- Explicit trust assumptions on successful evidence checks; no cryptography is proved here. -/
structure Sound (p : Primitives Key Evidence) (meaning : Semantics Key) : Prop where
  /-- Accepted contact evidence establishes the key and endpoint relation. -/
  contact : ∀ evidence key endpoint,
    p.verifyContact evidence key endpoint = true → meaning.Contact key endpoint
  /-- Accepted record evidence establishes confirmation of the exact record. -/
  record : ∀ evidence key r,
    p.verifyRecord evidence key r = true → meaning.Confirmed key r

/-- Each authenticated fact has independent source evidence under its committed key. -/
def Authentic (p : Primitives Key Evidence) (meaning : Semantics Key) (s : State) : Prop :=
  (∀ fact ∈ s.endpoints, ∃ key, p.hashKey key = fact.1 ∧ meaning.Contact key fact.2) ∧
    (∀ r ∈ s.records, ∃ key, p.hashKey key = r.keyHash ∧ meaning.Confirmed key r)

/-- Every permitted observation preserves authenticity, assuming sound evidence checks. -/
theorem authentic_step (p : Primitives Key Evidence) (meaning : Semantics Key)
    (sound : Sound p meaning) (s : State) (event : Event Key Evidence)
    (hs : Authentic p meaning s) : Authentic p meaning (step p s event) := by
  rcases hs with ⟨he, hr⟩
  cases event with
  | receipt r => exact ⟨he, hr⟩
  | contact expected key endpoint evidence =>
    simp only [step]
    split
    · rename_i h
      have checks := Bool.and_eq_true_iff.mp h
      refine ⟨?_, hr⟩
      intro fact hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨key, of_decide_eq_true checks.1, sound.contact _ _ _ checks.2⟩
      · exact he fact hf
    · exact ⟨he, hr⟩
  | confirmation r key evidence =>
    simp only [step]
    split
    · rename_i h
      have checks := Bool.and_eq_true_iff.mp h
      refine ⟨he, ?_⟩
      intro record hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨key, of_decide_eq_true checks.1, sound.record _ _ _ checks.2⟩
      · exact hr record hm
    · exact ⟨he, hr⟩

/-- Mixed histories preserve authenticity under the same explicit transport assumptions. -/
theorem authentic_run (p : Primitives Key Evidence) (meaning : Semantics Key)
    (sound : Sound p meaning) (s : State) (events : List (Event Key Evidence))
    (hs : Authentic p meaning s) : Authentic p meaning (run p s events) := by
  induction events generalizing s with
  | nil => exact hs
  | cons event events ih => exact ih _ (authentic_step p meaning sound s event hs)

end EthLib.Networking.Models.UnsignedEnr
