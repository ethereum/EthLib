module

import EthLib.Networking.Proofs.Models.UnsignedEnr
import EthLib.Networking.Enr.Address

/-!
# Offline tests of unsigned-record provenance

Cases are hand-derived from the model's trust boundaries, not PQ cryptographic vectors.

The v4 positive vector is EIP-778, Test Vectors; mutations test its signature and scheme rules.
-/

open EthLib.Base EthLib.Networking EthLib.Serialization.Rlp
open EthLib.Networking.Models.UnsignedEnr

namespace TestUnsignedEnr

-- A finite mock key space, not a hash algorithm or a PQ key encoding.
def hashKey (key : UInt8) : Bytes32 := Vector.replicate 32 key

def endpoint : Discv5.Endpoint := { ip := ⟨#[127, 0, 0, 1]⟩, port := 30303 }

def record : Record :=
  { keyHash := hashKey 7, seq := 1,
    pairs := [(Enr.KEY_IP, .bytes endpoint.ip)] }

inductive Evidence where
  | contact (key : UInt8) (endpoint : Discv5.Endpoint)
  | confirmation (key : UInt8) (record : Record)

def primitives : Primitives UInt8 Evidence where
  hashKey := hashKey
  verifyContact evidence key ep := match evidence with
    | .contact actual observed => decide (actual = key ∧ observed = ep)
    | _ => false
  verifyRecord evidence key r := match evidence with
    | .confirmation actual confirmed => decide (actual = key ∧ confirmed = r)
    | _ => false

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

def receiptTests : IO Unit := do
  let forged : Record :=
    { record with
      seq := 18446744073709551615
      pairs := [("eth2".toUTF8, .bytes ⟨#[0xff]⟩)] }
  let rs := [record, forged, record, { forged with keyHash := hashKey 8 }]
  let received := run primitives {} (rs.map Event.receipt)
  check "should retain hints when third parties relay records"
    (decide (received.received = rs.reverse))
  check "should authenticate nothing when relays raise the sequence or change metadata"
    (decide (received.endpoints = [] ∧ received.records = []))
  check "should keep the key binding when relays change all claimed content"
    (binds primitives forged.keyHash 7)
  let trusted : State := { endpoints := [(record.keyHash, endpoint)], records := [record] }
  let after := run primitives trusted (rs.map Event.receipt)
  check "should preserve existing facts when relays advertise newer incompatible records"
    (decide (after.endpoints = trusted.endpoints ∧ after.records = trusted.records))
  let colliding := { primitives with hashKey := fun _ => hashKey 0 }
  check "should allow collisions when no hash security assumption is given"
    (binds colliding (hashKey 0) 7 && binds colliding (hashKey 0) 8)
  let collisionState := run colliding {} [Event.receipt { record with keyHash := hashKey 0 }]
  check "should grant no authority even when the key hash collides"
    (decide (collisionState.endpoints = [] ∧ collisionState.records = []))

def contactTests : IO Unit := do
  let proof := Evidence.contact 7 endpoint
  let success := step primitives {} (.contact record.keyHash 7 endpoint proof)
  check "should authenticate only the observed endpoint when direct evidence matches"
    (decide (success.endpoints = [(record.keyHash, endpoint)] ∧ success.records = []))
  let wrongKey := step primitives {} (.contact record.keyHash 8 endpoint (.contact 8 endpoint))
  check "should reject a different key even when its contact evidence is accepted"
    (decide (wrongKey = ({} : State)))
  let otherEndpoint := { endpoint with port := 30304 }
  let wrongEndpoint := step primitives {} (.contact record.keyHash 7 otherEndpoint proof)
  check "should reject contact evidence when the observed endpoint differs"
    (decide (wrongEndpoint = ({} : State)))
  let wrongEvidence := step primitives {} (.contact record.keyHash 7 endpoint
    (.confirmation 7 record))
  check "should not treat record confirmation as contact evidence"
    (decide (wrongEvidence = ({} : State)))

def confirmationTests : IO Unit := do
  let proof := Evidence.confirmation 7 record
  let success := step primitives {} (.confirmation record 7 proof)
  check "should authenticate only record contents when direct confirmation matches"
    (decide (success.records = [record] ∧ success.endpoints = []))
  let wrongKey := step primitives {} (.confirmation record 8 (.confirmation 8 record))
  check "should reject a different key even when its record evidence is accepted"
    (decide (wrongKey = ({} : State)))
  let newer := step primitives {} (.confirmation { record with seq := 2 } 7 proof)
  check "should reject record evidence when the sequence differs"
    (decide (newer = ({} : State)))
  let changed := step primitives {} (.confirmation { record with pairs := [] } 7 proof)
  check "should reject record evidence when the metadata differs"
    (decide (changed = ({} : State)))
  let contactOnly := step primitives {} (.confirmation record 7 (.contact 7 endpoint))
  check "should not treat endpoint contact as record confirmation"
    (decide (contactOnly = ({} : State)))
  let mixed := run primitives {} [.receipt record,
    .contact record.keyHash 7 endpoint (.contact 7 endpoint),
    .receipt { record with seq := 2, pairs := [] }, .confirmation record 7 proof]
  check "should require each source of evidence in a mixed observation history"
    (decide (mixed.endpoints = [(record.keyHash, endpoint)] ∧ mixed.records = [record]))

-- EIP-778 Test Vectors, by Felix Lange, under CC0, pinned with the normative ENR implementation:
-- https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-778.md#test-vectors
def v4Text : String :=
  "enr:-IS4QHCYrYZbAKWCBRlAy5zzaDZXJBGkcnh4MHcBFZntXNFrdvJjX04jRzjzCBOonrkTf" ++
  "j499SZuOh8R33Ls8RRcy5wBgmlkgnY0gmlwhH8AAAGJc2VjcDI1NmsxoQPKY0yuDUmstAHYpMa2" ++
  "_oxVtw0RW_QAdpzBQA8yWM0xOIN1ZHCCdl8"

def v4Tests : IO Unit := do
  let r ← match Enr.fromText v4Text with
    | .ok r => pure r
    | .error _ => throw (IO.userError "EIP-778 vector did not decode")
  check "should accept the normative v4 signed record" (Enr.verifyV4 r)
  check "should reject a changed v4 sequence without a new signature"
    (!Enr.verifyV4 { r with seq := 2 })
  check "should reject an unsigned record under v4"
    (!Enr.verifyV4 { r with signature := .empty })
  let unknown := { r with pairs := r.pairs.map fun (key, value) =>
    (key, if key = Enr.KEY_ID then .bytes "mlk7".toUTF8 else value) }
  check "should reject the draft scheme name under v4" (!Enr.verifyV4 unknown)
  let tooLarge := Enr.decode ⟨Array.replicate 301 0⟩
  check "should retain the normative ENR size limit"
    (match tooLarge with
    | .error (.tooLarge size) => size == 301
    | _ => false)

end TestUnsignedEnr

public def main : IO Unit := do
  TestUnsignedEnr.receiptTests
  TestUnsignedEnr.contactTests
  TestUnsignedEnr.confirmationTests
  TestUnsignedEnr.v4Tests
