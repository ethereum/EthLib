module

import EthLib.Consensus.Proofs.Gossip.Libp2pTopic

/-!
# Compiled Electra attestation topic tests

`tests/consensus/libp2p_topic/README.md` records the byte layouts and the pinned inventory.
-/

open EthLib EthLib.Consensus EthLib.Networking.Gossip EthLib.Serialization.Ssz
open EthLib.Consensus.Proofs.Gossip.Libp2pTopic

namespace Libp2pTopicTests

def profile : Profile where
  preset := Preset.mainnet
  config := Config.mainnet
  digest := #v[0x12, 0x34, 0x56, 0x78]

def topic (name : String) : String := "/eth2/12345678/" ++ name ++ "/ssz_snappy"

def attestation : SingleAttestation where
  committeeIndex := 3
  attesterIndex := 5
  data := {
    slot := 0
    index := 0
    beaconBlockRoot := Vector.replicate 32 0
    source := { epoch := 0, root := Vector.replicate 32 0 }
    target := { epoch := 0, root := Vector.replicate 32 0 } }
  signature := Vector.replicate 96 0

-- Two little-endian uint64 fields, 128 bytes of attestation data and a 96-byte signature.
def bytes : ByteArray :=
  ⟨#[3] ++ Array.replicate 7 0 ++ #[5] ++ Array.replicate 231 0⟩

-- A length of 240, followed by one literal of length 240; no production encoder supplies it.
def wire : ByteArray := ⟨#[0xf0, 0x01, 0xf0, 0xef]⟩ ++ bytes

def check [DecidableEq ε] [DecidableEq α] [Repr ε] [Repr α] (label : String)
    (actual expected : Except ε α) : IO Unit := do
  let equal := match actual, expected with
    | .ok a, .ok b => decide (a = b)
    | .error a, .error b => decide (a = b)
    | _, _ => false
  unless equal do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

def selectionTests : IO Unit := do
  check "should preserve subnet 0" (select profile (topic "beacon_attestation_0")) (.ok 0)
  check "should preserve subnet 63" (select profile (topic "beacon_attestation_63")) (.ok 63)
  for name in ["unknown", "beacon_block", "beacon_attestation_", "beacon_attestation_-1",
      "beacon_attestation_00", "beacon_attestation_18446744073709551616"] do
    check s!"should reject unknown or noncanonical name {name}"
      (select profile (topic name)) (.error .unknownTopic)
  check "should reject an unavailable subnet" (select profile (topic "beacon_attestation_64"))
    (.error .unavailableTopic)
  check "should reject a mismatched digest"
    (select profile "/eth2/12345679/beacon_attestation_0/ssz_snappy") (.error .digest)
  check "should reject a different encoding"
    (select profile "/eth2/12345678/beacon_attestation_0/ssz") (.error (.topic .encoding))
  check "should reject the wrong prefix" (select profile "eth2/12345678/a/ssz_snappy")
    (.error (.topic .notEth2))
  check "should reject a slash in the topic name" (select profile (topic "a/b"))
    (.error (.topic (.name "a/b")))
  for digest in ["1234567", "123456789", "1234567A", "1234567g"] do
    match select profile ("/eth2/" ++ digest ++ "/beacon_attestation_0/ssz_snappy") with
    | .error (.topic (.forkDigest _)) => pure ()
    | result => throw (IO.userError s!"should reject malformed digest {digest}: {repr result}")

def decodingTests : IO Unit := do
  let correct := SszType.desc SingleAttestation
  let named := topic "beacon_attestation_0"
  check "should decode the independent SSZ fixture"
    (SszType.deserialize SingleAttestation bytes) (.ok attestation)
  check "should decode the independent Snappy fixture" (decode profile named correct wire)
    (.ok (0, attestation))
  check "should carry the selected subnet with the object"
    (decode profile (topic "beacon_attestation_63") correct wire) (.ok (63, attestation))
  for wrong in [SszType.desc (Attestation Preset.mainnet .dencun),
      SszType.desc SignedVoluntaryExit] do
    check "should reject a different object schema" (decode profile named wrong wire)
      (.error .schemaMismatch)
    check "should reject a schema mismatch before corrupt payload bytes"
      (decode profile named wrong ⟨#[0xf0]⟩) (.error .schemaMismatch)
  check "should reject an unknown topic before schema and payload checks"
    (decode profile (topic "unknown") (.uint 8) ⟨#[0xf0]⟩) (.error .unknownTopic)
  check "should reject another fork digest even with the same schema and payload"
    (decode profile "/eth2/12345679/beacon_attestation_0/ssz_snappy" correct wire) (.error .digest)
  -- A signed exit has 112 bytes; it must not be decoded as a single attestation.
  let exitWire : ByteArray := ⟨#[0x70, 0xf0, 0x6f] ++ Array.replicate 112 0⟩
  for malformed in [exitWire, ⟨#[0xef, 0x01, 0xf0, 0xee]⟩ ++ bytes.extract 0 239] do
    match decode profile named correct malformed with
    | .error (.ssz _) => pure ()
    | result => throw (IO.userError s!"should reject wrong SSZ shape: {repr result}")
  match decode profile named correct ⟨#[0xf0]⟩ with
  | .error (.payload (.snappy _)) => pure ()
  | result => throw (IO.userError s!"should reject truncated Snappy: {repr result}")
  check "should reject payload above the selected schema bound"
    (decode profile named correct ⟨#[0xf1, 0x01]⟩) (.error (.payload (.payloadTooLong 241 240)))

end Libp2pTopicTests

public def main : IO Unit := do
  Libp2pTopicTests.selectionTests
  Libp2pTopicTests.decodingTests
  IO.println "libp2p topic binding: all selection and decoding cases passed"
