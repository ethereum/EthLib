module

public import EthLib.Consensus.Gossip.Message
public import EthLib.Consensus.SlashingPause

/-!
# Gossip during the pause on attester slashings

[EIP-8560][eip], Blocks, Attester Slashings Outside Blocks and Other Operations.

[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8560.md#specification
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base Networking.Gossip Cryptography.Kzg

/-- Apply the pause before the topic checks of a decoded message and any update of seen keys. -/
def validateGossipMessage {preset : Preset} {fork : Fork} (policy : SlashingPause) (config : Config)
    (checks : SignatureChecks) (setup : TrustedSetup) (blockHashOf : BlockHashOf preset fork)
    (seen : Seen) (store : Store preset) (statuses : PayloadStatuses) (currentTimeMs : UInt64)
    (message : GossipMessage preset fork) :
    Except ForkChoiceError (ValidationResult × Seen) :=
  let validate := Consensus.validateGossipMessage config checks setup blockHashOf seen store
    statuses currentTimeMs
  match message with
  | .beaconBlock signed =>
    -- EIP-8560 requires REJECT even if the proposer and slot would cause an IGNORE.
    if policy.allowsBlock config signed.message then validate message
    else .ok (.reject "block contains attester slashings", seen)
  | .attesterSlashing _ => do
    -- Only the store clock determines whether to ignore the slashing before all topic checks.
    if ← policy.allowsStandalone config store then validate message
    else return (.ignore "attester slashings are disabled", seen)
  | _ => validate message

end EthLib.Consensus.SlashingPause
