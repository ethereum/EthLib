module

public import EthLib.Consensus.Containers.Preregistration
public import EthLib.Consensus.Proofs.Containers.Misc

/-!
# Proofs: the preregistration containers of PQ are lawful

Each container has distinct field names, and converts to and from the tuple of its fields.

So its bytes decode back to it.
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

instance : LawfulSszType ValidatorPreregistrationRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType ValidatorPreregistration :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderPreregistrationRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderPreregistration :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType VoluntaryExitRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

end EthLib.Consensus
