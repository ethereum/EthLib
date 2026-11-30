module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.RouteStart

/-!
# What both routes need of a signer

Both routes start from the stopped prepared experiment, which needs a game of short queries.

Both routes answer the signer's honest reads from a prepared cache.

Each of those reads must be unparsed, and cached or a message digest.

The counted signer satisfies both laws: its queries are short, and it makes no honest read.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenReveal Short
open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize

/-- The laws of a signer that both routes need. -/
structure RouteSigner {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature)) :
    Prop where
  /-- The game makes only short queries. -/
  short : ∀ (adversary : Adversary) (q : ℕ) (parameter : PublicParameter) (data : PublicData),
    OnlyShort (erase (trace (richProgramWith sign (internalize adversary) q parameter data)))
  /-- From a prepared cache, each honest read is unparsed, and cached or a message digest. -/
  reads : ∀ (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
      (remaining : RemainingOutputs) (steps : Message → Randomness)
      (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec),
    prepared ∈ support (preparation parameterOutput fixed highs remaining) → ∀ message,
      HonestOkFrom ForsSigner.IsMsgInput prepared.2 (sampleModel parameterOutput highs)
        (sign (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps) message)

/-- The counted signer satisfies the laws that both routes share. -/
theorem routeSigner_signCostSource : RouteSigner signCostSource where
  short := onlyShort_richProgram
  reads _ _ _ _ _ _ _ _ := honestOkFrom_of_isEmpty _ _ _

end SphincsSecurity.Security.ForsPotential
