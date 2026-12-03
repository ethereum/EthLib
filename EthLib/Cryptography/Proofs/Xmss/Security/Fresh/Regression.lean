module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Main
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.HashInputLemmas

/-!
# Fresh leanXMSS proof: regression for the hidden-read leak

A chain-slot input with a malformed one-byte payload is not a probe.

Deciding `KI` on it reads no hidden value.
-/

@[expose] public section

open OracleComp OracleSpec

namespace XmssSecurity.Fresh.Regression

/-- A chain-slot input whose payload is a single byte. -/
def oddInput (P : PublicParameter) (e : LeafIndex) (i : ChainIndex) (step : ChainStep) :
    HashInput :=
  tweakableHashInput P (.chain e i step) [0]

/-- The one-byte input lies in no chain slot. -/
theorem chainSlot_oddInput (P : PublicParameter) (e : LeafIndex) (i : ChainIndex)
    (step : ChainStep) : chainSlot P (oddInput P e i step) = none := by
  unfold chainSlot
  split
  · next hh =>
    exfalso
    obtain ⟨c, st, v, h⟩ := hh
    have := congrArg List.length h
    rcases c with ⟨e', i'⟩ | ⟨b, i'⟩ <;>
      simp [oddInput, tweakableHashInput, ChainId.domain, tweakBytes, length_fieldBytes,
        domainSuffix, length_bytesLE, Concrete.digestBytes] at this
  · rfl

/-- The one-byte input parses as its chain domain with the payload `[0]`. -/
theorem parse_oddInput (P : PublicParameter) (e : LeafIndex) (i : ChainIndex)
    (step : ChainStep) : parse P (oddInput P e i step) = some (.chain e i step, [0]) := by
  classical
  have hex : ∃ y : HashDomain × HashInput, tweakableHashInput P y.1 y.2 = oddInput P e i step :=
    ⟨(.chain e i step, [0]), rfl⟩
  have hspec := hex.choose_spec
  have hd := domain_eq_of_tweakableHashInput_eq P hspec
  have hpl : hex.choose.2 = [0] := by
    have h2 := hspec
    rw [hd] at h2
    exact payload_eq_of_tweakableHashInput_eq P _ h2
  unfold parse
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (Prod.ext hd hpl)

/-- A reader that fails on every hidden cell and answers every other cell from `g`. -/
def blockReader (g : Table) : (d : TabDom) → Option (TabRange d)
  | .inl _ => none
  | .inr r => some (g (.inr r))

/-- With a reader that fails on hidden cells, `keygenAnswer` on the one-byte input succeeds.

It returns `none`, so it reads no hidden cell. -/
theorem keygenAnswer_oddInput_reads_no_hidden (g : Table) (e : LeafIndex) (i : ChainIndex)
    (step : ChainStep) :
    keygenAnswer (blockReader g) (oddInput (readParameter (M := Id) g) e i step) = some none := by
  classical
  have hp := parse_oddInput (readParameter (M := Id) g) e i step
  have hc := chainSlot_oddInput (readParameter (M := Id) g) e i step
  simp only [readParameter] at hp hc
  simp only [keygenAnswer, candidate, readParameter, blockReader]
  simp [Option.bind, hp, hc]

end XmssSecurity.Fresh.Regression
