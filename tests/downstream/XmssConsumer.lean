module

import EthLib.Cryptography.Xmss
import Spec.Field
meta import Lean.Elab.Command

/-!
# A downstream consumer of leanXMSS

The precompiled client uses the executable verifier without importing the proofs.
-/

open EthLib.Base EthLib.Cryptography.Xmss

-- The executable hash uses EthLib's unrolled Keccak round.
example (input : HashSig.Bytes) :
    Internal.hash input =
      (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨input.toArray⟩).toList := rfl

example (aggregates : Array XMSSAggregateStatement → ByteArray → Bool)
    (key : XMSSPubkey) (message : Bytes40) (signature : XMSSSignature) :
    (XMSSChecks.leanVM aggregates).verify key message signature =
      verify key message signature := rfl

-- Load private imports too, so dependencies hidden by the pinned scheme are checked.
run_cmd do
  let env ← Lean.importModules #[{ module := `EthLib.Cryptography.Xmss }] {} (level := .private)
  for name in env.header.moduleNames do
    unless [`Init, `Std, `Lean, `EthLib, `Spec].contains name.getRoot do
      throwError "unexpected dependency of leanXMSS: {name}"
