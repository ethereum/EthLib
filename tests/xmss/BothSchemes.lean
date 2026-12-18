module

import Scheme.Spec
import Spec.Schemes.LeanXmss
meta import Lean.Elab.Command

/-!
# Import the 160-bit leanXMSS and leanSPHINCS verifiers together

The leanXMSS verifier alone must also load without Mathlib or VCVio.
-/

run_cmd do
  -- Both verifiers must resolve in the same environment.
  for name in [``LeanXmss.verify, ``leanSphincs.Spec.verify] do
    unless (← Lean.getEnv).contains name do
      throwError "missing verifier: {name}"
  -- Count private and transitive imports of leanXMSS too.
  let env ← Lean.importModules #[{ module := `Spec.Schemes.LeanXmss }] {} (level := .private)
  for name in env.header.moduleNames do
    unless [`Init, `Std, `Lean, `Spec].contains name.getRoot do
      throwError "unexpected dependency of leanXMSS: {name}"
