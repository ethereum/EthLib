module

import EthLib.Cryptography.Xmss
import Spec.Field
meta import Lean.Elab.Command

/-!
# A downstream consumer of leanXMSS

The specification alone gives a client leanVM's verifier on the same bytes.
-/

open EthLib.Base EthLib.Cryptography.Xmss

example (aggregates : Array XMSSAggregateStatement → ByteArray → Bool)
    (key : XMSSPubkey) (message : Bytes40) (signature : XMSSSignature) :
    (XMSSChecks.leanVM aggregates).verify key message signature =
      LeanXmss.verify ⟨key.bytes⟩ ⟨message⟩
        ⟨signature.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount⟩ := by
  simp only [XMSSChecks.leanVM, XMSSChecks.verify, verify, XMSSPubkey.toLeanVM, xmssMessageOf,
    XMSSSignature.toLeanVM]

-- Load private imports too, so dependencies hidden by the pinned scheme are checked.
run_cmd do
  let env ← Lean.importModules #[{ module := `EthLib.Cryptography.Xmss }] {} (level := .private)
  for name in env.header.moduleNames do
    unless [`Init, `Std, `Lean, `EthLib, `Spec].contains name.getRoot do
      throwError "unexpected dependency of leanXMSS: {name}"
