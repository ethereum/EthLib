module

public import EthLib.Cryptography.Proofs.Xmss.Checks
public import EthLib.Cryptography.Proofs.Xmss.LeanVM

/-!
# Proofs: the leaf index in a leanXMSS signature

The [signature][signature] starts with the leaf index as a little-endian 32-bit word.

A verifier reads this index without knowing which leaf the signer requested.

[signature]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/doc/lean_xmss/main.tex#L172-L177
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- The assumption on a prover: leanVM reads the requested leaf from its signatures with one key.

It holds for every leaf of the key and every message. -/
def XMSSProver.EncodesLeafOn (prover : XMSSProver) (key : Bytes32) : Prop :=
  ∀ leaf message, leaf < XMSS_KEY_LEAVES →
    (prover.sign key leaf message).toLeanVM.fields.leafIndex.val = leaf.toNat

/-- For any key pair that passes the checks, a prover can pass them and ignore the leaf.

It asks the original prover to sign every message at leaf zero. -/
theorem XMSSChecks.KeyPairOn.exists_not_encodesLeafOn {checks : XMSSChecks} {prover : XMSSProver}
    {key : Bytes32} {pubkey : XMSSPubkey} (pair : checks.KeyPairOn prover key pubkey) :
    ∃ other, checks.KeyPairOn other key pubkey ∧ ¬other.EncodesLeafOn key := by
  refine ⟨{ prover with sign := fun sk _ message => prover.sign sk 0 message },
    fun _ message _ => pair 0 message (by decide), ?_⟩
  -- The same signature would have to carry both zero and one.
  intro encodes
  have same := (encodes 0 default (by decide)).symm.trans (encodes 1 default (by decide))
  exact (by decide : (0 : UInt64).toNat ≠ (1 : UInt64).toNat) same

/-- The assumption can hold: some prover writes the requested leaf for every key.

It also meets the key pair assumption, with the checks that accept every signature. -/
theorem XMSSProver.exists_encodesLeafOn : ∃ prover : XMSSProver,
    ∀ key pubkey, XMSSChecks.acceptAll.KeyPairOn prover key pubkey ∧ prover.EncodesLeafOn key := by
  -- Each leaf of the key has a signature whose fields carry it.
  have carried (leaf : UInt64) : ∃ signature : XMSSSignature,
      signature.toLeanVM.fields.leafIndex.val = leaf.toNat % 2 ^ 32 := by
    obtain ⟨signature, same⟩ := XMSSSignature.fields_toLeanVM_bijective.2
      { (default : XMSSSignature).toLeanVM.fields with
        leafIndex := ⟨leaf.toNat % 2 ^ 32, Nat.mod_lt _ (by decide)⟩ }
    exact ⟨signature, congrArg (fun fields => fields.leafIndex.val) same⟩
  refine ⟨{ XMSSProver.zero with sign := fun _ leaf _ => (carried leaf).choose },
    fun key pubkey => ⟨XMSSChecks.acceptAll_keyPairOn _ key pubkey, fun leaf _ inKey => ?_⟩⟩
  rw [(carried leaf).choose_spec]
  exact Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp inKey)

end EthLib.Cryptography.Xmss
