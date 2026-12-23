module

public import EthLib.Cryptography.Proofs.Xmss.Checks
public import EthLib.Cryptography.Proofs.Xmss.LeanVM
public import EthLib.Cryptography.Proofs.Xmss.Leaves

/-!
# Proofs: the leaf index in a leanXMSS signature

The [signature][signature] starts with the leaf index as a big-endian 32-bit word.

A verifier reads this index without knowing which leaf the signer requested.

[signature]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean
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

/-- Signatures made at draws of one signer run carry distinct leaf indices, and no earlier leaf.

They may serve any purpose, such as a proof of possession, a duty, a bid or an envelope.

The run may crash and restart, and it may draw leaves whose signatures it never publishes.

The earlier leaves must be distinct and below the signer, and the prover must encode the leaf. -/
theorem XmssSignerRun.nodup_append_leafIndex {signer last : XmssSigner}
    {draws used signed : List UInt64}
    -- One run of the signer draws these leaves, in order.
    (run : XmssSignerRun signer draws last)
    -- The signatures sign at some of the draws, in the order of the run.
    (spent : signed.Sublist draws)
    -- The earlier leaves of the key are distinct and below the signer.
    (distinct : used.Nodup) (below : ∀ leaf ∈ used, signer.Below leaf)
    -- The prover writes the requested leaf into each signature with this key.
    {prover : XMSSProver} {key : Bytes32} (encodes : prover.EncodesLeafOn key)
    {signatures : List XMSSSignature}
    -- Each signature signs some message with the key at its draw.
    (made : List.Forall₂ (fun leaf signature => ∃ message, signature = prover.sign key leaf message)
      signed signatures) :
    -- The earlier leaves and the indices that leanVM reads from the signatures are distinct.
    (used.map UInt64.toNat ++
      signatures.map fun signature => signature.toLeanVM.fields.leafIndex.val).Nodup := by
  have inKey : ∀ leaf ∈ signed, leaf < XMSS_KEY_LEAVES := fun leaf drawn =>
    run.lt_keyLeaves leaf (spent.subset drawn)
  -- Each signature carries the leaf of its draw.
  have leaves : (signatures.map fun signature => signature.toLeanVM.fields.leafIndex.val) =
      signed.map UInt64.toNat := by
    clear spent
    induction made with
    | nil => rfl
    | @cons leaf signature _ _ head _ ih =>
      obtain ⟨message, rfl⟩ := head
      rw [List.map_cons, List.map_cons, encodes leaf message (inKey leaf List.mem_cons_self),
        ih fun other drawn => inKey other (List.mem_cons_of_mem _ drawn)]
  -- Read the leaves of the run as natural numbers, as leanVM does.
  have fresh := (run.nodup_append distinct below).1.map
    (f := UInt64.toNat) (fun _ _ => UInt64.toNat_inj.mp)
  rw [List.map_append] at fresh
  rw [leaves]
  exact fresh.sublist ((spent.map _).append_left _)

end EthLib.Cryptography.Xmss
