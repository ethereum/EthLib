module

public import EthLib.Execution.Proofs.Blocks.EoaEtherProvenance
public import EthLib.Execution.Proofs.Network.Pool
import EthLib.Execution.Proofs.Evm.Call.Rebuild

/-!
# Proofs: a pooled transaction of an account that no block lets sign or pay stays pooled

From Cancun on, take an account with no code and a nonzero nonce.

Suppose no transaction or EIP-7702 authorization in a block recovers to it.

Suppose no frame transaction sends from it or lets it pay, and it is not the EIP-8141 entry point.

A transaction that the pool admits for it at the start of the run is still admitted at the end.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base (Address Fork)
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Execution.Transactions

/-- A pooled transaction of an account that no block from Cancun on lets sign or pay stays pooled.

The account has no code and a nonzero nonce, and it is not the EIP-8141 entry point.

No block lets it sign or pay.

The pool checks the transaction under the same fork and chain ID at both ends of the run. -/
theorem eoa_admitToPool_kept_of_reaches {address : Address}
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    -- Every admitted block runs at Cancun or later.
    --
    -- The proof needs the EIP-6780 deletion rule of Cancun; earlier forks are not covered.
    (forks : ∀ chain fork block, allowed chain fork block → .dencun ≤ fork)
    -- No admitted frame transaction has `address` as its sender or as a payer of a frame.
    --
    -- A frame transaction has no outer signature to recover, so its sender is excluded here.
    (notInFrames : ∀ chain fork block, allowed chain fork block → ∀ tx ∈ block.transactions,
      ∀ frameTx, tx = .frame frameTx → frameTx.sender ≠ address ∧
        ∀ fr ∈ frameTx.frames, fr.flags.approvePayment = true →
          frameTx.resolveTarget fr ≠ address)
    -- No admitted transaction or EIP-7702 authorization recovers to `address`.
    (notSigner : ∀ chain fork block, allowed chain fork block → ∀ tx ∈ block.transactions,
      recoverSender fork tx ≠ .ok address ∧
        address ∉ tx.authorizations.filterMap recoverAuthority)
    -- The chain reaches `chain'` through admitted blocks.
    {chain chain' : BlockChain} (run : chain.Reaches allowed chain')
    -- The account is not the EIP-8141 entry point, whose key nobody holds.
    (notEntry : ENTRY_POINT ≠ address)
    -- The account starts with empty code.
    (codeless : (chain.account address).codeHash = EMPTY_CODE_HASH)
    -- The account starts with a nonzero nonce, so no creation can deploy code there.
    (nonceNonzero : (chain.account address).nonce ≠ 0)
    -- The fork, chain ID, and transaction under consideration.
    (fork : Fork) (chainId : UInt64) (tx : Transaction)
    -- The transaction is admitted to the pool for `address` at `chain`.
    (admitted : admitToPool fork chainId (TransactionState.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }) tx = .ok address) :
    -- The transaction remains admitted to the pool at `chain'`.
    admitToPool fork chainId (TransactionState.ofBlock
      { preState := chain'.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }) tx = .ok address := by
  have kept := eoa_account_kept_of_reaches forks notInFrames notSigner run notEntry codeless
    nonceNonzero
  obtain ⟨gas, hc, hn, hb, hcode⟩ := admitToPool_eq_ok_iff.mp admitted
  refine admitToPool_eq_ok_iff.mpr ⟨gas, hc, ?_, ?_, fun hh => ?_⟩
  · have e := kept.2.1
    unfold BlockChain.account at e
    rw [e]; exact hn
  · have e := kept.1
    unfold BlockChain.account at e
    omega
  · obtain ⟨code, hcd, hd⟩ := hcode hh
    have e0 := codeless
    have e1 := kept.2.2
    unfold BlockChain.account at e0 e1
    rw [e0, getCode_empty_hash] at hcd
    cases hcd
    exact ⟨_, by rw [e1, getCode_empty_hash], hd⟩

end EthLib.Execution.Network
