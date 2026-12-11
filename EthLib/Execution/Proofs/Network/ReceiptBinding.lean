module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Network.Receipts

/-!
# Proofs: completed eth receipts and block execution

A block that passes its transition gives receipts that each have a form on the wire from eth/69.

Those items, sent in parts that continue what a node holds, complete against the receipts root.

A completed list has the bytes of the receipts of the block, or names a Keccak-256 collision.

When its types are below `0xc0`, it is those items.

[EIP-7642][eth69] gives the eth/69 form, and [EIP-8141][eip-8141] that of a frame receipt.

[EIP-7975][eth70] gives the partial lists of eth/70.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#networking
[eth69]: https://eips.ethereum.org/EIPS/eip-7642#receipts-message-changes
[eth70]: https://eips.ethereum.org/EIPS/eip-7975#specification
-/

public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.Blocks EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork}

/-- A block that passes its transition gives receipts that each have a wire form from eth/69.

Those wire forms, in order, read back as the receipts. -/
theorem map_toConsensus_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork}
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result) :
    (result.output.receipts.filterMap WireReceipt.ofConsensus).map WireReceipt.toConsensus =
      result.output.receipts := by
  obtain ⟨-, -, bodyOk, -⟩ := stateTransitionWith_eq_ok.mp checked
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, _, _, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
  rw [receiptsEq]
  exact WireReceipt.map_toConsensus_filterMap_ofConsensus fun entry member =>
    ⟨(applyTransactions_receipts executed).1 entry member,
      fun _ => applyTransactions_receipts_isFrame executed entry member⟩

/-- From eth/69, the wire forms of the receipts of a checked block read back as those receipts. -/
private theorem mapM_consensusOfItem_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion} (versionOk : version ≠ .eth68)
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result) :
    ((result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem).mapM
      (consensusOfItem version fork) = .ok result.output.receipts := by
  conv => rhs; rw [← map_toConsensus_of_stateTransitionWith checked]
  rw [List.mapM_map]
  exact mapM_eq_ok_map fun r _ => consensusOfItem_toItem versionOk r

/-- From eth/69, the wire forms of the receipts of a block that passes its transition complete.

They must arrive as parts that continue what the node holds, with the flag of the last clear. -/
theorem receiveReceiptsPart_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion} (versionOk : version ≠ .eth68)
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} (continued : continuesHeld version held firstIndex false = true)
    (assembled : (held ++ part).map Prod.fst =
      (result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem) :
    receiveReceiptsPart version fork block.header.receiptRoot gasLimits blockGasLimit held
      firstIndex part false =
        .complete ((result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem) :=
  receiveReceiptsPart_eq_complete_iff.mpr ⟨continued, rfl, assembled.symm,
    (receiptsMatch_eq_true_iff_of_mapM
      (mapM_consensusOfItem_of_stateTransitionWith versionOk checked)).mpr
      (receiptsRoot_of_runBody (stateTransitionWith_eq_ok.mp checked).2.2.1
        (stateTransitionWith_eq_ok.mp checked).2.2.2)⟩

/-- A list that completes against a block that passes its transition is bound to its bytes.

The list reads as receipts whose bytes are those of the receipts of the block.

Otherwise the search over those bytes finds a Keccak-256 collision in the proofs of one index.

It holds at every version and for every type that the list reads. -/
theorem receiveReceiptsPart_bytes_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion}
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {items : List Item} {decoded : List (UInt8 × Receipt fork)}
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    (read : items.mapM (consensusOfItem version fork) = .ok decoded) :
    ∃ peerBytes blockBytes,
      decoded.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok peerBytes ∧
      result.output.receipts.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) =
        .ok blockBytes ∧
      (peerBytes = blockBytes ∨ ∃ pair,
        findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
          IsCollision keccak256 pair) := by
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  obtain ⟨peerBytes, peerEncoded, peerIndexed⟩ := receiptsRoot_eq_ok_iff.mp peerRoot
  obtain ⟨blockBytes, blockEncoded, blockIndexed⟩ :=
    receiptsRoot_eq_ok_iff.mp (receiptsRoot_of_runBody bodyOk checksOk)
  exact ⟨peerBytes, blockBytes, peerEncoded, blockEncoded,
    indexedRoot_binding peerIndexed blockIndexed⟩

/-- From eth/69, a list that completes against a block that passes its transition is bound to it.

The list is the wire forms of the receipts of the block, and it reads as those receipts.

Otherwise the search over their bytes finds a Keccak-256 collision in the proofs of one index.

Each type that the list reads must be below `0xc0`, as the binding of the receipts root asks. -/
theorem receiveReceiptsPart_binding_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion} (versionOk : version ≠ .eth68)
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {items : List Item} {decoded : List (UInt8 × Receipt fork)}
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    (read : items.mapM (consensusOfItem version fork) = .ok decoded)
    (types : ∀ entry ∈ decoded, entry.1 < 0xc0) :
    (items = (result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem ∧
        decoded = result.output.receipts) ∨
      ∃ peerBytes blockBytes pair,
        decoded.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok peerBytes ∧
        result.output.receipts.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) =
          .ok blockBytes ∧
        findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
          IsCollision keccak256 pair := by
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have wireRead := mapM_consensusOfItem_of_stateTransitionWith versionOk checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  -- The receipts of the block have types below `0xc0`, as those of the list must.
  have blockTypes : ∀ entry ∈ result.output.receipts, entry.1 < 0xc0 := by
    obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp bodyOk
    obtain ⟨_, _, _, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
    rw [receiptsEq]
    exact applyTransactions_receipts_type_lt executed
  rcases receiptsRoot_binding types blockTypes peerRoot (receiptsRoot_of_runBody bodyOk checksOk)
    with rfl | collision
  -- Two lists of items that read as the same receipts are the same list.
  · exact .inl ⟨mapM_ok_injective
      (fun _ _ _ _ _ ha hb => eq_of_consensusOfItem_eq_ok versionOk ha hb) read wireRead, rfl⟩
  · exact .inr collision

end EthLib.Execution.Network
