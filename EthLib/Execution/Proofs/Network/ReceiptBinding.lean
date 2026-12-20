module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Network.Receipts

/-!
# Proofs: completed eth receipts and block execution

A block that passes its transition gives receipts with wire forms that complete against its root.

A completed list has their bytes, and is those items, or names a collision.

From eth/70, parts that carry those wire forms complete them exactly when the last list held passes.

With parts before the last, it needs fewer receipts than gas limits and the EIP-7975 checks.

[EIP-7642][eth69], [EIP-8141][eip-8141] and [EIP-7975][eth70] give the wire forms and partial lists.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#networking
[eth69]: https://eips.ethereum.org/EIPS/eip-7642#receipts-message-changes
[eth70]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md#specification
-/

public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Execution.Blocks EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork}

/-- A block that passes its transition gives receipts that each have a wire form from eth/69.

Those wire forms, in order, read back as the receipts. -/
theorem mapM_toConsensus_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork}
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result) :
    (result.output.receipts.filterMap WireReceipt.ofConsensus).mapM WireReceipt.toConsensus =
      .ok result.output.receipts := by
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
  rw [List.mapM_map]
  have read :
      consensusOfItem version fork ∘ Codec.toItem = WireReceipt.toConsensus (fork := fork) :=
    funext (consensusOfItem_toItem versionOk)
  rw [read]
  exact mapM_toConsensus_of_stateTransitionWith checked

/-- From eth/69, the wire forms of the receipts of a block that passes its transition complete. -/
theorem receiveReceiptsPart_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version.
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/69 or later.
    (versionOk : version ≠ .eth68)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    -- Take the gas limits, the held receipts, the last part and its first index.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat}
    -- With the flag clear, the part continues the held receipts, and before eth/70 none are held.
    (continued : continuesHeld version held firstIndex false = true)
    -- The items of the held receipts and the part are the wire forms of the receipts, in order.
    (assembled : (held ++ part).map Prod.fst =
      (result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem) :
    -- The node reads the part with the flag clear, and the list completes with the wire forms.
    receiveReceiptsPart version fork block.header.receiptRoot gasLimits blockGasLimit held
      firstIndex part false =
        .complete ((result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem) :=
  receiveReceiptsPart_eq_complete_iff.mpr ⟨continued, rfl, assembled.symm,
    (receiptsMatch_eq_true_iff_of_mapM
      (mapM_consensusOfItem_of_stateTransitionWith versionOk checked)).mpr
      (receiptsRoot_of_runBody (stateTransitionWith_eq_ok.mp checked).2.2.1
        (stateTransitionWith_eq_ok.mp checked).2.2.2)⟩

-- Begin adapted material from using-system's Blueprints #711.
--
-- https://github.com/MuncleUscles/pq-evm-blueprints/pull/711
--
-- SPDX-SnippetBegin
--
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
--
-- EthLib uses the CC0-1.0 option for this passage.

/-- From eth/70, when a run of receipt parts completes for a block that passes its transition.

It completes with the wire forms exactly when the list held before the last part passes.

With no part before the last, that list passes unchecked.

Otherwise it needs fewer receipts than gas limits and the checks of EIP-7975. -/
theorem receiveHeldParts_receiveReceiptsPart_iff_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version.
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/70 or later.
    (hv : .eth70 ≤ version)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    -- The sizes and the gas limits are inputs, which the statement does not tie to the block.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held finalPart retained : List (Item × Nat)}
    {parts : List (List (Item × Nat))} {items : List Item}
    -- The items of the held receipts, the parts and the last part are the wire forms, in order.
    (assembled : ((held ++ parts.flatten) ++ finalPart).map Prod.fst =
      (result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem) :
    -- The node keeps each part cut short, each asked from the index after the held receipts.
    (receiveHeldParts version fork block.header.receiptRoot gasLimits blockGasLimit held parts =
        some retained ∧
      -- It then reads the last part with the flag clear, and the list completes with `items`.
      receiveReceiptsPart version fork block.header.receiptRoot gasLimits blockGasLimit retained
        retained.length finalPart false = .complete items) ↔
      -- The list held before the last part is the held receipts followed by every part.
      retained = held ++ parts.flatten ∧
        -- The completed list is the wire forms of the receipts.
        items = (result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem ∧
        -- With no part before the last, the held receipts are not checked.
        (parts = [] ∨ retained.length < gasLimits.length ∧
          -- And it passes the checks of EIP-7975.
          checkPartialReceipts gasLimits blockGasLimit (retained.map Prod.snd) = .ok ()) := by
  have versionOk : version ≠ .eth68 := by
    rintro rfl
    exact absurd hv (by decide)
  have continued : continuesHeld version (held ++ parts.flatten)
      (held ++ parts.flatten).length false = true := by
    simp [continuesHeld, hv]
  -- The last part completes the wire forms whatever the parts before it.
  have complete := receiveReceiptsPart_of_stateTransitionWith
    (gasLimits := gasLimits) (blockGasLimit := blockGasLimit) versionOk checked continued assembled
  rw [receiveHeldParts_eq_some_iff hv]
  constructor
  · rintro ⟨⟨rfl, last⟩, completed⟩
    exact ⟨rfl, ReceiptsProgress.complete.inj (completed.symm.trans complete), last⟩
  · rintro ⟨rfl, rfl, last⟩
    exact ⟨⟨rfl, last⟩, complete⟩

-- SPDX-SnippetEnd
--
-- End adapted material from Blueprints #711.

/-- A list that completes against a block that passes its transition is bound to its bytes. -/
theorem receiveReceiptsPart_bytes_of_stateTransitionWith {chain : BlockChain}
    -- Take the block, its result and the version, which may be any version.
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion}
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    -- Take the gas limits, the held receipts, the last part, the list and the receipts it reads as.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {items : List Item} {decoded : List (TxType × Receipt fork)}
    -- The node reads the last part with the flag clear, and the list completes with `items`.
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    -- The list reads as the receipts `decoded`, of any types.
    (read : items.mapM (consensusOfItem version fork) = .ok decoded) :
    -- The read receipts encode to `peerBytes`.
    ∃ peerBytes blockBytes,
      decoded.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok peerBytes ∧
      -- The receipts of the block encode to `blockBytes`.
      result.output.receipts.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) =
        .ok blockBytes ∧
      -- The two lists of bytes are equal.
      (peerBytes = blockBytes ∨ ∃ pair,
        -- Or the search over them finds a Keccak-256 collision in the proofs of one index.
        findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
          -- The two nodes of the pair differ and have the same hash.
          IsCollision keccak256 pair) := by
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  obtain ⟨peerBytes, peerEncoded, peerIndexed⟩ := receiptsRoot_eq_ok_iff.mp peerRoot
  obtain ⟨blockBytes, blockEncoded, blockIndexed⟩ :=
    receiptsRoot_eq_ok_iff.mp (receiptsRoot_of_runBody bodyOk checksOk)
  exact ⟨peerBytes, blockBytes, peerEncoded, blockEncoded,
    indexedRoot_binding peerIndexed blockIndexed⟩

/-- From eth/69, a list that completes against a block passing its transition is bound to it. -/
theorem receiveReceiptsPart_binding_of_stateTransitionWith {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion}
    -- The version is eth/69 or later.
    (versionOk : version ≠ .eth68)
    -- The block passes its transition on the chain, with the result `result`.
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result)
    -- Take the gas limits, the held receipts, the last part, the list and the receipts it reads as.
    {gasLimits : List Nat} {blockGasLimit : Nat} {held part : List (Item × Nat)}
    {firstIndex : Nat} {items : List Item} {decoded : List (TxType × Receipt fork)}
    -- The node reads the last part with the flag clear, and the list completes with `items`.
    (completed : receiveReceiptsPart version fork block.header.receiptRoot gasLimits
      blockGasLimit held firstIndex part false = .complete items)
    -- The list reads as the receipts `decoded`.
    (read : items.mapM (consensusOfItem version fork) = .ok decoded) :
    -- The list is the wire forms of the receipts of the block.
    (items = (result.output.receipts.filterMap WireReceipt.ofConsensus).map Codec.toItem ∧
        -- And it reads as those receipts.
        decoded = result.output.receipts) ∨
      -- Or the read receipts encode to `peerBytes`.
      ∃ peerBytes blockBytes pair,
        decoded.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok peerBytes ∧
        -- The receipts of the block encode to `blockBytes`.
        result.output.receipts.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) =
          .ok blockBytes ∧
        -- The search over those bytes finds a Keccak-256 collision in the proofs of one index.
        findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
          -- The two nodes of the pair differ and have the same hash.
          IsCollision keccak256 pair := by
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  have wireRead := mapM_consensusOfItem_of_stateTransitionWith versionOk checked
  have peerRoot := (receiptsMatch_eq_true_iff_of_mapM read).mp
    (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
  rcases receiptsRoot_binding peerRoot (receiptsRoot_of_runBody bodyOk checksOk)
    with rfl | collision
  -- Two lists of items that read as the same receipts are the same list.
  · exact .inl ⟨mapM_ok_injective
      (fun _ _ _ _ _ ha hb => eq_of_consensusOfItem_eq_ok versionOk ha hb) read wireRead, rfl⟩
  · exact .inr collision

end EthLib.Execution.Network
