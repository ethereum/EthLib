module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Network.Receipts

/-!
# Proofs: completed eth receipts and block execution

The [Networking section of EIP-8141][eip-8141] gives the wire form of a frame transaction receipt.

[EIP-7642][eth69] gives the eth/69 form and [EIP-7975][eth70] gives partial lists from eth/70.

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

private theorem applyTransactions_receipt_types {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (executed : applyTransactions env body transactions = .ok output) :
    ∀ entry ∈ output.receipts,
      entry.1 < 0xc0 ∧ entry.2.isFrame = (entry.1 == FrameTransactions.FRAME_TX_TYPE) := by
  refine applyTransactions_invariant (fun out => ∀ entry ∈ out.receipts,
    entry.1 < 0xc0 ∧ entry.2.isFrame = (entry.1 == FrameTransactions.FRAME_TX_TYPE))
    ?_ (by simp) executed
  intro index before after tx _ previous step
  have typeBound : tx.type < (0xc0 : UInt8) := by
    cases tx <;> simp only [Transaction.type] <;> decide
  obtain ⟨receipt, appended, form⟩ : ∃ receipt : Receipt fork,
      after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
        receipt.isFrame = (tx.type == FrameTransactions.FRAME_TX_TYPE) := by
    rcases applyBodyTransaction_cases step with ⟨notFrame, regular⟩ | ⟨_, rfl, _, framed⟩
    · obtain ⟨_, _, receipts⟩ := applyTransaction_receipts regular
      refine ⟨_, receipts, ?_⟩
      cases tx <;> first | rfl | cases notFrame
    · obtain ⟨_, _, _, _, _, _, _, receipts, _, _⟩ := applyFrameTransaction_eq_ok framed
      exact ⟨_, receipts, rfl⟩
  intro entry member
  rw [appended, List.mem_append] at member
  rcases member with retained | added
  · exact previous entry retained
  · obtain rfl := List.mem_singleton.mp added
    exact ⟨typeBound, form⟩

private theorem exists_wireReceipts {receipts : List (UInt8 × Receipt fork)}
    (valid : ∀ entry ∈ receipts, entry.2.bloom = logsBloom entry.2.logs ∧
      (Fork.hegota ≤ fork → entry.2.isFrame = (entry.1 == FrameTransactions.FRAME_TX_TYPE))) :
    ∃ wire : List (WireReceipt fork), wire.map WireReceipt.toConsensus = receipts := by
  induction receipts with
  | nil => exact ⟨[], rfl⟩
  | cons entry rest ih =>
    have roundTrip := (WireReceipt.toConsensus_ofConsensus entry.1 entry.2).mpr
      (valid entry List.mem_cons_self)
    cases found : WireReceipt.ofConsensus entry with
    | none => simp [found] at roundTrip
    | some head =>
      have headEq : head.toConsensus = entry := by simpa [found] using roundTrip
      obtain ⟨tail, tailEq⟩ := ih fun item member =>
        valid item (List.mem_cons_of_mem entry member)
      exact ⟨head :: tail, by rw [List.map_cons, headEq, tailEq]⟩

private theorem receiptsMatch_iff_of_decoded {version : EthVersion} {root : Hash32}
    {items : List Item} {decoded : List (UInt8 × Receipt fork)}
    (h : items.mapM (consensusOfItem version fork) = .ok decoded) :
    receiptsMatch version fork root items = true ↔ receiptsRoot decoded = .ok root := by
  rw [receiptsMatch_eq_true_iff]
  constructor
  · rintro ⟨receipts, len, decodedAt, rootOk⟩
    have mapped : items.mapM (consensusOfItem version fork) = .ok receipts :=
      mapM_eq_ok_iff.mpr ⟨len, fun i hi => decodedAt i (by rwa [len]) hi⟩
    rwa [Except.ok.inj (mapped.symm.trans h)] at rootOk
  · intro rootOk
    obtain ⟨len, decodedAt⟩ := mapM_eq_ok_iff.mp h
    exact ⟨decoded, len, fun i _ hi => decodedAt i hi, rootOk⟩

private theorem item_eq_of_consensusOfItem_eq_ok {version : EthVersion} {a b : Item}
    {entry : UInt8 × Receipt fork} (versionOk : version ≠ .eth68)
    (decodedA : consensusOfItem version fork a = .ok entry)
    (decodedB : consensusOfItem version fork b = .ok entry) : a = b := by
  obtain ⟨wireA, itemA, eqA⟩ := (consensusOfItem_eq_ok_iff versionOk).mp decodedA
  obtain ⟨wireB, itemB, eqB⟩ := (consensusOfItem_eq_ok_iff versionOk).mp decodedB
  have same := congrArg WireReceipt.ofConsensus (eqA.symm.trans eqB)
  have wireEq : wireA = wireB := by
    simpa only [WireReceipt.ofConsensus_toConsensus, Option.some.injEq] using same
  rw [← LawfulCodec.toItem_of_ofItem itemA, ← LawfulCodec.toItem_of_ofItem itemB, wireEq]

/-- A block that passes its transition gives a wire receipt list from eth/69.

A final continuation that assembles those items completes against the checked receipts root.

A completed list with decoded types below `0xc0` agrees in both forms or gives a trie collision. -/
theorem receiveReceiptsPart_binding_of_stateTransitionWith_eq_ok {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {verifiers : ProofVerifiers}
    {result : BodyResult fork} {version : EthVersion} (versionOk : version ≠ .eth68)
    (checked : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) =
      .ok result) :
    ∃ wire : List (WireReceipt fork),
      wire.map WireReceipt.toConsensus = result.output.receipts ∧
      ∀ (gasLimits : List Nat) (blockGasLimit : Nat) (held part : List (Item × Nat))
        (firstIndex : Nat),
        (continuesHeld version held firstIndex false = true →
          (held ++ part).map Prod.fst = wire.map Codec.toItem →
          receiveReceiptsPart version fork block.header.receiptRoot
            gasLimits blockGasLimit held firstIndex part false =
              .complete (wire.map Codec.toItem)) ∧
        (∀ (items : List Item) (decoded : List (UInt8 × Receipt fork)),
          receiveReceiptsPart version fork block.header.receiptRoot
            gasLimits blockGasLimit held firstIndex part false = .complete items →
          items.mapM (consensusOfItem version fork) = .ok decoded →
          (∀ entry ∈ decoded, entry.1 < 0xc0) →
          (items = wire.map Codec.toItem ∧ decoded = result.output.receipts) ∨
            ∃ peerBytes blockBytes pair,
              decoded.mapM (fun entry => encodeReceipt entry.1 entry.2) = .ok peerBytes ∧
              result.output.receipts.mapM (fun entry => encodeReceipt entry.1 entry.2) =
                .ok blockBytes ∧
              findIndexedCollision keccak256 peerBytes blockBytes = some pair ∧
              IsCollision keccak256 pair) := by
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp checked
  -- The body with no observer uses the supplied verifiers as the chain's verifiers.
  have bodyRan : runBody { chain with verifiers := verifiers } block = .ok result := bodyOk
  obtain ⟨_, -, applied, rootsOk⟩ := runBody_eq_ok.mp bodyRan
  have root := (outputRoots_receipts rootsOk).trans
    (congrArg Except.ok (outputChecks_receipts checksOk))
  obtain ⟨_, _, txs, _, _, executed, receiptsEq⟩ := applyBody_receipts applied
  have types := applyTransactions_receipt_types executed
  have blooms := (applyTransactions_receipts executed).1
  obtain ⟨wire, wireConsensus⟩ := exists_wireReceipts fun entry member =>
    ⟨blooms entry member, fun _ => (types entry member).2⟩
  have wireEq := wireConsensus.trans receiptsEq.symm
  have decodedWire :
      (wire.map Codec.toItem).mapM (consensusOfItem version fork) = .ok result.output.receipts := by
    rw [← wireEq, List.mapM_map]
    exact mapM_eq_ok_map fun r _ => consensusOfItem_toItem versionOk r
  have blockTypes : ∀ entry ∈ result.output.receipts, entry.1 < 0xc0 := by
    rw [receiptsEq]
    exact fun entry member => (types entry member).1
  refine ⟨wire, wireEq, fun gasLimits blockGasLimit held part firstIndex => ⟨?_, ?_⟩⟩
  · intro continued assembled
    exact receiveReceiptsPart_eq_complete_iff.mpr
      ⟨continued, rfl, assembled.symm, (receiptsMatch_iff_of_decoded decodedWire).mpr root⟩
  · intro items decoded completed decodedPeer peerTypes
    have matched := (receiveReceiptsPart_eq_complete_iff.mp completed).2.2.2
    have peerRoot := (receiptsMatch_iff_of_decoded decodedPeer).mp matched
    rcases receiptsRoot_binding peerTypes blockTypes peerRoot root with equal | collision
    · subst decoded
      exact .inl ⟨mapM_ok_injective (fun a _ b _ _ ha hb =>
        item_eq_of_consensusOfItem_eq_ok versionOk ha hb) decodedPeer decodedWire, rfl⟩
    · have encode_eq :
          (fun entry : UInt8 × Receipt fork => encodeReceipt entry.1 entry.2) =
            (fun (t, r) => encodeReceipt t r) := by
        funext entry
        cases entry
        rfl
      rw [encode_eq]
      exact .inr collision

end EthLib.Execution.Network
