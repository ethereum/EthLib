module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Network.Blocks

/-!
# Proofs: validated chain headers pass the eth protocol check

The encoded headers of a validated chain segment answer a rising request that skips no block.

The check is that of [GetBlockHeaders (0x03)][eth] in the eth protocol.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getblockheaders-0x03
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Serialization.Rlp

/-- The eth wire form of the header of a block: its RLP item and the bytes that encode it.

It fails when the header does not encode. -/
def encodedBlockHeader (entry : (fork : Fork) × Block fork Transaction) :
    Except RlpError Encoded :=
  (Codec.encode entry.2.header).map fun bytes =>
    { item := Codec.toItem entry.2.header, bytes := bytes }

/-- The wire form of a header reads back its number and parent hash, and hashes to its hash. -/
private theorem encodedBlockHeader_fields {entry : (fork : Fork) × Block fork Transaction}
    {wire : Encoded} (encoded : encodedBlockHeader entry = .ok wire) :
    headerNumber wire.item = .ok entry.2.header.number ∧
      headerParent wire.item = .ok entry.2.header.parentHash ∧
      entry.2.header.hash = .ok (headerHash wire) := by
  rcases computation : Codec.encode entry.2.header with error | bytes
  · simp [encodedBlockHeader, computation, Except.map] at encoded
  · have same : ({ item := Codec.toItem entry.2.header, bytes := bytes } : Encoded) = wire :=
      Except.ok.inj (by simpa only [encodedBlockHeader, computation, Except.map] using encoded)
    subst wire
    refine ⟨headerNumber_toItem _, headerParent_toItem _, ?_⟩
    simp only [Header.hash, computation, ok_bind, headerHash]
    rfl

/-- Adjacent headers encoded from a validated chain run satisfy the forward unskipped pair check. -/
private theorem followAll_of_chainRun {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {request : HeaderRequest} (forward : request.reverse = false) (adjacent : request.skip = 0)
    {wires : List Encoded} (encoded : blocks.mapM encodedBlockHeader = .ok wires) :
    followAll request wires = .ok () := by
  induction run generalizing wires with
  | nil =>
    have nil : wires = [] := (Except.ok.inj encoded).symm
    subst wires
    rfl
  | cons _ _ tail ih =>
    rw [List.mapM_cons] at encoded
    obtain ⟨first, firstOk, remain⟩ := bind_ok_iff.mp encoded
    obtain ⟨more, moreOk, done⟩ := bind_ok_iff.mp remain
    have same : first :: more = wires := Except.ok.inj done
    subst wires
    have follow := ih moreOk
    cases tail with
    | nil =>
      have nil : more = [] := (Except.ok.inj moreOk).symm
      subst more
      rfl
    | cons _ nextOk _ =>
      rw [List.mapM_cons] at moreOk
      obtain ⟨second, secondOk, moreOk⟩ := bind_ok_iff.mp moreOk
      obtain ⟨later, _, done⟩ := bind_ok_iff.mp moreOk
      have same : second :: later = more := Except.ok.inj done
      subst more
      have firstFields := encodedBlockHeader_fields firstOk
      have secondFields := encodedBlockHeader_fields secondOk
      obtain ⟨steps, _⟩ := stateTransition_steps nextOk
      obtain ⟨parent, parentAt, number, root⟩ := checkBlock_link steps.checksOk
      rw [BlockChain.addBlock_getLast?, Option.some.injEq] at parentAt
      subst parent
      have adjacentWire : followsIn request first second = .ok () := by
        apply followsIn_eq_ok_iff.mpr
        refine ⟨⟨_, _, firstFields.1, secondFields.1, ?_⟩, fun _ => ?_⟩
        · simp [HeaderRequest.nextNumber, forward, adjacent, number]
        · simp only [forward, Bool.false_eq_true, ↓reduceIte, secondFields.2.1]
          exact root.symm.trans firstFields.2.2
      simp only [followAll, adjacentWire, ok_bind, follow]

/-- Completeness: the encoded headers of a validated chain segment answer a request for them.

The request rises, skips no block and asks for at least as many headers.

It starts at the first block, by its number or by its hash.

Only headers that encode are covered. -/
theorem checkHeaders_complete {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {rest : List ((fork : Fork) × Block fork Transaction)}
    {request : HeaderRequest}
    -- Each block passes its transition from the chain that the blocks before it leave.
    (run : ChainRun chain (⟨fork, block⟩ :: rest))
    -- The request asks for rising block numbers.
    (forward : request.reverse = false)
    -- The request skips no blocks between consecutive headers.
    (adjacent : request.skip = 0)
    -- The request starts at the first block, by its number or by its hash.
    (start : (∃ number : UInt64, request.start = .number number ∧
        number.toNat = block.header.number) ∨
      ∃ hash, request.start = .hash hash ∧ block.header.hash = .ok hash)
    -- The segment length does not exceed the requested header limit.
    (limit : rest.length + 1 ≤ request.limit)
    {wires : List Encoded}
    -- Each header of the segment RLP-encodes, giving its wire form.
    (encoded : (⟨fork, block⟩ :: rest).mapM encodedBlockHeader = .ok wires) :
    -- The encoded headers pass the eth protocol header response check.
    checkHeaders request wires = .ok () := by
  have wireCount := mapM_ok_length encoded
  refine checkHeaders_eq_ok_iff.mpr ⟨by simpa [wireCount] using limit,
    ?_, followAll_of_chainRun run forward adjacent encoded⟩
  rw [List.mapM_cons] at encoded
  obtain ⟨first, firstOk, encoded⟩ := bind_ok_iff.mp encoded
  obtain ⟨more, _, done⟩ := bind_ok_iff.mp encoded
  have same : first :: more = wires := Except.ok.inj done
  subst wires
  intro head member
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at member
  subst head
  have fields := encodedBlockHeader_fields firstOk
  rcases start with ⟨number, startAt, numberAt⟩ | ⟨hash, startAt, hashAt⟩
  · simp only [startAt, isStart, fields.1, Except.mapError, numberAt, ok_bind, decide_true]
    rfl
  · rw [fields.2.2, Except.ok.injEq] at hashAt
    simp only [startAt, isStart, hashAt, decide_true]
    rfl

end EthLib.Execution.Network
