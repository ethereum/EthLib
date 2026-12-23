module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Network.Blocks

/-!
# Proofs: validated chain headers pass the eth protocol check

The canonically encoded headers of a validated chain segment pass the forward header check.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Serialization.Rlp

/-- Canonical RLP wire encoding of a block header for the eth protocol. -/
def encodedBlockHeader (entry : (fork : Fork) × Block fork Transaction) :
    Except RlpError Encoded :=
  (Codec.encode entry.2.header).map fun bytes =>
    { item := Codec.toItem entry.2.header, bytes := bytes }

/-- A canonically encoded block header preserves its number, parent hash, and header hash. -/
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
    refine ⟨headerNumber_toItem _, ?_, ?_⟩
    · rw [Header.toItem_eq]
      simp only [headerParent, Item.toItems, ok_bind]
      exact LawfulCodec.ofItem_toItem _
    · simp only [Header.hash, computation, ok_bind, headerHash]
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
  | @cons chain fork block post rest checkFirstSeal accepted tail ih =>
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
    | @cons _ nextFork nextBlock nextPost following nextSeal nextOk nextTail =>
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

/-- Canonically encoding the headers of a validated chain segment passes the header check. -/
theorem checkHeaders_of_chainRun {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {rest : List ((fork : Fork) × Block fork Transaction)}
    {request : HeaderRequest}
    -- The chain run validates the first block and every following block across fork changes.
    (run : ChainRun chain (⟨fork, block⟩ :: rest))
    -- The request asks for rising block numbers.
    (forward : request.reverse = false)
    -- The request skips no blocks between consecutive headers.
    (adjacent : request.skip = 0)
    -- The request starts at the number of the first block.
    (start : request.start = .number (UInt64.ofNat block.header.number))
    -- The first block number fits in an unsigned 64-bit integer.
    (fits : block.header.number < 2 ^ 64)
    -- The segment length does not exceed the requested header limit.
    (limit : rest.length + 1 ≤ request.limit)
    {wires : List Encoded}
    -- Each block header in the segment encodes canonically to its wire form.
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
  have fields := (encodedBlockHeader_fields firstOk).1
  simp [start, isStart, fields, Except.mapError]
  exact (Nat.mod_eq_of_lt fits).symm

end EthLib.Execution.Network
