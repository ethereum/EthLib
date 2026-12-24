module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Network.Blocks
import EthLib.Execution.Proofs.Blocks.History

/-!
# Proofs: validated chain headers pass the eth protocol check

A request selects headers from a validated chain in either direction, with any skip.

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

/-- The request selects these blocks by their positions in the run.

Consecutive positions differ by `skip + 1`, down for a falling answer and up for a rising one. -/
def HeaderRequest.Selects (request : HeaderRequest)
    (blocks selected : List ((fork : Fork) × Block fork Transaction)) : Prop :=
  -- The peer may return fewer blocks than requested.
  selected.length ≤ request.limit ∧
  -- The first selected block, if any, has the requested number or hash.
  (∀ first ∈ selected.head?,
    (∃ n, request.start = .number n ∧ n.toNat = first.2.header.number) ∨
    ∃ h, request.start = .hash h ∧ first.2.header.hash = .ok h) ∧
  -- Count the skipped blocks in the run, without subtracting past its first position.
  ∃ positions : List (Fin blocks.length), selected = positions.map blocks.get ∧
    positions.IsChain fun i j =>
      if request.reverse then i.val = j.val + (request.skip + 1)
      else j.val = i.val + (request.skip + 1)

/-- The part of a block that the chain keeps in its recent history. -/
private def recentBlock (entry : (fork : Fork) × Block fork Transaction) : RecentBlock :=
  { fork := entry.1, header := entry.2.header, ommers := entry.2.ommers }

/-- Each transition links its block to the last block of the preceding chain. -/
private theorem linked_of_chainRun {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {parent : RecentBlock} (last : chain.recent.getLast? = some parent) :
    LinkedList (parent :: blocks.map recentBlock) := by
  induction run generalizing parent with
  | nil => trivial
  | cons _ transition _ ih =>
    obtain ⟨steps, _⟩ := stateTransition_steps transition
    obtain ⟨prev, prevAt, number, hash⟩ := checkBlock_link steps.checksOk
    rw [last, Option.some.injEq] at prevAt
    subst prev
    exact ⟨⟨number, _, hash, rfl⟩, ih BlockChain.addBlock_getLast?⟩

/-- Two positions in a linked run give the requested number step and any required parent link. -/
private theorem followsIn_of_positions
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each block after the first links to its predecessor.
    (linked : LinkedList (blocks.map recentBlock)) {request : HeaderRequest}
    {i j : Fin blocks.length} {a b : Encoded}
    -- The first header comes from position i.
    (first : encodedBlockHeader (blocks.get i) = .ok a)
    -- The second header comes from position j.
    (second : encodedBlockHeader (blocks.get j) = .ok b)
    -- The two positions are one request step apart in the requested direction.
    (step : if request.reverse then i.val = j.val + (request.skip + 1)
      else j.val = i.val + (request.skip + 1)) :
    -- The second header follows the first in the answer.
    followsIn request a b = .ok () := by
  obtain ⟨na, pa, ha⟩ := encodedBlockHeader_fields first
  obtain ⟨nb, pb, hb⟩ := encodedBlockHeader_fields second
  refine followsIn_eq_ok_iff.mpr ⟨⟨_, _, na, nb, ?_⟩, fun adjacent => ?_⟩
  · -- Both block numbers are measured from the same last block, even across a skip.
    have atIndex (k : Fin blocks.length) : k.val < (blocks.map recentBlock).length := by
      simp
    have nonempty := List.length_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (atIndex i))
    have left := linked.number_getElem (atIndex i) nonempty
    have right := linked.number_getElem (atIndex j) nonempty
    rw [List.getElem_map] at left right
    simp only [recentBlock, List.length_map] at left right
    simp only [List.get_eq_getElem, HeaderRequest.nextNumber]
    split at step <;> rename_i direction <;> simp [direction] <;> omega
  · -- With no skip the child names the parent, whichever one comes first in the answer.
    have link (x y : Fin blocks.length) (next : y.val = x.val + 1) :
        (blocks.get x).2.header.hash = .ok (blocks.get y).2.header.parentHash := by
      have bound : x.val + 1 < (blocks.map recentBlock).length := by
        rw [List.length_map, ← next]
        exact y.isLt
      obtain ⟨_, h, hash, parent⟩ := linked.linked_getElem bound
      rw [List.getElem_map] at hash parent
      simp only [recentBlock] at hash parent
      rw [getElem_congr_idx next.symm] at parent
      exact hash.trans (congrArg Except.ok parent.symm)
    simp only [adjacent, Nat.zero_add] at step
    split at step <;> rename_i direction
    · rw [ite_eq_left direction, ite_eq_left direction, pa]
      exact (link j i step).symm.trans hb
    · rw [ite_eq_right direction, ite_eq_right direction, pb]
      exact (link i j step).symm.trans ha

/-- Encoding the requested selection from a linked segment gives an accepted answer. -/
private theorem checkHeaders_of_linked
    {blocks selected : List ((fork : Fork) × Block fork Transaction)}
    (linked : LinkedList (blocks.map recentBlock)) {request : HeaderRequest}
    (selection : request.Selects blocks selected)
    {wires : List Encoded} (encoded : selected.mapM encodedBlockHeader = .ok wires) :
    checkHeaders request wires = .ok () := by
  obtain ⟨limit, start, positions, rfl, stride⟩ := selection
  obtain ⟨length, atIndex⟩ := mapM_eq_ok_iff.mp encoded
  refine checkHeaders_eq_ok_iff.mpr ⟨length.trans_le limit, ?_, followAll_eq_ok_iff.mpr ?_⟩
  · intro head member
    rw [List.head?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at member
    obtain ⟨bound, rfl⟩ := member
    have first := atIndex 0 (by omega)
    have fields := encodedBlockHeader_fields first
    specialize start _ (by
      rw [List.head?_eq_getElem?, Option.mem_def]
      exact List.getElem?_eq_getElem (by omega))
    rcases start with ⟨number, startAt, numberAt⟩ | ⟨hash, startAt, hashAt⟩
    · simp [startAt, isStart, fields.1, numberAt, Except.mapError]
    · rw [fields.2.2, Except.ok.injEq] at hashAt
      simp [startAt, isStart, hashAt]
      rfl
  · intro k bound
    have a := atIndex k (by omega)
    have b := atIndex (k + 1) (by omega)
    rw [List.getElem_map] at a b
    exact followsIn_of_positions linked a b (stride.getElem k (by simpa [length] using bound))

/-- A selection may include the initial chain's last block, for example genesis. -/
theorem checkHeaders_of_chainRun_with_parent
    {chain : BlockChain} {parent : (fork : Fork) × Block fork Transaction}
    {blocks selected : List ((fork : Fork) × Block fork Transaction)}
    {request : HeaderRequest} {wires : List Encoded}
    -- The initial chain ends at the given block.
    (last : chain.recent.getLast? = some
      { fork := parent.1, header := parent.2.header, ommers := parent.2.ommers })
    -- Each subsequent block passes its transition.
    (run : ChainRun chain blocks)
    -- Positions count from the parent, which has index zero.
    (selection : request.Selects (parent :: blocks) selected)
    -- Only the selected headers need to encode.
    (encoded : selected.mapM encodedBlockHeader = .ok wires) :
    -- The encoded answer passes the check.
    checkHeaders request wires = .ok () :=
  checkHeaders_of_linked (blocks := parent :: blocks) (linked_of_chainRun run last)
    selection encoded

/-- The selected headers of a validated run answer the request in either direction. -/
theorem checkHeaders_of_chainRun {chain : BlockChain}
    {blocks selected : List ((fork : Fork) × Block fork Transaction)}
    {request : HeaderRequest} {wires : List Encoded}
    -- Each block passes its transition on the chain left by the preceding blocks.
    (run : ChainRun chain blocks)
    -- The request selects the blocks by start, direction, skip and limit.
    (selection : request.Selects blocks selected)
    -- Only the selected headers need to encode.
    (encoded : selected.mapM encodedBlockHeader = .ok wires) :
    -- The encoded answer passes the check.
    checkHeaders request wires = .ok () := by
  refine checkHeaders_of_linked ?_ selection encoded
  cases run with
  | nil => trivial
  | cons _ _ tail => exact linked_of_chainRun tail BlockChain.addBlock_getLast?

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
  refine checkHeaders_of_chainRun run ?_ encoded
  -- Selecting every position in order gives the original segment.
  refine ⟨limit, ?_, List.finRange _, (List.map_get_finRange _).symm, ?_⟩
  · simpa using start
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp [forward, adjacent]

end EthLib.Execution.Network
