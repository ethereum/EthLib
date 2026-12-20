module

public import EthLib.Consensus.Transition.Basic

/-!
# `Consensus.PayloadTimeliness`

The balance-weighted selection, windows of committees, and the payload timeliness committee.

A balance-weighted selection draws candidates with a chance that grows with their balance.

It walks the candidates in turn, in their order or in shuffled order, and may draw one twice.

Each draw is the draw of a proposer at the fork of the state.

From Electra, that draw reads two random bytes.

One hash gives the random bytes of 32 draws before Electra, and of 16 draws from Electra.

Gloas selects the proposers and the payload timeliness committee this way.

From Altair, the sync committee is a selection of this kind too.

The payload timeliness committee of a slot votes on whether the payload of its block arrived.

It is a balance-weighted selection of a fixed size from the beacon committees of the slot.

From PQ the size is `PTC_SIZE_PQ`, and the upgrade keeps the first members of each committee.

The state keeps the committees of the previous epoch, the current epoch and the lookahead.

That window moves by one epoch at each epoch boundary.

A vote of the committee names its members by bits, and its indexed form by sorted indices.

A failed assertion of the rule, a read past the end of a list, or a 64-bit overflow is an error.

A division by a parameter of the preset assumes that it is not zero.

[EIP-7732] adds the committee and its window.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- The search of a balance-weighted selection, from draw number `i` on.

Draw `i` reads the candidate at position `order (i mod n)`, among `n` candidates.

It carries the hash of the block of draw `i`, and hashes again only when a new block starts.

The draw counter is a 64-bit integer, so the search fails when it would reach `2^64`.

The default candidate is never read when each position of the order is in range. -/
def balanceWeightedSearch (preset : Preset) (fork : Base.Fork) (indices : Array ValidatorIndex)
    (balances : Array Gwei) (order : Nat → Nat) (seed : Bytes32) (size : Nat)
    (selected : Array ValidatorIndex) (bound : selected.size ≤ size) (i : Nat)
    (random : { random // random = drawHash fork seed i }) :
    Except AccessorError (Vector ValidatorIndex size) :=
  -- The selection stops once it holds `size` candidates.
  if full : selected.size = size then .ok ⟨selected, full⟩
  else do
    -- Draw `i` reads the candidate at position `order(i mod n)`, and accepts it by its balance.
    let position := order (i % indices.size)
    let accepted ← drawAccepts preset fork random.1 i (balances.getD position 0)
    -- An accepted candidate joins the selection.
    let next : { next : Array ValidatorIndex // next.size ≤ size } :=
      if accepted then ⟨selected.push (indices.getD position 0), by simp; omega⟩
      else ⟨selected, bound⟩
    -- A new hash only when draw `i + 1` starts a new block of draws.
    let random : { random // random = drawHash fork seed (i + 1) } :=
      if start : (i + 1) % drawsPerHash fork = 0 then ⟨drawHash fork seed (i + 1), rfl⟩
      else ⟨random.1, random.2.trans (drawHash_succ start).symm⟩
    if i + 1 < 2 ^ 64 then
      balanceWeightedSearch preset fork indices balances order seed size next.1 next.2 (i + 1)
        random
    else throw (.arith .overflow)
termination_by 2 ^ 64 - i

/-- A list of `size` candidates, each drawn with a chance that grows with its effective balance.

The candidates are read in their order, or in the order of the shuffle of their positions.

A candidate may be drawn more than once.

There must be at least one candidate, and each must name a validator.

A shuffled draw hashes a 4-byte bucket number and a 1-byte round number in each round.

So a shuffled selection of at least one member fails before its first draw in two cases.

It fails for more than `2^40` candidates with a round, or for more than 256 rounds. -/
def computeBalanceWeightedSelection (state : BeaconState preset fork)
    (indices : Array ValidatorIndex) (seed : Bytes32) (size : UInt64) (shuffleIndices : Bool) :
    Except AccessorError (Vector ValidatorIndex size.toNat) := do
  -- There is at least one candidate.
  if indices.size = 0 then throw .noCandidates
  unless indices.size < 2 ^ 64 do throw (.arith .overflow)
  -- The effective balance of each candidate.
  let balances ← indices.mapM fun index => return (← getValidator state index).effectiveBalance
  -- A shuffled draw needs at most `2^40` candidates when a round runs, for 4-byte bucket numbers.
  if shuffleIndices ∧ size ≠ 0 ∧ preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size then
    throw (.shuffle (.countTooLarge indices.size.toUInt64))
  -- A shuffled draw needs at most 256 rounds, so that each round number fits in one byte.
  if shuffleIndices ∧ size ≠ 0 ∧ 256 < preset.SHUFFLE_ROUND_COUNT.toNat then
    throw (.shuffle (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT))
  -- Each draw shuffles only its own position, so a draw costs the same at any count.
  --
  -- The pivots depend only on the seed and the count, so the draws share them.
  let pivots := if shuffleIndices then
      Shuffle.pivots preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size
    else #[]
  -- The order of the candidates: shuffled, or as given.
  let order : Nat → Nat :=
    if shuffleIndices then Shuffle.shuffledIndexBy pivots seed indices.size else id
  -- The draws from draw 0.
  balanceWeightedSearch preset fork indices balances order seed size.toNat #[] (Nat.zero_le _) 0
    ⟨drawHash fork seed 0, rfl⟩

/-- The payload timeliness committee of a slot, from the seed of its epoch for this duty.

The beacon committees of the slot are cut from the given active validators and shuffle.

The count of those committees in the slot is given. -/
def computePtcOf (state : BeaconState preset fork) (slot : Slot) (epochSeed : Bytes32)
    (perSlot : UInt64) (active : Array ValidatorIndex) (shuffled : Array UInt64) :
    Except AccessorError (PayloadTimelinessCommittee preset fork) := do
  -- The seed `SHA-256(epoch seed || s as 8 bytes, little-endian)`, for the slot `s`.
  let seed :=
    Cryptography.Hash.Sha256.hash32 ⟨epochSeed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩
  -- `PTC_SIZE` members before PQ, and `PTC_SIZE_PQ` from PQ, from the slot's committees.
  --
  -- They are weighted by effective balance, as EIP-7732 specifies.
  --
  -- The members are read in committee order, not shuffled.
  let members ← slotCommitteeMembersOf preset slot perSlot active shuffled
  computeBalanceWeightedSelection state members seed (ptcSize preset fork) false

/-- The payload timeliness committee of a slot, which may hold a validator more than once. -/
def computePtc (config : Config) (state : BeaconState preset fork) (slot : Slot) :
    Except AccessorError (PayloadTimelinessCommittee preset fork) := do
  -- The seed of the epoch of the slot for this duty, and its shuffle of attesters.
  let epoch := computeEpochAtSlot preset slot
  let epochSeed ← getSeed state epoch DOMAIN_PTC_ATTESTER
  let (active, shuffled) ← attesterShuffle state epoch
  computePtcOf state slot epochSeed (getCommitteeCountPerSlot config state epoch) active shuffled

/-- The slot at a position of a window of committees, counted from the first slot of an epoch.

The epoch is that of the position after the first. -/
def committeeWindowSlot (preset : Preset) (firstEpoch : Epoch) (position : Nat) :
    Except AccessorError Slot := liftArith do
  -- Let `f` be the first epoch and `P = SLOTS_PER_EPOCH`.
  --
  -- Position `q` is slot `q mod P` of epoch `f + floor(q / P)`.
  let perEpoch := preset.SLOTS_PER_EPOCH.toNat
  let epoch ← addChecked firstEpoch (position / perEpoch).toUInt64
  addChecked (← computeStartSlotAtEpoch preset epoch) (position % perEpoch).toUInt64

/-- A window of committees when it first appears, at the fork or at genesis.

The previous epoch holds the given empty entry.

Each later slot holds its entry, computed from inputs that its epoch shares. -/
def initializeCommitteeWindow {α β : Type} [SszType α] (state : BeaconState preset fork)
    (empty : α) (inputs : Epoch → β) (compute : Slot → β → Except AccessorError α)
    (outOfRange : Slot → AccessorError) :
    Except AccessorError (RootedVector α
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)) :=
  let perEpoch := preset.SLOTS_PER_EPOCH.toNat
  let current := getCurrentEpoch state
  -- The inputs are computed once for the current epoch, and once for each epoch of the lookahead.
  let shared : Array β := (Array.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1)).map fun ahead =>
    -- This sum may wrap, but then the checked slot of each position of that epoch fails first.
    inputs (current + ahead.toUInt64)
  RootedVector.ofVector <$> (Vector.range _).mapM fun position => do
    -- The positions of the previous epoch hold the empty entry.
    if position < perEpoch then return empty
    -- Each later position holds the entry of its slot.
    let slot ← committeeWindowSlot preset current (position - perEpoch)
    match shared[(position - perEpoch) / perEpoch]? with
    | some epochInputs => compute slot epochInputs
    -- Every position after the previous epoch reads an epoch of the inputs, so this never fails.
    | none => throw (outOfRange slot)

/-- A window of committees moved by one epoch, as at an epoch boundary.

It drops its first epoch, and appends the entries of the epoch after the lookahead.

Those entries are computed from inputs that their epoch shares.

The slot after that epoch must fit 64 bits. -/
def shiftCommitteeWindow {α β : Type} [SszType α] (state : BeaconState preset fork)
    (window : RootedVector α
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat))
    (inputs : Epoch → β) (compute : Slot → β → Except AccessorError α) :
    Except AccessorError (RootedVector α
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)) := do
  -- The epoch `e + MIN_SEED_LOOKAHEAD + 1`, for the current epoch `e`.
  let nextEpoch ← liftArith do
    let next ← addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1
    -- Its slots end before its first slot plus `SLOTS_PER_EPOCH`, which must fit 64 bits.
    discard <| addChecked (← computeStartSlotAtEpoch preset next) preset.SLOTS_PER_EPOCH
    return next
  -- The inputs of that epoch are computed once.
  let epochInputs := inputs nextEpoch
  let fresh ← (Vector.range preset.SLOTS_PER_EPOCH.toNat).mapM fun offset => do
    compute (← committeeWindowSlot preset nextEpoch offset) epochInputs
  -- The entries that stay keep their leaves in the tree of the window.
  --
  -- So only the new entries are hashed, with the levels above the leaves.
  return window.shift fresh (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- The position of a slot in a window of committees, or the given error for a slot it misses.

The window holds the previous epoch first, then the current epoch and the lookahead. -/
def committeeWindowPosition (outOfRange : AccessorError) (state : BeaconState preset fork)
    (slot : Slot) : Except AccessorError UInt64 := do
  let epoch := computeEpochAtSlot preset slot
  let stateEpoch := getCurrentEpoch state
  -- Here `x` is the epoch of the slot `s`, `P = SLOTS_PER_EPOCH` and `e` the current epoch.
  --
  -- The previous epoch, `x + 1 = e`, takes position `s mod P`.
  if epoch < stateEpoch then
    unless epoch + 1 = stateEpoch do throw outOfRange
    return slot % preset.SLOTS_PER_EPOCH
  else
    -- Else `e ≤ x ≤ e + MIN_SEED_LOOKAHEAD`, at position `(x - e + 1) * P + s mod P`.
    unless epoch ≤ (← liftArith (addChecked stateEpoch preset.MIN_SEED_LOOKAHEAD)) do
      throw outOfRange
    let offset ← liftArith do
      mulChecked (← addChecked (epoch - stateEpoch) 1) preset.SLOTS_PER_EPOCH
    liftArith (addChecked offset (slot % preset.SLOTS_PER_EPOCH))

/-- The position in the window of the payload timeliness committee of a slot.

The slot must be from the fork, and in one of the epochs of the window. -/
def ptcWindowPosition (config : Config) (state : BeaconState preset fork) (slot : Slot) :
    Except AccessorError UInt64 := do
  let outOfRange := AccessorError.ptcSlotOutOfRange slot state.slot
  -- The epoch of the slot is at or after the first epoch of Gloas.
  unless config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot do throw outOfRange
  committeeWindowPosition outOfRange state slot

/-- The payload timeliness committee of a slot, as the window of the state keeps it. -/
def getPtc (config : Config) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (slot : Slot) : Except AccessorError (PayloadTimelinessCommittee preset fork) := do
  -- The committee at the position of the slot in the window.
  let position ← ptcWindowPosition config state slot
  match (state.ptcWindow gloas).elements[position.toNat]? with
  | some committee => return committee
  | none => throw (.ptcSlotOutOfRange slot state.slot)

/-- A committee cut to its first members, as many as a committee has at the fork `post`.

A committee at `post` must be no larger. -/
def cutPtc (post : Base.Fork) (fits : (ptcSize preset post).toNat ≤ (ptcSize preset fork).toNat)
    (committee : PayloadTimelinessCommittee preset fork) : PayloadTimelinessCommittee preset post :=
  -- The first `n` members, for `n` the size at `post`.
  (committee.take (ptcSize preset post).toNat).cast (Nat.min_eq_left fits)

/-- A window of committees, each cut to the size of a committee at the fork `post`.

A committee larger at `post` cannot be cut, so the cut fails. -/
def cutPtcWindow (post : Base.Fork) (window : PayloadTimelinessCommitteeWindow preset fork) :
    Except Err (PayloadTimelinessCommitteeWindow preset post) :=
  -- A committee has `n` members at the fork `post`, and `m` in the window.
  let n := (ptcSize preset post).toNat
  let m := (ptcSize preset fork).toNat
  -- When `n <= m`, each committee keeps its first `n` members, and the tree is built again.
  if fits : n ≤ m then .ok (RootedVector.ofVector (window.elements.map (cutPtc post fits)))
  -- Else too few members for a committee at `post`.
  else .error (.count n m)

/-- The members of a committee whose bit is set, in committee order. -/
def ptcAttesters (committee : PayloadTimelinessCommittee preset fork)
    (bits : PayloadTimelinessCommitteeBits preset) : List ValidatorIndex :=
  -- Member `j` attests when bit `j` is set.
  (committee.toList.zip bits.bits.toList).filterMap fun (member, bit) =>
    if bit then some member else none

/-- A committee has at most as many attesters as the bits have positions. -/
theorem length_ptcAttesters_le (committee : PayloadTimelinessCommittee preset fork)
    (bits : PayloadTimelinessCommitteeBits preset) :
    (ptcAttesters committee bits).length ≤ preset.PTC_SIZE.toNat :=
  Nat.le_trans (List.length_filterMap_le _ _) (by simpa using Nat.min_le_right _ _)

/-- A vote of the committee with the sorted indices of its signers in place of its bits.

An index that appears twice in the committee appears twice in the indices. -/
def getIndexedPayloadAttestation (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (attestation : PayloadAttestation preset) :
    Except AccessorError (IndexedPayloadAttestation preset) := do
  -- The attesters of the committee of the slot of the vote, sorted, with their repeats.
  let committee ← getPtc config state gloas attestation.data.slot
  let attesters := ptcAttesters committee attestation.aggregationBits
  let sorted := attesters.mergeSort (· ≤ ·)
  return {
    attestingIndices :=
      ⟨sorted.toArray, by simpa [sorted] using length_ptcAttesters_le committee _⟩
    data := attestation.data
    signature := attestation.signature }

/-- Whether an indexed vote of the committee has signers, in sorted order, and a valid signature.

An index may repeat, since the committee may hold a validator twice. -/
def isValidIndexedPayloadAttestation (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (attestation : IndexedPayloadAttestation preset) :
    Except TransitionError Bool := do
  let indices := attestation.attestingIndices.data.toList
  -- The indices are nonempty and sorted, repeats allowed.
  if indices = [] ∨ indices ≠ indices.mergeSort (· ≤ ·) then return false
  -- The signature is the aggregate of the keys of the signers over the vote.
  --
  -- The domain is that of the committee, at the epoch of the slot of the vote.
  let pubkeys ← indices.toArray.mapM fun index => do
    return (← liftAccessor (getValidator state index)).pubkey
  let domain ← liftAccessor (getDomain config state DOMAIN_PTC_ATTESTER
    (some (computeEpochAtSlot preset attestation.data.slot)))
  let signingRoot ← liftSsz (computeSigningRoot attestation.data domain)
  return checks.fastAggregateVerify pubkeys (bytesOfVector signingRoot)
    attestation.signature

/-- The state after a payload attestation of a block, which the state does not change. -/
def processPayloadAttestation (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (attestation : PayloadAttestation preset) :
    Except TransitionError (BeaconState preset fork) := do
  let data := attestation.data
  -- The vote is on the parent of the block.
  ensure (data.beaconBlockRoot = state.latestBlockHeader.parentRoot)
    (.payloadAttestationNotForParent data.beaconBlockRoot state.latestBlockHeader.parentRoot)
  -- Its slot is the slot before that of the state.
  ensure (data.slot.toNat + 1 = state.slot.toNat)
    (.payloadAttestationWrongSlot data.slot state.slot)
  -- Its signers sign it, as an indexed vote of the committee of that slot.
  let indexed ← liftAccessor (getIndexedPayloadAttestation config state gloas attestation)
  let valid ← isValidIndexedPayloadAttestation config checks state indexed
  ensure (valid = true) (.invalidPayloadAttestation data.slot indexed.attestingIndices.data.size)
  return state

/-- The window of committees when the field first appears, at the fork or at genesis.

The previous epoch holds committees whose every seat is validator 0.

The other epochs hold their computed committees.
-/
def initializePtcWindow (config : Config) (state : BeaconState preset fork) :
    Except AccessorError (PayloadTimelinessCommitteeWindow preset fork) :=
  let perEpoch := preset.SLOTS_PER_EPOCH.toNat
  let current := getCurrentEpoch state
  -- The committees of an epoch read the same two seeds, shuffle and count of committees per slot.
  --
  -- So these are computed once for the current epoch, and once for each epoch of the lookahead.
  let inputs : Array (Except AccessorError _) :=
    (Array.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1)).map fun ahead => do
      -- This sum may wrap, but then the checked sum of each slot of that epoch fails first.
      let epoch := current + ahead.toUInt64
      return (← getSeed state epoch DOMAIN_PTC_ATTESTER,
        getCommitteeCountPerSlot config state epoch, ← attesterShuffle state epoch)
  RootedVector.ofVector <$> (Vector.range _).mapM fun position => do
    -- The positions of the previous epoch hold committees whose every seat is validator 0.
    if position < perEpoch then return Vector.replicate _ 0
    -- Each later position holds the computed committee of its slot.
    let slot ← committeeWindowSlot preset current (position - perEpoch)
    match inputs[(position - perEpoch) / perEpoch]? with
    | some shared =>
      let (epochSeed, perSlot, active, shuffled) ← shared
      computePtcOf state slot epochSeed perSlot active shuffled
    -- Every position after the previous epoch reads an epoch of the inputs, so this never fails.
    | none => throw (.ptcSlotOutOfRange slot state.slot)

/-- The state with its window of committees moved by one epoch.

The last epoch of the window becomes the epoch after the lookahead, with its computed committees.

The slot after that epoch must fit 64 bits.

It fails on an overflow of that epoch, of its first slot or of the slot after its last one.
-/
def processPtcWindow (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) :
    Except AccessorError (BeaconState preset fork) := do
  let perEpoch := preset.SLOTS_PER_EPOCH.toNat
  -- The epoch `e + MIN_SEED_LOOKAHEAD + 1`, for the current epoch `e`.
  let nextEpoch ← liftArith do
    let epoch ← addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1
    -- The slot after the last slot of that epoch must be a 64-bit slot too.
    let _ ← epochSlots preset epoch
    return epoch
  -- The new committees read the same two seeds, shuffle and count, so these are computed once.
  let inputs : Except AccessorError _ := do
    return (← getSeed state nextEpoch DOMAIN_PTC_ATTESTER,
      getCommitteeCountPerSlot config state nextEpoch, ← attesterShuffle state nextEpoch)
  -- The committees of each slot of that epoch.
  let fresh ← (Vector.range perEpoch).mapM fun offset => do
    let slot ← committeeWindowSlot preset nextEpoch offset
    let (epochSeed, perSlot, active, shuffled) ← inputs
    computePtcOf state slot epochSeed perSlot active shuffled
  -- The window drops its first `SLOTS_PER_EPOCH` committees, and the new ones join its end.
  --
  -- The committees that stay keep their leaves in the tree of the window.
  --
  -- So only the new committees are hashed, with the levels above the leaves.
  --
  -- The window is bound here, once, so that each read of the field shares its tree.
  let moved := (state.ptcWindow gloas).shift fresh (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  return { state with ptcWindow := fun _ => moved }

end EthLib.Consensus
