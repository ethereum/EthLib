module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Transition.Genesis
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: an honest member of a payload timeliness committee keeps its seat on its chain

A validator finds the slot of its payload timeliness committee in the state of its duty.

The handler of its message checks the seat in the state of the block that the message names.

The two states agree on that committee when chain steps reach both from one state of Gloas.

The epoch of the slot is at most the last epoch of the lookahead of that state.

When all three states are at one fork, the member can sign under the state of its duty.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- From Gloas: the handler takes the message of a committee member that signs under its block. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment {config : Config}
    -- The fork of the store is Gloas or later.
    {checks : SignatureChecks} {store : Store preset} {gloas : .glamsterdam ≤ fork}
    -- The state of the duty is at Gloas or later.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned :
      getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The state `base` is from Gloas, since the upgrade to Gloas draws a new window.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Chain steps reach the state of the duty from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the state of the block from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The block is before PQ, and the chain to the duty does not cross into PQ.
    (before : fork < .pq) (dutyWithin : PqUncrossed base.fork duty.fork)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block's state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validator signs under the state of the block, where the handler reads the seat.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler records the votes of the message at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas
          { message with signature := fun _ => signature } false =
        store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) := by
  obtain ⟨inEpoch, ⟨assignedPtc, assignedOk, member⟩, -⟩ := getPtcAssignment_sound assigned
  obtain ⟨position, positionOk, inside, -⟩ := getPtc_ok assignedOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have forkLe := (ptcWindowPosition_sound positionOk).1
  -- The block is at the slot, so its window covers the slot as one of the current epoch.
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot := by
    rw [← forSlot, atSlot]
    rfl
  obtain ⟨ptc, ptcOk⟩ := getPtc_exists (config := config) (state := state) gloas (slot := slot)
    positive blockFits windowFits forkLe (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- Both states reach the slot's committee from the common state.
  have same := getPtc_eq_of_chainSteps toDuty toBlock dutyWithin (.inl before) baseGloas
    (lastGloas := gloas)
    (by rw [inEpoch]; exact lookahead) (getPtcAssignment_fits assigned) blockFits windowFits
    assignedOk ptcOk
  rw [← forSlot] at ptcOk
  exact ⟨_, ptcOk, onPayloadAttestationMessage_getPayloadAttestationMessageSignature known atSlot
    ptcOk (same ▸ member) signed found keyed current before⟩

/-- From Gloas, in one fork, the handler takes a message signed under the state of its duty. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_of_dutySigned {config : Config}
    -- Assume the fork is Gloas or later.
    {checks : SignatureChecks} {store : Store preset} {gloas : .glamsterdam ≤ fork}
    {base duty state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- Assume the validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex = .ok (some slot))
    -- Assume the message is for that slot.
    (forSlot : message.data.slot = slot)
    -- Assume the store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- Assume that block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- Assume chain steps reach the state of the duty, at the same fork, from a common state `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, duty⟩)
    -- Assume chain steps reach the state of the block, at the same fork, from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, state⟩)
    -- Assume the epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume the last epoch of the lookahead of the block's state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- Assume the number of slots of the window fits in 64 bits too.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Assume the validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- Assume the block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Assume the public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- Assume the message is for the current slot, before PQ.
    (current : store.getCurrentSlot config = .ok message.data.slot) (before : fork < .pq) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler records the votes of the message at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas
          { message with signature := fun _ => signature } false =
        store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) := by
  -- Both states keep the fork versions and the genesis validators root of the common state.
  have dutyContext := SigningContextKept.of_chainSteps toDuty
  have blockContext := SigningContextKept.of_chainSteps toBlock
  -- So both states read one domain, and the signature is the one under the state of the block.
  have underBlock : getPayloadAttestationMessageSignature config state message key =
      .ok signature := by
    unfold getPayloadAttestationMessageSignature at signed ⊢
    rw [signAtEpoch_eq_of_versionAt (state := duty)
      (by rw [blockContext.forkVersions, dutyContext.forkVersions])
      (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
    exact signed
  exact onPayloadAttestationMessage_of_getPtcAssignment (duty := ⟨fork, duty⟩)
    (dutyGloas := gloas) assigned forSlot known atSlot gloas toDuty toBlock before (.inl before)
    lookahead blockFits windowFits underBlock found keyed current


/-- A prefix reads the same entry as the full list below its length. -/
private theorem prefix_getElem? {α : Type} {short full : List α} (pref : short <+: full) {i : Nat}
    (below : i < short.length) : short[i]? = full[i]? := by
  obtain ⟨rest, rfl⟩ := pref
  rw [List.getElem?_append_left below]

/-- Two prefixes of one list agree on membership via positions below the shorter length. -/
private theorem mem_iff_of_prefixes {α : Type} {base left right : List α} {x : α}
    (leftPref : left <+: base) (rightPref : right <+: base) (len : left.length ≤ right.length) :
    x ∈ left ↔ ∃ i < left.length, right[i]? = some x := by
  constructor
  · intro mem
    obtain ⟨i, below, eq⟩ := List.getElem_of_mem mem
    refine ⟨i, below, ?_⟩
    rw [prefix_getElem? rightPref (Nat.lt_of_lt_of_le below len), ← prefix_getElem? leftPref below,
      List.getElem?_eq_getElem below, eq]
  · rintro ⟨i, below, eq⟩
    have inRight : i < right.length := Nat.lt_of_lt_of_le below len
    rw [prefix_getElem? rightPref inRight, ← prefix_getElem? leftPref below] at eq
    exact List.mem_of_getElem? eq

/-- A committee at PQ is at most as long as a duty committee with a common ancestor. -/
private theorem length_le_of_prefixes {dutyFork baseFork : Fork} (pq : .pq ≤ fork)
    (ordered : baseFork ≤ dutyFork)
    {blockPtc : PayloadTimelinessCommittee preset fork}
    {dutyPtc : PayloadTimelinessCommittee preset dutyFork}
    {basePtc : PayloadTimelinessCommittee preset baseFork}
    (blockPref : blockPtc.toList <+: basePtc.toList) :
    blockPtc.toList.length ≤ dutyPtc.toList.length := by
  by_cases late : .pq ≤ dutyFork
  · rw [Vector.length_toList, Vector.length_toList]
    unfold ptcSize
    rw [ite_eq_left_of_eq_true _ _ (eq_true pq), ite_eq_left_of_eq_true _ _ (eq_true late)]
  · have early : dutyFork < .pq := Nat.lt_of_not_le late
    have baseEarly : baseFork < .pq := Nat.lt_of_le_of_lt ordered early
    have bound := blockPref.length_le
    simp only [Vector.length_toList] at bound ⊢
    rw [ptcSize_of_lt_pq early]
    rw [ptcSize_of_lt_pq baseEarly] at bound
    exact bound

/-- From PQ: a duty seat survives the upgrade cut exactly when a duty position is below PQ size. -/
theorem getPtc_mem_iff_of_chainSteps_pq {config : Config} {checks : SignatureChecks}
    -- The block fork is Gloas or later and at least PQ.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork)
    -- The duty state is at Gloas or later, possibly before PQ.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {validatorIndex : ValidatorIndex}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty.state dutyGloas epoch validatorIndex = .ok (some slot))
    -- That slot is the slot of the block state.
    (atSlot : slot = state.slot)
    -- The common state `base` is from Gloas.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Chain steps reach the duty state from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the block state from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- Both states have committees for the slot, and the block seat holds iff a duty index fits.
    ∃ ptc dutyPtc, getPtc config state gloas slot = .ok ptc ∧
      getPtc config duty.state dutyGloas slot = .ok dutyPtc ∧
      (validatorIndex ∈ ptc.toList ↔
        ∃ i < (ptcSize preset fork).toNat, dutyPtc.toList[i]? = some validatorIndex) := by
  obtain ⟨inEpoch, ⟨dutyPtc, dutyOk, -⟩, -⟩ := getPtcAssignment_sound assigned
  obtain ⟨position, positionOk, inside, -⟩ := getPtc_ok dutyOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have forkLe := (ptcWindowPosition_sound positionOk).1
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot := by
    rw [atSlot]
    rfl
  obtain ⟨ptc, ptcOk⟩ := getPtc_exists (config := config) (state := state) gloas (slot := slot)
    positive blockFits windowFits forkLe (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  have look : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    rw [inEpoch]; exact lookahead
  obtain ⟨basePtc, baseOk, blockTake⟩ := getPtc_take_of_chainSteps (last := ⟨fork, state⟩)
    toBlock baseGloas (gloas' := gloas) look blockFits windowFits ptcOk
  obtain ⟨basePtc', baseOk', dutyTake⟩ := getPtc_take_of_chainSteps toDuty baseGloas look
    (getPtcAssignment_fits assigned) windowFits dutyOk
  cases Except.ok.inj (baseOk.symm.trans baseOk')
  have blockPref : ptc.toList <+: basePtc.toList := blockTake ▸ List.take_prefix _ _
  have dutyPref : dutyPtc.toList <+: basePtc.toList := dutyTake ▸ List.take_prefix _ _
  have len := length_le_of_prefixes (dutyPtc := dutyPtc) pq (fork_le_of_chainSteps toDuty) blockPref
  refine ⟨ptc, dutyPtc, ptcOk, dutyOk, ?_⟩
  rw [mem_iff_of_prefixes blockPref dutyPref len]
  simp

/-- From PQ: the handler records a vote when a duty seat survives the committee cut. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_pq {config : Config}
    {checks : SignatureChecks} {store : Store preset}
    -- The block fork is Gloas or later and at least PQ.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork)
    -- The duty state is at Gloas or later, possibly before PQ.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {prover : Cryptography.Xmss.XMSSProver}
    {key : Bytes32} {leaf : UInt64} {signature : Cryptography.Xmss.XMSSSignature}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned :
      getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The common state `base` is from Gloas.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Chain steps reach the duty state from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the block state from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validator signs under the state of the block.
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The verifier accepts signatures made by the prover under that validator's key.
    (keyPair : ∀ root,
      checks.xmss.verify validator.xmssPubkey root (prover.sign key leaf root) = true)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot)
    {dutyPtc : PayloadTimelinessCommittee preset duty.fork}
    -- The duty state gives `dutyPtc` for the slot.
    (dutyRead : getPtc config duty.state dutyGloas slot = .ok dutyPtc)
    -- Some position below the PQ committee size holds the validator in `dutyPtc`.
    (kept : ∃ i < (ptcSize preset fork).toNat, dutyPtc.toList[i]? = some message.validatorIndex)
    -- The flag says whether the message came from a block or from the wire.
    (isFromBlock : Bool) :
    -- The block state has a committee `ptc`, and the handler records the votes at its positions.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      getPtc config state gloas message.data.slot = .ok ptc ∧
      store.onPayloadAttestationMessage config checks gloas
          { message with xmssSignature := fun _ => signature } isFromBlock =
        store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) := by
  obtain ⟨ptc, dutyPtc', ptcOk, dutyOk, seat⟩ := getPtc_mem_iff_of_chainSteps_pq (gloas := gloas)
    pq assigned (forSlot.symm.trans atSlot) baseGloas toDuty toBlock lookahead blockFits windowFits
  cases Except.ok.inj (dutyRead.symm.trans dutyOk)
  rw [← forSlot] at ptcOk
  exact ⟨ptc, ptcOk, onPayloadAttestationMessage_getPayloadAttestationMessageXmssSignature pq known
    atSlot ptcOk (seat.mpr kept) signed found keyPair current isFromBlock⟩

/-- From PQ: the handler refuses a vote when the upgrade cut drops the validator's duty seats. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_cut_pq {config : Config}
    {checks : SignatureChecks} {store : Store preset}
    -- The block fork is Gloas or later and at least PQ.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork)
    -- The duty state is at Gloas or later, possibly before PQ.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned :
      getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The common state `base` is from Gloas.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Chain steps reach the duty state from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the block state from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {dutyPtc : PayloadTimelinessCommittee preset duty.fork}
    -- The duty state gives `dutyPtc` for the slot.
    (dutyRead : getPtc config duty.state dutyGloas slot = .ok dutyPtc)
    -- No position below the PQ committee size holds the validator in `dutyPtc`.
    (cut : ¬∃ i < (ptcSize preset fork).toNat, dutyPtc.toList[i]? = some message.validatorIndex)
    -- The flag says whether the message came from a block or from the wire.
    (isFromBlock : Bool) :
    -- The handler refuses the message as not in the committee.
    store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .error (.notInPtc message.validatorIndex) := by
  obtain ⟨ptc, dutyPtc', ptcOk, dutyOk, seat⟩ := getPtc_mem_iff_of_chainSteps_pq (gloas := gloas)
    pq assigned (forSlot.symm.trans atSlot) baseGloas toDuty toBlock lookahead blockFits windowFits
  cases Except.ok.inj (dutyRead.symm.trans dutyOk)
  rw [← forSlot] at ptcOk
  exact onPayloadAttestationMessage_notInPtc known atSlot ptcOk (fun mem => cut (seat.mp mem))
    isFromBlock

/-- From PQ, signed under a PQ duty state from one genesis of deposits, the handler takes it. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_of_dutySigned_pq {config : Config}
    {checks : SignatureChecks} {store : Store preset}
    -- The fork is Gloas or later and at least PQ.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork)
    {fork0 : Fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {genesis : BeaconState preset fork0}
    -- The genesis state starts at Phase 0.
    {phase0 : fork0 = .phase0}
    -- One genesis of deposits starts the chain.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    {base : ForkedBeaconState preset}
    -- Chain steps reach a common state `base` from genesis.
    (toBase : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesis⟩ base)
    -- The common state `base` is from Gloas, possibly before PQ.
    (baseGloas : .glamsterdam ≤ base.fork)
    {duty state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {prover : Cryptography.Xmss.XMSSProver}
    {key : Bytes32} {leaf : UInt64} {signature : Cryptography.Xmss.XMSSSignature}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- Chain steps reach the duty state at `fork` from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, duty⟩)
    -- Chain steps reach the block state at `fork` from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageXmssSignature config duty prover message key leaf =
      .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The verifier accepts signatures made by the prover under that validator's key.
    (keyPair : ∀ root,
      checks.xmss.verify validator.xmssPubkey root (prover.sign key leaf root) = true)
    -- The message is for the current slot, from the wire or from a block.
    (current : store.getCurrentSlot config = .ok message.data.slot) (isFromBlock : Bool) :
    -- The block state has a committee `ptc`, and the handler records the votes at its positions.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      getPtc config state gloas message.data.slot = .ok ptc ∧
      store.onPayloadAttestationMessage config checks gloas
          { message with xmssSignature := fun _ => signature } isFromBlock =
        store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) := by
  have versions := forkVersions_eq_of_fork initialized (toBase.trans toDuty) (toBase.trans toBlock)
    rfl
  have dutyRoot := genesisValidatorsRoot_chainSteps toDuty
  have blockRoot := genesisValidatorsRoot_chainSteps toBlock
  have underBlock : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature := by
    unfold getPayloadAttestationMessageXmssSignature xmssSignAtEpoch at signed ⊢
    have domain : ∀ domainType epoch, getDomain config state domainType (some epoch) =
        getDomain config duty domainType (some epoch) := by
      intro domainType epoch
      unfold getDomain
      simp only at versions dutyRoot blockRoot
      rw [← versions, blockRoot, ← dutyRoot]
      simp only [Option.getD_some]
    rw [domain]
    exact signed
  obtain ⟨-, ⟨dutyPtc, dutyOk, member⟩, -⟩ := getPtcAssignment_sound assigned
  obtain ⟨i, inside, eq⟩ := List.getElem_of_mem member
  exact onPayloadAttestationMessage_of_getPtcAssignment_pq (duty := ⟨fork, duty⟩)
    (dutyGloas := gloas) pq assigned forSlot known atSlot baseGloas toDuty toBlock lookahead
    blockFits windowFits underBlock found keyPair current dutyOk
    ⟨i, by simpa using inside, by rw [List.getElem?_eq_getElem inside, eq]⟩ isFromBlock

end EthLib.Consensus
