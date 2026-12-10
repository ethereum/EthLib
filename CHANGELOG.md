# Changelog

This file lists the changes of each release that a caller of EthLib may need to act on.
The version is the same in `pyproject.toml` and `lakefile.lean`.

## 0.4.0

Not yet released.

### Proof additions

- In Lean, `getLcExecutionRoot_payloadHeaderRoot` (new, `Consensus/Proofs/LightClient/Execution.lean`) binds the execution root that a Gloas light client rebuilds for a slot before Gloas to the payload of a body (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  Take a valid header from Gloas at a slot from Capella and before Gloas, other than the empty header, and a body from Capella to Fulu whose root is the body root of the header.
  The rebuilt root is then the root of the header of the payload of that body, or a search over the last four nodes of the two branches names a SHA-256 collision.
  `verifyMerkleProof_of_append` (new, `Serialization/Proofs/Ssz/Merkle/Branch.lean`) splits a branch that passes the check at a joined index: its back part passes the check from the middle node at the outer index.
  `gindexConcat_payloadHeaderBlockHash_deneb` and `gindexConcat_payloadHeaderBlockHash_capella` (new, `Consensus/Proofs/LightClient/Containers.lean`) give the joined block hash index of each fork, in place of a private lemma of `Consensus/Proofs/LightClient/Upgrade.lean`.
  No existing theorem statement changes.
- In Lean, `Run.builderKeysValid` (new, `Consensus/Proofs/Transition/BuilderKeys.lean`) proves that a run with the BLS signature checks keeps every key of the builder registry valid, from a start whose builder keys are valid (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  `BuilderKeysValid` (new, same file) states that every builder key passes key validation, and `BuilderKeysValid.of_lt` gives it for every state before Gloas.
  `keyValidatePoint_of_isValidDepositMessageSignature` (new, `Consensus/Proofs/Transition/DepositKeys.lean`) gives, with the BLS checks, a valid key from a deposit message signature that the check accepts under any domain.
  `keyValidatePoint_of_isValidDepositSignature` moves to that file from `Consensus/Proofs/Transition/RegisteredDeposits.lean`, and now derives from it, with its statement unchanged.
  `processWithdrawals_builderKeys` (new, `Consensus/Proofs/Transition/BuilderDebtWithdrawals.lean`) shows that the withdrawals of a block keep the key at each position of the builder registry.

- In Lean, `Run.departureDrop_le_keyLoss` (new, `Consensus/Proofs/DirectSafety/IntervalBounds.lean`) bounds the drop of the effective balances that a run charges (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  On a run from genesis, each charge of a key active at the start falls below that key's effective balance there by at most the loss that `effectiveFall_le_keyLoss` charges to it (`keyLoss`).
  A charge of another key keeps its own term.

- In Lean, `Run.consolidationCredits_le_charges` (new, `Consensus/Proofs/DirectSafety/ConsolidationCharges.lean`) bounds the consolidation credits of a run by the departure charges of the run, which include those of their sources (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  Each charge adds the source's balance at the start above it and the source's increases along the run; each entry pending at the start adds the larger of its source's effective balance and balance there, and the source's increases.
  It takes a positive `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` and `PendingSources` at the start of the run.
  `upgradeNext_pending` (`Consensus/Proofs/Transition/PendingConsolidations.lean`) is now public, and its case for the Electra upgrade also receives that the state before it is before Electra.
  The same file holds the lemmas about the queue that the new theorem and `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean` share.
  `processUpgrades_fundingSources`, `EpochStage.Edge.fundingSources_eq` and `EpochTrace.fundingSources_eq` (new) keep the queue across the upgrades and the epoch stages other than its pass.
  `processPendingConsolidations_fundingSources` (new) drops the entries that the pass reads, `DirectSafety.fundingSources_of_electra` (new) reads the queue from Electra on, and `ConsolidationQueueRise.applySignedBlock_appends` (new) appends to it in a block.
  `consolidationCredits_append` and `consolidationCredits_eq_zero` (new, `Consensus/Proofs/DirectSafety/ConsolidationPool.lean`) split and clear the consolidation credits of a list of events.
  `departureRise_charge_le` (`Consensus/Proofs/Transition/DepartureQueue/Window.lean`) and `effectiveKept_pendingDeposits` (`Consensus/Proofs/Transition/EffectiveKept.lean`) are now public, and `Step.mem_departureCharges` (new, `Consensus/Proofs/Transition/DepartureQueue/Charges.lean`) gives the charge of each exit that a step assigns.

- In Lean, `envelopePayloadForSlot_of_prepareExecutionPayloadGloas` (new, `Engine/Proofs/PreparePayload.lean`) derives `EnvelopePayloadForSlot` for a payload that carries the time, the slot number and the withdrawals of the attributes of `prepareExecutionPayloadGloas` (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  The block must pass block processing from the state of the proposer and build its bid on the head of the update.
  From a full parent it must carry the requests of the payload that the store holds, and the hashes of the latest bid must differ.
  The theorem does not assume that the latest block hash is the parent hash of the latest bid: on an empty parent, block processing forces it.
  `payloadExpectedWithdrawals_processBlock` (new, `Consensus/Proofs/Transition/PayloadInputs.lean`) shows that from Gloas the steps of a block after its withdrawals keep the slot, the genesis time and the withdrawals recorded for the payload.
  `blockHash_ne_parentBlockHash_processBlock` (new, same file) shows that from Gloas the latest bid after a block has a block hash other than its parent hash.
  `latestBlockHash_of_parentEmpty_processBlock` (new, same file) shows that from Gloas a block on an empty parent builds its bid on the latest block hash before it.
  No existing theorem statement changes.

- In Lean, `DirectSafety.twoRunsAggregateFailProbability_le_coCdhAdvantage` (new, `Consensus/Proofs/DirectSafety/SignedAggregateForgeryStep.lean`) bounds how often an aggregate call of two runs from a Phase 0 deposit genesis passes the checks at the oracle's hashes for an honest key that never signed (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  A forger that outputs only the runs (`TwoRunsAggregateOnlyAdversary`, new) meets the event `WinsAtTable` (new) with at most the deposit game's bound at `q + H + 1` message and `qD + 2 * K` deposit hash calls.
  `TwoRunsAggregateOnlyAdversary.withCalls` (new) is the forger of that bound: it hashes each call of a list that holds every aggregate call, and each of its keys' deposit pairs.
  `Cryptography/Proofs/Bls/Security/MultiDepositLog.lean` (new) holds the facts of the deposit game that the step reads: `MultiByteSpec.signRequests` and `signed_of_mem_support_withQueryLog` for the logged signing requests, the byte-to-group passthrough lemmas `run_simulateQ_depQuery`, `run_simulateQ_depQueries` and `run_simulateQ_msgQuery`, `depQueries`, `mem_support_depQueries`, `mem_support_msgQuery` and `length_decodeDepositKeys_le`, with the step lemmas `run_multiImpl_liftM`, `mem_support_multiOnMsg`, `msg_of_mem_support_multiDepHash` and `signed_of_mem_support_query`.
  `list_of_mem_support_run_withQueryLog` (new, `Cryptography/Proofs/Bls/Security/MultiKeyLog.lean`) states once the induction that both logged signed-list lemmas share, and `find?_zip_map_of_mem` (new, `Consensus/Proofs/DirectSafety/SignedForgeryStep.lean`) the pick argument that both forger steps share.
  `MultiSpec.signRequests` and `MultiByteSpec.signRequests` now read the new selectors `MultiSpec.signRequest` and `MultiByteSpec.signRequest`, with the same values.
  No existing statement changes.

- In Lean, for an attester slashing built from two aggregates that runs accepted, its failure at a slashing state is characterized, and an accepted one slashes every slashable validator in both (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  `isValidIndexedAttestation_of_signerKeys` (new, `Consensus/Proofs/Transition/ValidatorKeys.lean`) carries the validity of an indexed attestation to a state where each signer keeps its key.
  That state must read the same fork version at the target epoch and have the same genesis validators root.
  `isValidIndexedAttestation_of_keys` is now its corollary, with its statement unchanged.
  `processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys` (new, `Consensus/Proofs/DirectSafety/Includable.lean`) and `processAttesterSlashing_slashed_of_slashable` (new, `Consensus/Proofs/Transition/AttesterSlashingAccepted.lean`) state when such a slashing fails, and that an accepted one slashes every validator in both that was slashable.
  `getValidator_slashValidator_of_ne` (`Consensus/Proofs/Mutators.lean`) becomes public, in place of a private copy in `DirectSafety/IntervalFunding.lean`.

- In Lean, `Run.departureRise_le` (new, `Consensus/Proofs/Transition/DepartureQueue/Window.lean`) bounds the rise of the effective balances that a run charges (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  When the start of the run is reached from genesis and the preset orders its caps, each charge rises by at most the lesser of two terms.
  The first is its cap at the end less the charge; the second is its balance at the start above the charge plus the increases of its balance along the run.
  `Run.departureRise_le_credits` (new, same file) gives the second term alone, with no premise.
  The rise is the open term of `churnTerm_le` and of `exitCarryBound`; the new theorems bound it from outside.
  `pathCredits_append` and `Run.pathCredits_append` (new, `Consensus/Proofs/Transition/EffectiveKept.lean`) split the increases of a path and of a run.
  `Run.departure_charge_site` moves from `DirectSafety/IntervalBounds.lean` to `Transition/DepartureQueue/Charges.lean`.
  `balance_le_pathCredits` moves from `DirectSafety.Apriori.Internal` to `EthLib.Consensus`, in `Transition/EffectiveKept.lean`.

- In Lean, `churnTerm_le` (new, `Consensus/Proofs/Transition/DepartureQueue/Window.lean`) bounds the stake behind the churn term of a justification step before Gloas, at the end of a run (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  The term is the stake of the validators active in the previous epoch and not in the current one, which all exit at the current epoch when the registry stays within the limit of the preset.
  A run from a state `x` from Electra bounds it by the validators already exiting there at `x`, a term per queue (one churn and one straddling call when the queue at `x` is before that epoch, the churn left there when it is at it, nothing after), and the rise of the charged effective balances (`Run.departureRise`, new).
  `Run.departureRise` reads any set of exit epochs, and `chargedRise` (`DirectSafety/ExitCarry.lean`) is now its window case, with the same value.
  `departure_charges_at_epoch_le` (new, `DepartureQueue/Window.lean`) bounds the charges of a run at one exit epoch, through `DepartureQueueTrace.epoch_le_weighted` (new, `DepartureQueue/Trace.lean`).
  `Run.exitingStake_le` (new, `DepartureQueue/Window.lean`) bounds the stake that exits at one epoch by those charges, and `Run.departure_origin_of_lt_glamsterdam` (new, `DepartureQueue/Charges.lean`) finds the charge of each exit.
  `Run.departureCharge_amount_le` (`DepartureQueue/Window.lean`) moves from a private lemma of `DirectSafety/ExitCarry.lean`, which reads it.
  No existing theorem statement changes; the body of `chargedRise` changes, not its value.

- In Lean, `keccak256Indifferentiable` (new, `Cryptography/Proofs/Hash/Keccak/SpongeTight.lean`) proves `Keccak256Indifferentiable`, which was a hypothesis.
  It states that Keccak-256 over a uniform permutation is indifferentiable from a random oracle.
  Its bound is the closed form of [Bertoni et al.](https://keccak.team/files/SpongeIndifferentiability.pdf), §4.3, equation (6).
  `indifferentiable_spongeHash_tight` (new, `Cryptography/Proofs/Sponge/TightIndifferentiability.lean`) gives every sponge the bound `spongeTightBound`, and `spongeTightBound_keccak256_le` (new) places it below `spongeBound 1088 512` for Keccak-256.
  `keccak256_realProb_le_spongeBound` (new) carries a random-oracle bound on Keccak-256 to the uniform permutation with the closed form.
  The proof charges a new state only for the used capacities (`usedC`, new, `Cryptography/Proofs/Sponge/Inv.lean`) and bounds the collisions with a product potential (`capPot`, new, `Cryptography/Proofs/Sponge/Potential.lean`).
  `sv_cap_inj`, `unrooted_ne_node`, `gEdge_snd_inj`, `node_inj`, `gEdge_fst_inj`, `lookup_all` and `lookup_swap_all` read new versions that assume no collision at a used capacity, such as `sv_cap_inj_of_not_usedCollision`.
  `chain_eq_of_path` reads `chain_eq_of_path_of_nodup`, and `combInv_fwd_rooted` reads `combCons_fwd_rooted`.
  `combInv_combHash` reads `combHash_spec`, and `prEvent_foldIdeal_diff_le` reads `prEvent_foldIdeal_diff_le_visRun`.
  `prEvent_real_le_ideal`, `prEvent_ideal_le_real` and `indifferentiable_spongeHash` read their `_of_diff_le` versions, and `keccak256_indifferentiable` reads `keccak256_indifferentiable_of_spongeHash`.
  The lemmas that they read are all new.
  `spongeBound_eq_ofReal` is now public.
  The statements of the existing theorems do not change.

- In Lean, `Evm.payCall_steps` (new, `Execution/Evm/Call/Instructions.lean`) states which charges a successful payment of a call makes (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  From Glamsterdam, CALL charges its extra price and memory, then the state gas of a new account, then the gas of the message.
  Any other call charges its extra price, the gas of the message and memory at once.
  `Evm.payCall_pays` (`Execution/Evm/Call/Instructions.lean`) reads it in place of unfolding the payment.
  `Evm.payCall_message` and `Evm.memory_payCall` (`Execution/Proofs/Evm/Call/Instructions.lean`), `Evm.staticStep_payCall` (`StaticStep.lean`), `Evm.state_payCall` (`Reads.lean`), `Evm.MeterRules.payCall_keeps` (`MeterSteps.lean`) and `Evm.payCall_gasHeld` (`LogsPaidSteps.lean`) read it in the same way.
  `Evm.payCall_moves` (`Execution/Proofs/Evm/OpTables/Messages.lean`) and `Evm.le_gasLeft_of_payCall` (`Covers.lean`) read it too.
  Four private proofs in `Execution/Proofs/Evm/Call/` (`ChildGas`, `NoninterferenceRun`, `Rebuild`, `SlotSurplusCalls`) read it as well.
  Their statements are unchanged.

- In Lean, `Node.newPayloadStep_with_blocks` (new, `Engine/Proofs/Node.lean`) states that a step of `engine_newPayload` changes only the known blocks of a node (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  Setting the blocks of the next node back to those of the node gives the node again.
  `Node.newPayloadStep_config` (`Engine/Proofs/Node.lean`) and the private `newPayloadStep_forkchoice` in `Engine/Proofs/Node/ReplayRuns.lean` read it in place of their own walk of the step.
  `Node.executeOn_with_blocks`, `Node.validateChain_with_blocks` and `Node.validateHead_with_blocks` (new, same file) state the same of a run, a validation and the validation of an update.
  `Node.validateChain_config`, `Node.validateHead_transition`, `Node.validateHead_forkchoice`, `Node.forkchoiceUpdatedStep_builds` and `Node.forkchoiceUpdatedStep_config` read them in place of their own walk.
  The statements of these readers do not change.

- In Lean, `StateBeforeOperationsRun.parentedStepOk` (new, `Consensus/Proofs/Transition/StateTransition.lean`) gives the state after the parent payload step of a block from its run.
  Before Gloas the step returns the input state; from Gloas it processes the parent payload.
  `stateBeforeOperations_eq_result` and the private proofs `block_floor`, `block_partialLedger` (`EffectiveFall.lean`) and `operationsInput_parented` (`Totality/RegistryLoadBlock.lean`) read it with no change to their statements.

- In Lean, `PowMod.pow_ne_natCast` (new, `Cryptography/Proofs/PowMod.lean`) states that `b` has no `k`-th root modulo a prime `p`, by the easy half of Euler's criterion (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  If `k` divides `p - 1`, `b` is nonzero modulo `p` and `b^((p - 1) / k) mod p` is not 1, then no `z` has `z^k = b`.
  `AltBn128.cube_ne_neg_three` (`Cryptography/Proofs/AltBn128/Order.lean`), `Secp256k1.cube_ne_neg_seven` (`Cryptography/Proofs/Secp256k1/Order.lean`) and `Bls.G1Rotation.not_dvd_of_nonresidue` (`Cryptography/Proofs/Bls/G1Rotation.lean`) read it in place of their own copy of the argument.
  Three private proofs in `Cryptography/Proofs/Bls/` (`Compress`, `Fp6`, `G2Validity`) read it too.
  `Bls.Fp.sq_ne_two` (new, `Cryptography/Proofs/Bls/FpZMod.lean`) reads it to state that 2 is not a square modulo the BLS prime.
  It replaces the private copies of that fact in `Fp12` and `Isogeny`.
  The statements of the other theorems do not change.

- In Lean, `Evm.createStepUsing_steps` (new, `Execution/Evm/Call/Create.lean`) states that a successful step of CREATE or CREATE2, with any handler, pops its operands, charges and runs the paid creation (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  It charges at least the base price of a creation and extends memory if needed.
  `Evm.genericCreateUsing_eq_ok` moves from `Execution/Proofs/Evm/Call/Create.lean` to `Execution/Evm/Call/Create.lean`, with an unchanged full name and statement, since the library proof `Evm.genericCreate_decreases` reads it.
  `Evm.createStep_decreases` (`Execution/Evm/Call/Create.lean`) reads the new lemma in place of unfolding the step.
  `Evm.createStepUsing_eq_ok` (`Execution/Proofs/Evm/Call/Create.lean`), `Evm.MeterRules.createStep_keeps` (`Execution/Proofs/Evm/Call/MeterSteps.lean`), `Evm.createStep_covers` (`Execution/Proofs/Evm/OpTables/Covers.lean`) and `Evm.createStep_follows` (`Execution/Proofs/Evm/OpTables/Messages.lean`) read it in the same way.
  Five private proofs in `Execution/Proofs/Evm/Call/` (`ChildGas`, `Halts`, `LogsPaid`, `NoninterferenceRun`, `SlotSurplusCalls`) read it too.
  Six of the ten proofs that unfolded the step split `genericCreateUsing` by hand, and now read the moved lemma in place of that split.
  They are `Evm.MeterRules.createStep_keeps`, `Evm.createStep_follows` and the private proofs of `ChildGas`, `Halts`, `LogsPaid` and `SlotSurplusCalls`.
  The statements of the theorems that contain them do not change.

- In Lean, `isActiveAt_of_getPendingAttestingIndices` (`Consensus/Proofs/Transition/Totality/FlagsActive.lean`) is now public, with an unchanged statement (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  It states that each signer of a pending attestation is active at the epoch of its slot.
  `PendingWellFormed.signer_active` reads it in place of a private copy of the same fact, which is removed.

- In Lean, the two facts on the pending attestations before Altair that the fast confirmation rule's rise bound of a Phase 0 epoch needs now hold (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PendingWellFormed.signer_active` and `Run.pending_signer_active` (new, `Consensus/Proofs/Transition/PendingIncluders.lean`) state that each signer of a list of pending attestations is active in the epoch of the list.
  `PendingIncluded` (new) says that each pending attestation was included at or before the latest block header, within one epoch of its slot, and that two included at one slot name one proposer; `Run.pendingIncluded` shows it along a run from a genesis state built from deposits.
  `PendingIncluded.includers_card_le` and `Run.includers_card_le` (new) bound the includers of each list by `2 * SLOTS_PER_EPOCH`.

- In Lean, `PinDrift.Internal.Step.slashed_activated_any_fork` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/HeaderSupplies.lean`) states that a key a step newly slashes was activated by the epoch of its start, at every fork from Altair, since a step appends no key with an assigned exit (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  With it no proof of the fast confirmation rule's pin drift bound reads the setting's premise `fork < .glamsterdam`.

- In Lean, each chain head of the Beacon API has the payload status that the source allows, and its optimistic flag reads its own node (part of [#3619](https://github.com/ethereum/EthLib/issues/3619)).
  `chainHeads_preGloas_full` (new, `Consensus/Proofs/BeaconApi/Debug.lean`) states that a chain head whose block is before Gloas is full, in a store of any fork.
  `chainHeads_ne_pending` (new) states that no chain head is pending.
  `chainHeads_flag` (new) states that the optimistic flag of a chain head is set exactly when its own node is optimistic.

- In Lean, `PinDrift.Internal.indexable_of_early` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) gives 64-bit registry positions before Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).

- In Lean, a step leaves the validators it appends with no assigned epoch at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `Step.new_validators_unassigned_any_fork` (new, `Consensus/Proofs/ForkChoice/BlockRuns.lean`) states it: from Gloas a block appends no validator.
  `advanceSlotAcross_new_validators_unassigned` (new, `Consensus/Proofs/Transition/RegistryLifecycle.lean`) states the slot case, which holds at every fork.
  The pin of the fast confirmation rule reads it where it read the before-Gloas form.

- In Lean, the proof that the departure charges of the counting branch of the fast confirmation rule's pin fit the reserve's queue window no longer reads the setting's premise that it is before Gloas; its Gloas case reads the exit and consolidation churns of EIP-8061 (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinTerms.exitChurnGloas` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) names the Gloas exit churn that `pinTerms` reads, with the same value; `pinTerms` reads the Gloas consolidation churn through `DirectSafety.Apriori.gloasConsolidationChurn`, also with the same value.

- In Lean, `Evm.messageInstruction_eq_some` (new, `Execution/Evm/Call/Create.lean`) states that the instruction of an opcode that may send a message is the step of a call or of a creation (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  It is `callStep kind` for some `kind`, or `createStep create2` for some `create2`.
  `Evm.orElse_eq_some` moves from `Execution/Evm/Interpreter.lean` to `Execution/Evm/Call/Create.lean`, with an unchanged full name and statement, since the new lemma reads it.
  Twenty-three places that case-split on that instruction now read it: `Evm.messageInstruction_decreases` (`Execution/Evm/Call/Create.lean`), and proofs in `Execution/Proofs/Evm/Call/` (`ChildGas`, `Create`, `Depth`, `Funded`, `Halts`, `LogsPaid`, `MeterSteps`, `MissingCode`, `NoncesFit`, `Noninterference`, `NoninterferenceRun`, `Rebuild`, `SimulatedLogsErase`, `SlotSurplusCalls`, `StateAborts`, `StateErrors`, `StaticMessage`, `StepRules`), `Execution/Proofs/Evm/Padding/Messages.lean` and `Execution/Proofs/Rpc/TraceGas.lean`.
  The statements of the theorems that contain them do not change.

- In Lean, `processPendingConsolidations_eq` (new, `Consensus/Proofs/Transition/Requests.lean`) states that a successful step of the pending consolidations runs one `passPendingConsolidations` at the next epoch over the whole queue (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  The queue keeps the part that the pass did not read, and the next epoch fits in 64 bits.
  `processPendingConsolidations_kept`, `processPendingConsolidations_proposerLookahead`, `processPendingConsolidations_pendingPartialWithdrawals`, `processPendingConsolidations_exitQueue` and `processPendingConsolidations_pass` (`Requests.lean`) read it instead of unfolding the step.
  `processPendingConsolidations_balance_le` (`ConsolidationWindow.lean`), `processPendingConsolidations_fields` (`Totality/PendingDeposits.lean`) and `sharedPotential_processPendingConsolidations` (`Totality/PotentialEpochSteps.lean`) read it too, instead of unfolding the step or rebuilding its result from its parts.
  `effectiveRise_le` (`EffectiveRise.lean`), `consolidation_transfer_bound` (`Consensus/Proofs/DirectSafety/BalanceSources.lean`) and `EpochBaseLaws.processPendingConsolidations` (`Invariants.lean`) read it in the same way.
  Their statements are unchanged.

- In Lean, `DirectSafety.Apriori.Internal.Run.contains_step_split_epoch` (new, `Consensus/Proofs/Transition/Trace.lean`) splits a run at one of its steps and bounds the step's input epoch by the run's end epoch, at every fork; the existing `Run.contains_step_facts` also bounds the step's fork before Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The pin drift reads it at each place that needs no fork bound.

- In Lean, from Gloas, under the flagged guard, the margin of the weak subjectivity period reads the flagged loss budget in place of the losses of the events (for [#1451](https://github.com/ethereum/EthLib/issues/1451)).
  `source_safety_of_weakSubjectivityPeriod_gloasEnvelope_of_guard` and `source_safety_of_weakSubjectivityPeriod_gloasEnvelope_mainnet_of_guard` (new, `Consensus/Proofs/DirectSafety/WeakSubjectivity.lean`) put `lossBudgetWith true` in the excess, with `gloasEnvelopeExcess_mono_loss` (new); the consolidation charge stays read from the events.

- In Lean, the losses that the source envelope charges to the unslashed keys active at the reference state fit the loss budget at every fork, also past Gloas, with the flagged budget (for [#1451](https://github.com/ethereum/EthLib/issues/1451), part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `lossCorrection_le_lossBudgetWith` and `lossCorrection_le_lossBudgetWith_of_guard` (new, `Consensus/Proofs/DirectSafety/LossBudgetFork.lean`) take a branch supported with the Gloas flag; `lossBudgetWith` (new) reads the flagged penalties and withdrawal budget, and `lossBudget_eq_lossBudgetWith_false` (new) equates the old budget with the flag off.
  `escapeDrop_le_floorWith` and `increment_lt_debits_of_escapesWith` (new, `LeakFloor.lean`) bound the escape drop of a key and the cost of an escape at every fork.
  `withdrawal_site_floor` (`Apriori/Ceiling.lean`) is now public; `windowPenaltiesWith_eq_false_of_pre` and `withdrawalBudgetWith_eq_false_of_pre` (new, `Apriori/PreElectraFlag.lean`) drop the flag before Electra.

- In Lean, from Gloas, two conflicting finalized checkpoints keep the margin of the weak subjectivity period less two thirds of an excess of the source envelope, at every later fork (for [#1451](https://github.com/ethereum/EthLib/issues/1451)).
  `source_safety_of_weakSubjectivityPeriod_gloasEnvelope` (new, `Consensus/Proofs/DirectSafety/WeakSubjectivity.lean`) reads the flagged source envelope of `source_safetyWith`; `sourceDriftWith_le_gloasEnvelope` (new) splits it into three weighted churns per epoch and `gloasEnvelopeExcess` (new), which charges the rate `gloasEnvelopeRate` (new, `2E + A + 3C` of the funded window) beyond them once per epoch, with the carries, the losses, the consolidation charge and the exit cohort as from Electra. `gloasExitCarryExcess` and `gloasEnvelopeExcess_mono_rate` (new) complete it.
  `gloasEnvelopeRate_sub_le_mainnet` (new) bounds that rate on mainnet by `9/65536` of the growth of the funded window over the total at `x`, plus six ether and 4 Gwei of rounding per epoch, and `source_safety_of_weakSubjectivityPeriod_gloasEnvelope_mainnet` (new) is the margin on mainnet with that bound. The a priori form `source_safety_of_weakSubjectivityPeriod_gloas` is unchanged.

- In Lean, the event route of the drift and accountable safety with the source envelope hold at every fork, also past Gloas, with the flagged envelope (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `derivedDrift_le_sourcesWith` (new, `Consensus/Proofs/DirectSafety/IntervalBounds.lean`) bounds the drift of a run by `sourceDriftWith gloas`, and `source_safetyWith` (new, `SourceSafety.lean`) reads both runs' envelopes there; the flag must be set from Gloas on, and a run from before Electra into Gloas assumes `GloasChurnOrder`. With the flag, each churn of the envelope is the larger of its Electra and Gloas envelopes, and the pending deposits are charged at `Apriori.activationChurnFor`, which bounds the activation churn of EIP-8061. `derivedDrift_le_sources` and `source_safety` are their wrappers with the flag off.
  `Run.deposit_credit_le_funding_any_fork` (new) drops the premise that the run ends before Gloas; `Run.deposit_credit_le_funding` is its wrapper, with that premise renamed `_early`. `blockBalanceReplay_no_consolidations`, `gloasBlockBalanceReplay_no_consolidations` and `Step.block_balanceEvents_no_consolidations` (new, `IntervalFunding.lean`) state that a block records no consolidation event.

- In Lean, the loss side of the event route of the drift holds at every fork, also past Gloas, a second step toward the source envelope past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `departure_charges_le_funded_windowWith` (new, `Consensus/Proofs/DirectSafety/IntervalBounds.lean`) bounds the departure charges of a run by the flagged exit window; with the flag off it is `departure_charges_le_funded_window`, and a run that crosses from before Electra into Gloas assumes `GloasChurnOrder`.
  `effectiveFall_le_keyLoss_any_fork`, `Run.consolidation_credits_le_pool_any_fork` and `Run.consolidation_credits_eq_debits_any_fork` (new, `IntervalBounds.lean` and `ConsolidationPool.lean`) drop the premise that the run ends before Gloas; the old theorems are their wrappers, with that premise renamed `_early`.

- In Lean, the source envelope of the drift has a flagged form whose churns hold at every fork from Electra, also past Gloas, a first step of the event route through Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `sourceDriftWith`, `exitWindowWith`, `activationWindowWith`, `depositChurnWindowWith`, `activeStakeWindowWith`, `depositWindowWith`, `exitRateWith`, `exitChurnRateWith`, `activationRateWith` and `consolidationRateWith` (new, `Consensus/Proofs/DirectSafety/SourceWindows.lean` and `IntervalBounds.lean`) take a flag; with it each churn is the larger of its Electra and Gloas envelopes (a window that starts before Electra charges the exit cap envelope `Apriori.exitCapFor`), and deposits read the activation churn of EIP-8061. Each has a `_false` bridge to the unflagged definition, which is unchanged; `activeStakeWindowWith_le_append` and `consolidationRateWith_mono` (new) give their monotonicity.
  `Apriori.activationChurnFor` (with `_false`, `_mono`, `_le_exitChurnFor`, `_false_le`), `depositChurnLimit_le_activationChurnFor` and `depositChurn_le_activationChurnFor_of_stages` (new, `GloasChurn.lean`) bound the deposit churn by the activation envelope; `funding_window_of_stepsWith` (new) bounds the active stake by the flagged window, and `funding_window_of_steps` moves to `SourceWindows.lean` with its statement unchanged.
  `Apriori.epoch_credits_data_of_altair` (new, `Apriori/Credits.lean`) states the epoch credit bounds of `epoch_credits_data` from Altair.

- In Lean, two conflicting finalized checkpoints keep the margin of the weak subjectivity period from Electra at every fork, also past Gloas, less two thirds of an a priori excess (for [#1451](https://github.com/ethereum/EthLib/issues/1451)).
  `source_safety_of_weakSubjectivityPeriod_gloas` (new, `Consensus/Proofs/DirectSafety/WeakSubjectivity.lean`) reads the a priori drift `forkDrift`, with the weighted churn of the period from Gloas and the balance churn before it; past Gloas it asks for at most `2^40` keys at the end of each run.
  `aprioriExcess` (new) is that drift less three churns per epoch of the window; while the guard holds it grows with the window, since the drift charges at least five exit churns and five consolidation churns per epoch, plus penalties and rounding.

- In Lean, plausible liveness of the beacon chain holds from Altair at every fork, past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `ForkContinuationConditions` (new, `Consensus/Proofs/PlausibleLiveness.lean`) are the conditions of the continuation without the premise that the state is before Gloas; from Gloas they ask that the registry has at most `2^40` keys. `ContinuationConditions.toFork` (new) turns the old conditions into them.
  `plausible_liveness_beaconWith` (new) takes the Gloas flag: the guard `aprioriGuardAtWith` and the margin `stakeMarginWith` read it, with the flag off every state of the continuation through `e + 2` must be before Gloas, and with it on the preset keeps the block roots of two epochs (`2 * SLOTS_PER_EPOCH ≤ SLOTS_PER_HISTORICAL_ROOT`).
  `plausible_liveness_beacon_fork` (new) takes the flag that the window sets, with the guard `forkGuardAt` and the margin `forkStakeMargin`, so it asks for no premise on the fork of the window; when the window reaches Gloas, the preset must keep the block roots of two epochs.
  `plausible_liveness_beacon` keeps its statement and follows from `plausible_liveness_beaconWith` with the flag off.

- In Lean, a window of empty slots through two epochs that stays before Gloas does not reach Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `reachesGloas_eq_false_of_slots` (new, `Consensus/Proofs/LivenessGloasReach.lean`) states that `reachesGloas config x (e + 1)` is false, for the epoch `e` of `x`, when the forks start in order, `x` is at the fork of its epoch with its latest block header at its slot or before, and every state that empty slots reach from `x` through epoch `e + 2` is before Gloas with a slot step that succeeds.
  `reachesGloas_eq_false_of_genesis` (new) states the same for a state reached from a genesis state, when Altair does not start at epoch zero.

- In Lean, the honest stake keeps two thirds through a window at every fork, past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `stakeMarginWith` (new, `Consensus/Proofs/StakeMovement.lean`) is twice the a priori drift with the Gloas flag plus twice the slashed headroom, and `forkStakeMargin` (new) takes the flag that the window sets; `stakeMargin` is the margin with the flag off (`stakeMargin_eq_stakeMarginWith_false`, new).
  `quorum_of_stakeMarginWith`, `quorum_without_slot_of_stakeMarginWith` (new, `Consensus/Proofs/SlotCommitteeStake.lean`) and `exists_counted_quorumWith` (new, `Consensus/Proofs/PlausibleLivenessSteps.lean`) state `quorum_of_stakeMargin`, `quorum_without_slot_of_stakeMargin` and `exists_counted_quorum` with the flag; with the flag off the state must be before Gloas, and from Gloas its registry must have at most `2^40` keys.
  `quorum_of_forkStakeMargin`, `quorum_without_slot_of_forkStakeMargin` and `exists_counted_quorum_fork` (new) take the guard `forkGuardAt` and the margin `forkStakeMargin`, so they ask for no fork, only that registry room.
  `activeStake_le_add_referenceGain_any_fork` (new) states `activeStake_le_add_referenceGain` without its fork premise, which it never needed.
  Each previous name keeps its statement and follows from its new form.

- In Lean, before Electra the departure charges of a run number at most the count churn of a window (for [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `pre_electra_charges_count_le_window` (new, `Consensus/Proofs/Transition/DepartureQueue/PreElectra.lean`) bounds the charges whose exit epoch is at most `high` by the epochs of the window times the larger of one and the count churn of `bound` keys; `pre_electra_charges_le_window` now reads its amount bound from the same count.

- In Lean, the a priori drift bound holds at every fork, past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `stateDrift_le_driftWith`, `derivedDrift_le_driftWith` and `AccountableOrHashEvidence.aprioriWith` (new, `Consensus/Proofs/DirectSafety/AprioriFork.lean`) state `stateDrift_le_drift`, `derivedDrift_le_drift` and `AccountableOrHashEvidence.apriori` with the Gloas flag `gloas`: each end before Gloas when the flag is off, and from Gloas at most `2^40` keys at each end; the drift and the guard are read with the flag.
  `stateDrift_le_forkDrift`, `derivedDrift_le_forkDrift` and `AccountableOrHashEvidence.aprioriFork` (new) take the flag that the window sets, so they ask for no fork at all, only that registry room: the drifts are at most `forkDrift x high` under `forkGuardAt config x high`.

- In Lean, the drift of a branch from genesis is at most the a priori drift with the Gloas flag, on a supported branch with that flag, so also past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `StateProducerWith` (new, `Consensus/Proofs/DirectSafety/Apriori/Contracts/Producers.lean`) states that on `SupportedWith gloas` the drift `stateDrift x y` is at most `driftWith gloas x high`, and `stateProducer_provedWith` (new, `Apriori/BlockFold.lean`) proves it for either flag; `gainWithoutPreviousOnly_le_gainBudgetWith` (new) bounds the gain by the flagged gain budget.
  `aprioriGuardAtWith_iff_false_of_pre`, `driftWith_eq_false_of_pre` and `gainBudgetWith_eq_false_of_pre` (new, `Apriori/PreElectraFlag.lean`) state that before Electra the guard, the drift and the gain budget do not depend on the flag, and `SupportedWith.toFalse_of_pre` (new, `Apriori/Assembly.lean`) turns a supported branch from before Electra into one with the flag off.
  `CommonLedgerWith`, `DerivedProducerWith`, `SelectedReleaseProducerWith` (new, `Apriori/Contracts/Producers.lean`), `SelectedInputsWith` (new, `Apriori/Assembly.lean`), `CumulativeFundingWith` and `SelectedCapacityWith` (new, `Apriori/Ownership.lean`) are the contracts on `SupportedWith gloas`; `StateProducerWith.toStateProducer`, `CommonLedgerWith.toCommonLedger`, `SelectedInputsWith.toSelectedInputs` and `SelectedReleaseProducerWith.toSelectedReleaseProducer` give the old contracts at `gloas = false`, and `SelectedInputs.toWith` and `SelectedReleaseProducer.toWith` the converse.
  `commonLedger_provedWith`, `stateProducer_of_ledgerWith`, `gainWithoutPreviousOnly_le_gainBudgetWith_of`, `gainWithoutPreviousOnly_le_gainBudgetWith_of_block`, `stateProducer_of_blockWith`, `depositExits_provedWith`, `oldBoundary_leWith`, `selected_call_commonLedgerWith`, `derivedProducer_of_stateWith`, `selected_capacityWith`, `cumulativeFunding_boundWith`, `total_le_of_read`, `RoundLedgerWith.sourceFalling_of_firstDown`, `ReservedReplay.fresh_source_round_boundWith` and `ReservedReplay.release_roundingWith` (new) are its steps.
  `recent_inactive_same_epoch_any_fork` (new, `DirectSafety/Cohorts.lean`), `run_queue_provenance_any_fork` (new, `Apriori/Reserved/Epoch.lean`), `consolidationSite_epoch_total_any_fork` (new, `Transition/DepartureQueue/Sites.lean`) and `endpointDemand_of_reserveCut_any_fork` (new) drop the premise that the branch ends before Gloas, and `mem_boundary_iff_of_indexable` (new, `DirectSafety/ChurnBounds.lean`) takes a registry with 64-bit positions in its place.
  `depositStages_total_eq` (new, `DirectSafety/IntervalFunding.lean`) states that the deposit stages of an epoch keep the total active balance, and `depositChurn_le_exitChurnFor_of_stages` (new, `DirectSafety/GloasChurn.lean`) bounds the deposit churn by the exit churn with the flag.
  The contracts, `stateProducer_provedWith` and their steps are in the namespace `DirectSafety.Apriori.Internal`; the public theorems of `DirectSafety/Apriori.lean` are unchanged.
  Each previous name keeps its statement and follows from its new form.

- In Lean, the Beacon API events `light_client_finality_update` and `light_client_optimistic_update` have a content rule.
  `finalityUpdateEvent` and `optimisticUpdateEvent` (new, `Consensus/BeaconApi/LightClient.lean`) compare the latest update that the node knows before and after a change, each of its own fork.
  An event comes when the finality or the optimistic update of the latest update changes, and carries the answer of its endpoint.
  `finalityUpdateEvent_eq_none_iff` and `optimisticUpdateEvent_eq_none_iff` (new, `Consensus/Proofs/BeaconApi/LightClient.lean`) state when no event comes.
  `finalityUpdateEvent_spec` and `optimisticUpdateEvent_spec` (new) show that an event carries the update of the latest update, with the version of its fork.
  `finalityUpdateEvent_version` and `optimisticUpdateEvent_version` (new) show that this is the fork of the epoch of its attested header, when the update passes the check of its fork.
  `finalityUpdateEvent_ne_error` and `optimisticUpdateEvent_ne_error` (new) show that the events never fail.
  `checkUpdateFork_fork` (new) states that an update that passes the check of its fork has the fork of the epoch of its attested header.

- In Lean, the guard of the a priori drift bound holds for every shorter window from the same state, and under the guard of the longer window the a priori drift grows with the end of the window (for [#2059](https://github.com/ethereum/EthLib/issues/2059)).
  `aprioriGuardAtWith_anti` and `driftWith_mono` (new, `Consensus/Proofs/DirectSafety/Apriori/BoundMono.lean`) state this for either value of the Gloas flag, and `aprioriGuardAt_anti` and `drift_mono` (new) without Gloas: for `high ≤ high'`, the guard at `high'` gives the guard at `high`, and then the drift at `high` is at most the drift at `high'`.

- In Lean, the new-cohort allocation of a branch from Electra and the scheduled boundary of a branch hold on a supported branch with the Gloas flag, so also past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `NewCohortAllocationWith` (new, `Consensus/Proofs/DirectSafety/Apriori/Contracts/Cohorts.lean`) is the new-cohort allocation on `RoundLedgerWith gloas`, with the budgets read with the flag, and `newCohortAllocation_electraWith` (new, `Apriori/Assembly.lean`) builds it on `SupportedWith gloas`.
  `NewCohortCuts.retained_debit_regimeWith`, `NewCohortCuts.stopped_debit_regimeWith`, `NewCohortCuts.ledger_budget_of_ceilingWith` (new, `Apriori/Contracts/Cohorts.lean`), `NewCohortCuts.debit_budget_of_penaltiesWith`, `NewCohortCuts.allocation_electra_of_ceilingWith` (new, `Apriori/Contracts/Producers.lean`) and `NewCohortAllocationWith.loss_boundary_bound` (new) are its steps; `NewCohortCuts.debit_budget_of_penaltiesWith` and `NewCohortCuts.allocation_electra_of_ceilingWith` take the bound on the window penalties as a hypothesis, in place of a penalty producer.
  `ScheduledBoundaryProducerWith` (new, `Apriori/Contracts/Producers.lean`) is the scheduled-boundary contract on `SupportedWith gloas`, and `scheduledBoundaryProducerWith` (new, `Apriori/Common.lean`) proves it; `nonreference_boundary_leWith` (new) bounds the boundary gain by the flagged edge load and gain budget.
  `activeKey_iff_of_indexable` (new, `DirectSafety/IntervalBounds.lean`), `NewCohortCuts.exists_of_indexable`, `NewCohortCuts.charged_cohort_of_indexable`, `commonSlashed_le_commonReserve_of_indexable` and `Stop.selected_charge_loss_of_small` (new) replace the premise that a state is before Gloas by a registry with 64-bit positions, or from Gloas at most `2^40` keys.
  Each previous name keeps its statement and follows from its new form.

- In Lean, the round ledger of a branch from Electra holds on a supported branch with the Gloas flag, so also past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `RoundLedgerWith` (new, `Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`) is the round ledger with every budget read with the flag `gloas`, and `LedgerCuts.roundLedger_closed_electraWith` (new, `Apriori/Penalties.lean`) builds it on `SupportedWith gloas`; `LedgerCuts.roundLedger_regimeWith`, `LedgerCuts.roundLedger_electraWith` and `regime_of_supportedWith` (new, `Apriori/Contracts/Cohorts.lean`) are its steps.
  `run_partial_paid_card_le_any_fork` (new, `DepartureQueue/PartialFunding.lean`) counts the keys paid a partial withdrawal at every fork from Electra, given a registry that each step can index; from Gloas a block pays at most one sweep, and nothing after a parent without its payload. `partialCost_key` (new) is the partial cost of one key before Gloas, which the fast confirmation rule's pin drift now reads in place of its own copy.
  `run_partials_le_paid_of_endpoint_floorOn`, `firstUpdate_of_slot_replay_any_fork`, `initial_active_carrier_card_le_any_fork` and `penalties_monotoneWith` (new) are the forms these steps read; `run_steps_indexable` is now public.
  Each previous name keeps its statement and follows from its new form.

- In Lean, a run has no consolidation event before Electra.
  `Run.consolidation_event_electra` (new, `Consensus/Proofs/DirectSafety/IntervalBounds.lean`) states that a consolidation event of a run starts at Electra or later, and `Run.no_consolidation_event_before_electra` (new) that a run that ends before Electra has none.

- In Lean, the stake floor of a branch from Electra holds on a supported branch with the Gloas flag, so also past Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `floor_all_runs_electraWith` (new, `Consensus/Proofs/DirectSafety/Apriori/Penalties.lean`) takes the flag `gloas` and the guard read with it; at every state `u` of the window with `gloas = false → u.fork < .glamsterdam` and, from Gloas, at most `2^40` keys, the total active balance is at least `stakeFloorAtWith config gloas x high` at its epoch.
  `floorProducer_provedWith`, `penaltyProducer_electraWith`, `issuance_electraWith` and `ceilingFloor_electraWith` (new) state the producers on `SupportedWith gloas`, and `floor_by_epoch_inductionWith` (new) is the epoch induction of the floor for any condition on states and either flag; `FloorProducerWith` (new, `Apriori/Contracts/Producers.lean`) is `FloorProducer` on `SupportedWith gloas`, and `FloorProducerWith.toFloorProducer` gives the old one with the flag off.
  `activeStake_le_ceilingOn`, `activeStake_prefix_witnessOn` (new, `Apriori/Ceiling.lean`), `stepTotal_le_ceilingOn` and `stopped_joint_budget_of_ceilingOn` (new, `Apriori/Contracts/Ledger.lean`) ask for the floor only at the states `u` that lead to the end `y` of the branch: the floor callback also receives a run from `u` to `y`.
  `segment_events_cases_any_fork`, `run_cuts_of_additive_any_fork`, `run_cuts_le_any_fork`, `no_crossing_of_regime_any_fork` and `window_split` (new) drop the premise that the branch ends before Gloas.
  Also, `segment_events_cases_any_fork` drops the conjunct `u.fork < .glamsterdam` from its conclusion, `run_cuts_of_additive_any_fork` asks the cost to add only on runs that reach the end of the branch, and `window_split` drops the bound on the departure charges of the rest, which `window_cut` still states.
  Each previous name keeps its statement and follows from its new form.

- In Lean, the partial withdrawal funding and the joint departure budget of a branch hold at every fork from Electra (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `PartialCostGloas` (new, `Consensus/Proofs/DirectSafety/DepartureQueue/PartialFunding.lean`) is what a cost of balance events pays from Gloas: nothing after a parent without its payload, and at most the selected entries read after the builders after a full parent; `partialCostGloas_all` and `partialCostGloas_key` prove it for the partial debits of all keys and of one key.
  `run_partial_queue_net_any_fork`, `run_partial_queue_trace_any_fork` and `run_joint_partial_window_cap` (new) state `run_partial_queue_net`, `run_partial_queue_trace` and `run_joint_partial_window` at every fork: the net form given `PartialCostGloas` from Gloas, the trace with the flag `gloas` set, and the window with an exit cap that each step's exit churn stays within; each takes a registry that each step can index.
  `exitChurnLimit_total_any_fork` (new, `DirectSafety/IntervalFunding.lean`), `consolidationChurnLimit_total_any_fork` and `slot_events_no_withdrawals_any_fork` (new, `PartialFunding.lean`) drop the premise that the fork is before Gloas.
  `Apriori.Internal.run_partials_le_paid_of_endpoint_floorWith` and `Apriori.Internal.stopped_joint_budget_of_ceilingWith` (new, `Apriori/Contracts/Ledger.lean`) take the flag `gloas` with `gloas = false → y.fork < .glamsterdam`, and read the guard, the ceiling, the floor, the allowance and the budgets with that flag.
  Each previous name keeps its statement and follows from its new form.

- In Lean, the departure charges of a run exit at least the seed lookahead after the next epoch at every fork before Gloas, not only from Electra.
  `DirectSafety.Run.departureCharges_epoch_ge_start_of_lt_glamsterdam` (new, `Consensus/Proofs/Transition/DepartureQueue/Sites.lean`) states it with no premise on the first fork; `Run.departureCharges_epoch_ge_start` keeps its statement, whose Electra premise is now unused, and follows from it.

- In Lean, `Internal.otherCredit_le_allowanceAtWith_electra` (new, `Consensus/Proofs/DirectSafety/Apriori/Whistleblower.lean`) bounds the other funding credits by the allowance read at `x`, `whistleblowerAllowanceAtWith (config := config) gloas x high`, from Electra at every later fork.
  It takes a flag `gloas` with `gloas = false → y.fork < .glamsterdam`, and the guard, the issuance envelope and the exit flow with that flag.
  `Internal.otherCredit_le_allowanceAt_electra` keeps its statement, as the instance with `gloas = false`.

- In Lean, `payloadAttributesEventOfHead` and `payloadAttributesEventOfHeadGloas` (`Engine/BeaconApiEvents.lean`) give the content of the `payload_attributes` event from the state of the head: `proposalState` advances it to the slot of the proposal, and the event is that of the proposer on the state reached (`proposerPayloadAttributesEvent`, `proposerPayloadAttributesEventGloas`, which the C exports now call).
  `payloadAttributesEventOfHead_withdrawals_of_last` (`Engine/Proofs/BeaconApiEvents.lean`) shows that on a head at the last slot of an epoch the withdrawals of the event are read after the epoch transition, and `payloadAttributesEventOfHeadGloas_withdrawals` states them from Gloas, on the full and the empty parent.

- In Lean, `Execution.finalized_ancestor_of_heads_or_apriori` and `Execution.observedRestart_covers_or_apriori` (`Consensus/Proofs/ForkChoice/FastConfirmation/AnchorApriori.lean`) state the safety of the finalized fallback and of the restart from the observed justified block before Gloas, with `AnchorAprioriEvidence` in place of the cross-store evidence: twice the a priori drift of the anchor stays explicit in the bound.
  They add `CapOrder`, `MaxEffectiveBalancesAligned`, two slots per epoch and a fork before Gloas, and the evidence is informative only where the guard of the drift holds (part of [#2059](https://github.com/ethereum/EthLib/issues/2059)).

- In Lean, `AnchorAprioriEvidence` (`Consensus/Proofs/ForkChoice/FastConfirmation/AnchorApriori.lean`) is the a priori form of the fast-confirmation evidence alternatives: two runs from the anchor to held states bound the unslashed active stake `U` at the anchor by the stake `A` that the runs make accountable, `U ≤ 3 * A + 2 * drift anchor (max horizon (anchorEpoch - 1))` at the anchor, or hash evidence; it is informative only when the guard of the drift holds at the later of the horizon and `anchorEpoch - 1`.
  `CrossStoreDirectSafetyEvidence.apriori`, `CrossStoreJustifiedEvidence.apriori`, `HistoricalDirectSafetyEvidence.apriori` and `HeldStateFinalityEvidence.apriori` derive it before Gloas, and `Execution.heldJustified_epoch_le_horizon` bounds a held state's justified epoch by the horizon (part of [#2059](https://github.com/ethereum/EthLib/issues/2059)).

- In Lean, `AccountableOrHashEvidence.apriori_of_any` (`Consensus/Proofs/DirectSafety/Apriori.lean`) reads direct-safety evidence from any state `x` through the a priori drift, with no premise on the epoch of `x`: the drift is read at the later of the evidence's epoch and the epoch before that of `x`.
  It rests on `derivedDrift_mono` (`Consensus/Proofs/DirectSafety/Drift.lean`), by which the observed drift grows with the horizon, and `AccountableOrHashEvidence.mono` (`Consensus/Proofs/DirectSafety/Safety.lean`), by which the evidence up to an epoch holds up to any later epoch (part of [#2059](https://github.com/ethereum/EthLib/issues/2059)).

- In Lean, `slashedRiseCorrection_le_budget` and `slashedRiseCorrection_le_budget_of_guard` (`Consensus/Proofs/DirectSafety/SlashedRise.lean`) state that for a run from genesis that ends within the seed lookahead of `x`, the effective balances active and slashed at `y` rise over `x` by at most `slashedRiseBudget x high`, read at `x` alone.
  The budget is the room below the largest effective balance of the fork of `x` (`drawCap`), over the validators of `x` that activate by epoch `high + 1` and have not exited.
  It is crude: from Electra that room is below `MAX_EFFECTIVE_BALANCE_ELECTRA`, far above the active stake, so the reserve is useful only before Electra.
  `runSlashedRiseWithin_of_room` (`Consensus/Proofs/ForkChoice/FastConfirmation/MarginSlashedRise.lean`) discharges the fast-confirmation assumption `RunSlashedRiseWithin` with it, and `runDriftReserve_of_guard_of_room` gives the margin drift reserve before Gloas with no assumption beyond the guard, a seed lookahead of at least four and the run from genesis.

- In Lean, `departure_charges_le_window_from_cap` (`Consensus/Proofs/Transition/DepartureQueue/Window.lean`) states the bound of `departure_charges_le_window_from` at every fork, with the exit churn cap `exitCap` in place of `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
  It assumes 64-bit registry positions where each step starts, and from Electra an exit churn of at most `exitCap` there.
  When the run crosses from before Electra into Gloas, it also assumes `GloasChurnOrder`, which orders the churn constants.
  If the Electra, Fulu and Gloas fork epochs are equal, one slot makes that crossing, and the queues then carry Electra churn.
  `GloasChurnOrder.mainnet` and `GloasChurnOrder.minimal` give it for both configurations.
  `departure_charges_le_window_from` is now its instance before Gloas.
  `exitChurnLimit_le_of_forks` and `consolidationChurnLimit_le_of_forks` (same file) state that a churn of the same total does not drop at a later fork; across the Gloas fork they assume `GloasChurnOrder`.
  `consolidationSite_rate_any_fork` (`Consensus/Proofs/Transition/DepartureQueue/Sites.lean`) states `consolidationSite_rate` with no premise on the fork.

- In Lean, `pinGuardAt` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Band.lean`) is the a priori guard plus, before Electra, a ratio of the stake ceiling with the previous-only stake to the floor; `PinDrift.Internal.ratio_of_pinGuard` holds at every fork where the guard can hold, and `stakeCeilingAt_mono` now holds at every fork with no premise (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).

- In Lean, `Execution.segmentMembers_cover_of_run` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCallStep.lean`) states the cover of a one-confirmed segment of a call's head chain from the premises of the run of calls that `callInvariant_of_run` reads, without the calls' obligations, and the segment's premises, with `MemberObligations` for its members (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).

- In Lean, `extcodesizeStep_of_gasLeft_lt`, `extcodesizeStep_paid`, `extcodecopyStep_of_gasLeft_lt` and `extcodecopyStep_paid` (`Execution/Proofs/Evm/ExternalCodeReads.lean`) state when EXTCODESIZE and EXTCODECOPY read their address from Glamsterdam.
  The price is the access plus a warm access, and for EXTCODECOPY also the copy and the growth of memory.
  Below that price, the step fails out of gas before the read, so the block access list does not gain the address.
  A step that completes has taken exactly that price from the execution gas left, and has recorded the read.

- In Lean, `sstore_write_net`, `sstore_clear_net`, `sstore_net` and `sstore_state_net` (`Execution/Proofs/Evm/Instructions/StorageNetMetering.lean`) state the net metering of SSTORE by EIP-8038, over any list of writes of one transaction to one slot.
  From Glamsterdam, net of their accesses and of the refunds of restoring writes, the writes pay the write price once when the last value differs from the original value.
  The state gas nets to one new slot when a zero slot ends nonzero.
  From Istanbul, the refund to clear a slot nets to one refund when a nonzero slot ends at zero.
  The writes are those that stay: the writes of a frame that reverts are out of scope.

- In Lean, `runBalanceRiseWithin_of_gainBudget` (`Consensus/Proofs/ForkChoice/FastConfirmation/MarginRise.lean`) states that before Gloas, under the direct-safety guard at the source, the unslashed effective rise of every run within four epochs is at most `gainBudget` read at the source, for the window through four epochs after it.
  `runDriftReserve_of_guard` (same file) gives the margin drift reserve from the guard, with `runFallWithin_of_drift` for the fall; it keeps the new assumption `RunSlashedRiseWithin`, which `runSlashedRiseWithin_of_room` discharges.

- In Lean, `riseCorrection_le_gainBudget` and `riseCorrection_le_gainBudget_of_guard` (`Consensus/Proofs/DirectSafety/RiseBudget.lean`) state that on a supported branch the effective balances active and unslashed at `y` rise over `x` by at most the a priori gain budget `gainBudget x high`, read at `x` alone.
  `riseCorrection x y` sums that rise position by position, a fall counting zero, with joiners included.
  Positions slashed at `y` are not counted: the gain budget does not cover them.

- In Lean, `ceilingFloor` (`Consensus/Proofs/DirectSafety/CeilingFloor.lean`) states the stake ceiling and floor of a supported branch at every fork before Gloas, without the Electra premise of `ceilingFloor_electra`.
  The stake active at the previous epoch of `y` is bounded by the ceiling plus `previousOnlyStake x`: before Electra, keys active at the epoch before `x` that exit at the epoch of `x` lie outside the count path.
  `pre_previous_ceiling` states that bound before Electra.

- In Lean, `increment_le_ceiling_of_guard` (`Consensus/Proofs/DirectSafety/CeilingFloor.lean`) states that under the a priori guard one effective-balance increment is at most the first stake ceiling of the window, with no premise on the fork.
  It joins `ceiling_unit_of_guard`, which needs Electra, and the pre-Electra case of `pre_increment_le_ceiling`, which needs a supported branch.

- In Lean, `gainWithoutPreviousOnly_le_gainBudget` (`Consensus/Proofs/DirectSafety/Apriori/BlockFold.lean`) states that on a supported branch the gain outside the initial previous-only keys fits `gainBudget x high`.
  `gainWithoutPreviousOnly_le_gainBudget_of` (`Assembly.lean`) and `gainWithoutPreviousOnly_le_gainBudget_of_block` (`SlotReplay.lean`) state it from the inputs of the release and from the block replay.
  `pre_meb_count_le_ceiling` and `pre_validator_cap` (`Penalties.lean`) become public, with their statements unchanged.

- In Lean, `FloorTrace.event_any_fork` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) charges a non-slashing event of a step to the floor account of a key at every fork.
  From Gloas it assumes that the registry at the end of the step holds at most `2^40` validators, so that no validator index carries the builder flag; `SOUNDNESS.md` shows why.
  `FloorTrace.event` keeps its statement and follows from it before Gloas.
  `getExpectedWithdrawals_sweep_floor_gloas` (`Consensus/Proofs/Transition/BalanceCappedWithdrawals.lean`) gives the floor of the withdrawals from Gloas, with the queued partial withdrawals read as with no prior withdrawals.
  `processParentExecutionPayload_withdrawableLate` (`Consensus/Proofs/Transition/PendingConsolidations.lean`) states that the payload of the parent keeps each withdrawable epoch or sets it after the current epoch.

- In Lean, `funding_block_gloas` and `funding_block_extra_gloas` (`Consensus/Proofs/DirectSafety/FundingBlock.lean`) state that a block from Gloas raises the funded stake plus the deposit carry by at most the funding credits of its replay.
  The payload of the parent runs first, and its switches only lower balances (`consolidationRequest_balance`, new and public, formerly a private lemma of `IntervalBounds.lean`).
  `funding_block_events_gloas` (`IntervalFunding.lean`) states that the deposit events of such a block carry no credit.

- In Lean, `PaymentFacts.builderWithdrawalsInside` (`Consensus/Proofs/Transition/PaymentReleaseRun.lean`) shows that each queued builder withdrawal names a builder of the registry.
  `QueuedWithdrawalsFunded` (`Consensus/Proofs/Transition/BuilderDebt.lean`) says that each queued builder withdrawal has a positive amount, and `PaymentFacts` holds it as the field `queued`.
  `openWithdrawal_amount_pos` and `PaymentStep.queuedFunded` show that each step queues only withdrawals of positive amounts.
  `builderIndex_lt_of_balance_pos` shows that an index with a positive balance names a builder of the registry.
  `withdrawal_builderIndex_lt_of_covered` reads it for a queued withdrawal of a positive amount, when each balance covers its debt, and `BuilderDebtCovered.builderWithdrawalsInside` for every queued withdrawal.
  `processUpgrades_fromGloas` (`Consensus/Proofs/Transition/BuilderDebtBlock.lean`) shows that the upgrades due at a slot keep a property of the states from Gloas that the upgrades to Gloas and to Heze keep.
  In `Consensus/Proofs/Transition/PaymentFactsRun.lean`, `ForkedPaymentFacts` states the facts on the payments for a state of any fork, and `ForkedPaymentFacts.processUpgrades` and `ForkedPaymentFacts.advanceSlotAcross` carry them across the upgrades due at a slot and across one slot.
  `ForkedPaymentFacts.chainStep` carries them across one step of a chain, with the upgrades to Gloas and to Heze.
  `Run.paymentFacts` gives them for the last state of a run from genesis, and `reachable_builderWithdrawalsInside` states the bound on the builder index there.
  `ChainStep.buildersGrowAcross` shows that a step of a chain never shrinks the registry of builders, across forks.
  The run-level theorems take a positive payment quorum and at least two slots in an epoch.
  Each registry of the last state must hold at most 2^40 entries.

- In Lean, `epoch_lt_gloas_of_run` (`Consensus/Proofs/Transition/DepartureQueue/Window.lean`) states that a run from before Gloas that reaches Gloas starts before the Gloas fork epoch and ends at or after it.
  `fork_lt_glamsterdam_of_not_reachesGloas` (`Consensus/Proofs/DirectSafety/Apriori/Bound.lean`) follows: a run from `x` whose end lies in the window through `high + 1` ends before Gloas when `reachesGloas config x high` is false.
  `queueCarry_le_of_tail` (`Window.lean`) bounds the capacity left in each departure queue at the end of a run from Electra, at every fork, by the larger of its capacity at the start and a cap on the churn of the run.

- In Lean, `Consensus/Proofs/PayloadTimeliness.lean` shows that when a balance-weighted selection succeeds, a selection of fewer validators from the same state, candidates, seed and shuffle flag draws its first ones: `balanceWeightedSearch_take` and `computeBalanceWeightedSelection_take`.

- In Lean, `isValidIndexedAttestation_total` (`Consensus/Proofs/Transition/AttesterSlashingEpoch.lean`) states that an indexed attestation whose indices each name a validator is checked without error, at every fork and for every target epoch.
  `indicesWellShaped` names the shape that the check asks of the indices, and `isValidIndexedAttestation_of_indicesWellShaped_eq_false` states that indices of another shape make it false.
  `validateAttesterSlashingCheapFirst` (`Consensus/Proofs/Gossip/AttesterSlashingOrder.lean`) runs the ranges, the index shape and the slashable validator of the attester slashing topic before either validity check.
  `validateAttesterSlashingCheapFirst_withoutReason` states that it accepts, ignores and rejects the same messages as the topic, with the same errors, when the reasons of the outcomes are dropped.
  No rule changes.

- In Lean, `EthLib.Execution.Evm.processMessage_of_disablePrecompiles` (`Execution/Proofs/Evm/Call/MessageCall.lean`) states that a message to a precompile address with precompiles off ends with no error, no output and the gas meter it started with, whatever code it carries.
  So a delegation of [EIP-7702](https://eips.ethereum.org/EIPS/eip-7702#delegation-indicator) to a precompile address runs empty code, even when the state holds code at that address.
  `precompileAddress_of_precompiles` (same file) names the precompile that the transaction maps a code address to.
  `processMessage_callMessage_of_delegatedPrecompile` (`Execution/Proofs/Evm/Call/Instructions.lean`) states it for the message of a call whose callee delegates to an address that the transaction maps to a precompile.
  `processMessageCall_of_delegatedPrecompile` (`Execution/Proofs/Transactions/PrecompileDelegation.lean`) states it from Pectra for a call transaction whose recipient delegates to such an address: it ends with no error and no output.

- In Lean, `BuilderConfigSetting.resolve_eq_ok` (`Consensus/Proofs/KeymanagerApi/BuilderConfig.lean`) states each term of a builder configuration that the Keymanager API resolves, as [`builder_entry.yaml`](https://github.com/ethereum/keymanager-APIs/blob/2d8a02843cbf91f7ebc6274bf68a89b908019130/types/builder_entry.yaml) defines it.
  A floor or a weight is the entry's own, else the default of the key, else that of the client.
  A cap on the execution payment is the entry's own, else that of the client.
  `mapM_ok_of_mem_zip` (`Base/Proofs/MapM.lean`) sends each input of a successful map to the output in the same place.
  No rule changes.

- In Lean, `Totality/Departures.lean` counts the validators that leave the active set, and bounds the weight of the flags by that count (part of [#2601](https://github.com/ethereum/EthLib/issues/2601)).
  - `departingAt state epoch` counts the positions active at the epoch before and not at the epoch, and `departedSince state first` sums it over the epochs from a first one to the one before the current epoch.
  - A position leaves at most once: `sum_departingAt_le_size` and `departedSince_add_departingAt_le_size` bound these counts by the registry size.
  - A step that keeps activity up to a bound keeps the count at each epoch up to it, keeps `departedSince` within an epoch, and on a step into the next epoch adds those who leave at the epoch it ends (`departingAt_of_activeKept`, `departedSince_of_activeKept`, `departedSince_of_next`).
  - `activeBalanceAt_previous_le` bounds the active balance of the previous epoch by the current one plus the largest cap for each validator that leaves.
  - `flagRewardWeight_le_departing` bounds the weight of the flags by `attestationWeightBound`, which grows as the root of the budget, plus `Preset.departureWeight` for each validator that leaves at the current epoch.
    It needs flags only at active validators and effective balances within their caps, but no bound on the exit churn.

- In Lean, `ConfirmedCalls.segmentMembers_cover` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCalls.lean`) covers a one-confirmed segment of a call's head chain whose base is of the epoch before the call's or a later one, not only the walk that the call accepts (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Each member of the segment passes the call's one-confirmation test, and the segment's base covers honest heads from the call on.
  Then every up-to-date honest head descends from each member up to the horizon, or two honest stores collide, or accountable-safety evidence holds.
  It also assumes each member's obligations and viability and a block at or below the base, of the epoch before the call's or a later one, that covers honest heads from the start of the call's epoch; SOUNDNESS.md lists them.
  `ConfirmedCalls.walkMembers_cover` keeps its statement and is now this theorem for the call's walk.

- In Lean, the fast confirmation rule's pin drift gains facts on block deposits before Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.effective_le_max_pre` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/BalanceBounds.lean`) states that a key's effective balance at a state reached from genesis is at most `MAX_EFFECTIVE_BALANCE` there, for a preset whose caps are in order.
  `PinDrift.Internal.effective_cut_pre` then cuts the deposits in any bound on that effective balance to `MAX_EFFECTIVE_BALANCE`, since a deposit's amount has no bound before Electra.
  `PinDrift.Internal.step_block_deposit_keys_pre` and `PinDrift.Internal.run_block_deposit_keys_pre` (`PinDriftBound/Setting.lean`) state that the keys that block deposits credit are at most `MAX_DEPOSITS` for each block of a step or a run.

- In Lean, `BeaconState.RegistryIndexable` (`Consensus/Containers/State.lean`) says that each position of the registry fits a 64-bit validator index.
  From Gloas the registry is a progressive list, so its type no longer bounds it, but every reachable state still has this property.
  `RegistryWithinLimit.indexable` (`Consensus/Proofs/Accessors.lean`) derives it from the limit of the preset.
  `Invariant` holds it as the field `registryIndexable`.
  A new validator takes a checked 64-bit index from Altair, and before Altair the append checks the limit of the preset, so each slot, each valid block and each upgrade keep it.
  Each state of a run from genesis has it.
  `processEpoch_registryIndexable` carries it through an epoch transition.

- In Lean and Python, the network form of a blob transaction of eth/72, with its blobs elided, has its own check (`validateElided`, `Execution/Transactions/Network.lean`; `execution.transactions.elided_check`).
  EIP-8070 writes the blobs as the empty list, and keeps the commitments and the cell proofs.
  `validateElided_eq_ok_iff` (`Execution/Proofs/Transactions/Network.lean`) states when the check passes.
  It passes exactly when there is no blob, one commitment and `CELLS_PER_EXT_BLOB` (128) cell proofs for each versioned hash, and each commitment hashes to its versioned hash.
  The check of the blobs and this check share one search for a commitment that does not hash to its versioned hash (`firstHashMismatch`).
  `firstHashMismatch_eq_some` states that a rejected commitment is the first one that does not hash to its versioned hash.

- In Lean, `sendEth_blob` and `run_no_blob` (`Execution/Proofs/Network/Session.lean`) state that an eth session never sends a Transactions message that holds a blob transaction.
  `mayBroadcastWire_of_encodeTransaction` (`Execution/Proofs/Network/Pool.lean`) states that the check on the wire agrees with the check on a decoded transaction.

- In Lean, `answerJson_of_unstructured_params` (`Execution/Proofs/Rpc/Methods.lean`) states that a JSON-RPC object whose parameters are neither an array nor an object gets the error `-32600`.
  The response carries the identifier of the object if it can be read, else `null`.

- In Lean, `followsIn_eq_error_pastGenesis` (`Execution/Proofs/Network/Blocks.lean`) states that a header after one with no next number fails with `pastGenesis`.
  `HeaderRequest.next_eq_none_iff` states that a header has no next number exactly when the answer falls and the header is below `skip + 1`.

- In Lean, `accountProofOfJson_unknown_key` and `storageProofOfJson_unknown_key` (`Execution/Proofs/Rpc/Proof.lean`) state that the readers of an `eth_getProof` answer and of one of its slots reject an object with a key outside its schema.
  `onlyKeys_mkObj` and `onlyKeys_rejects` (`Serialization/Proofs/JsonRpc.lean`) state when an object holds only the given keys.

- In Python, `serialization.ssz` gains `verify_merkle_proof`, `compute_merkle_multiproof`, `verify_merkle_multiproof`, `value_of_json` and `json_of_value`, over the definitions of `Serialization/Ssz/Merkle/Verify.lean`, `Serialization/Ssz/Codec/Proof.lean` and `Serialization/Ssz/Codec/Json.lean`.
  The tagged form of a type spells the byte alias as `{"byte": None}`, which the JSON mapping writes as hex.
  The suite runs the 575 vectors of the ssz-specs release v0.2.0, in all six of its formats.

- In Lean, `p7_mono` and `p7_of_le_threshold` (`Networking/Proofs/Gossip/Score.lean`) state that `P₇` grows with its counter and is zero up to `BehaviourPenaltyThreshold`.
  `receiveRpc_forward_ne_src` (`Networking/Proofs/Gossip/Router.lean`) states that the router never forwards a message back to the peer that sent it.

- In Lean and Python, the identities answer of the Beacon API has an SSZ body (`identitiesSsz`, `Consensus/BeaconApi/Registries.lean`; `consensus.api_validator_identities_ssz`).
  ethereum/beacon-APIs at `2178c84` gives it the type `List[Container{index: uint64, pubkey: BLSPubkey, activation_epoch: uint64}, VALIDATOR_REGISTRY_LIMIT]`, where it gave none.

- In Lean, `decodeEre_totalDifficulty_iff` (`Execution/Proofs/History/Ere.lean`) states that, where `preMergeHistory` tells, a block of an accepted ere file holds a total difficulty exactly when the file holds history before the Merge.

- In Lean, `compressChecked_eq` and `decompress_of_compressChecked` (`Networking/Proofs/Snappy/Compress.lean`) state that the checked Snappy compressor refuses an input of more than 2^32 - 1 bytes, and that a block it writes decompresses back to its input.

- In Lean, `Fork.le_consensus_iff` (`Consensus/Proofs/ForkSchedule.lean`) states that, from Phase 0, a fork and its consensus fork come at or after the same consensus forks.
  `Fork.consensus_eq_self_iff`, `Fork.consensus_consensus`, `Fork.consensus_le` and `Fork.consensus_eq_fusaka_iff` state which forks are consensus forks, and where the consensus fork of a fork lies.
  `Config.forkVersion_consensus` and `Fork.consensusVersion?_consensus` state that the version and the consensus version of a fork are those of its consensus fork.
  `Config.activationEpoch_isSome_iff` states that a fork has a first epoch exactly when it is a consensus fork, and `Config.consensus_of_nextFork` that only a consensus fork has a next fork.
  `Config.forkAtEpoch_consensus`, `stateTransitionAcross_consensus` and `BeaconApi.checkUpdateFork_consensus` state that the fork at an epoch, the fork of an accepted block and the fork of an accepted light client update are consensus forks.
  `forkOf_consensus`, `forkOf_of_forkUpTo` and `forkOf_of_fusaka` (`Consensus/Proofs/Exports/Parameters.lean`) state that the reader of the consensus exports returns the consensus fork of the name, so it reads BPO1 to BPO5 as Fusaka.
  `computeForkDigest_of_fulu_le` (`Consensus/Proofs/Signing.lean`) states that from Fulu the fork digest masks the root of the fork data with the hash of the blob parameters.

- In Lean and Python, the GET pool endpoints of the Beacon API are new (`Consensus/BeaconApi/Pool.lean`, `consensus.api_pool`): attestations, payload attestations from Gloas, attester and proposer slashings, voluntary exits and credential changes.
  The attestations answer keeps the attestations whose data has the requested slot and that name the requested committee.
  Before Electra the committee is the index of the data; from Electra it is one whose committee bit is set.
  `mem_selectPoolAttestations` (`Consensus/Proofs/BeaconApi/Pool.lean`) states exactly which attestations the answer lists, `mem_selectPoolAttestations_of_electra` states the committee filter on the bits from Electra, and `mem_selectPoolPayloadAttestations` states the slot filter of the payload attestations.

- In Lean and Python, the syncing endpoint of the Beacon API, `GET /eth/v1/node/syncing`, is new (`Consensus/BeaconApi/Syncing.lean`, `consensus.api_syncing`).
  The head slot is the slot of the head block of the fork choice, and the distance runs from it to the current slot of the store, 0 for a head not behind.
  The optimistic flag is that of the head node, and the caller gives the syncing flag and the offline flag of the execution client.
  `syncingStatus_eq` (`Consensus/Proofs/BeaconApi/Syncing.lean`) states the answer from the head, its block and the clock, and three other theorems give code 500 when one of them cannot be read.

- In Lean, `filterOfJson_eq_ok_iff` (`Execution/Proofs/Rpc/Filter.lean`) states, through the reader of each member, which JSON objects read as the filter of `eth_getLogs`, and the filter that each gives.
  An object reads exactly when its addresses and its topics read and it has at most four topic positions.
  With `blockHash`, it has neither bound and the hash reads; without it, each present bound reads as a number or a tag other than `pending`.
  Refusing a block hash with one bound alone is EthLib's reading, since the fixture `filter-error-invalid-blockHash-and-range.io` sends both bounds.
  `filterTopic_eq_ok_iff` and `filterAddress_eq_ok_iff` state the readers of one topic position and of the addresses.
  `blockNumberOrTagForRange_eq_ok_iff` and `blockNumberOrTag_eq_ok_iff` (`Execution/Proofs/Rpc/BlockParam.lean`) state that a bound reads exactly from the text of a number or the name of a tag, `pending` refused for a range.
  `hash32_eq_ok_iff` (`Execution/Proofs/Rpc/Base.lean`) states that a hash reads exactly from `0x` and 64 lowercase hex digits.
  `ite_error_bind_eq_ok_iff` (`Base/Proofs/Except.lean`) states that a check that fails under a condition succeeds exactly when it passes and the rest succeeds.

- In Lean, `Consensus/Slasher.lean` states what a slasher must find among the recorded votes of one validator.
  `minSpan` and `maxSpan` are the least target of the votes with a later source, and the greatest target of those with an earlier source.
  `slashableWithRecorded` reports a new vote by these spans and by the root of the data at its target epoch.
  `exists_isSlashableAttestationData_of_slashableWithRecorded` and `slashableWithRecorded_or_root_eq_of_isSlashableAttestationData` (`Consensus/Proofs/Slasher.lean`) show that it reports a new vote exactly when the vote is slashable with a recorded one, unless that recorded vote is different data with the same root.
  `surroundsRecorded_recent`, `surroundedByRecorded_recent_iff` and `doubleVoteRecorded_recent_iff` state what a window of recent epochs keeps.

- In Lean, `isSlashableAttestationData_swap_of_surround` (`Consensus/Proofs/Transition/Block.lean`) states that the slashing check rejects a surround vote given with its inner vote first.
  `isSlashableAttestationData_and_swap_iff` states that the check accepts two votes in both orders exactly when they are a double vote.
  `processAttesterSlashing_eq_error_of_surrounded` states that an attester slashing whose second attestation surrounds its first is rejected; the same pair in the other order passes the check.

- In Lean, `BlockOperationLaws` (`Consensus/Proofs/Transition/BlockStep.lean`) carries a relation through a block from one law for each stage and operation.
  Its law for a credential change reads the old and the new record at one index.
  `BlockInputLaws`, `BlockPreRequestLaws` and `processBlock_parts_of` in the same file carry relations through the parts of a block.
  `processPendingDeposits_of` (`Transition/EpochPending.lean`) carries a relation through the pending-deposit pass and its final write.
  `applyExpectedWithdrawals_of_partialUpdate` (`Transition/Invariants.lean`) carries one through the expected withdrawals, with a second relation for the update of the partial-withdrawal queue.
  The proofs of `RegistryLifecycle`, `EffectiveKept`, the balance caps and the departure queues now read these walks.
  The departure-queue proofs move from `DirectSafety/DepartureQueue.lean` and `DirectSafety/ChurnBounds.lean` to `Transition/DepartureQueue/` and `DirectSafety/DepartureQueue/PartialFunding.lean`, and `Transition/BalanceDrift.lean` becomes `Transition/EffectiveKept.lean`.
  The old modules re-export the new ones, so their imports still work.
  `processVoluntaryExit_initiates` moves to `Transition/Operations.lean`, and `processSyncAggregate_eq` to `Transition/SyncAggregate.lean`.
  `Step.consolidationSites` and `Run.consolidationSites` now list the states before the consolidation requests that grow the pending-consolidation queue.
  Some earlier private declarations are now public, with unchanged statements: `effectiveKept_setValidatorAt`, `EpochFrameLaws.updateNextWithdrawalIndex_of` and `EpochFrameLaws.updateNextWithdrawalValidatorIndex_of`.
  No other public statement changes.

- In Lean, `Base.length_flatMap_eq_mul` and `Base.getElem?_flatMap_mul_add` (`Base/Proofs/List.lean`) read a list joined from one piece of `k` items for each item of a list.
  The first states that the joined list has `k` times as many items as the list.
  The second states that item `k * i + j`, for `j < k`, is item `j` of piece `i`.
  The length lemma replaces the inductions of `ByteOrder.length_flatMap_toBE`, `length_flatMap_byteHexDigits`, `byteListBits_length`, `size_spongeBlocksBytes`, `flatMap_byteBits_length`, `flatMap_bytesLE_length'`, `length_bytesToNibbleList`, `getCustodyColumns_length` and `length_knownC`.
  It also proves private length lemmas in the Keccak exports, Keccak lanes, two pairing precompile and SSZ multiproof size proofs.
  It proves local facts in the CRC and SSZ multiproof proofs and in `readIndex_eq_ok_iff` too.
  The index lemma replaces those of `getD_flatMap_bytesOfLane`, `byteListBits_get` and `flatMap_byteBits_getElem`, and of private index lemmas in the Keccak exports and JSON-RPC proofs.
  No statement changes.

- In Lean, `EthLib.Consensus.Checkpoint.toNat_epoch_ite` (`Consensus/Proofs/ForkChoice/Handlers.lean`) states that a checkpoint update keeps the larger of the two epochs, as a natural number.
  The update takes the new checkpoint only at a greater epoch.

- In Lean, `ScoreState` (`Networking/Gossip/Scoring.lean`) keeps the counters of the gossipsub v1.1 score of each peer, and `ScoreState.apply` turns each event that the router names into the counter that the source names.
  `ScoredRouter` runs the router with the standing and order of each peer from its score, and applies the events of each step.
  It tracks the IWANT promises and breaks those past their deadline at a heartbeat.
  It keeps the counters of a disconnected peer for `RetainScore`, and decays them at each call of `decay`.
  `disconnect` (`Networking/Gossip/Router.lean`) removes a peer from every mesh and names its departures.
  The theorems in `Networking/Proofs/Gossip/Scoring.lean` show that each event moves only the counter that the source names, for its peer alone.
  They show that a GRAFT within the backoff and a broken promise raise the behaviour penalty, and that a peer that reconnects within `RetainScore` gets its counters back.
  `standing_antitone` (`Networking/Proofs/Gossip/Score.lean`) shows that the standing of a lower score raises every flag of a higher one.

- In Lean, `serveBlocksByRange` (`Consensus/ReqResp/Serving.lean`) gives the answer of a node to a request for blocks by range: ResourceUnavailable when the range starts below its earliest available slot, and otherwise the blocks of the range within the limits.
  `requiredEarliestSlot` gives the first slot whose block a node must serve, and `advertisedEarliestSlot` the earliest available slot of a Fulu status.
  `backfillBlocks` and `backfillFromAnchor` check backfilled blocks: each has the root that the block above it names, a lower slot, and the signature of its proposer at the fork version of its epoch, except the genesis block.
  The theorems in `Consensus/Proofs/ReqResp/Serving.lean` show that a node never serves a block below its earliest available slot, that it serves the first blocks of the range it holds, and that its answer passes the response check.
  They also show that a backfill forms a chain in increasing order of slot up to the anchor block.

- In Lean, `checkWeakSubjectivitySync` (`Consensus/WeakSubjectivity.lean`) checks a weak subjectivity checkpoint that a client takes at startup against its chain, as the sync procedure of the weak subjectivity document asks.
  Up to the finalized epoch it reads the chain from the finalized block, which every canonical chain holds.
  After it, it reads the path of the sync, which must first reach the first slot of the epoch.
  The block of the chain at the epoch is the last one at or before that first slot, and the verdict `WeakSubjectivitySyncVerdict` is `consistent`, `conflicting` with the root of that block, or `pending`.
  The theorems in `Consensus/Proofs/WeakSubjectivitySync.lean` give the verdict in each case.
  `checkWeakSubjectivitySync_parent` accepts the last block before an empty first slot.
  `checkWeakSubjectivitySync_ne_consistent_of_after` rejects every block after the first slot, and `checkWeakSubjectivitySync_stateRoot` rejects a state root that differs from the block root.

- In Lean, `ScoreParams.score` (`Networking/Gossip/Score.lean`) states the score of a gossipsub peer by [gossipsub v1.1, The Score Function](https://github.com/libp2p/specs/blob/dbb98ec63ed3e371e56151dfea694319ab65ed87/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function), from its counters: `P₁` to `P₇` and the cap of the topics.
  `ScoreParams.decay` decays the counters, and `ScoreThresholds.standing` gives the standing that the router reads.
  `ScoreParams.Valid` and `ScoreThresholds.Valid` take the constraints of the source.
  The theorems in `Networking/Proofs/Gossip/Score.lean` show when `P₃` and `P₆` are zero and that the thresholds nest.
  They show that decays reach zero, for a factor below one and a positive zero threshold.
  They show that the score moves with each counter by the sign of its weight, for nonnegative topic weights.
  The router still takes the standing as an input.

- In Lean, `Stream.apply` (`Networking/Libp2p/YamuxSession.lean`) now states the order in which the flags of one yamux frame act.
  SYN and ACK act before the data, and FIN and RST after it; the source fixes no order, so this is a choice of EthLib.
  `step_data_fin` and `step_ack_fin` (`Networking/Proofs/Libp2p/YamuxSession.lean`) cover a Data frame of the peer with exactly FIN, or exactly ACK and FIN.
  Each is accepted, takes its data within the window, and then closes the peer's direction.
  No rule changes.

- In Lean, `receiveRpc` (`Networking/Gossip/Router.lean`) reads the IDONTWANT messages of [gossipsub v1.2, Basic scenario](https://github.com/libp2p/specs/blob/dbb98ec63ed3e371e56151dfea694319ab65ed87/pubsub/gossipsub/gossipsub-v1.2.md#basic-scenario), which it ignored before.
  It records the IDs that each peer does not want, and a relayed message skips those peers.
  The new client choice `maxIDontWantMessages` caps the IDONTWANTs that it reads per peer and heartbeat.
  An ID counts for the lifetime of the seen cache, and the heartbeat drops older ones.
  `receiveRpc_dontSend_record`, `receiveRpc_dontSend` and `receiveRpc_skip_dontSend` (`Networking/Proofs/Gossip/Router.lean`) state the record and the skip, and `heartbeat_idontwants` and `heartbeat_dontSend` (`Networking/Proofs/Gossip/Heartbeat.lean`) the heartbeat.
  `heartbeat_dontSend_holds` keeps an IDONTWANT through a heartbeat within the lifetime, with `times_expire` and `holds_expire` (`Networking/Proofs/Gossip/Cache.lean`).
  `steps_idontwant_skip` (`Networking/Proofs/Gossip/Steps.lean`) states the skip across any steps of `StepWithin` between, heartbeats within the lifetime included.
  `receiveRpc_forward_delivered` now states the forwards with the skip.
  In Python, `ClientChoices` takes `max_idontwant_messages`, and `RouterState` has `idontwants` and `dont_send` (`ethlib.networking.gossip.router`).

- In Lean, `advertiseCustody` (`Consensus/HonestProposer.lean`) gives the metadata and the status of a node after it computes its custody requirement from Fulu.
  A higher requirement is advertised at once, with the next sequence number, and the slot of the change becomes the earliest available slot; a lower one changes nothing.
  `advertiseCustody_of_lt`, `advertiseCustody_of_le`, `advertiseCustody_custodyGroupCount`, `advertiseCustody_earliestAvailableSlot`, `advertiseCustody_increase_then_decrease`, `advertiseCustody_eq_error_iff` and `advertiseCustody_custodyGroupCount_le` (`Consensus/Proofs/HonestProposer.lean`) state these rules, and `lookup_cgc_of_advertiseCustody` that a node record written with the new count holds the higher count.

- In Lean, `importBuiltDataColumnSidecars` (`Consensus/Gossip/CrossSeed.lean`) gives the column sidecars that a node publishes after it builds them itself, by rebuilding the data or from the blobs of its execution layer, and its seen keys after.
  It skips a sidecar whose key is seen, records the key of each other one, and publishes it exactly when it subscribes to the subnet of its column.
  `containsDataColumnSidecar_importBuilt`, `mem_importBuilt_published`, `mem_importBuilt_published_of_new`, `importBuilt_published_pairwise`, `importBuilt_exists_ok`, `validateDataColumnSidecar_importBuilt` and `validateGloasDataColumnSidecar_importBuilt` (`Consensus/Proofs/Gossip/CrossSeed.lean`) state these duties; gossip then ignores any sidecar with the key of a built one.
  `Seen.recordColumnSidecar` (`Consensus/Gossip/Sidecar.lean`) records the key of a column sidecar from Fulu, for gossip and for built sidecars, and `Seen.containsDataColumnSidecar` reads it.

- In Lean, `getSamplingColumns` (`Consensus/DataAvailability/Sampling.lean`) gives the columns that a node samples at least, at each slot from Fulu: those of `max(SAMPLES_PER_SLOT, custody_group_count)` custody groups, from the same search as its custody groups.
  `getCustodyColumns` (`Consensus/DataAvailability/CustodyColumns.lean`) gives the columns of the custody groups of a node, and `getCustodyColumnBits` now reads that list, with the same result.
  `sampledColumnsAvailable` (`Consensus/ForkChoice/Handlers.lean`) checks the columns of a block with blobs against the list of the sampled columns, which the check of the fork choice takes on trust.
  `isSampledDataAvailable` and `isSampledPayloadDataAvailable` run it with the commitments of the body at Fulu and of the bid from Gloas.
  `custodyColumns_subset_samplingColumns` (`Consensus/Proofs/DataAvailability/Sampling.lean`) shows that the custody columns are sampled, when the searches for groups succeed.
  `getSamplingColumns_length` and `getSamplingColumns_nodup` show that a node samples that many groups' worth of distinct columns; on mainnet a node with 4 custody groups then samples 8 columns.
  `getCustodyGroups_mono` (`Consensus/Proofs/DataAvailability/Custody.lean`) now lets the two searches run with different fuel.
  `sampledColumnsAvailable_ok_iff`, `sampledColumnsAvailable_of_no_blobs`, `sampledColumnsAvailable_of_missing` and `custodyColumns_available_of_sampled` (`Consensus/Proofs/ForkChoice/Handlers.lean`) characterize the check.

- In Lean, `decodeE2hs` (`Execution/History/E2hs.lean`) reads an e2hs file of the [e2hs document](https://github.com/eth-clients/e2store-format-specs/blob/de304de54b132aeee000e101f545f3788ff15ff4/formats/e2hs.md): 8192 blocks, each header with its proof.
  Its block index counts from the start of the file, as the published files do.
  `decodeE2hs_offset` (`Execution/Proofs/History/E2hs.lean`) states that each offset finds the header record of its block.
  `decodeE2hs_header` and `decodeE2hs_parent` state that the blocks form a chain from the first number of the index.
  `e2hsFileName` names a file; no theorem covers it.
  In Python, `decode_e2hs` and `e2hs_file_name` (`ethlib.execution.history`) expose them, and raise `E2hsError`.

- In Lean, `entropyToMnemonic` (`Cryptography/Bip39.lean`) writes entropy as an English sentence, by [BIP-39, Generating the mnemonic](https://github.com/bitcoin/bips/blob/0d1b892ddb21c22def4af4541bfed7a2a3480e4a/bip-0039.mediawiki#generating-the-mnemonic).
  `mnemonicToEntropy` reads it back, and rejects a sentence whose word count, words or checksum BIP-39 does not allow, with `MnemonicError`.
  The English word list (`Cryptography/Bip39/Wordlist.lean`) is generated from `english.txt` of bitcoin/bips, pinned in `tests/cryptography/bip39`.
  `mnemonicToEntropy_entropyToMnemonic`, `length_entropyToWords`, `entropyToMnemonic_ok_iff` and `mnemonicToEntropy_flip` (`Cryptography/Proofs/Bip39.lean`) state the round trip, the (ENT + CS) / 11 words, the lengths allowed, and that one flipped checksum bit is rejected.
  `entropyToMnemonic_of_mnemonicToEntropy` states that every accepted sentence is the sentence of its entropy.
  Python gains `ethlib.cryptography.bip39.entropy_to_mnemonic` and `mnemonic_to_entropy`, which raise `Bip39Error`.

- In Lean, `Bip39.seed` (`Cryptography/Bip39.lean`) states the seed of [BIP-39, From mnemonic to seed](https://github.com/bitcoin/bips/blob/0d1b892ddb21c22def4af4541bfed7a2a3480e4a/bip-0039.mediawiki#from-mnemonic-to-seed), which ERC-2333 recommends as the input of its master key derivation.
  It is PBKDF2-HMAC-SHA512 of the sentence and of `mnemonic` followed by the passphrase, both in UTF-8 NFKD, with 2048 iterations and 64 bytes.
  `seed_size`, `seed_ok_iff` and `seed_eq_of_nfkd_eq` (`Cryptography/Proofs/Bip39.lean`) give its length, when it exists, and that it reads its inputs only through their NFKD forms.
  SHA-512 (`Cryptography/Hash/Sha512.lean`, FIPS 180-4 §6.4) is new, with HMAC-SHA-512 and PBKDF2-HMAC-SHA-512.
  HMAC and PBKDF2 now take the hash as an argument, and the SHA-256 forms are their instances, with the same names and meanings.
  Merkle-Damgård padding takes the block size and the size of the length field.
  Python gains `ethlib.cryptography.sha512.sha512`, `ethlib.cryptography.hmac.hmac_sha512`, `ethlib.cryptography.kdf.pbkdf2_sha512` and `ethlib.cryptography.bip39.mnemonic_to_seed`.

- In Lean, `decodeEre` (`Execution/History/Ere.lean`) reads an ere file of the [ere document](https://github.com/eth-clients/e2store-format-specs/blob/de304de54b132aeee000e101f545f3788ff15ff4/formats/ere.md), with its DynamicBlockIndex.
  `ereFileName` names a file with its profile; no theorem covers it.
  It identifies the optional parts of each block by the types of their records, not by their count.
  `decodeEre_offset` and `decodeEre_components` (`Execution/Proofs/History/Ere.lean`) state that each offset finds a record of the type of its part, and that the types follow from the parts that every block holds.
  `decodeEre_totalDifficulty` states that each total difficulty adds the difficulty of its block, and `decodeEre_merge` that the blocks of zero difficulty, after the Merge, come last.
  `decodeEre_accumulator` states that the accumulator covers only the blocks of nonzero difficulty.
  In Python, `decode_ere` and `ere_file_name` (`ethlib.execution.history`) expose them, and raise `EreError`.

- In Lean, `servesStorageRanges` (`Execution/Network/Snap.lean`) states the rule that a node follows when it answers GetStorageRanges, from the slots that it holds under each state root.
  Without the state of the root or of a requested account, it must send the empty reply, as [GetStorageRanges (0x02)](https://github.com/ethereum/devp2p/blob/277ceb399c15df86efb17d51eb58200c26879784/caps/snap.md#getstorageranges-0x02) asks.
  Otherwise it sends at most one range for each account, for the first accounts in the order of the request.
  The ranges are whole, but the last one may stop early, and the answer holds at least one slot unless none exists.
  A single account is served from the starting hash; several accounts are served whole.
  `servesStorageRanges_of_none` and `servesStorageRanges_of_some` (`Execution/Proofs/Network/Snap.lean`) characterize both cases.
  `servesStorageRanges_nil_of_some` shows that a node with the state never sends the empty reply, and `le_of_servesStorageRanges_single` that a single account is never served below the start.

- In Lean, `servesReceipts` (`Execution/Network/Receipts.lean`) states the rule that a node follows when it answers GetReceipts, from the receipt lists that it holds.
  Before eth/70 each list is the complete list of some requested block, and EthLib reads them in the order of the request.
  From eth/70 the answer goes no further than the first block that the node does not have, as [Receipts (0x10)](https://github.com/ethereum/devp2p/blob/277ceb399c15df86efb17d51eb58200c26879784/caps/eth.md#receipts-0x10) recommends; EthLib takes that recommendation as the rule.
  The rule leaves out the 10 MB size condition of the flag `lastBlockIncomplete`.
  `serveReceipts` gives the complete answer.
  `servesReceipts_false_iff` and `servesReceipts_true_iff` (`Execution/Proofs/Network/Receipts.lean`) show that from eth/70 a passing answer is a prefix of the complete answer, its last list cut short when the flag is set.
  `length_le_of_servesReceipts` shows that it does not go past a block that the node does not have.
  `servesReceipts_skip` shows that an answer which skips such a block follows the rule on eth/69 but not on eth/70.

- In Lean, `bestUpdatesByPeriod` (`Consensus/LightClient/FullNode.lean`) gives the best light client update of each sync committee period among the updates of a full node.
  The candidates are `AnyLightClientUpdate`s, each with its fork, so a period may span a fork.
  It ranks them by `isBetterAnyUpdate`, which upgrades the update of the earlier fork for the comparison only, and keeps each update in its own fork.
  It counts only the updates that `LightClientUpdate.isConsidered` accepts; `recordBestUpdate` is its step.
  `bestUpdatesByPeriod_period` (`Consensus/Proofs/LightClient/BestUpdates.lean`) shows that both slots of the chosen update are in its period.
  `bestUpdatesByPeriod_not_better` shows that no counted candidate of the period ranks above it, and `bestUpdatesByPeriod_mem` that it is a candidate.
  `bestUpdatesByPeriod_isSome` shows that each period of a counted candidate has a best update.
  `bestUpdatesByPeriod_checkUpdateFork` shows that the chosen update passes `checkUpdateFork` when every candidate does.
  `LightClientUpdate.updateRank_upgrade` shows that an upgrade keeps the rank of an update, and `bestUpdatesByPeriod_ok_of_side` that the best updates exist when no two candidates lie on the two sides of Gloas.

- In Lean, `EthLib.Consensus.PartialWithdrawalsInside` (`Consensus/Proofs/Transition/Invariants.lean`) says that from Electra each queued partial withdrawal names a validator of the registry.
  `Invariant` holds it as the field `partialWithdrawalsInside`, at every fork.
  So each slot, each valid block and each upgrade keep it, and each state of a run from genesis has it.
  `reachable_partialWithdrawal_lt` (`Consensus/Proofs/Transition/ChainRoots.lean`) states the bound for a state of a run from genesis.
  `PartialWithdrawalsInside.of_kept` carries it through a step that keeps the queue and does not shrink the registry, and `processEpoch_partialWithdrawalsInside` through an epoch transition.
  `frame_setPendingPartialWithdrawals` and `frame_updatePendingPartialWithdrawals` give the block frames of the writes of the queue that keep it.
  `WithdrawalAccepted.lt_size` (`Consensus/Proofs/Transition/Requests.lean`) states that an accepted withdrawal request names a validator of the registry.
  `Frame.of_validators`, `EpochFrame.of_validators` and `BlockFrame.of_validators` take a last argument, that the step keeps `pendingPartialWithdrawals`, with `rfl` as its default.

- In Lean, `DirectSafety.twoRunsAggregateForgeAdvantage_le_coCdhAdvantage` (`Consensus/Proofs/DirectSafety/SignedAggregateForgery.lean`) bounds aggregate forgeries on two runs from a Phase 0 deposit genesis (closes [#3433](https://github.com/ethereum/EthLib/issues/3433)).
  It extracts each participating key's accepted deposit from the genesis or blocks via `DirectSafety.aggregateCalls_deposited`.
  Reducing to `Deposit.multiByteForgeAdvantage_le_coCdhAdvantage` gives `n * (q * coCdh + (q + 4 * qD + 1) / r)`, for `q >= 1`, `2 * qD + 1 <= r`, and the tagged deposit-pair oracle.
  `DirectSafety.exists_wins_of_not_bls_aggregateSoundOn` shows that any failure of `SignatureChecks.bls.AggregateSoundOn` on those calls yields a winning call, with the message at its hash to `G2` and each deposit at the hash to `G2` of its signing root.
  The bound and that winning call meet only by treating the concrete hashes as the oracle: the message hash as the random oracle, and the hash to `G2` of a deposit signing root as the tagged oracle, an idealisation that no theorem justifies.

- In Lean, `EthLib.Cryptography.Bls.Security.Deposit.forgeAdvantage_le` (`Cryptography/Proofs/Bls/Security/DepositBound.lean`) bounds BLS aggregate forgeries when keys are registered by deposit signatures on `(key, extra)` pairs, under one random oracle whose input is tagged as a message or a deposit pair (part of [#3433](https://github.com/ethereum/EthLib/issues/3433)).
  The tag stands for the deposit domain and lets the reduction read the key, a stronger idealisation than Ethereum's hash of a deposit signing root.
  The game (`Cryptography/Proofs/Bls/Security/DepositGame.lean`) allows any number of distinct deposits per key, and the honest key signs regular messages and deposit pairs for its own key only.
  The reduction scales each proof-of-possession key hash by a fresh scalar per deposit pair, so one honest proof signs every deposit.
  The bound is `q` times the co-CDH advantage plus `(q + 4 * qD + 1) / |F|`, for at most `q >= 1` message hash calls, at most `qD` deposit hash calls, and `2 * qD + 1 <= ringChar F`.
  `Deposit.multiForgeAdvantage_le_coCdhAdvantage` (`Cryptography/Proofs/Bls/Security/MultiDeposit.lean`) extends the bound to `n` honest keys with a factor `n`, reusing `Security.hash_mk` and `Security.prEvent_update_uniform` (now public in `Cryptography/Proofs/Bls/Security/MultiKey.lean`).
  `Deposit.multiByteForgeAdvantage_le_coCdhAdvantage` (`Cryptography/Proofs/Bls/Security/MultiDepositBytes.lean`) carries the multi-key bound to EthLib's byte checks of keys, deposit signatures and fast aggregates, with the deposit oracle still on the pair of key bytes and extra data.
  `Deposit.prEvent_multiRunAt_le` extends it to forgers with any output.

- In Lean, `verifyCellKzgProofBatch_empty` (`Cryptography/Proofs/Kzg/CellVerifier.lean`) states that the batch check of cells returns true on the empty batch, for every setup.
  It is the analogue of `verifyBlobKzgProofBatch_empty` for blobs.

- In Lean, `EthLib.Consensus.Run.depositsWitnessed` (`Consensus/Proofs/Transition/RegisteredDeposits.lean`) states for a run from a Phase 0 genesis built from deposits, through each later fork up to Hegotá, that each key of the registry is the key of a deposit that the run took in.
  Those deposits are the ones of the genesis, and those that `Run.Deposit` names: the deposits of a block, its deposit requests from Electra before Gloas, and the deposit requests of its parent payload from Gloas (`BlockDeposit`).
  `isValidDepositSignature` accepts the deposit of each key, with the signature that the deposit carries.
  `DepositsWitnessed` is that statement, and from Electra it also says that each queued deposit is one of those deposits or is for a key of the registry.
  `DirectSafety.aggregateCalls_deposited` and `DirectSafety.verifyCalls_deposited` (`Consensus/Proofs/DirectSafety/Signatures.lean`) give that deposit for each key of an accepted aggregate check of an indexed attestation and of an accepted check of a slashed header (part of [#3433](https://github.com/ethereum/EthLib/issues/3433)).
  New shared lemmas support it.
  `validatorKeys_eq_of_prefix_size` and `addValidatorToRegistry_pendingDeposits` sit in `Consensus/Proofs/Transition/Operations.lean`.
  `OperationsInput.validators_size_eq`, `EpochStepLaws.and`, `processOperations_cut_of`, `validatorKeys_setValidatorAt` and `validatorKeys_setValidator` sit in `Consensus/Proofs/Transition/Invariants.lean`.
  `upgradeNext_validators_size_eq` sits in `Consensus/Proofs/Transition/ForkBoundary.lean`, and `AttestationSite.sameSizes` in `Consensus/Proofs/Transition/FfgSlackChain.lean`.
  Several lemmas of `Consensus/Proofs/Transition/Totality/RegistryLoad.lean` and `RegistryLoadBlock.lean` that keep the registry size and the queue in a step are now public.

- In Lean, `DirectSafety.isValidDepositSignature_bls_oracle` (`Consensus/Proofs/DirectSafety/DepositProofOfPossession.lean`) reads Ethereum's deposit-signature check as a proof of possession in the random oracle model.
  It models the hash to `G2` as the oracle.
  Then the deposit check is the test that a signature verifies under the key on the hash of the deposit signing root, which embeds the key.
  `DirectSafety.isValidDepositMessageSignature_bls_oracle` states it for any deposit domain type, and `DirectSafety.isValidDepositMessageSignature_bls_eq` for the verification before the oracle step.
  `DirectSafety.exists_sign_isValidDepositSignature` shows an honest key's deposit signature exists and passes the check, so the test is not vacuous.

- In Lean, `EthLib.Consensus.BuilderSweepStartInside` (`Consensus/Proofs/Transition/Invariants.lean`) says that from Gloas the next sweep of builders starts at a builder of the registry, or at index zero.
  `Invariant` holds it as the field `builderSweepStartInside`.
  So each slot, each valid block and each upgrade keep it, and each state of a run from genesis has it.
  `BuilderSweepStartInside.lt` gives the bound when the registry holds a builder.
  `reachable_builderSweepStart_lt` (`Consensus/Proofs/Transition/ChainRoots.lean`) states that bound for a state of a run from genesis.
  `processEpoch_builderSweepStartInside` carries the property through an epoch transition.
  `BuilderSweepStartInside.of_kept` carries the property through a step that keeps the start and does not shrink the registry of builders.
  `frame_setBuilderSweepStart`, `frame_setBuilders` and `frame_putBuilder` give the block frames of the writes that keep it.
  `processBuilderDepositRequest_buildersGrow` and `processBuilderExitRequest_buildersGrow` (`Consensus/Proofs/Transition/BuilderRequests.lean`) show that a request of a builder never shrinks the registry of builders.
  `Frame.of_validators`, `EpochFrame.of_validators` and `BlockFrame.of_validators` take two last arguments, that the step keeps `builders` and `nextWithdrawalBuilderIndex`, with `rfl` as their default.

- In Lean, `EthLib.Consensus.SweepStartInside` (`Consensus/Proofs/Transition/Invariants.lean`) says that from Capella the next sweep of withdrawals starts at a validator of the registry, or at index zero.
  `Invariant` holds it as the field `sweepStartInside`.
  So each slot, each valid block and each upgrade keep it, and each state of a run from genesis has it.
  `SweepStartInside.lt` gives the bound when the registry holds a validator.
  `reachable_sweepStart_lt` (`Consensus/Proofs/Transition/ChainRoots.lean`) states that bound for a state of a run from genesis.
  `processEpoch_sweepStartInside` carries the property through an epoch transition.
  `frame_setSweepStart` shows that a write of a start inside the registry forms a block frame.
  `SweepStartInside.of_kept` carries the property through a step that keeps the start and does not shrink the registry.
  `Frame.of_registry` gives the frame of a step that keeps the registry, given that the step keeps `SweepStartInside`.
  `Frame.of_validators`, `EpochFrame.of_validators` and `BlockFrame.of_validators` take a last argument, that the step keeps `nextWithdrawalValidatorIndex`, with `rfl` as its default.

- In Lean, `DirectSafety.run_partial_paid_card_le` (`Consensus/Proofs/DirectSafety/DepartureQueue.lean`) bounds the number of validators that pending partial withdrawals can pay over a pre-Gloas run from Electra on.
  Entries already queued at the start count if due by the end of the window and before new requests can mature.
  From that cutoff on, each slot of the window pays at most `MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP` validators.
  `DirectSafety.Apriori.Internal.carrier_sweep_count_le` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`) bounds a rounding carrier by splitting validators with no partial withdrawal debit from those covered by that paid set.
  `getPendingPartialWithdrawals_size_le` (`Consensus/Proofs/Transition/Withdrawals.lean`) bounds one read of the queue by one sweep, and replaces a private copy of the same proof in `Consensus/Proofs/Transition/EffectiveFall.lean`.

- In Lean, `EthLib.Consensus.epochIfLast_of_boundary` and `EthLib.Consensus.epochIfLast_of_inside` (`Consensus/Proofs/Transition/StateTransition.lean`) rewrite the two known branches of `epochIfLast`.
  `epochIfLast` is `processEpoch` when the next slot is a multiple of `SLOTS_PER_EPOCH`, and returns the state unchanged otherwise.
  Public readers, which rewrite with them instead of unfolding `epochIfLast` or splitting on `epochIfLast_cases`:
  `hysteresis_of_advanceSlot`, `advanceSlotAcross_of_same_epoch`, `voterEpoch_advanceSlot`, `leakEpoch_advanceSlot`, `advanceSlot_quiet`, `advanceSlot_justifies`, `advanceSlot_total_of_last`, `advanceSlot_flagsKept`, `advanceSlot_exists_ok`, `previousStake_le_ceiling`, `reservedFrame_advanceSlot_inside` and `Store.ForwardReachableWith.countedRun_enoughStake`.

- In Lean, `EthLib.Execution.Evm.callStepWithCharges` gives the step of a CALL-family instruction with its charges as an `EthLib.Execution.Evm.CallCharge`, and `EthLib.Execution.Evm.stepWithCharges` gives the step of a frame with them.
  `callStepWithCharges_ok` (`Execution/Proofs/Evm/Call/Charges.lean`) ties each field to the accesses, payment and finish of the step, and a halting call gives no charges.
  `stepWithCharges_charge` (`Execution/Proofs/Evm/Interpreter.lean`) shows that charges come only from a CALL-family opcode, through its charged call step.
  `stepWithCharges_result` in the same module as the charges shows that dropping them gives the plain step.
  `callStep_eq` and `payCall_eq` state the plain call step and its payment directly.

- In Lean, `EthLib.Consensus.Store.getAncestor_ok_induction` (`Consensus/Proofs/ForkChoice/Store.lean`) is an eliminator over successful ancestor walks, with only the two successful steps as cases.
  The eight inductions over a successful walk in `Store.lean`, `Ghost.lean`, `SharedAncestry.lean` and `BlockRuns.lean` now use it.

- In Lean, `EthLib.Consensus.Store.updateUnrealizedCheckpoints_eq` (`Consensus/Proofs/ForkChoice/Handlers.lean`) states the store after an update of the unrealized checkpoints as one record update.
  Each unrealized checkpoint is the given one when its epoch is greater than the store's, else the store's; every other field stays.
  `EthLib.Consensus.Store.updateCheckpoints_eq` moves unchanged from `Consensus/Proofs/ForkChoice/Checkpoints.lean` to the same module, beside it.

- In Lean, `EthLib.Consensus.Store.getAncestor_ok_cases` (`Consensus/Proofs/ForkChoice/Store.lean`) shows that a successful ancestor walk starts at a known block.
  That block is at or below the slot, or it is above the slot with a known parent at a lower slot.
  In that second case, the walk from the parent's node reaches the same ancestor.

- In Lean, `EthLib.Execution.Evm.haltWithOutput_eq_ok` (`Execution/Proofs/Evm/Instructions/Return.lean`) identifies the two stack pops, the memory charge and the frame returned by a successful halt with output.
  `EthLib.Execution.Evm.revertStep_eq_ok` in the same module identifies the successful RETURN frame on which REVERT sets the revert error.

- In Lean, `Base.foldlM_ok_rel` (`Base/Proofs/MapM.lean`) relates the start and end of a successful fold when each successful step respects a reflexive, transitive relation.

- In Lean, `XmssSecurity.lift_sample_romImpl` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/RandomizedStatement.lean`) shows that the random oracle runs a lifted sampling computation as that computation runs, and leaves the hash cache unchanged.

- In Lean, leanSPHINCS verification is stated in pieces, as leanXMSS verification is (`Cryptography/Proofs/Sphincs/Verify.lean`).
  `Sphincs.layerRoot_eq_some_iff` says that a layer reaches a root exactly when its counter encodes the message as a codeword and the path leads the leaf of the codeword's chain ends there.
  `Sphincs.layerRoot_eq_none_iff` says that a layer fails exactly when its counter does not encode the message.
  `Sphincs.verify_iff_layerRoot` states acceptance through the roots of the three layers, from the digest of the message, and `Sphincs.verify_of_layerRoot`, `Sphincs.verify_of_layerRoot_ne`, `Sphincs.verify_of_layerRoot_none`, `Sphincs.verify_of_layerRoot_middle_none` and `Sphincs.verify_of_layerRoot_top_none` accept or reject from those roots.
  `Sphincs.verifyWith_run` gives the answer of the verifier, and `Sphincs.verify_eq_verifyWith` applies it to the deployed verifier.
  `Sphincs.forsRecover_eq` (`Cryptography/Proofs/Sphincs/Fors.lean`) gives the FORS public key from the root that each opening leads to.
  Every hash call of a one-time key, a tree and FORS is a tweakable hash at its address (`Sphincs.chainStep_eq_th` and the other `_eq_th` lemmas).
  `Sphincs.chain_succ`, `Sphincs.fold_eq_climb` and `Sphincs.treeRecover_run` unfold a chain and a path one step at a time.

- In Lean, each leanSPHINCS hash call unfolds to one hash of an explicit byte list, as the leanXMSS calls do.
  `Sphincs.th_run` (`Cryptography/Proofs/Sphincs/TweakableHash.lean`) gives a tweakable hash as the first 16 bytes of the hash of `PK.seed | ADRS | M`, and `Sphincs.toList_data_thInput` lists those bytes.
  `Sphincs.toList_adrs` (`Cryptography/Proofs/Sphincs/Address.lean`) lists an address as its six big-endian words.
  `Sphincs.hMsg_run` and `Sphincs.toList_data_hMsgInput` (`Cryptography/Proofs/Sphincs/Digest.lean`) give the message digest as the first 34 bytes of two hashes of 84 listed bytes.

- In Lean, `EthLib.Consensus.reads_of_getForkchoiceStore` (`Consensus/Proofs/ForkChoice/Store.lean`) states the three steps that a successful `getForkchoiceStore` passes.
  The anchor state hashes to the state root of the anchor block, and the anchor block hashes to some root.
  The time of the anchor slot also computes without error.

- In Lean, `EthLib.Consensus.getForkchoiceStore_unrealizedJustifications` (`Consensus/Proofs/ForkChoice/Store.lean`) shows that a new store holds one unrealized justification.
  It is the anchor checkpoint, recorded for the anchor block.

- In Lean, `byte_eq_ok_iff` (`Execution/Proofs/Rpc/Base.lean`) states the reader of the `byte` schema of the execution JSON-RPC API in full.
  A byte reads exactly from its quantity, such as `0x5`, or from its two lowercase hex digits, such as `0x05`, which the pattern `^0x[0-9a-f]{1,2}$` of [`base-types.yaml`](https://github.com/ethereum/execution-apis/blob/1ca0818569467cff85b7f41372f22e728d5daa14/src/schemas/base-types.yaml) admits.
  So `0x` alone, an uppercase digit and three or more digits are rejected wherever the API reads a byte, such as the `type` of a call request and each `yParity`.
  Before, only the round trip of the writer was proved, which says nothing about the texts that no writer writes.

- In Lean, `EthLib.Consensus.lookaheadState_slot` (`Consensus/Proofs/ForkChoice/Handlers.lean`) shows that a successful lookahead from a state at or before the requested slot returns a state at that slot.

- In Lean, `EthLib.Consensus.nextSlot_boundary_of_crossing` proves that advancing one slot into a later epoch lands on its first slot (`Consensus/Proofs/Time.lean`).

- In Lean, at every fork before Gloas, Phase 0 included, the root that any one call of an honest validator stores lies on later honest heads, under the run premises and the obligations of each call (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  It lies on every up-to-date honest head from the start of the following slot through the inclusive time limit.
  Otherwise two honest stores collide or accountable-safety evidence holds.
  `Execution.confirmedWalk_end_on_honest_heads` (`Consensus/Proofs/ForkChoice/FastConfirmationSafety.lean`) assumes the obligations of each call of the run.
  It assumes a quorum drift within each call's reserve only before Altair, and derives it from Altair.
  That premise is itself a disjunction: the bound, or a collision of two honest stores.
  No endpoint yet derives the call obligations or the drift premise before Altair.
  The walk assumes `JustifiedPinned`; from Electra to before Gloas the pin follows under the setting's hypotheses.
  `Execution.callInvariant_of_run` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCallStep.lean`) gives the call invariant at each call by the limit, or that evidence; `Execution.confirmedRoot_covers` reads it.

- In Lean, from Glamsterdam the block access list rebuilds the state after a mainnet block in which no creation lands on an account with nonce 0, no code and storage ([#4989](https://github.com/ethereum/EthLib/issues/4989)).
  `Blocks.stateTransition_rebuild_of_wipeAllowed` and `Blocks.stateTransition_rebuild_nonce_of_wipeAllowed` (`Execution/Proofs/Blocks/BodyFollow.lean`) assume of the state before the block only that its codes match their hashes and that no account with nonce 0 has a delegation's code hash.
  They assume that the body wipes no storage of an account that had nonce 0, no code and storage before the block (`Evm.WipeAllowed`, `Execution/Proofs/Evm/Call/Rebuild.lean`), which on mainnet excludes only a creation at one of the 28 accounts of EIP-8253.
  The theorems from a rebuildable block keep their statements and follow from these.

- In Lean, the refund counter of a run of a transaction is at least zero when the block state has three properties ([#5021](https://github.com/ethereum/EthLib/issues/5021)).
  Each code matches its hash, every delegation indicator comes with a nonce, and no empty account holds storage (`Transactions.EmptyAccountsHoldNoStorage`, `Execution/Proofs/Transactions/Refund.lean`).
  An empty account has nonce 0, no code and balance 0 (`State.TransactionState.EmptyAt`).
  The 28 accounts of EIP-8253 hold ether, so mainnet meets the third property.
  `Transactions.TransactionRun.wipes` proves that each storage that the first frame of a run wipes held only zeros in the block state, or is at an empty account there.
  `Transactions.TransactionRun.wipesHideZeros` and `Transactions.TransactionRun.refundCounter_nonneg` (`Execution/Proofs/Transactions/Refund.lean`) follow.
  So does `Transactions.TransactionRun.runStack_refundCounter_nonneg` (`Execution/Proofs/Transactions/RefundStack.lean`).
  `Transactions.TransactionRun.messageReady` (`Execution/Proofs/Transactions/Rebuild.lean`) gives the start of the message of a run, for both the rebuild and the refund proofs.

- In Lean, the refund counter that a transaction settles is at least zero on mainnet too, when the first frame of its message wipes no storage that holds a nonzero word ([#5017](https://github.com/ethereum/EthLib/issues/5017)).
  `Transactions.prepareFirstFrame_refundCounter_nonneg_of_wipesHideZeros`, `Transactions.processMessageCall_refundCounter_nonneg_of_wipesHideZeros` (`Execution/Proofs/Transactions/Refund.lean`) and `Transactions.runStack_refundCounter_nonneg_of_wipesHideZeros` (`Execution/Proofs/Transactions/RefundStack.lean`) are new forms that do not assume that no account with nonce 0 and no code holds storage.
  They assume that each wipe in the state of the first frame hid only zero words of the block state (`Transactions.WipesHideZeros`).
  For a transaction, the first frame wipes only an authority with nonce 0, no code and no balance that an authorization to the zero address names.
  The 28 accounts of EIP-8253 hold ether, so they are never wiped there.
  The theorems from a rebuildable block keep their statements and follow from these through `Evm.RebuildEnd.wipesHideZeros`.

- In Lean, the refund counter that a transaction settles is at least zero ([#4951](https://github.com/ethereum/EthLib/issues/4951)).
  `Transactions.processMessageCall_refundCounter_nonneg` (`Execution/Proofs/Transactions/Refund.lean`) shows that a message that succeeds settles the counter of the frame that ends it, with no clamp, from a state that `Transactions.TransactionRun.refundReady` gives.
  `Evm.processMessage_clearedRefund_le` and `Evm.processCreateMessage_clearedRefund_le` (`Execution/Proofs/Evm/Call/Refund.lean`) show that from Spurious Dragon a message that succeeds gains at least the refund of the slots that it leaves cleared.
  `Evm.nonceOrCodeSlots` gives the lemmas of the fresh slots for any set of slots read from the words, and `Evm.nonceOrCodeClearedSlots` uses them.
  `Evm.CreatesPlain`, `Evm.KeepsPlain`, `Evm.CodeAtNonceOrCode` and `Evm.childRelByKind_of_step` (`Execution/Proofs/Evm/Call/CreatesPlain.lean`) are now public, and `Evm.createdAccounts_finishSelfdestruct` moves to `ToDelete.lean`.

- In Lean, `Kzg.everyOther` moves from `Kzg/Fft.lean` to `Kzg/FftHalves.lean`, with an unchanged full name.

- In Lean, `Bls.Fp.modulus`, `Bls.Fr.modulus` and `Bls.blsX` move from `Bls/Fp.lean` and `Bls/Fr.lean` to `Bls/Constants.lean`, with unchanged full names and values.

- In Lean, STATICCALL to an account with no code that is no precompile returns no data under the state gas meter of EIP-8037, at every fork from Berlin ([#4790](https://github.com/ethereum/EthLib/issues/4790)).
  `Evm.Logic.staticcall_noCode_meter` and `Evm.Logic.staticcall_noCode_returndatasize_meter` (`Execution/Proofs/Evm/Logic/CallMeter.lean`) hold for code that passes the check of that meter, with the call at an opcode position.
  So a check that the call returned 32 bytes fails closed under that meter too.
  `Evm.Logic.NoCodeSucceeds.lowerMeter` gives the assumption on a call to no code under one counter from the one under the state gas meter.
  The other rules for the calls (`Logic/Call.lean`) carry to that meter through `Evm.Logic.HoareUnder.meterCovers`, when the assumption under that meter gives the one under one counter for the frame that ends a covering message.
  The rules under a specification of the callee code (`Evm.Logic.RunsAs`) do not yet carry: no theorem shows that the runner of that meter meets a form of it.

- In Lean, a triple under an assumption on the frames that end messages, over one counter of gas, carries to the state gas meter of EIP-8037 ([#4790](https://github.com/ethereum/EthLib/issues/4790)).
  `Evm.Logic.HoareUnder.meterCovers` and `Evm.Logic.SpecUnder.covered` (`Execution/Proofs/Evm/Logic/MeterRun.lean`) hold for checked code whose runs end with no error or a revert.
  The assumption on the frames that end messages under the state gas meter must give the one under one counter (`compat`).
  It must do so for a frame that ends a covering message, seen under one counter with its gas capped by the message (`Evm.Logic.lowerMeter`).
  `Evm.Logic.MeterCovers` now also asks, for a frame right after GAS, that GAS be the opcode before it, and `MeterCovers.followsMeter_of_prev` uses that.
  The runner under one counter is a table of the messages of the joint run of the two meters (`Evm.Logic.tableRunner`, `Evm.Logic.JointStep`).
  A caller and its message hold less gas than the frame that sends them (`Evm.Logic.callStep_child_lt`), so no caller sends the same message from two frames of that run.
  `Evm.Logic.MeterReady` and `Evm.Logic.step_meterReady` (`MeterReach.lean`) are now public, and `Evm.Logic.MeterReady.child` shows that a message of checked code comes from a call.

- In Lean, the rules of a call that adds a request to the contracts of EIP-7002 and EIP-7251 hold under the state gas meter of EIP-8037 ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `spec_add_covered` (`Execution/Proofs/Blocks/SystemCall/WithdrawalRequests.lean`, `ConsolidationRequests.lean`) holds for every frame of that meter whose execution gas covers the gas of `spec_add`.
  `Evm.Logic.Spec.covered` (`Execution/Proofs/Evm/Logic/MeterReach.lean`) lifts a specification of checked code whose runs stop with no error or a revert, through `Evm.Logic.Covered`.
  `Evm.Logic.At.ready` gives its hypotheses for a frame of checked code at an opcode position, and `Evm.Logic.zero_boundary` shows that the start of a code is one.
  `RequestQueue.carried_of_added` shows that both outcomes of an add stop with no error or a revert.
  Only the execution gas covers the counter: the reservoir is not used.

- In Lean, `Evm.Logic.staticcall_noCode` (`Execution/Proofs/Evm/Logic/Call.lean`) proves a rule for STATICCALL to an account with no code that is no precompile, from Berlin to before Glamsterdam ([#4790](https://github.com/ethereum/EthLib/issues/4790)).
  It holds for any input and output ranges, under the assumption that a call to no code ends with no error and no output, which the interpreter meets.
  The caller pushes 1, its return data is empty, and its output range keeps its old bytes.
  `Evm.Logic.staticcall_noCode_returndatasize` adds RETURNDATASIZE, which then pushes 0, so a check that the call returned 32 bytes fails closed.
  `Evm.Logic.runFrame_of_code_le` shows that a frame past the end of its code keeps its error and output.
  `Evm.Logic.processMessage_of_empty` shows that a message with no code, to no precompile, ends with no error and no output.

- In Lean, the bridge to the state gas meter of EIP-8037 carries a run that ends in a revert ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `Evm.Logic.Reaches.followsMeter_revert` (`Execution/Proofs/Evm/Logic/MeterReach.lean`) lifts a run of checked code from a frame with no error to a frame that reverts.
  `Evm.Logic.rollback_followsMeter` (`MeterSimulation.lean`) shows that the rollback of a revert keeps the execution gas at least the counter.
  `Evm.Logic.Sim` and `Evm.Logic.Lifts` now also say that the run under one counter never fails with the error of a revert, and `Lifts` asks for a success under the state gas meter after a revert too (`Evm.Logic.Carried`).
  `Evm.Logic.MeterFields` adds that a running result keeps the error of the frame.
  `Sim.error`, `Sim.throw` and `Lifts.error` take a proof that the error is no revert, found by default.
  `Sim.refl` takes a proof that the run never fails with the error of a revert, and `Sim.ofState` gives it for a read of the state.

- In Lean, the bridge to the state gas meter of EIP-8037 also covers DUPN, SWAPN and EXCHANGE ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `Evm.Logic.meterSupported` (`Execution/Proofs/Evm/Logic/MeterReach.lean`) accepts them, and `dupnStep_bridge`, `swapnStep_bridge` and `exchangeStep_bridge` (`MeterInstructions.lean`) move the program counter past the immediate byte.
  `nextOpcode_succ_of_immediate` and `immediateByte_range_of_ok` show that, after a success of one of them, an opcode starts 2 bytes on.
  GAS stays out.
  It pushes the execution gas left, which the state gas meter can make larger, so code that reads it can take another path.

- In Lean, `wp` (`Execution/Proofs/Evm/Logic/Wp.lean`) is the weakest precondition of an opcode at a fork, defined by a match on every opcode ([#4789](https://github.com/ethereum/EthLib/issues/4789)).
  `wp_iff` and `wpFrame_iff` (`Logic/Message.lean`) prove, for every opcode and every fork, that a running frame whose byte decodes to the opcode meets it exactly when one step under a runner of messages reaches a frame of the postcondition.
  `Hoare.of_wp` turns it into a triple of one step.
  `At.rule`, `Step.of_instruction`, `HoareUnder.of_child` and `HoareOn.of_child` are proved through these theorems, with their statements unchanged.
  `Logic/Accounts.lean` gives the rules of BLOCKHASH, BLOBHASH, TLOAD, TSTORE and SELFBALANCE, and of BALANCE and EXTCODEHASH from Berlin, over the one-counter meter.

- In Lean, `prEvent_bodyWins_le` (`Execution/Proofs/Network/BodiesRandomOracle.lean`) bounds the probability of finding a header and two different bodies that pass for it, with the hash a random oracle, by `Q^2 / 2^256` ([#4612](https://github.com/ethereum/EthLib/issues/4612)).
  `withdrawalsRootM_binding` (`Execution/Proofs/Blocks/Roots.lean`) states the binding of the withdrawals root for any plain hash, with `withdrawalsRootM_eq` and `withdrawalsRootM_eq_ok_iff` (`Execution/Proofs/Blocks/TypedRoots.lean`).
  `checkTransactionsM_eq`, `checkWithdrawalsM_eq`, `checkOmmersM_eq`, `checkBodyM_eq`, `checkOmmers_eq` and `checkBody_eq` (`Execution/Proofs/Network/Bodies.lean`) state the checks with a plain hash.

- In Lean, `Execution/Proofs/Evm/Call/StorageInvariant.lean` proves that every message keeps an invariant of the storage of an account that holds a given code, when no frame of its run outputs another code with the Keccak-256 hash of that code (`NoCollision`) ([#4794](https://github.com/ethereum/EthLib/issues/4794)).
  Each frame that runs that code at the account must keep it: `FramesKeepCode`.
  `goodAt_processMessage` and `goodAt_processCreateMessage` then keep the invariant and the code over each call that returns a frame, and each creation at another address.
  A call must start where the account holds the code, and run it if it goes there (`RunsCode`).
  `CodeHyp` states what the code must meet: a hash other than that of the empty code, and no delegate.
  `step_eq_child_callsCode` (`Execution/Proofs/Evm/Call/StepRules.lean`) states that a call to another account runs the code that the state holds there, when that code names no delegate.

- In Lean, `prEvent_indexedWins_le` (`Execution/Proofs/Blocks/RootsRandomOracle.lean`) bounds the probability of finding two different lists with one root, with the hash a random oracle, by `Q^2 / 2^256`.
  `indexedRootM_binding` (`Execution/Proofs/Blocks/Roots.lean`) states the binding of the root of a list for any plain hash, with `indexedRootM_eq` and `indexedRootM_eq_ok_iff` ([#4612](https://github.com/ethereum/EthLib/issues/4612)).
  `Execution/Proofs/Trie/RandomOracle.lean` gains `mem_witnesses_of_findCollision`, the proof-node half of the secured-trie lemma.

- In Lean, `VoteAt.slot_le_of_latest_rank` (`Consensus/Proofs/ForkChoice/VoteDelivery.lean`) bounds a receiver's latest vote below by the slot of an honest duty vote.
  It applies when the latest vote ranks at least as high as the duty vote, to each signed vote that the latest vote records.
  `VoteAt.latest_signed_at_next_slot` and `Execution.mem_supportersOf_of_duty_interval_core` now apply it, in place of two copies of its proof.
  `Execution.lt_two_mul_honest_supportersOf_of_isOneConfirmed` moves to `Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCalls.lean` from `Consensus/Proofs/ForkChoice/HonestEquivocators.lean`, with its name and statement.
  `HonestEquivocators.lean` no longer imports the fast confirmation proof modules, so neither does `VoteDelivery.lean`.

- In Lean, `applyBody_toBodyOutput` (`Execution/Proofs/Blocks/Transition.lean`) reads a body that runs with any overrides.
  Its output agrees with the output of its transactions on every field of that output but the body state.
  `applyBody_receipts` and three proofs of the RPC and simulation modules now apply it.

- In Lean, each opcode of one, two or three stack operands has a rule of its own in the EVM program logic, with its byte, its price and its fork (`Execution/Proofs/Evm/Logic/Stack.lean`, `add_rule` to `clz_rule`, each with a form `*_ruleG` over the steps from frames that are monotone in gas) ([#4789](https://github.com/ethereum/EthLib/issues/4789)).
  The opcodes that read the block and the transaction have theirs in `Execution/Proofs/Evm/Logic/Environment.lean`: COINBASE, TIMESTAMP, NUMBER, PREVRANDAO and the difficulty before Paris, GASLIMIT, CHAINID, BASEFEE, BLOBBASEFEE, SLOTNUM and GASPRICE.
  An opcode that reads a number takes the hypothesis that the number fits a word.

- In Lean, `Execution/Proofs/Evm/Call/StorageAt.lean` proves that a message keeps the storage of an account that it does not read, or wipes it.
  Every frame at an account starts from a state that has read it, and no revert drops that read.
  So `keptOrRead_processMessage` and `keptOrRead_processCreateMessage` state that a message keeps or wipes the storage of an account, unless the account is among its reads.
  `keptOrRead_processTransaction` (`Execution/Proofs/Transactions/StorageAt.lean`) and `keptOrRead_systemCall` (`Execution/Proofs/Blocks/StorageAt.lean`) state the same for every transaction and every system call.
  `KeptOrWiped` (`Execution/Proofs/State/Wiped.lean`) names the writes that keep or wipe the storage of an address, and covers each write of the state but a write of storage.
  The reads lemmas of the end of a transaction in `Execution/Proofs/Transactions/NoninterferenceRun.lean` are public.

- In Lean, `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint` (`Consensus/Proofs/ForkChoice/FastConfirmation/CheckpointConsistency.lean`) gives equality of the receiver's justified checkpoint and the caller's current target at the same epoch, or an honest block collision or cross-store justified evidence.
  It assumes a reserved count, a pin and coverage of an origin of that epoch (part of [#2058](https://github.com/ethereum/EthLib/issues/2058)).
  Its premises are these.
  - The anchor and its store: `anchored`, `start`, `anchorSlot` and `anchorBoundary`, with `genesis` and the run `pre` to the anchor state.
  - The timing and the setting: `slots`, `fits` (`DelayFits`: a vote delayed by the bound from its deadline arrives before the next slot), `windows` (`AssignmentWindowAgreement`), `params`, `roots` (`HeldBlockStateRootsNonzero`) and `absent` (`AnchorParentAbsent`).
  - The bounds through the limit `time`: `storeBound` (`HonestStoreEpochsBounded`), `enough` (`HeldRunStakeFloor`), `terminal` (`HeldTerminalStakeFloor`) and `early` (`HeldStatesBeforeUpgrade`).
  - The call: the honest `caller`, its head (`headOk`), the no-conflict test (`check`), its current target (`targetOk`), the reserved count (`reserved`), a target epoch after the anchor's justified epoch (`afterAnchor`), and the call at a slot start (`callOk`, `callBeginOk`, `atCall`).
  - The coverage: an origin of the target epoch on the caller's head chain (`originEpochOk`, `descends`), on every up-to-date honest head from the call through the start of the next epoch's first slot (`nextOk`, `firstOk`, `beginOk`, `covers`).
  - The receiver: the honest `receiver`, up to date (`ready`), with a justified checkpoint of the target epoch (`sameEpoch`); both events are by the limit (`callBound`, `byTime`).
  - The pin `pins` (`JustifiedPinned` at the anchor's justified epoch).
  In `Consensus/Proofs/ForkChoice/FastConfirmation/PinJustified.lean`, `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting` derives the pin and the held-state fork bound from the setting from Electra until Gloas.
  It takes the same premises without `slots`, `early` and `pins`, and adds `[DecidablePred (· ∈ J)]`, `bls`, `header` and `zero` (the anchor header matches the anchor block except for its zero state root), `delay` (a positive inclusion delay), `unslashed` (no honest slashing in counted states), `finality` (each honest justified chain reads each honest finalized checkpoint whose epoch it reaches), `guarded` (the pin guard), `preGloas`, `electra`, `forkWindow` (the horizon precedes the next scheduled fork), `bands` (the balance increment is positive and within the upward band), `caps` and `maxAligned` (the balance caps are ordered and increment-aligned), `exitWindow` (the maximum seed lookahead is at least three epochs), `long` (an epoch has more than one slot) and `facts` (the preset meets the pin's drift bounds).

- In Lean, `Execution/Proofs/State/RandomOracle.lean` bounds the probability of finding two storages, or two states, with one root that differ, with the hash a random oracle.
  `prEvent_storageWins_le` and `prEvent_stateWins_le` give the bound `Q^2 / 2^256`, for `Q` hash calls of the experiment.
  `Execution/Proofs/Trie/RandomOracle.lean` gains `queryWitnesses`, the queries of the binding inputs of two tries at one key, which `extract` now runs after the two roots.

- In Lean, three fast confirmation theorems derive the caller's head read that their originals assume ([#3352](https://github.com/ethereum/EthLib/issues/3352)).
  Two originals assume that read at each rollover, `CallRolloverRead`; the current-target original assumes it at the start of the next epoch, `CallerHeadAt`.
  `Execution.rootInFilteredTree_of_checked_or_evidence` and `Execution.honestTargetVotes_signed_of_checked_or_evidence` are in `Consensus/Proofs/ForkChoice/FastConfirmation/HonestHeads.lean`.
  `Execution.rootViableAt_of_checked_or_evidence` is in `Consensus/Proofs/ForkChoice/FastConfirmation/HistoricalCoverage.lean`.
  Each applies `Execution.callRolloverRead_or_evidence` once, so its conclusion adds `HistoricalDirectSafetyEvidence`.
  The two proofs of confirmed-root coverage that split on that read now apply `Execution.rootViableAt_of_checked_or_evidence`.

- In Lean, `VoteAt.latest_signed_at_next_slot` and `Execution.latest_signed_of_duty` (`Consensus/Proofs/ForkChoice/VoteDelivery.lean`) bound the latest vote of an honest duty from the next slot on ([#2053](https://github.com/ethereum/EthLib/issues/2053)).
  Take a receiver up to date at the next slot, at least a delay after the duty's deadline.
  At each later event its latest message for the validator is a signed vote from the duty slot or later, not necessarily the duty vote.
  Otherwise honest stores up to the time of that event exhibit a block collision.
  Both assume delayed block admission, and that no block in the voter's store has a zero state root.
  They also assume that the voter's store reads the receiver's held finalized checkpoint as the checkpoint of the vote's block root.
  `Execution.data_eq_of_signed_of_target_epoch`, `Execution.latest_slot_floor_of_signed_rank` and `VoteAt.signed_sent` move to `Consensus/Proofs/ForkChoice/VoteDelivery.lean` from `Consensus/Proofs/ForkChoice/FastConfirmation/DutySupport.lean`, with their names and statements.

- In Lean, `Execution.finalized_ancestor_of_heads_or_evidence` (`Consensus/Proofs/ForkChoice/FastConfirmation/HistoricalReads.lean`) states the ancestry-or-evidence form of the safety of the fallback of the fast confirmation rule to the finalized block ([#2059](https://github.com/ethereum/EthLib/issues/2059)).
  Take an honest caller at the start of a slot, and an up-to-date honest receiver that reads its head at an event from the next slot's start through the limit.
  Then the caller's finalized root is an ancestor of that head, or two honest stores collide by the limit, or cross-store direct-safety evidence holds.
  It assumes synchrony, delayed block admission (`BlocksAdmitted`) and a delay that satisfies `DelayFits`.
  It also assumes a run from genesis to the anchor state, the direct-safety preset parameters, honest store epochs bounded by the horizon, held states before the next upgrade, the run and terminal stake floors, and absence of the anchor parent from honest stores through the limit.
  It assumes no honest held block with a zero state root (`HeldBlockStateRootsNonzero`).
  The successor slot and both slot-start times are computed successfully, and the receiver's head read succeeds.
  Honest participants start at the store initialized from the anchor state and block, which share a slot at the start of an epoch.
  The slot duration is positive.
  The result does not cover executions whose honest stores hold states past the next scheduled fork.
  The evidence counts drift from the anchor, so with enough churn since the anchor it holds with no accountable key; it is not shown to be one third of slashable stake.
  `Execution.finalized_ancestor_of_heads`, in the same file, proves the ancestry alone, with no evidence alternative and none of the run, direct-safety parameter, horizon, anchor-boundary, anchor-parent, pre-upgrade and stake hypotheses.
  It assumes instead an invariant anchor state, nonempty epochs, two epochs of block-root history, block agreement and cross-store finality reads through the limit.
  `Execution.carrier_delivered`, in the same file, is a new public theorem; it was private in `Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCallStep.lean`.
  It concerns a sender that holds a block and its state and reads the receiver's finalized checkpoint at that root.
  The sender and receiver are honest.
  Both events are by the limit, with the receiver's at least a delay after the sender's.
  The up-to-date receiver then holds that block and state.
  It assumes synchrony, delayed admission, a nonempty epoch and at least two epochs of block-root history.
  It also assumes an initialized invariant anchor with matching block and state slots at which all honest validators start, agreement of bounded honest stores on blocks at common roots, and nonzero state roots of their held blocks.

- In Lean, `Execution.observedRestart_covers_or_evidence` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCallStep.lean`) states that a restart of the fast confirmation rule from the observed justified block is safe ([#2059](https://github.com/ethereum/EthLib/issues/2059)).
  At a call that replaces its base, that block is on every up-to-date honest head from the call through the limit.
  Otherwise two honest stores collide, or cross-store direct-safety or justified evidence holds.
  It assumes synchrony, delayed block admission (`BlocksAdmitted`) and `JustifiedHonestlySigned`.
  It also assumes a run from genesis to the anchor state, the direct-safety preset parameters, honest store epochs bounded by the horizon, held states before the next upgrade, the run and terminal stake floors, and absence of the anchor parent from honest stores through the limit.
  It assumes no honest held block with a zero state root (`HeldBlockStateRootsNonzero`).
  Honest participants start at the store initialized from the anchor state and block, which share a slot at the start of an epoch.
  The slot duration is positive, and the delays fit.
  An epoch has more than one slot.
  The caller's run starts from the anchor's fast-confirmation store, with the first call after the anchor state's epoch.
  The caller reads each successive slot and calls at its computed start.
  At the selected call by the limit it reads its slot and replaces its base with the observed justified block.
  Through the limit, when an up-to-date honest store reads its slot and its justified epoch exceeds the anchor's justified epoch, an honest validator has signed a vote targeting that checkpoint.
  The vote is from an earlier slot and appears in a message sent by the store's event time.

- In Lean, `Store.ForwardReachable.finalized_epoch_add_two_le` (`Consensus/Proofs/ForkChoice/CheckpointBlocks.lean`) states the timing of a finalized checkpoint other than the anchor's ([#2059](https://github.com/ethereum/EthLib/issues/2059)).
  The store is forward reachable from the store initialized from the anchor state and block, and it reads its current epoch.
  Suppose its finalized checkpoint differs from the anchor's.
  Then that checkpoint's root has a block epoch at most its epoch, and its epoch plus two is at most the current epoch.
  It assumes the anchor invariant, that the anchor block is not after the anchor state and that the anchor state does not hash to the zero root, a positive slot duration and epoch length, and a history of at least two epochs of block roots.

- In Lean, `Base.pairwise_zip_of_pairwise` (`Base/Proofs/List.lean`) states that a relation that holds pairwise on a list holds pairwise on the first items of its zip.
  `List.takeWhile_eq_take`, `List.dropWhile_eq_drop` and `List.findIdx?_eq_of_nodup` move to `Base/Proofs/List.lean` from `Networking/Proofs/Devp2p/ForkId.lean`.
  `Consensus.mem_array_foldl_insert` (`Consensus/Proofs/ForkChoice/FastConfirmation/Basic.lean`) is public.

- In Lean, shared lemmas replace sums, folds and 64-bit facts that several modules proved again.
  `Base/Proofs/List.lean` gains `sum_map_filter_le`, `add_sum_map_range_le`, `sum_map_range_getElem?` and `sum_map_add`.
  `Base/Proofs/MapM.lean` gains `foldlM_ok_le_add_sum`, a bound on a measure that a fold raises.
  `Base/Proofs/Uint64.lean` gains `toUInt64_lt_of_lt`, `mod_le` and `toNat_sub_mod`.

- In Lean, `Consensus.decodeGossipAtTopic` (`Consensus/Gossip/Decode.lean`) decodes the payload of a gossip message at the bound of its topic.
  The bound is that of the fork that the topic's digest names, so the caller passes no fork and no bound.
  That fork is the fork of the first epoch with the digest, as `forkOfDigest` finds it.
  A digest that no epoch has raises `BoundsError.unknownDigest`, code 305.
  A digest that only the far future epoch has raises `BoundsError.unscheduledDigest`, code 306, since no message has it.
  The gossip decoder and the response chunk decoder take this fork from one definition, `Consensus.forkOfScheduledDigest` (`Consensus/ReqResp/Bounds.lean`).
  A name that is no topic of the fork raises `BoundsError.topicNotAtFork`, code 303.
  A malformed topic raises the new codes of `Networking.Gossip.TopicError`, 201 to 204, and refused data the code of `PayloadError`.
  The new `gossip_decode_at_topic` of `ethlib.consensus` returns the names of the fork and the topic, with the payload.
  `EthLib.Consensus.Proofs.Gossip.Decode` states that a decoded message is one that the payload decoder accepts at the bound of a topic of its fork (`decodeGossipAtTopic_eq_ok`).
  Each refusal of the topic has its theorem: a malformed topic, an unknown digest, a digest of the far future epoch alone, and a name that is no topic of the fork.
  With `digestsIdentify`, a message that decodes from the topic of an epoch's digest has that epoch's fork and that topic (`decodeGossipAtTopic_fork_of_digest`).
  A message that a node serializes at that fork, sent on that topic, decodes and reads back (`decodeGossipAtTopic_message`).
  The epoch must not be the far future one, and the message must fit the payload cap and the size limit of the topic.
  A decoded payload is within the largest size of the type of its topic (`size_le_of_decodeGossipAtTopic`).

- In Lean, `Base.map_fst_zip_prefix` (`Base/Proofs/List.lean`) states that the first items of a zip are a prefix of the first list, whatever the two lengths.
  `blockBlobs_sublist` (`Consensus/Proofs/BeaconApi/Blocks.lean`), `ReservedReplay.selected_allocation_round_sum_le` (`Consensus/Proofs/DirectSafety/Apriori/Ownership.lean`), `ledger_processSyncAggregate` (`Consensus/Proofs/Transition/BlockLedger.lean`) and `syncAggregate_floor` (`Consensus/Proofs/Transition/EffectiveFall.lean`) read its `.sublist` in place of their own proofs.

- In Lean, `ancestor_ghost_payloadTree_of_honest_support` (`Consensus/Proofs/Models/ForkChoice/PayloadTree.lean`) is Lemma 2 of the fast confirmation paper ([arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4), Appendix A.1) on the tree of payload-status nodes ([#2057](https://github.com/ethereum/EthLib/issues/2057)).
  Each block has a pending node, used before its payload status is known, and under it an empty and a full node.
  Take a bound for each block of the chain from just above `a` up to and including `b`.
  The bound caps the weight of its pending node plus that of any other child of the parent node it builds on.
  It also caps the weight of its pending node plus that of the other payload status of that parent.
  That second cap applies only when that status is in the view.
  Suppose the supporters of each such pending node in a set of validators hold more than half of its bound.
  The pending node of `b` must also be in the view, since GHOST only visits nodes of the view.
  Then LMD-GHOST from the pending node of `a` ends at the pending node of `b` or below it, at any payload status.

- In Lean, `E2store.readIndex_eq_ok_iff` in `EthLib.Serialization.Proofs.E2store` says that the data of an e2store index record reads exactly as its first number, its offsets and its count.
  Each takes 8 little-endian bytes, and an offset is in two's complement, as the SlotIndex document lays out.
  Era files read their SlotIndex records this way.
  Era1 files read their BlockIndex record the same way, since the era1 document gives no width or sign.
  So the reader takes all 8 bytes of each number, and returns the one index that the data writes.
  No statement changes.

- In Lean, the column builder of PeerDAS ([EIP-7594](https://eips.ethereum.org/EIPS/eip-7594)) succeeds on full rows, and the sidecars it builds from blobs pass the batch check ([#4615](https://github.com/ethereum/EthLib/issues/4615)).
  `getDataColumnSidecars_exists_ok` (`Consensus/Proofs/DataAvailability/Column.lean`) needs each row to have a cell and a proof per column, and before Gloas as many rows as commitments.
  `getDataColumnSidecars_exists_ok_of_computed` gives the same for the rows of blobs, under a preset of at most 128 columns, and before Gloas one blob per commitment.
  `size_computeCellsAndKzgProofs` says that a computed row has the 128 cells and the 128 proofs of an extended blob.
  `verifyDataColumnSidecarKzgProofs_of_getDataColumnSidecars` assumes a well-formed trusted setup, and needs cells, proofs and commitments from the same blobs, in order.
  Those commitments are the carried ones before Gloas, and those of the bid from Gloas.

- In Lean, `Cryptography/Sec1.lean` writes the point encoding of SEC 1 v2 once, for every short Weierstrass curve over an odd prime field ([#4695](https://github.com/ethereum/EthLib/pull/4695)).
  `Sec1.encode` and `Sec1.decode` are the conversions of §2.3.3 and §2.3.4, with the typed error `Sec1.Sec1Error`, and `Sec1.validatePublicKey` is the public key validation of §3.2.2.1.
  `Sec1.decode_eq_ok_iff` (`Cryptography/Proofs/Sec1.lean`) says that octets decode to a point exactly when they are one of its encodings, so decoding is canonical.
  `Sec1.decode_encode` is the round trip, and `Sec1.decompress_eq_ok_iff` says that decompression finds the point of the requested parity exactly when one exists.
  They assume a prime `p` and a square root that obeys `Sec1.IsSqrt`, which `Sec1.isSqrt_sqrt3Mod4` proves for `α^((p + 1) / 4)` when `p = 3 mod 4`.
  `Sec1.eq_of_decode_eq_ok` says that two octet strings of one length that decode to one point are equal.
  `Sec1.validatePublicKey_eq_ok_iff` states the checks of validation, and `Sec1.validatePublicKey_eq_ok_iff_nsmul` says that, through a map onto a field, validation accepts exactly the points of the curve other than `O` with `n Q = 0`.

- In Lean, Keccak-256 over a permutation oracle is related to Keccak-256 over a function, and its permutation calls are counted ([#2767](https://github.com/ethereum/EthLib/issues/2767)).
  `mmap_absorbBlocks`, `mmap_stateBeforeLastPermutation`, `mmap_spongeAbsorb`, `mmap_keccak256LanesWith` and `mmap_keccak256With` (`Cryptography/Proofs/Hash/Keccak/Basic.lean`) say that a monad morphism maps the sponge over `f` to the sponge over its image of `f`.
  The lemmas `absorbBlocks_pure` to `keccak256With_pure` keep their statements, and now follow from these at the embedding of the identity monad.
  In `Cryptography/Proofs/Hash/Keccak/QueryBound.lean`, `simulateQ_keccak256LanesWith` and `simulateQ_keccak256With` apply this to answering the oracle's queries with a query implementation.
  `simulateQ_keccak256LanesWith_of_pure` and `simulateQ_keccak256With_of_pure` say that when a function `g` answers each call, the hash is `pure` of its value over `g`, as in the real world of the random-permutation model.
  `isQueryBoundP_absorbBlocks`, `isQueryBoundP_stateBeforeLastPermutation`, `isQueryBoundP_spongeAbsorb`, `isQueryBoundP_keccak256LanesWith` and `isQueryBoundP_keccak256With` say that the sponge makes at most `c` selected queries per block of the padded message when each call makes at most `c`.

- In Lean, `SubmitBlockRequest.servable` (`Consensus/RelayApi.lean`) says whether the block scoring rule lets a relay serve a submission ([#2131](https://github.com/ethereum/EthLib/issues/2131)).
  From Deneb, its bid value must pass the check against the proposer's fee recipient.
  `SubmitBlockRequest.servable_iff` (`Consensus/Proofs/RelayApi.lean`) states that check in Wei, and `SubmitBlockRequest.servable_of_lt_deneb` says that before Deneb the rule sets no condition.

- In Lean, `RelayApi.verifyBidValue` (`Consensus/RelayApi.lean`) is the check of the Deneb builder specification that the value of a bid is the payment of its builder to the fee recipient ([#2125](https://github.com/ethereum/EthLib/issues/2125)).
  `verifyBidValue_iff` (`Consensus/Proofs/RelayApi.lean`) says that it passes exactly when the balance change of the fee recipient is the value plus the withdrawals to it, in Wei.
  In Python, `relay_verify_bid_value` runs it on an SSZ payload.

- In Lean, `accessStorageKey_fst_of_mem_accesses` (`Execution/Proofs/Transactions/AccessListWarm.lean`) says that a slot of the access list of a transaction is warm in every frame that its message reaches ([#4569](https://github.com/ethereum/EthLib/pull/4569)).
  That holds at any depth and after any call that failed, so SLOAD and SSTORE price it as warm there.
  `accessAddress_fst_of_mem_accesses` says the same of an address of the access list.
  `RunReaches.accessesLe` and `RunBurns.accessesLe` (`Execution/Proofs/Evm/Call/AccessesRun.lean`) say that every frame a run reaches, and the frame it ends in, hold every access of its start.

- In Lean, `processMessage_accessesLe` (`Execution/Proofs/Evm/Call/AccessesGrow.lean`) says that every call and creation ends with every access of the substate it is sent with ([#4568](https://github.com/ethereum/EthLib/pull/4568)).
  That holds whether its frame fails or not.
  `Substate.AccessesLe` (`Execution/Proofs/Evm/Instructions/Static.lean`) is the relation: one substate holds every accessed address and storage key of another.
  `accessesLe_processMessage` and `accessesLe_processCreateMessage` state it for one call and one creation.
  `stepRules_accessesLe` says that each step keeps every accessed address and storage key, so the step rules carry the accesses.

- In Lean, `Node.validRecord_isSome` (`Engine/Proofs/Node/Replay.lean`) says that every valid block of a node reached from a starting block has a record, so its body runs again ([#4557](https://github.com/ethereum/EthLib/pull/4557)).
  `Node.view_isSome` says that such a node has a chain view, and `Node.Reachable.validRecord_eq` that the record of a valid block stays the same in every later node.
  `Node.Reachable.chainAt_eq` (`Engine/Proofs/Node/Ancestry.lean`) says that the chain at a valid block stays the same in later nodes.
  They assume that the last node they read knows no block under the parent hash of its starting block, which would close a cycle of block hashes.

- In Lean, `Node.forkchoiceUpdatedStep_of_newPayloadStep_invalid` (`Engine/Proofs/Node/LatestValid.lean`) says that a later update to a payload answered `INVALID` answers `INVALID` with the same latest valid hash ([#4555](https://github.com/ethereum/EthLib/pull/4555)).
  That update leaves the node as it was.
  The node is reached from a starting block, and the payload passed the checks before execution.
  `Node.Grounded` (`Engine/Proofs/Node/Grounded.lean`) is the invariant behind it, and `Node.grounded_of_start` with `Node.Reachable.grounded` shows that every such node keeps it.

- In Lean, `Run.getBeaconProposerIndex_ok` in `EthLib.Consensus.Proofs.Transition.AssignedProposers` says that, from Fulu, each state that a run reaches from genesis has a proposer for its slot ([#4493](https://github.com/ethereum/EthLib/pull/4493)).
  That proposer is a validator of the registry.
  It needs a preset with at least one slot in an epoch.
  `AssignedProposers.selected`, in the same module, says that a proposer read from a state that holds `AssignedProposers` is an assigned validator of the registry.
  Before Fulu that proposer is drawn from the active validators.

- In Lean, `DirectSafety.twoRunsForgeAdvantage_le_coCdhAdvantage` (`Consensus/Proofs/DirectSafety/SignedForgery.lean`) bounds a forged header call of two runs against `n` honest keys by `n * q` times a co-CDH solver ([#3433](https://github.com/ethereum/EthLib/issues/3433)).
  `Security.multiByteForgeAdvantage_le_coCdhAdvantage` (`Cryptography/Proofs/Bls/Security/MultiKeyBytes.lean`) carries the BLS bound against `n` keys to EthLib's bytes.
  `DirectSafety.exists_wins_of_not_bls_verifySoundOn` shows that a failure of the assumption on the header calls of signed direct safety is a winning call.
- In Lean, `Sphincs.Unforgeability.Bridge.stronglyUnforgeable_randomPermutationModel` (`Cryptography/Proofs/Sphincs/Unforgeability/Permutation.lean`) bounds a leanSPHINCS forgery by `(q + 264685) / 2^127`, with Keccak-256 over a uniform permutation.
  `q` counts only the adversary's own calls of the permutation and its inverse.
  `stronglyUnforgeable_randomPermutationModel_two_pow_nineteen` rounds the slack up to `2^19`.
- In Lean, `Sphincs.isChargeBound_keyGenWith_permutations`, `isChargeBound_signWith_permutations` and `isChargeBound_verifyWith_permutations` (`Cryptography/Proofs/Sphincs/QueryBound.lean`) bound the Keccak-f[1600] permutation calls of leanSPHINCS key generation, signing and verification by 271361, `481350 + 3 * 2^32` and 515, on every path.
- In Lean, `Sphincs.Unforgeability.Bridge.stronglyUnforgeable` (`Cryptography/Proofs/Sphincs/Unforgeability.lean`) bounds a leanSPHINCS forgery by `(q + 264684) / 2^127`, where `q` counts only the adversary's own hash calls.
- In Lean, `Xmss.Unforgeability.stronglyUnforgeable` (`Cryptography/Proofs/Xmss/Unforgeability/AdversaryBudget.lean`) bounds an XMSS forgery by `(qH + 318) / 2^127` ([#3373](https://github.com/ethereum/EthLib/issues/3373)).
  The forger makes at most `qH` calls of `H` and at most `2^32` signing requests, and the requests cost nothing in the bound.
  `XmssSecurity.Bridge.realGame_le_model` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/Bridge/Security.lean`) now holds the hops from the real game to the model's game, and `realGame_security` keeps its statement.
- In Lean, `BeaconApi.dutiesResponse_proposer_error_code_of_run` (`Consensus/Proofs/BeaconApi/DutiesReachable.lean`) classifies the failures of a proposer answer ([#3585](https://github.com/ethereum/EthLib/issues/3585)).
  From Fulu, at a state that a run from the Phase 0 genesis state built from deposits reaches, such an answer that fails has code 400.
  It takes the bounds of `dutiesResponse_proposer_error_code` on the slots of the epoch and on the slot of the state.
  `Run.assignedProposers` (`Consensus/Proofs/Transition/AssignedProposers.lean`) says that along such a run, from Fulu, each entry of the lookahead names a validator with an assigned activation epoch.
  `BeaconApi.dutiesResponse_proposer_error_code_of_run` reads this invariant.
  `initializeProposerLookahead_drawn` (`Consensus/Proofs/Proposers.lean`) says that entry `k` of a lookahead drawn from a state is a proposer that the state draws for the epoch that is `k / SLOTS_PER_EPOCH` epochs after the current one.
  `Internal.AssignedProposers` (`Consensus/Proofs/Transition/ValidatorStep.lean`) becomes `AssignedProposers` (`Consensus/Proofs/Transition/AssignedProposers.lean`), with the same body.
  Four lemmas about it become public there: `getBeaconProposerIndices_assigned`, `initializeProposerLookahead_assigned`, `AssignedProposers.transfer` and `AssignedProposers.refresh`.
  `AssignedProposers.transfer` relates states of two forks.
  `upgradeNext_proposerLookahead` (`Consensus/Proofs/Transition/ProposerLookahead.lean`) and `registryLifecycle_processEpoch` (`Consensus/Proofs/Transition/RegistryLifecycle.lean`) become public.
  No public statement changes.

- In Lean, `syncCommitteesResponse_error_code_of_keys` (`Consensus/Proofs/BeaconApi/Committees.lean`) gives a condition under which every error of the sync committees answer has code 400 ([#3585](https://github.com/ethereum/EthLib/issues/3585)).
  From Altair, a validator of the registry holds each key of the current and the next sync committee.
  Before Altair the state holds no sync committee, and the answer gets code 400.
  From Altair, an epoch outside the current and the next period of the state gets code 400.
  For the current or the next period, the lookup of each key names a validator, so the answer has a value.
  `syncCommitteeOf_ok`, `syncCommitteeOf_error_code`, `epochSyncCommittees_ok_of_keys` and `resolveValidatorId_pubkey_isSome` carry these steps.
  `syncCommitteesResponse_error_code_of_run` (`Consensus/Proofs/BeaconApi/SyncCommitteesReachable.lean`) applies it to a state of a run from a genesis of deposits.
  On a state not known to satisfy the hypothesis, such as a decoded checkpoint state, a key that no validator holds still gives code 500.

- In Lean, `getBeaconProposerIndex_congr_of_seed` (`Consensus/Proofs/Accessors.lean`) says that two states of one fork get the same result from `getBeaconProposerIndex`, an error included ([#4245](https://github.com/ethereum/EthLib/issues/4245)).
  It takes an equal slot and, from Fusaka, equal proposer lookahead vectors.
  Before Fusaka, it also takes an equal seed of the current epoch with the proposer domain and equal checked active indices of that epoch.
  Before Fusaka, it also takes an equal effective balance at every position of the registry of the state on the right of its equation.
  `getBeaconProposerIndex_congr` follows from it, with an unchanged statement.
  `RunStart.afterBlocks_succ` (`Totality/ChainHolds.lean`) says that one more block adds the step to the supply, effective, load, ceiling and slashed bounds of a run start.

- In Lean, `readP256_eq_ok_iff` in `EthLib.Networking.Proofs.Libp2p.Tls` says that the libp2p TLS reader of a P-256 key accepts exactly a SubjectPublicKeyInfo of 26 fixed octets (RFC 5480 §§2.1.1, 2.1.1.1, 2.2), then octets that the uncompressed decoder accepts, and returns their point ([#4261](https://github.com/ethereum/EthLib/pull/4261)).
  So it refuses another key type or curve, another parameter form, a long length form, an unused bit and a trailing octet.
  `size_of_readP256_eq_ok` derives that such a SubjectPublicKeyInfo has 91 octets.
  The proof reads public lemmas of `EthLib.Serialization.Proofs.Der` on a short value and on the values that a SEQUENCE holds; `Proofs.Der.size_eq_length` is public too.
  No statement changes.

- In Lean, `Secp256r1.decodeUncompressed_eq_some_iff` in the new module `EthLib.Cryptography.Proofs.Secp256r1.Encoding` says that the uncompressed decoder of SEC 1 v2 §2.3.4 accepts exactly the bytes `04 ‖ x ‖ y` of the affine points `(x, y)` on the curve, and returns that point ([#4260](https://github.com/ethereum/EthLib/pull/4260)).
  So it refuses the octet `00` of `O`, every prefix other than `04`, every length other than 65 bytes, a coordinate of `p` or more, and a pair off the curve.
  No statement changes.

- At every fork, the simulated logs that a message starts with change nothing else that it computes ([#3584](https://github.com/ethereum/EthLib/issues/3584)).
  The new module `EthLib.Execution.Proofs.Evm.Call.SimulatedLogsErase` defines `Evm.prependSimulatedLogs`, `Evm.eraseSimulatedLogs` and `StepResult.prependSimulatedLogs`.
  `step_prependSimulatedLogs` says that a step from any frame with logs in front of its simulated logs gives the same result with them in front, so no step reads them.
  `processMessage_prependSimulatedLogs` and `processCreateMessage_prependSimulatedLogs` say that logs put in front of the simulated logs at the start stay in front at the end, and nothing else changes.
  `processMessage_eraseSimulatedLogs`, `processCreateMessage_eraseSimulatedLogs` and `Transactions.processMessageCall_eraseSimulatedLogs` say that two runs that differ only in their starting simulated logs end alike but for them.
  No statement changes.

- `Xmss.chainStarts` builds the 58 chain starts with `Vector.flatMap` over the 29 derivations, and `Xmss.Internal.digit` reads a digit with one shift and `% 4` ([#4255](https://github.com/ethereum/EthLib/pull/4255)).
  The new lemma `Xmss.getElem_cast_flatMap_halves` in `EthLib.Cryptography.Proofs.Xmss.Ots` gives chain `i` as half `i mod 2` of derivation `floor(i / 2)`.
  The statements of `Xmss.chainStarts_seedPrf` and `XmssSecurity.Bridge.halves_eq` follow the new body of `chainStarts`.
  Both functions keep their values, and `Xmss.digit_val` keeps its statement.

- `registryLifecycle_processParentExecutionPayload` (`Transition/RegistryLifecycle.lean`) states that, from Gloas, successful processing of the parent payload preserves each existing validator's index and any assigned activation and exit epochs ([#4243](https://github.com/ethereum/EthLib/issues/4243)).
  `registryLifecycle_processBlock` in the same file, `block_balances` in `Transition/BlockCredits.lean` and the signed-conflict slashing theorem in `DirectSafety/Includable.lean` read it.
  It replaces two copies of the same proof.

- In Lean, `getPendingAttestingIndices_lt` in `EthLib.Consensus.Proofs.Transition.EpochJustification` says that each attester of a pending attestation is in the registry, at every fork.
  It was a private Phase 0 lemma of the upgrade to Altair.
  The totality of the unslashed signers and the upgrade to Altair read it ([#4253](https://github.com/ethereum/EthLib/pull/4253)).

- `registryLifecycle_processOperations` (`Transition/RegistryLifecycle.lean`) says that the operations of a block keep the lifecycle of the registry.
  `registryLifecycle_processBlock` and the effective-balance fall read it.

- `Run.registryWithinLimit_of_room` (`ForkChoice/BlockRuns.lean`) bounds, at every fork, the registry at the end of a run that starts at the anchor and stays at the anchor's fork.
  From Gloas, a run that ends within the horizon keeps its registry within the limit, given the anchor's registry room.
  Before Gloas, the type bounds it.
  `Execution.quorumDriftWithin` reads it at the counting state.
  `registryWithinLimit_of_anchorRoom` (`ForkChoice/BlockRuns.lean`) is the arithmetic that it shares with `Store.ForwardReachable.registriesWithinLimit_of_room` and the confirmed-root proof.
  A registry at an epoch within the horizon fits the anchor's room if it grew by at most one epoch of pending deposits per epoch.

- In Lean, the payload of the parent has a balance ledger from Gloas, and its old validators read at both ends are later.
  `BlockLedger.ledger_processParentExecutionPayload` changes no balance outside a set of converted validators.
  That set has no more members than a payload can carry consolidation requests; no balance rises, and only a conversion lowers one.
  `BlockLedger.lives_processParentExecutionPayload` says that an old validator read at both ends is later at the end, and that a new validator is not activated.
  `BlockCredits.block_balances` reads them.

- The fresh-slot facts of a change of an account, of new code and of a record of a read are now shared lemmas ([#4235](https://github.com/ethereum/EthLib/issues/4235), second part).
  `TransactionState.freshSlots_modifyState`, `freshSlots_setCode` and `freshSlots_recordAccountRead` in `EthLib.Execution.Proofs.State.FreshSlots` are new public lemmas, taken from private copies in `EthLib.Execution.Proofs.Transactions.StateGasUsed`.
  The new lemma `StateGasMeter.stateGasUsed_absorb_sub` in `EthLib.Execution.Proofs.Evm.Gas.StateGas` gives the net state gas of any merge of a child, and `stateGasUsed_absorb` now follows from it.
  The new lemma `StateGasMeter.stateGasUsed_charge` there proves that a charge of execution gas keeps the net state gas, in place of three proofs by hand in the slot-surplus proofs.
  No statement changes.

- The rebuild proof of a message and the proof that a message pays for its slots take each nonce or code they keep from the proof that every message keeps them ([#4235](https://github.com/ethereum/EthLib/issues/4235), first part).
  `KeepsNonceOrCodeFrame`, `KeepsNonceOrCodeCall` and `KeepsNonceOrCodeCreate` in `EthLib.Execution.Proofs.Evm.Call.NonceOrCode` are now public.
  The new lemmas `stepRules_keepsNonceOrCodeFrame`, `keepsNonceOrCodeFrame_step`, `keepsNonceOrCodeCall_rollbackOnError` and `keepsNonceOrCodeCreate_depositCode` there state the rule of each step, call and creation.
  `keepsNonceOrCode_setCode_of_not_hasNonceOrCode` in `EthLib.Execution.Proofs.Evm.Call.NonceOrCodeWrites` proves that new code at an account with neither a nonce nor code keeps each nonce or code; the rebuild proof of a delegation uses it.
  `EthLib.Execution.Proofs.Evm.Call.Rebuild` now imports `EthLib.Execution.Proofs.Evm.Call.NonceOrCode`.
  No statement changes.

- Each fact that a write of a transaction state keeps each nonce or code now has one proof ([#4144](https://github.com/ethereum/EthLib/issues/4144)).
  The new module `EthLib.Execution.Proofs.Evm.Call.NonceOrCodeWrites` holds `HasNonceOrCode`, `KeepsNonceOrCode` and the lemma of each write, below both the rebuild property and the theorems on messages.
  None of them needs the rebuild property of the state.
  `keepsNonceOrCode_setStorage`, `_setTransientStorage`, `_touchAccount`, `_createEther`, `_setAccountBalance`, `_depositCode` and `_startState` are new, and `keepsNonceOrCode_of_getAccountOptional` and `keepsNonceOrCode_rollbackOnError` are now public.
  The `RebuildState` lemmas of the same writes keep their statements, and take their second half from these.
  `EthLib.Execution.Proofs.Evm.Call.NonceOrCode` no longer imports `EthLib.Execution.Proofs.Evm.Call.Rebuild`.

- `processTransaction_gasLeft_le_of_glamsterdam` proves that from Glamsterdam the execution gas left and the reservoir left of a transaction are at most its gas limit less its intrinsic gas, so its gas used before the refund never floors at zero ([#4038](https://github.com/ethereum/EthLib/issues/4038)).
  `processMessageCall_stateGasUsed_nonneg` proves that the net state gas of the message of a transaction is at least 0, for a message that runs at its recipient from a state with no fresh slot, with no other hypothesis on the state before the transaction.
  SOUNDNESS.md ("Transaction gas") no longer records this as a gap.

- `processMessage_messagePays` and `processCreateMessage_messagePays` prove that from Glamsterdam every call whose code runs at an account with a nonce or code, and every creation at an address with neither, pays for the fresh slots it counts (`MessagePays`), whether or not it ends with an error ([#4038](https://github.com/ethereum/EthLib/issues/4038), sixth part).
  A message that fails rolls back its state gas to the floor of its meter, and its counted slots to those of its start, with no hypothesis on the state.
  `accountDeployable_of_create_step` is now public.

- `paysSlots_messageInstruction` proves that from Glamsterdam each call and creation pays for the fresh slots it counts (`PaysSlots`), given that each message it sends pays (`MessagePays`) ([#4038](https://github.com/ethereum/EthLib/issues/4038), fifth part).
  `paysSlots_step` gives the same for every step of a running frame whose code, when not empty, runs at an account with a nonce or code.

- `slotSurplus` is the net state gas of a frame of EIP-8037, less the state gas of a new slot for each fresh slot of an account with a nonce or code ([#4038](https://github.com/ethereum/EthLib/issues/4038), fourth part).
  `PaysSlots` relates two frames when the second failed (it stops with an error, and its meter rolled back unless it reverted), or when, without an error, its surplus did not drop; it is a preorder (`PaysSlots.refl`, `PaysSlots.trans`).
  `paysSlots_instruction` proves that from Glamsterdam each instruction that gives the next frame keeps it, from a running frame whose current account has a nonce or code.
  `MessagePays` states what a message must pay for its slots, from the floor of its meter.

- `keepsNonceOrCode_processMessage` and `keepsNonceOrCode_processCreateMessage` prove that from Spurious Dragon every call and creation lowers no nonce and keeps a nonce or code wherever an account has one, with no hypothesis on the state ([#4038](https://github.com/ethereum/EthLib/issues/4038), third part).
  `processMessage_rebuildState` and `processCreateMessage_rebuildState` also need the rebuild property of the state, a code condition at the target or a deployable target, and a value condition.
  `stepRules_keepsNonceOrCode` gives the same for each step, at every fork.

- `nonceOrCodeFreshSlots` counts the fresh slots of the accounts with a nonce or code, the only accounts where code runs ([#4038](https://github.com/ethereum/EthLib/issues/4038), second part).
  `sstoreStateGas_sub_sstoreStateRefill_of_hasNonceOrCode` proves that from Glamsterdam a storage write at such an account pays for them: its state gas net of its refill is the state gas of a new slot times their change.
  The count stays through a read, a write of transient storage, a change that keeps the nonce and the code, a move of ether, a touch, a nonce rise or new code at an account that already has a nonce or code, and the start of a creation at an account with none.
  A rollback on the same block that keeps the created accounts restores the count of its snapshot, when each account created since had no nonce or code there (`nonceOrCodeFreshSlots_restoreTxState`).

- `TransactionState.freshSlots` is the finite set of slots whose word was zero before the transaction and is not zero now, by `mem_freshSlots` ([#4038](https://github.com/ethereum/EthLib/issues/4038), first part).
  A transaction with no write has none (`freshSlots_ofBlock`), and a storage write adds or removes only its own slot (`freshSlots_setStorage`, `card_freshSlots_setStorage`).
  `sstoreStateGas_sub_sstoreStateRefill` proves that from Glamsterdam the state gas of a storage write, net of its refill, is the state gas of a new slot times the change in the number of fresh slots.

- `Schedule.Bounded` checks that every fork of a fork identifier schedule is below `2^64`, as EIP-2124 and EIP-6122 hold each fork as a `uint64` ([#3855](https://github.com/ethereum/EthLib/issues/3855)).
  `readSchedule_bounded` proves that the schedule reader of the exports returns only such schedules, and `mainnet_bounded` that mainnet is one.
  For such a schedule, `checksumInput_eq_iff` proves that the checksum input holds each fork whole, and `forkId_next_toNat` that `FORK_NEXT` holds the next fork whole.

- `processTransaction_stateGas_le_of_glamsterdam` proves that from Glamsterdam the state gas that a transaction adds to its block is at most the gas it used before its refund, so subtracting it for the execution gas of the block never floors at zero ([#3851](https://github.com/ethereum/EthLib/issues/3851)).

- `length_transactions_lt_of_checkBlock` proves that from Fusaka a block that passes its checks has fewer than `2^32 - 1` transactions, so every position of its block access list fits 32 bits ([#3849](https://github.com/ethereum/EthLib/issues/3849)).
  `applyBody_nonceChanges_le` proves that the body records no nonce above `2^64 - 1` when the state before it meets EIP-2681, so every nonce of the list fits 64 bits.
  `one_le_lengthPrefix_size`, `one_le_encode_size`, `joinEncodings_size_ge` and `encode_list_size_gt` bound the size of an RLP encoding from below.

- In Lean, `Base.hexValue?_toUpper` and `Base.hexBytesFrom?_map_toUpper` state that a hex digit, and a run of hex digits, decode the same in uppercase ([#3837](https://github.com/ethereum/EthLib/issues/3837)).
  The SSZ JSON codec uses them for its case rule.

- At a state where the facts of a chain hold, an attester slashing of one validator by two signatures on a double or surround vote succeeds at its turn in a block within the limits ([#3431](https://github.com/ethereum/EthLib/issues/3431)).
  Otherwise the validator is already slashed there.
  A slashing that succeeds leaves the validator slashed, with its key, in the state right after it.
  `DirectSafety.processAttesterSlashing_single_slashed_or_accepted_at` (`DirectSafety/Includable.lean`) states it for a key whose validator is activated and not yet withdrawable at the epoch of a state of a run.
  The pair of votes is a `DirectSafety.VotePairAt`, and the result is conditional on the inclusion of the slashing and on the success of the steps before it.
  The block is at a strictly later slot in the epoch of that state or the next, at the same fork, and the slots up to it advance successfully.
  In the next epoch, three requirements apply.
  The block's epoch is at most the first epoch of the chain plus its number of epochs.
  `SignersAtEnds` holds for the slots up to the block.
  The signer epoch is the epoch before that state's, or epoch 0 itself when that state is in epoch 0.
  At the last slot of the epoch of that state, after its roots are cached, the signers of the signer epoch hold at most the current total active balance of the cached state.
  That balance is the total active balance of the epoch of that state.
  Before Altair, the signers are the unslashed attesters of the pending attestations of the signer epoch that match the source.
  From Altair, for each participation flag, the unslashed validators active in the signer epoch that set it hold at most that balance; the bound is per flag, not on their union.
  The comparison is required only when those reads succeed.
  No fact of a chain gives that comparison.
  The chosen validator, if unslashed in that state, has a withdrawable epoch recorded in that state after the block's epoch.
  `slashValidator_total_of_block` (`Totality/ChainBlock.lean`) states that slashing succeeds at that turn, at the state that `SlashingTurn` (`Transition/Invariants.lean`) describes.
  `SlashRoom` with `slashValidator_total_of_room` (`Totality/SlashValidator.lean`) gives a room that suffices for slashing to succeed.
  `slashingTurn_kept` there states that the steps from the operations to that turn keep the frame, activity and the proposer.
  `slashingTurn_exits`, `slashingTurn_supply_le` and `slashingTurn_slashed_le` bound the exits, the supply and the slashed balances at that turn.
  `initiateValidatorExit_total_of_electra` states that an exit succeeds from Electra within bounds on the exit queue, the churn and the exit epochs.
  `run_of_advanceSlotsAcross` (`Transition/Trace.lean`) states that slots that advance a state across forks are a run.
  `slashings_initiateValidatorExit` states that an exit keeps the slashed balances.
  `forkVersions_eq_of_fork` states that two states at one fork, on chains from one genesis, hold the same versions.
  `DirectSafety.mem_keysAt_epoch_of_within` is `DirectSafety.mem_keysAt_epoch` with the registry limit in place of a fork before Gloas; `DirectSafety.mem_keysAt_epoch` keeps its statement.
  Some earlier private declarations are now public, with unchanged statements: `ExitsBelow`, `initiateValidatorExit_total_of_lt_electra`, `activeStep_operationsInput`, `RunBounded.size_le`, and `getBeaconProposerIndex_of_kept`, which moves from `Transition/BlockLedger.lean` to `Transition/BalanceDrift.lean`.
  `upgradeNext_forkVersions` and `forkVersion_of_lt_altair` move from `BeaconApi/Config.lean` and are public in `Transition/ForkVersions.lean`, outside the `BeaconApi` namespace.
  `getBeaconProposerIndex_slashDebit` (`Transition/BalanceDrift.lean`) is new: the exit, the slashed mark, the slashings write and the debit of a slashing keep the proposer that an earlier state reads.
  `DirectSafety.genesisValidatorsRoot_chainSteps` (`DirectSafety/Signatures.lean`) is new: steps of a chain keep the genesis validators root.
  `effectiveBalanceSum_eq_of_effectiveKept` (`Totality/SupplyBlock.lean`) is new: a step that keeps the size of the registry and each effective balance keeps their sum.

- `Store.getAncestor_pending_root` and `Store.isAncestor_of_getAncestor_root` (`ForkChoice/Store.lean`) are new.
  The first says that a walk from any node to a slot reaches the same root from that node's pending node.
  The second says that a walk from a pending start to a known block's slot that reaches that block's root gives descent to its pending node.

- `Store.isAncestor_getHeadFrom_of_sibling_bound` (`ForkChoice/PayloadGhost.lean`) shows that, from Gloas, the head walk from a node of the path descends from a viable target node.
  Below each node from that start to the target, the child toward the target must outweigh every viable rival that is not a payload decision of the previous slot.
  When any distinct viable rival exists, that child must also have positive weight.
  `Store.siblingBound_of_majority` gives that bound from a target whose votes exceed half the sum of the stake and the boost.
  `Store.getHeadFrom_of_visited` shows that, from Gloas, a head walk passing a node ends where the walk from that node ends.

- `Store.isAncestor_getHead_root` (`ForkChoice/Ghost.lean`) shows that the head's ancestry at a pending node reads only the head's root, at every fork.
  `Store.getCheckpointBlock_walk_root` (`ForkChoice/Store.lean`) shows that a checkpoint read is the root of a walk back to the first slot of the epoch, at every fork.
  `HonestRegistriesWithinLimit` and `Execution.honestRegistries_of_room` (`ForkChoice/FastConfirmation/HistoricalStatements.lean`) are now public, unchanged: from Gloas, honest registries stay within the limit while the stores' epochs stay bounded.

- `Store.HeadWeightAtMost` (`ForkChoice/HeadTotality.lean`) bounds the stake of every set of validators of a state that are active or known to equivocate: the weights that the weak-head test reads.
  `CheckpointHeadWeightCeiling` (`ForkChoice/FastConfirmation/HonestHeads.lean`) asks it of every honest justified state up to a time.
  It is the Gloas head endpoint's stake bound, restricted to the validators that the weak-head test reads.
  `Store.headWeightAtMost_of_effectiveBalanceSum_le` derives it from a bound on the registry's effective-balance sum.
  `Execution.honestHeadsExist_or_evidence_of_gated` gives honest heads at every fork, from the pre-Gloas premises before Gloas and the Gloas ones, gated, from Gloas.
  It takes the active-stake ceiling and the seed bound at every fork.

- `Store.getCheckpointBlock_of_descendant` (`ForkChoice/Store.lean`) shows that an ancestor of a tip reads the tip's checkpoint block, at an epoch whose first slot is at or before the ancestor.
  It is the converse of `Store.getCheckpointBlock_of_isAncestor`.
  `Store.isPreviousSlotPayloadDecision_eq_false` (`ForkChoice/Head.lean`) shows that a pending node, or a node of a block not from the previous slot, is no payload decision of the previous slot.

- `Store.isAncestor_getSupportedNode` (`ForkChoice/Head.lean`) shows that a supported node descends from a pending node exactly as the vote's block does, at every fork.

- `Store.weight_add_weight_add_stake_le_stake_withBoost_of_isChild` (`ForkChoice/SiblingCap.lean`) bounds two sibling nodes and a set supporting neither by a window plus one boost, for any tree and view of the store's votes.
  `Store.weight_add_weight_add_stake_le_stake_withBoost` is now its case for sibling blocks.

- `honestRegistries_of_gated` (`ForkChoice/FastConfirmation/HistoricalStatements.lean`) gives the honest registry bound at every fork from its Gloas form; before Gloas the type of the registry bounds it.

- `Store.FullParentsVerified` (`ForkChoice/PayloadGhost.lean`) says that, from Gloas, each held block that builds on a held full parent finds the parent's payload verified.
  `Store.Reachable.fullParentsVerified` (`ForkChoice/StoreEntries.lean`) proves it for a reachable store that holds no block at the anchor's parent root.
  `Store.onBlock_validateParentPayload` (`ForkChoice/Handlers.lean`) shows that a new block the handler accepts passed the check of its parent's payload.

- In Lean, the laws of a four-word Montgomery field are proved once in `Word64.Montgomery`, from the laws of its sum, difference and product that an instance of `Word64.Montgomery.Laws` gives ([#3827](https://github.com/ethereum/EthLib/issues/3827)).
  They are the bridge `toMont` to the shared field on eight limbs with its laws, `toFin_val_eq`, the read-back laws `toFin_zero` to `toFin_ofFin`, and the new `ofFin_toFin`.
  The helpers `element_ext`, `mont_ext`, `modulus_odd` and `eq_of_radix_mul_mod` are public there.
  Both base fields, of secp256r1 and of secp256k1, are instances; the secp256k1 product law that its instance reads is public as `Secp256k1.Montgomery.mul_val_words`.

- The secp256r1 double scalar multiplication of verification runs in Montgomery form on four words ([#3796](https://github.com/ethereum/EthLib/issues/3796)).
  `Secp256r1.Point.mulAdd_eq_jacobian` states that it equals the shared Jacobian chain on `Fp`, for every input.
  `Secp256r1.Montgomery.toFin_embedding` states that reading the four-word form back into `Fp` keeps the operations and is one to one.
  `Word64.Raw.val_injective` and `Word64.Raw.bit_iff` state that four words are determined by their integer, and that a bit read from them is a bit of it.
  `Word64.add4_spec` and `Word64.sub4_spec` give the integer of a four-word sum with its carry, and of a difference with its borrow.
  The word lemmas that were private in the secp256k1 field and that both fields use are public in `Word64`: `mulHigh_spec`, `add_with_carry`, `mac_spec`, `sub_split`, `yes_le_one`, `lowValue_lt`, `value_low_of_top_zero`, `rawOfNat_val`, and in the proofs `value_wide`, `val_narrow` and `wide_narrow`.

- `Store.ForwardReachable.registriesWithinLimit_of_room` (`ForkChoice/CheckpointBlocks.lean`) bounds registries from Gloas.
  A forward store whose epoch is within a horizon keeps its held and justified registries within the limit.
  The anchor's registry must leave room up to that horizon.
  The anchor state must satisfy the state invariant, and the anchor block must be at or before its slot.

- `Store.VotesHaveOrigins.exists_attestation_of_voteCountsFor` (`ForkChoice/VoteOrigins.lean`) works in a store whose latest votes have attestation origins.
  There a counted vote for a known node comes from an attestation at or after its block's slot.
  `Store.VotesHaveOrigins.slot_lt_of_voteCountsFor` adds that the block is before the current slot.

- `Store.filterNodeTree_root_ancestor` (`ForkChoice/PayloadGhost.lean`) holds at every fork.
  If parents have lower slots and filtering from a start node succeeds, each returned node's block root descends from the start's block root.

- `Store.boostScoreOfGloas_le_boostScore` (`ForkChoice/PayloadGhost.lean`) bounds the score of the boost from Gloas by the boost score of the LMD-GHOST model.

- `Store.getNodeChildren_ok_of_known` (`ForkChoice/Head.lean`) shows that the children of a node can be computed when the store holds its block.

- `Store.getSupportedNode_exists` (`ForkChoice/Head.lean`) shows that a vote for a held block supports a node of the store, at every fork.

- `PinDrift.Internal.total_band_of_setting` is public, in `PinDriftBound/Setting.lean`.
  In the pin's setting, take a pre-Gloas state on a run from the finalized state, by R's next epoch.
  When both total active balance reads succeed, each total is at most three halves of the other.

- `DirectSafety.exitChurnLimit_total` is public: it gives the total active balance read by a successful exit churn limit before Gloas.
  `ExitCharges` reads it for the pin reserve, and `BlockFold` reads it for the deposit churn bound.

- The proof of the pin reserve bound separates the estimates for balances, exits and rewards into modules.
  The helpers shared by these modules are public in the `PinDrift.Internal` namespace.
  The bound's statement and import path are unchanged.

- `Run.nil_append` drops an empty prefix, and `Run.snoc_append_eq` puts the split of a run before its final prefix step instead of after it.
  `PinDriftBound` reads both to split event replays.

- `Run.split_at_flip` cuts a run at a step that gains a property, and `ChainStep.epoch_le_succ` bounds one step's epoch increase by one.
  `PinDriftBound` reads them to locate changes along a run.

- `Run.cross_split` cuts a run at the slot that leaves a given epoch, and `Run.exists_epoch_split` cuts it at a state in a given epoch.
  `PinDriftBound` reads both, and `Run.split_next` follows from `Run.cross_split` with its statement unchanged.

- `Run.blockCount_le_epochs` bounds the blocks of a run by the slots of the epochs it touches.
  `PinDriftBound` reads it to count sync committee debits and credits.

- `Run.mem_balancePath_split` locates a balance-path state at a run boundary or inside a slot step before upgrades.
  `PinDriftBound` reads it to bound balances along the path.

- `ceil_div_le` bounds a rounded-up natural-number quotient by its numerator.
  `PinDriftBound` reads it for a rounded balance bound.

- `floor_add_ceil_le`, `rounded_add_ceil_le`, `rounded_add_floor_le` and `floor_le_of_lt` bound natural-number quotients and amounts rounded to an increment.
  `PinDriftBound` reads them to bound sums and compare balances.

- `signers_elsewhere_of_unseated` says that no member of a sync committee takes the position of a validator whose key the committee lacks, regardless of the member's participation bit.
  `processSyncAggregate_proposer` reads it, and the pin's bound on a position that a sync aggregate moves reads it in `PinDriftBound`.

- `Step.eq_slot_of_crossing` says that a step of a run that crosses an epoch is a slot step, and gives the step as that slot.
  `DirectSafety.Apriori.Internal.slot_of_crossing` now follows from it, and its statement is unchanged.
  The pin's drift bound, the penalty segments and the active-stake ceiling read it where a step leaves its epoch.

- `DirectSafety.Apriori.Internal.segment_slot_cases` splits a segment of a run that starts in an epoch: it stays in its epoch, or it ends with the slot of the epoch boundary after an inner run.
  `segment_events_cases` builds on it, and the pin's credit scan of a segment reads it.

- `DirectSafety.Apriori.Internal.segment_events_cases` splits the events of a segment of a branch that starts in an epoch.
  The segment stays in its epoch, or it ends with the slot of the epoch boundary after an inner run, and it gives the epoch passes of that run by their source.
  The cohort's penalties in `Penalties` and one key's pass debits in the pin's drift bound read it.

- `PinTerms` names the terms of `pinReserve`, `PinTerms.total` is their weighted sum, and `pinTerms` computes them from a call's state, its ancestor and the finalized block's state.
  `pinReserve` is `(pinTerms config state ancestor finalizedState).total`.
  Through `pinTerms`, it reads the churn of the a priori drift bound.
  The pin's drift bound in `PinDriftBound` reads the terms one by one.

- `PinTerms.capAt`, `PinTerms.dueAmount` and `PinTerms.exitedSlashable` read a key's cap, its due partial withdrawals and its exit from a state, as `pinTerms` does.
  `PinTerms.syncEnvelope` and `PinTerms.wide` are bounds that `pinTerms` computes from a total.
  `joiningStake` is the stake joining the active set, which `quorumReserve` and `pinTerms` both read, with `quorumReserve`'s value and statement unchanged.
  The pin's drift bound in `PinDriftBound` reads them at other states and totals.

- `ConsolidationQueueRise.Appends` says that the queue of pending consolidations only grows at its end inside a block, and `ConsolidationQueueRise.appendStep_processBlock` proves it for a block from Altair, with the frame and the registry lifecycle.
  `riseStep_processBlock` now follows from it.
  The pin's `block_step` reads it.

- `Execution.justifiedSigned_at` generalizes `Execution.justifiedHonestlySigned` to one receiver and any set of signers.
  A store's justified checkpoint after an epoch has a signer in a set `p`.
  This holds when the quorum voters outside `p` hold less than two thirds of the total in each state that the store counts in.
  `justifiedHonestlySigned` is its instance with `p` the honest set, and its statement is unchanged.
  The pin's reader takes `p` to be the voters of a call.

- `setting_runs_of_call` is public: it gives the runs and epochs of the pin's setting, for one call and one counting state.
  The finalized block's state is reached from genesis, and a split state from it.
  Runs from the split state reach the pulled-up state of the call and the counting state.
  The pin's reader reads it.

- `Run.slashed_withdrawable_eq` says that a validator that is slashed, with an assigned exit, keeps its withdrawable epoch along a run.
  The pin's floors read it for the keys that the counting branch slashes before the split.

- `Run.withdrawable_eq_exit_delay` says that a validator reached from genesis, if it is not slashed, has no withdrawable epoch before its exit is assigned.
  After the exit is assigned, its withdrawable epoch is exactly the withdrawal delay after it.
  It extends `Run.exit_withdrawable_delay` with the upper bound, and the pin's floors read it for the keys that the counting branch exits.
  The private invariant `ActivationExitOrder.Holds` gains the upper bound as a fifth conjunct.
  The new `Holds` implies the old one, so each reader of the old four conjuncts is unchanged.

- `hysteresis_of_run_slot` says that a slot step of a run from genesis ends within the bands of hysteresis.
  The step must reach the first slot of an epoch.
  It composes the epoch transition with the upgrades of the slot, which keep the bands because every effective balance is at most its cap.
  `run_boundaryEpoch` and the pin's charge lemmas read it.

- `DirectSafety.Apriori.Internal.FloorTrace.run_potential_floor_slash` is public: a key unslashed at the start of a run keeps its balance within the closed form of a slash, over one more epoch.
  The pin's `segment_potential_slash` reads it for the floor of a key that the counting run slashes.
  The clean and slashed potential bounds admit a fixed fork without an Altair floor; they retain the Fulu alternative and pre-Gloas endpoint.
  `run_potential_floor_once` and `run_potential_floor_slash` take `.inl fulu` or `.inr back`.

- `Run.exit_activated` says that a validator with an assigned exit, in a run from genesis, has reached its activation epoch.
  It lets a reader of `Step.slashed_activated` discharge its `exited` premise.
  The private invariant `ActivationExitOrder.Holds` gains it as a sixth conjunct.
  The new `Holds` implies the old one, so each reader of the old five conjuncts is unchanged.

- `DirectSafety.Apriori.Internal.perIncrement_exists` is public: the base reward per increment exists at a positive total when the scaled factor fits.
  The pin reads it to show that its base reward per increment is at least four.
  The pin's preset facts include `fits`, that the scaled base reward factor fits in a `Gwei`, which both presets meet.
  They also include `activation`, that the activation balance is at most the largest effective balance before Electra, which both presets meet.
  The pin reads `activation` for the bands of hysteresis through a chain of upgrades.

- `DirectSafety.Apriori.Internal.run_cuts_of_additive` sums a bound over the one-epoch segments of a branch, for any quantity that adds over `Run.append`.
  `run_cuts_le` is its instance for the cost of the replayed events.
  The pin's proposer-credit bound reads it for the credits of the block steps.

- `processBlockHeader_proposer` is public.
  It says that a block's header step reads the proposer of the block at the state before it.
  The pin's gross-credit count reads it for the proposer of a block step.

- `DirectSafety.Apriori.Internal.activeStake_eq_of_same_epoch` says that the effective balances active in an epoch sum the same at two states of one epoch of a run.
  `activeStake_same_epoch` and the pin's proposer-credit bound read it.

- `Run.pendingConsolidation_targets` says that each pending consolidation of a state of a run from genesis has its target in the registry.
  A request finds its target by pubkey in the registry, which only grows.
  The pin reads it to exclude a created key that only a consolidation funds.

- `DirectSafety.Apriori.Internal.effectiveAt_le_withdrawalMax` says that a key's effective balance at a state of a run from genesis is at most the largest one its credentials allow.
  The pin's floors read it.

- `slashedFlagAt_advanceSlot` says that advancing one slot keeps each slashed flag; `Step.slashed_activated` reads it.

- `Step.slashed_activated` says that a key which a step newly slashes was activated by the epoch of the step's start, from Electra.
  A key that has begun to exit before the step must be activated, as a hypothesis, and a block never appends a slashed key.
  The pin's closure of the created keys reads it.

- `Step.new_validators_unassigned` says that a step from Electra and before Gloas leaves every validator it appends with no activation or exit epoch; the pin's `created_first_state` reads it.

- A signing root in one domain type is never one in another, unless SHA-256 collides on the signing data ([#3433](https://github.com/ethereum/EthLib/issues/3433)).
  `computeSigningRoot_ne_or_collision_of_domain_ne` states it for two different domains, and `computeSigningRoot_ne_or_collision_of_domainType_ne` for two domain types at any fork versions and chains.
  `signingDataMessages` names the inputs of the node hash in the signing data of an object root and a domain.

- In Lean, `payloadInputs_processExecutionRequests` (PayloadInputs.lean) shows that from Electra to Fulu the requests of the execution layer in a block keep the inputs of a payload.

- A double or surround vote of signed direct safety, with a signature by the key alone on each data, gives an attester slashing that a state accepts exactly when it can slash the validator, when the state reads the fork versions of the signatures and the validator is slashable there ([#3431](https://github.com/ethereum/EthLib/issues/3431)).
  `processAttesterSlashing_eq_slashValidator_of_single` shows that a slashing whose two attestations name one validator, with both signatures verifying in the domains the state reads and the validator slashable there, returns what slashing that validator returns.
  `processAttesterSlashing_single_eq_slashValidator` and its run form apply it to `singleAttesterSlashing`, built from the two signed data of direct safety and two given signatures by the key alone, at a state that reads their fork versions and where the validator is slashable.

- Direct accountable safety has a one-third form, for the accountable keys and for the keys that signed conflicting objects ([#3429](https://github.com/ethereum/EthLib/issues/3429)).
  `derivedDrift_eq_zero_of_stableKeys` shows that the drift of a tail is zero when its unslashed active keys stay those of `x` not slashed since, with their effective balances, and no unslashed key leaves the active set at an epoch boundary (`StableKeys`).
  `accountable_safety_third` and `accountable_safety_signed_third` then bound the unslashed active stake at `x` by three times the stake of those keys, or the hashes show evidence.
  In both, the keys must stay stable up to one epoch past the later finalized epoch.

- On a chain whose digests name their forks, the digest of each update or bootstrap of a valid light client response names the fork of its epoch ([#2642](https://github.com/ethereum/EthLib/issues/2642)).
  `forkOfDigest_of_isValidLightClientUpdatesByRangeResponse` and `forkOfDigest_of_isValidLightClientBootstrapResponse` state it.
  `isValidLightClientUpdatesByRangeResponse_iff_without_count` shows that the updates check needs no bound of its length by the count.

- `Unforgeability.Bridge.unforgeable_capped` charges the SPHINCS signer's counter searches apart from the adversary's queries ([#3375](https://github.com/ethereum/EthLib/issues/3375)).
  An adversary with at most `q` hash calls of its own and `r` signing requests forges with probability at most `(q + cappedCalls (2^22) r + 1) / 2^127`.
  `cappedCalls T r` charges each request `470595 + 3 T` calls and one request `3 * 2^32` more; at `2^30` requests the floor drops from about `2^-63.4` to `2^-73.4`.
  `forgeAdvantage_le_capped` states the bound for every cap `1 <= T <= 2^32`, and `unforgeable` and `unforgeable_adversary` are unchanged.
  `HashSig.prEvent_failedSearch_le` bounds, in the random oracle model, the chance that some search fails its first `T` trials, whoever queried them.
  `hashCost` names the cost of a query, and `countedOracle_eq` and `experiment_eq` state the counted game as the random oracle with that cost; `countedOracle_cost` is removed, and `hashCost_eq` replaces it.
  The bridge's budget transfers are proved once for any computation, so the kernel replay of `Count`, `AdversaryCalls` and the new modules stays within a few GB.

- `VoteAt.validatePayloadVote_or_collision` shows that from Gloas a receiver passes the payload check of an honest duty vote for a block it holds ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  Both stores start at the anchor store, and the receiver reads the vote at least the delay after its deadline.
  For each envelope in its view that the receiver accepts, the receiver's store must already mark the block root verified.
  Otherwise two honest stores at bounded times collide.
  `Execution.reachable_of_start` shows that the store of any validator that is reachable from the anchor at the start stays reachable, and `Execution.reachable` now follows from it.

- `Execution.honestHeadsExist_or_evidence_of_gloas` shows that from Gloas an up-to-date honest store has a head ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  Otherwise two honest stores collide, or direct-safety evidence holds.
  It is the Gloas companion of `Execution.honestHeadsExist_or_evidence`, which keeps its statement.
  `CheckpointHeadWeightCeiling` bounds each honest store at each event up to time `last` where the justified-state lookup succeeds.
  Take any set of validators each active at that state's current epoch or known to that store to equivocate.
  Their effective balances in that state add up to at most the cap.
  `AnchorRegistryRoom` asks the anchor's registry to leave room for the pending deposits of each epoch up to the horizon.

- The Gloas head endpoint adds these facts.
  `Store.Reachable.validators_size_le_of_gloas` bounds the registry of each held block state and checkpoint state from Gloas by the anchor's registry and the epochs since the anchor.
  `advanceSlots_validators_size_le`, `processSlots_validators_size_le` and `stateTransition_validators_size_le` bound the validators that runs of slots and a block from Gloas add.
  `Store.ForwardReachableWith.registered_of_shared_checkpoint` gives each validator active in a held block state an index in a state processed to a checkpoint that both blocks read.
  Both blocks must read one checkpoint at or past that state's finality.
  `Store.updateCheckpoints_finalizedCheckpoint` states that replacing the checkpoints keeps the finalized checkpoint or adopts the given one.

- `Execution.payloadVerified_of_partiallySynchronous` delivers, from Gloas, a payload that an honest sender verified ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  It reaches each honest receiver that holds its block state, at least the delay after the sender's event and after stabilization.
  For each envelope in its view that the receiver accepts, the receiver's store must already mark the block root verified.
  Otherwise bounded honest stores collide; those may be any honest stores, not only the two that start at the anchor.
  `Store.onTick_payloads`, `Store.onBlock_payloads`, `Store.onAttestation_payloads` and `Store.onAttesterSlashing_payloads` show that those handlers keep the verified payloads.
  `HonestCollision`, `Execution.blocksAgree_or_collision` and `Execution.not_honestCollision_of_agree` move from `FastConfirmation/HistoricalStatements.lean` to `BlockAgreement.lean`, with their statements unchanged.

- `Store.getNodeChildren_held` shows that the children of a held node can be computed at every fork, when the store's parents sit below their children (`ParentsBelow`).
  Each child is held and lower in rank.

- `Store.isPayloadVerified_of_getHead` shows that from Gloas a full head of a store has its payload verified by that store.

- `VoteAt.accepted_at_next_slot_of_payloadVote` accepts a held duty vote at the next slot at every fork, or names a collision of bounded honest stores ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  From Gloas it takes the receiver's check of the payload status that the vote names.

- `Execution.blocks_of_partiallySynchronous_of_anchorSlot` delivers a block at every fork, when from Gloas the anchor block is not after the anchor state ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  It needs partial synchrony, the sender's read of the receiver's finalized checkpoint, and a receiver that admits the delivered blocks.
  Otherwise bounded honest stores collide.
  From Gloas the payload of a full parent reaches the receiver through `Execution.payloadVerified_of_partiallySynchronous`.

- `Store.getHead_exists_of_gloas` shows that from Gloas the head of a store that the handlers build can be computed ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  It is the Gloas twin of `Store.getHead_exists`.
  The store must hold its justified state, in which each set of validators active or known to the store to equivocate weighs at most `2 * 10^17` Gwei (`Store.HeadWeightAtMost`).
  `HeldRegistriesWithinLimit` asks each held block state to have its registry within the limit.
  `ActiveEquivocatorsRegistered` asks each equivocator active in a held block's state, at that block's epoch, to have a place in the justified state.
  `Config.HeadWeightsFit` bundles the slot length and the reorg threshold that the head reads need, and `Config.headWeightsFit_mainnet` and `Config.headWeightsFit_minimal` prove it.

- The Gloas head adds these facts.
  `Store.Reachable.payloadInclusionListSatisfaction_isSome` gives, from Heze, the inclusion-list answer of each verified payload of a reachable store.
  `getBeaconCommittees_nodup` shows that the committees of one slot together repeat no member.
  `advanceSlot_validators_size_le` bounds the validators that one slot adds, and `foldlM_validators_size_le` the validators that a fold adds.

- `Xmss.Cost` and `Sphincs.Cost` state the hash calls of key generation, signing and verification ([#3334](https://github.com/ethereum/EthLib/issues/3334)).
  XMSS bounds key generation and signing on every path: at most `13434881` and `8616804556` calls.
  Under a fixed answer function, XMSS key generation makes exactly `13434881` calls.
  leanSPHINCS counts the calls under a fixed answer function.
  Key generation makes exactly `264193`, signing at most `12885372483`, and verification at most `491`, exactly `491` when it accepts.
  `HashSig.length_queriesWith_node` and `HashSig.length_queriesWith_ofFnInOrder_const` count the calls of shared loops.
- `Unforgeability.Bridge.unforgeable_adversary` bounds a SPHINCS forgery by the adversary's own hash calls ([#3336](https://github.com/ethereum/EthLib/issues/3336)).
  An adversary with at most `q` hash calls of its own and `r` signing requests forges with probability at most `(q + schemeCalls r) / 2^127`.
  `schemeCalls r` bounds the calls of key generation, of `r` requests and of verification, about `2^63.7` at the model's cap of 1,182,000,000 requests.
  `HasAdversaryQueryBound` reads both counts from `adversaryExperiment`, the game with a counter on the adversary's hash calls.
  `mem_support_counted_iff` now holds for a game with any result type, not only a Boolean one.

- XMSS signing builds the bottom tree once, for both the key's path and the root its top key signs ([#3395](https://github.com/ethereum/EthLib/pull/3395)).
  `Xmss.signDerived_eq_path_node` proves that every signature stays the same, byte for byte, for every hash function.
  `Merkle.build` computes every node under a position, with the calls of the node there, in the same order.
  The signing bound drops from `8630239231` to `8616804556` calls, and a request's bound `requestQueries` from `2^33 + 615 * 2^16` to `2^33 + 410 * 2^16 + 204`.
  `Cost.signCalls_eq`, `isQueryBoundP_signDerived`, `isQueryBoundP_signWith` and `lifetimeQueries_eq` state the new constants.

- leanSPHINCS signing builds each tree once: the top tree, the two lower trees and the 24 FORS trees ([#3401](https://github.com/ethereum/EthLib/pull/3401)).
  Each build gives both the path of a key and the root that the layer above signs.
  `signWith_eq_recompute` proves that every signature stays the same, byte for byte, for every hash function.
  `signDerived` now takes `PK.seed` and the built top tree, `signLayer` takes the key's built tree, and `forsSign` also returns the FORS public key.
  The signing bound drops from `939499 + 3 * 2^32` to `470595 + 3 * 2^32` calls, and so does `signCalls` in `schemeCalls`.
  `Cost.signCalls_eq` and `hashCalls_signWith_le` state the new constants, and `unforgeable_adversary` keeps its 127 bits.

- `Xmss.Unforgeability.forgeAdvantage_le_adversaryBudget` bounds an XMSS forgery by the adversary's own calls ([#3335](https://github.com/ethereum/EthLib/issues/3335)).
  An adversary with at most `qH` calls of `H` and `r` signing requests (`HasAdversaryBudget`) forges with probability at most `gameQueries qH r / 2^127`.
  `gameQueries qH r` adds upper bounds on the calls of key generation, of `r` requests and of the verification.
  `forgeAdvantage_le_lifetime` takes `r <= 2^32`, and its constant `lifetimeQueries` is `2^65 + 410 * 2^48 + 204 * 2^32 + 205 * 2^16 + 385`.
  `unforgeable` is unchanged.

- `quorumDrift_le_quorumReserve` bounds the drift of a fast-confirmation call's quorum by `quorumReserve` ([#2058](https://github.com/ethereum/EthLib/issues/2058)).
  It compares the call's pulled-up state with a later state in the target's epoch or the next, from Electra.
  It takes the counting state's registry within the limit, which the type of the registry gives before Gloas.
  `Execution.quorumDriftWithin` builds those runs from the stores and proves `QuorumDriftWithin` with BLS checks.
  The anchor state is reached by a run with BLS checks from a genesis built from deposits, and an epoch has at least one slot.
  `Execution.rootViable_of_checked_call` takes the same genesis and run for any signature checks; this theorem fixes them to BLS.
  The other premises are the anchor store and slot, and positive slot durations.
  The preset keeps the bands of hysteresis, its seed lookahead covers at least one epoch, and the withdrawal delay is at least one epoch.
  The preset meets `CapOrder` and the new `ActivationWithinMaxEffective`, which together make `MAX_EFFECTIVE_BALANCE` equal `MIN_ACTIVATION_BALANCE`.
  `ActivationWithinMaxEffective.mainnet` and `ActivationWithinMaxEffective.minimal` show that it holds on both presets.
  No separate headline discharges `QuorumDriftWithin`: from Altair a caller with BLS checks composes `Execution.quorumDriftWithin` with `Execution.rootViable_of_checked_call` or `Execution.honestHeadsCover_of_checked_call`, passing the anchor's registry room from Gloas.
  `Execution.heldStatesBeforeUpgrade_of_bounded` derives their premise `HeldStatesBeforeUpgrade` from the horizon and `HonestStoreEpochsBounded`.
  `effectiveRise_le` bounds the rise of the active effective balances over an epoch end, and `effectiveFall_le` the fall of a voter's.
  `Run.balanceCorrections_of_same_epoch` bounds the balances along a branch inside one epoch.

- `processProposerSlashing_balanceDown` says that a proposer slashing does not raise the balance of any index other than the proposer's, and keeps `getBeaconProposerIndex`.
  It needs the mixes to span more than the seed lookahead plus two epochs.
  The pin's gross credit count reads it for each recorded pass of a block.

- `processAttesterSlashing_balanceDown` says that an attester slashing does not raise the balance of any index other than the proposer's, and keeps `getBeaconProposerIndex`.
  It needs the mixes to span more than the seed lookahead plus two epochs.
  The pin's gross credit count reads it for each recorded pass of a block.

- `processAttestation_balanceDown` says that an attestation does not raise the balance of any index other than the proposer's, and keeps `getBeaconProposerIndex`.
  It needs the mixes to span more than the seed lookahead plus two epochs.
  The pin's gross credit count reads it for each recorded pass of a block.

- `DirectSafety.selected_deposit_le` says that a balance event credits a set of keys, none of them withdrawable before it, at most the gains of the keys that are not withdrawable.
  For a deposit event from Electra, that sum is its funding credit.
  The pin's bound on the deposits credited to the active keys of the counting run reads it, in `deposit_each_le`.

- `FloorTrace.step_general_of_route` and `FloorTrace.run_of_le_cap_of_route` extend the per-key floor trace to a key with no activation epoch.
  Before Gloas, the floor trace also covers an unassigned key from Electra or on any fixed fork.
  They also accept a different guard in place of the final key's exit.
  It is that the withdrawable epoch of the key at the start of the step is past the call's epochs.
  The existing statements are the cases with the exit guard.
  In `DirectSafety.Apriori.Internal.FloorTrace`, `step_general_of_route` replaces `step_general_or_fulu`; `run_of_le_cap_of_route` replaces `run_of_le_cap_or_fulu`.
  Both, and `run_of_le_cap_general`, accept assigned activation or an Electra start in the left arm, or a fixed fork in the right.
  For old Fulu calls, weaken the fork bound by `.pectra ≤ .fusaka` before injecting it.
  `PinDrift.Internal.Run.balanceFloor_events_of_route` replaces `balanceFloor_events_or_fulu`.
  Pass the widened trace route and omit initial `unslashed`; final `stays` suffices.
  The debit inequality and other replay guards do not change.
  `Consensus.processUpgrades_eq_of_window` moves from `DirectSafety.Apriori.Internal` to the fork-boundary proofs.
  Pass `.inl back` or `.inr ⟨fulu, early⟩`.
  The pin's drift bound reads them for keys that are not yet active.

- `Consensus.Step.block_balanceEvents_no_penalties` rules out penalty and inactivity sources in any successful block replay.
  `DirectSafety.Apriori.Internal.step_same_epoch_penaltyFree` gives the same exclusion for any successfully replayed step within one epoch.
  Neither takes `early`.
  This does not extend the public potential bounds to Gloas.
  `DirectSafety.Apriori.Internal.BlockKept` drops its penalty-free conjunct, and `BlockKept.step` drops its `free` premise.
  The replay of a block reads that exclusion from `Step.block_balanceEvents_no_penalties`.

- `Consensus.Run.effective_origin` replaces `DirectSafety.Apriori.Internal.FloorTrace.run_effective_origin` and the pin's `PinDrift.Internal.cfloor_origin`.
  It needs an initial index bound and either a fixed fork or the Fulu window, not a genesis prefix, aligned caps, or floor-replay guards.
  Either the end value equals the start value, or the run splits at a witness whose effective balance equals the end value.
  The second alternative guarantees funding at the witness: there the effective balance is at most the balance.
  It gives no modulus.
  The origin statement gives equal effective balances at the split and end; it does not quantify over every intervening state's effective balance.
  Callers with endpoint alignment can transport it by that equality.
  `balanceDrift_slot_upper` and the member form of `reachable_effective_alignment` keep their existing contracts.
  The stay step of the pin's counting-branch floor reads it.

- `Consensus.Invariant.effective_aligned` replaces `DirectSafety.Apriori.Internal.FloorTrace.effective_aligned`.
  It says that a key's effective balance at a state with the invariant is a whole number of increments, given the aligned caps `MaxEffectiveBalancesAligned preset`.
  It takes the state invariant in place of a run from genesis; pass `run.invariant genesis.invariant`.
  Update its qualified readers, including `ActiveRise`, `BalanceBounds`, `CreditBudgets`, `ExitCharges`, `HeaderSupplies` and `Whistleblower`.
  The pin's drift bound reads it.

- `Consensus.hysteresis_of_crossing_slot` moves from `DirectSafety.Apriori.Internal` to the balance-drift proofs and takes those same alternatives.
  It says that a slot step to a later epoch leaves the state within the bands of hysteresis, given `preset.IncrementWithinUpwardBand`.
  The slot stays on one fork, or runs from Fulu to before Gloas.
  `DirectSafety.Apriori.Internal.slot_of_crossing` says that a step that ends in a later epoch is a slot step.
  The pin's claim about the keys that are pending at the start of an epoch reads them.

- `processEpochAltair_credentials` says that an epoch from Altair keeps the withdrawal credentials of each validator in the registry before it.
  `processEffectiveBalanceUpdates_owned` says that the pass of the effective balances finds a balance at each position of its registry.
  The pin's balance bound for a key that switches to compounding on the counting branch reads both.

- `compoundingKept_beforeConsolidations` says that the operations of a block before its consolidation requests keep whether each validator compounds.
  It covers the slashings, attestations, deposits, exits and BLS changes, and the deposit and withdrawal requests, from Electra before Gloas.
  `ledger_depositWithdrawalRequests` says that the deposit requests and then the withdrawal requests of a payload move no balance and keep the credentials.
  `ledger_processConsolidationRequest` says that a consolidation request converts at most one validator and moves no other balance.
  `recordBalance_single` says that a recorded operation that succeeds runs its action at the input state and appends one event with its source, states and limits.
  The pin's balance bound for a key that switches to compounding reads these four lemmas.

- `run_partial_queue_net` bounds the partial cost of a run plus the due entries left in its queue.
  The pin's bound on the penalties and partials of a key on the pulled-up branch reads it.

- `Run.deposit_credit_le_funding` bounds what a deposit event of a run credits the keys recent at the run's end by the event's funding credit.
  The pin's deposit-queue bound for the keys that vote on the pulled-up branch reads it.

- `processRegistryUpdates_withdrawableEpoch_of_unassigned_late` says what registry updates do to the withdrawable epoch of a key with no exit.
  They keep it, or set it after the current epoch, the seed lookahead and the withdrawal delay.
  The existing `processRegistryUpdates_withdrawableEpoch_of_unassigned` is its weaker case.
  The pin's drift bound reads it for the keys that registry updates eject before the pending consolidations.

- `Step.consolidation_withdrawable` says what a step does to the withdrawable epoch of a key before its pending consolidations.
  The key keeps the withdrawable epoch it had at the start of the step, or has one set after the next epoch.
  It takes a step with a positive withdrawal delay.
  The pin's drift bound reads it for the source of a pending consolidation.

- `Run.departure_charge_site` (`Consensus/Proofs/Transition/DepartureQueue/Charges.lean`) splits a run at the step that assigns the exit of a departure charge, with the validator before and after that step.
  The pin's drift bound reads it for the activation of a key whose exit a counting state charges.

- `Run.exit_activation_gap` shows that an assigned exit in a run from genesis comes at least the seed lookahead and one epoch after the activation.
  The pin's drift bound reads it.

- `Run.eligibility_le_finalized` shows that a validator with an assigned activation in a run from genesis was eligible by the finalized epoch.
  The pin's drift bound reads it.

- `preActivation_waiting` shows that each validator put back into the activation queue at an upgrade has no activation epoch.
  The exit-order walk, `queues_preActivation_fold` in the churn bounds and `balanceDrift_preActivation_excludes` in the balance drift read it.

- The quorum drift bound adds these facts of runs.
  `Run.blockCount` counts the blocks of a run, `Run.blockCount_append` adds them over two runs, and `Run.blocks_le_slots` bounds them by one per slot.
  `run_of_stateTransition` and `run_of_processSlots` give a run for one block or for the slots before it, when the slot is before the next fork.
  `Run.split_next` splits a run that ends one epoch after it starts at the slot where its epoch changes.
  `Run.induction_of_same_epoch` inducts over a run inside one epoch, and `advanceSlotAcross_of_same_epoch` shows such a slot only caches the slot.
  Inside one epoch, `Run.fork_eq_of_same_epoch` keeps the fork, `Run.currentSyncCommittee_eq_of_same_epoch` the keys of the sync committee, and `Run.effectiveKept_of_same_epoch` each effective balance.
  `Run.induction_of_same_period` inducts over a run inside one period of epochs, and `Run.induction_of_same_epoch` is its instance for one epoch.
  `Run.currentSyncCommittee_eq_of_same_period` keeps the keys of the current sync committee inside one period of the committee rotation.
  Their readers are the count of the keys that a branch credits, and the bound on the sync-seat holders that a branch debits, in the pin reserve bound.
  `Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period` makes the keys of the current committee, one period later, the keys of the next committee at the start.
  The pin's seat count reads it to bound the debited sync-committee seats of the two branches.
  `pending_deposit_rises` bounds the positions whose balance the pending-deposit pass raises by the deposits that it may read, and `pending_deposit_bound` is its projection.
  `Step.slot_deposit_site` says that a deposit event of a slot step is the pending-deposit pass at some state with matching sizes and ordered exits.
  The registry of that state keeps its assigned epochs to the end of the slot.
  The slot ends an epoch, and it records at most one deposit event.
  Their reader is the count of the keys that a branch credits, in the pin reserve bound.
  `Run.withdrawableKept_of_same_epoch` and `withdrawableKept_processRegistryUpdates` keep `WithdrawableKept` inside an epoch and through the registry updates.
  `Genesis.invariant` gives the invariant of a genesis built from deposits, and `Run.invariant` keeps it along a run.
  `syncRewards_bounds` bounds the sync rewards at a position.
  They do not raise it without a signer or a paid proposer there, and do not lower it without an unsigned member there.
  The pin's drift bound reads it for the keys that hold no seat.

- Its transition facts are in `Transition/BlockLedger.lean`, `Transition/BlockCredits.lean`, `Transition/BranchLedger.lean`, `Transition/EffectiveRise.lean`, `Transition/EffectiveFall.lean`, `Transition/EpochReads.lean` and their neighbours.
  The ledger of a block's balances is in `BlockLedger`, its proposer and deposit credits in `BlockCredits`, and the tally of an epoch's blocks in `BranchLedger`.
  The helpers of the first two are public in the namespaces `BlockLedger` (such as `BlockLedger.Ledger` and `BlockLedger.Lives`) and `BlockCredits` (such as `BlockCredits.Kept` and `BlockCredits.lt_size_of_isActiveAt_recent`).
  The generic pieces sit with their kind: `getBeaconProposerIndex_congr` and `proposerSearch_congr_validators` in `Accessors`, `WithdrawableKept` in `RegistryLifecycle`, and `withdrawableKept_processRegistryUpdates` in `PendingConsolidations` next to the registry-update lemma it reads.
  `payloadInputs_addValidatorToRegistry` and `payloadInputs_processDeposit` are in `PayloadInputs`, and the `actualBalanceAt_*` step lemmas and the hysteresis lemmas are in `BalanceDrift`.
  The growth of the queue of pending consolidations inside an epoch is in `PendingConsolidations`, as `ConsolidationQueueRise.QueueFrom`, `ConsolidationQueueRise.Grows`, `ConsolidationQueueRise.RiseStep` and `ConsolidationQueueRise.riseStep_processBlock`.
  `Array.findIdx?_of_prefix` is in `Base/Proofs/List.lean`.
  `Hysteresis` puts each effective balance within the bands of its balance.
  `processEffectiveBalanceUpdates_hysteresis` establishes it, `Hysteresis.of_data` carries it to a state with the same validators and balances, and `Hysteresis.upgrade` keeps it across upgrades.
  `EpochTrace.through_effectiveBalances` splits an epoch trace after the effective-balance updates.
  `activeBalanceTotal` is the active effective balance as a natural number, and `getTotalActiveBalance_toNat` makes it the value of a successful read.
  `syncRewardAt` is the participant reward of the sync committee as a natural number, and `syncParticipantReward_toNat` makes it the value of a successful read.
  `syncSeats` counts the seats of a validator in the current sync committee, and `syncSeats_eq_length` equates it with the length of the beacon API's `BeaconApi.syncSeats`.
  `activeFilter_eq` and `activeSum_eq` keep the active positions and their effective balances between two registries, and `seats_eq` keeps `syncSeats`.
  `Store.Reachable.nonempty_run_of_blockState` gives a run from the anchor state to each held state, with the store's setting of the checks.
  `getBaseReward_congr` reads the same base reward for two validators with the same effective balance, in one state or in two.
  `processRewardsAndPenalties_balance_le_of_inactivityUpdates` bounds each balance after the rewards pass, given a bound on each base reward.
  `processOperations_floor` bounds the balance of an unslashed validator through the operations of a block from Electra.
  The balance stays at least the smaller of its balance and its effective balance before them.
  `actualBalanceAt_increaseBalance` and `actualBalanceAt_decreaseBalance` change the balance at one index and keep every other, and `actualBalanceAt_push` reads an appended balance.
  `passPendingConsolidations_balanceNotLowered_of_waiting` keeps the balance of a source that cannot yet leave, and `queueConsolidation_queued` records the exit epoch and the queue entry of a consolidation.
  `processBlock_currentSyncCommittee` keeps the current sync committee across a block.
  `Transition/PartialWithdrawalQueue.lean` holds the step facts of the queue of pending partial withdrawals that the departure queue and the drift bound share.
  `departureQueues` and its step lemmas move there from `DirectSafety/DepartureQueue.lean` and become public, with unchanged statements except the changes below.
  Three only drop their pre-Gloas binder; `withdrawals_departureQueues`, `blockExecution_departureQueues` and `getExpectedWithdrawals_partials` also change their conclusions.
  `PartialsSame` says that two states hold the same queue, and `PartialsSame.of_queues` reads it from equal departure queues.
  `flagSumOf` states the flag sums of `SupplyBlock` for any base reward, and `recentFlagSum` adds both recent epochs; `flagRewardWeight` keeps its value.
  `flagSumOf_le` bounds a flag sum by 54 base rewards per position, and `flagSumOf_foldlM_addAttesterFlags` raises it by at least the numerator its attesters gain.
  `processAttestation_keepsFlag` keeps each flag an attestation finds, and `flags_exit` and `flags_processExecutionRequests` keep both lists of flags.
  `processSlots_pendingPartialWithdrawals` keeps the queue of pending partial withdrawals across slot steps from Altair.
  `hysteresis_of_advanceSlot` and `hysteresis_of_processSlots` put a state at the first slot of an epoch within the bands of hysteresis.
  `Store.ForwardReachableWith.relation_of_checkpointPrefix_with` composes a relation that needs to hold only for transitions with the store's checks.
  `runScore_le_start` bounds the inactivity score of a key along a run by its start score plus a bias for each epoch.
  The pin's bound on the penalty of one rewards pass at a state reads it.

- Some earlier private declarations are now public, with unchanged statements.
  They are the flag frames `flags_operationsInput`, `flags_proposerSlashing`, `flags_attesterSlashing`, `flags_increase`, `flags_decrease`, `flagsBelow_add` and `flagsBelow_deposit`.
  They are also `flagValue`, `flagValue_le`, `isActiveAt_of_getAttestingIndices` and `withdrawnFrom_split`.
  They are also `StepKeeps.refl`, `StepKeeps.trans`, `StepKeeps.of_validators` and fifteen `stepKeeps_*` step lemmas, of setValidator, decreaseBalance, initiateValidatorExit, slashValidator and the block operations.
  They are also `effectiveKept_setValidator`, `effectiveKept_decrease`, `effectiveKept_exit`, `effectiveKept_requests` and `balanceDrift_upgrades_upper` (its pre-Gloas binder is dropped below).
  They are also `Unassigned`, `UnassignedFrom`, `unassignedFrom_size`, `UnassignedKept` and `UnassignedKept.processDeposit`.
  `DirectSafety.total_active_congr` moves from `DirectSafety/DepartureQueue.lean` to `Transition/BalanceDrift.lean`, with its name unchanged; its pre-Gloas binders are dropped below.
  `DirectSafety.queueCarry_le_of_run` bounds the exit and consolidation capacity that the queues carry at the end of a run from a state of a run from genesis.
  `DirectSafety.Run.departureCharges_epoch_ge_start` bounds the exit epoch of each departure charge of a run from Electra from below.
  The bound is the epoch of the start, plus one epoch and the seed lookahead.
  `DirectSafety.departureCharges_run_indices` shows that the departure charges of a run name each registry index at most once.
  The pin's drift bound reads it for its exit-queue terms.
  `sync_bounds_combined` bounds a sync aggregate's credits plus debits by the committee size times a reward and its share.
  PinDriftBound's sync-debit bound reads it.
  `DirectSafety.Apriori.Internal.replayRewards_passes` gives the four passes of deltas that the rewards replay runs from Altair, after the first epoch.
  `DirectSafety.Apriori.Internal.replayDeltas_flows` bounds what one pass of deltas debits and credits at one position.
  `DirectSafety.Apriori.Internal.rewardCredit` is the credit of one reward event at a position, the sibling of `penaltyDebit`.
  The pin's per-key epoch reward bound reads all three.

- `queueConsolidation_steps` states the steps of queueing a consolidation once ([#2334](https://github.com/ethereum/EthLib/issues/2334)).
  The churn call writes only the churn left and the earliest consolidation epoch.
  The source then gets its exit and withdrawable epochs, and the consolidation joins the queue.

- `Execution.confirmedRoot_covers` covers the last confirmed root of consecutive calls of the fast confirmation rule by one honest validator ([#1458](https://github.com/ethereum/EthLib/issues/1458), Theorem 1).
  That root is on every up-to-date honest head from the next slot to a horizon.
  The alternatives are a collision of two honest stores and four kinds of accountable-safety evidence: historical, cross-store direct-safety, cross-store justified and held-state finality.
  It covers executions whose honest stores verify signatures with BLS (`checks = .bls`), because the specification's pulled-up head state processes slots with BLS checks.
  Each call assumes `CallObligations`, with `MemberObligations` for each member of its walk.
  `CallObligations` does not include the caller's head read at each rollover: `Execution.callRolloverRead_or_evidence` derives `CallRolloverRead` from the theorem's other premises.
  `MemberObligations` states each window reserve at `exitReserveNear`, the reserve that the exit bound of the walk's receivers gives.
  The run assumes `JustifiedPinned`, `ByzantineCountedStake`, `TargetIncluded` and `StaleHeadVotersInWindow`; `SOUNDNESS.md` describes them.
  With `Preset.InclusionDelayPositive` and two conditions on the anchor, the theorem derives the signed justification inside, through `Execution.justifiedHonestlySigned`.
  It derives `HeldStatesBeforeUpgrade` through `Execution.heldStatesBeforeUpgrade_of_bounded`, from its horizon and `HonestStoreEpochsBounded`, so it does not take it.
  It takes `CapOrder` and `ActivationWithinMaxEffective`, which it passes to `Execution.quorumDriftWithin`.
  Its proof is a private step: one call keeps the call invariant, given the invariant at every earlier call.
  `CallAt` names one call in a run of calls by one validator.
  `FastConfirmation/ConfirmedCalls.lean` holds the walk of a call and the call invariant; the helpers that the step reads are public in its `ConfirmedCalls` namespace.
  `FastConfirmation/ConfirmedCallStep.lean` holds the step and the theorem.
  The step reads these new or newly public lemmas:
  - `Store.viable_of_ancestor` passes viability from a root to its ancestors.
  - `Store.held_of_isAncestor` now gives the held block at the root of any ancestor node, not only of a pending one.
  - `Store.Reachable.finalized_known` gives the block of a reachable store's finalized checkpoint; steps of `RootViability.lean` and `RootHeld.lean` read it too.
  - `Execution.walk_covers` covers a walk of roots from its start and a step, and `honestHeadsCover_mono` shrinks the interval of a coverage.
  - `Execution.honestHeadsCover_of_viableAt` is the induction behind the historical-anchor headlines, with the root's viability given per time.
    Its window reserve and its receivers' exits read one reserve value; the headlines pass `exitReserve`.
  - `Execution.rootViableAt_of_checked` gives that viability for the root of a checked call.
  - `Execution.currentSlot_le_of_time_le` orders the current slots of honest stores at ordered times; `Execution.previousSlot_le_of_time_le` keeps its statement and reads it.
    Both are in `ForkChoice/VoteDelivery.lean`; `Execution.previousSlot_le_of_time_le` moves there from `FastConfirmation/HistoricalTransport.lean`.
  - `Store.ForwardReachable.justified_origins_epoch`, `Store.ForwardReachable.pulledUp_le_unrealized`, `Store.Reachable.justified_epoch_le_unrealized` and `Execution.unrealizedJustified_epoch_le_of_le` bound the justified checkpoints of a store.
    `Store.onBlock_pulledUp` gives the pull-up of a block that the store adds, which their block steps read.
  - `Store.adversaryRange_start` and `Store.ForwardReachableWith.supportersOf_mem_committees_of_near` read the adversary's range of a block and its committees; `Store.ForwardReachableWith.supportersOf_mem_committees` now reads the second.
  - `Store.updateCheckpoints_justifiedCheckpoint`, `Store.onTick_unrealizedJustifiedCheckpoint` and `Store.onBlock_unrealized_epoch_le` are the store steps of the justified bounds above.
    `Store.updateCheckpoints_unrealizedJustifiedCheckpoint` and `Store.onTick_justifiedCheckpoint_of_unrealized` are now public, with their statements unchanged.
  - `Execution.crossStoreFinality_or_evidence` puts one honest store's finalized checkpoint on another's justified chain at that epoch or later, or gives `CrossStoreDirectSafetyEvidence`.
    `Execution.finalized_read_or_accountable` is its step for one pair of stores.
  - `Execution.anchor_stateRoot_nonzero` shows that an honest held copy of the anchor block has a nonzero state root.
  - `Store.getCheckpointForBlock_eq_ok_iff` reads the checkpoint of an epoch in a chain as that epoch and its checkpoint block.
  - `computeStartSlotAtEpoch_le_of_epoch_le`, `Store.getCurrentStoreEpoch_eq`, `Store.getCheckpointBlock_of_ancestor_epoch` and `Store.getCheckpointBlock_self` read the clock and the checkpoint reads of a store.
  - `Store.Reachable.anchor_le_finalized`, `Store.ForwardReachable.block_epoch_le_current`, `Store.ForwardReachable.justified_before_current`, `Store.ForwardReachable.unrealizedJustification_epoch_le` and `Store.ForwardReachable.votingSource_epoch_le` bound the epochs that a store holds.
  - `Execution.isAncestor_of_le` keeps an ancestor test at every later event, and `Execution.anchor_unrealized_le` bounds an honest store's unrealized justified epoch below by the anchor store's.
    `Execution.getBlockEpoch_of_le` keeps the epoch read of a held block at every later event.
  - `Store.parentRoot_of_getAncestorRoots` and `Store.isAncestor_terminal_of_getAncestorRoots` in `ForkChoice/AncestorRoots.lean` read a walk of roots.
    Each root has the root before it as parent, or the terminal block; the head descends from it, and it descends from the terminal block.
    `Store.isAncestor_parentRoot_of_isAncestor` passes descent from a known block to its parent.
  - `Store.not_isOneConfirmed_of_slot_eq_current` shows that a held block at the current slot is not one-confirmed in a forward store.
  - `Store.unrealizedJustification_found` reads an unrealized justification as its stored entry.
  - `isStartSlotAtEpoch_eq`, `isStartSlotAtEpoch_next_eq_false` and `computeStartSlotAtEpoch_of_isStartSlotAtEpoch` read the start test of a slot as its remainder by the epoch length.

- `Execution.rootViable_of_checked_call` shows that the confirmed root of a call of the fast confirmation rule stays viable from the call up to `time` ([#2058](https://github.com/ethereum/EthLib/issues/2058), Theorem 3, for the confirmed root).
  At each up-to-date honest store, the root is in the filtered tree or below the justified block.
  The alternatives are a collision of two honest stores and accountable-safety evidence.
  `Execution.honestHeadsCover_of_checked_call` keeps the root on every up-to-date honest head chain over the same interval.
  It replaces the consistency and the leaf of `Execution.honestHeadsCover_of_signed_justification` with the rule's checks.
  It derives the honest signer from `ByzantineCountedStake anchorEpoch 0 time`, a wider bound than the call-epoch one of `Execution.honestHeadsCover_of_byzantine_bound`, and adds the premise `JustifiedPinned`.
  `Execution.rootInFilteredTree_of_checked` and `Execution.justified_comparable_of_checked` give the root's step at one time.
  They and `justified_descends_of_duty` may instead give `HonestCollision`, two honest stores that collide on a block, and the first two may give `CrossStoreJustifiedEvidence`.
  `Execution.blocksAgree_or_collision` splits that collision from the agreement of honest stores on the blocks they both hold, and `Execution.not_honestCollision_of_agree` rules it out under that agreement.
  `Store.findBlockCollision_held` places a collision's two blocks in the two stores, and `Store.findBlockCollision_valid` now reads it.
  `Execution.rootHeld_of_honest_vote` holds the root from the call on, from the honest vote that `Execution.honest_vote_of_caller_margin` finds behind the caller's margin.
  `Execution.heldFinality_or_evidence` reads a store's finalized checkpoint on a held state's justified chain, or gives `HeldStateFinalityEvidence`.
  `DelayFits.deadline_add_le`, `Store.ForwardReachable.finalized_add_two_le_or_anchor` and `Store.getCheckpointBlock_trans` are general steps.
  The new premises `CallCheckpointInputs`, `TargetChecked`, `AcceptedRealizedRecent`, `AcceptedRealizedHead`, `CallRolloverRead` (derived by the headlines), `JustifiedPinned`, `TargetIncluded` and `QuorumDriftWithin` are described in `SOUNDNESS.md`.
  `DirectSafety.AccountableOrHashEvidence` is the direct-safety bound on two tails or hash evidence on their runs, and the statements that spelled it out now name it.
  `quorumReserve` and `pinReserve` are the reserves that `QuorumDriftWithin`, `JustifiedPinned` and the reserved count of a call read.
  `RootViableAt` is the viability of a root at one time.
  When the root is in the store's filtered tree, it also bounds the store's justified epoch.

- The checked-call proofs add these general facts.
  `SelectedCheckpointsAgree` says that honest justified checkpoints agree at each epoch, and `Execution.selectedCheckpointsAgree_or_evidence` derives it or returns evidence.
  `Execution.justified_eq_or_accountable` and `Store.Reachable.justified_eq_or_accountable` give two equal justified checkpoints of one epoch, or evidence.
  `Execution.held_finalized_read_or_accountable` reads an honest finality on a held state's justified chain, or gives evidence.
  `HonestHoldsFrom` says that honest stores hold a root over an interval, and `ReservedTargetVotes` is a call's honest count with its pin reserve.
  `quorumReserve_le_pinReserve` bounds the quorum reserve by the pin reserve.
  `includedVotes_votingSource_ge` lifts the voting sources above a block that holds a target's counted votes to that target.
  `boundary_le_of_duty` and `duty_after_call` place an honest duty in time.
  `DirectSafety.view_justified_fields` shows that a justified field of a view is the genesis checkpoint, or a quorum targets it.

- The store facts are `Store.getCheckpointBlock_walk`, the one walk of a checkpoint read, and `Store.held_of_isAncestor`.
  `Store.comparable_of_ancestors` and `Store.eq_of_isAncestor_antisymm` order two ancestors of one head.
  `Store.getCheckpointBlock_of_shared_origin` passes a checkpoint read to another store that agrees on its blocks.
  `Store.exists_leaf_above_mem_filterNodeTree`, `Store.isViableLeaf_eq_true`, `Store.filterNodeTree_cases` and `Store.filterNodeTree_sub` read the filtered tree.
  `Store.ForwardReachable.pulledUpHeadState_epoch`, `Store.ForwardReachable.votingSource_le_justified` and `Store.ForwardReachable.justified_le_of_pulledUp` bound the epochs that a store reads.
  `Store.Reachable.blockState_induction`, `Store.Reachable.justified_le_of_blockState`, `Store.Reachable.finalizedState_of_blockState`, `Store.Reachable.finalized_lt_justified_or_anchor`, `Store.Reachable.realized_le_source` and `Store.Reachable.unrealizedJustification_origin` read the held states.
  `DelayFits.start_add_lt_of_lt`, `slot_le_of_epoch_lt` and `exists_nextEpochStart_lt` are facts of the clock.

- The transition facts are in `Transition/IncludedTargetVotes.lean`, `Transition/ParticipationFrames.lean` and their neighbours.
  `processJustificationAndFinalization_justifies` and `advanceSlot_justifies` justify an epoch whose active, unslashed target voters (`UnslashedAt`) hold two thirds.
  `weighJustificationAndFinalization_justifies`, `processJustificationAndFinalization_totalActiveBalance` and `advanceSlot_total_of_last` are their steps.
  `advanceSlots_keepsVotes`, `processBlock_keepsVotes`, `keptVotes_trans` and `recentEpoch_eq` keep those votes inside an epoch.
  `PendingAtOwnEpoch` and `pendingAtOwnEpoch_stateTransition` keep each pending attestation at its own epoch.
  `advanceSlots_currentJustified_mono` and `stateTransition_currentJustified_mono` show that slots and blocks never lower the current justified epoch of an invariant state.
  `TargetFlagAt.of_processBlock` keeps a target flag through a block, read from `processBlock_participationKept`.
  `ParticipationKept`, `ParticipationKeptBelow`, `ParticipationKept.below` and `ParticipationKept.foldlM` are the participation-flag frames.
  `RunKept.getPendingAttestingIndices_eq` and `recordPendingAttestation_lists` read pending attestations.

- `advanceSlot_epochs` splits one slot into the end of an epoch or a step inside it, with the epochs on each side.
  `recentPending_advanceSlot` adds the two lists of pending attestations, and `recentPending_pendingFrame` keeps them across a frame.
  `TargetFlagsVoted.of_advanceSlot` and `PendingVoted.of_advanceSlot` read them, as does the proof of `Execution.rootViable_of_checked_call`.

- `mem_getUnslashedParticipatingIndices_of_recent_flag` places an active, unslashed validator with a flag among the participants of the current or the previous epoch.
  `mem_getUnslashedParticipatingIndices_of_flag` keeps its statement and is now its case of the previous epoch.

- `Store.onTick_slot_induction` passes a fact of a store at its slot through a forward tick, from each tick within a slot.
  `epoch_lt_of_offset_zero` places a slot at the start of its epoch in a later epoch than each earlier slot.
  The proofs of the justified and finalized ages of a forward-reachable store read them.

- `slotStart_le_of_slotAtTime` shows that each slot up to the slot at a time starts by that time.
  `nextSlotStart_le_of_slotAtTime` shows it for the slot after an earlier one.
  `slotStart_le_clock`, `DelayFits.deadline_add_le` and `duty_window_of_slot_le` read them.
  `Store.isAncestor_of_getCheckpointBlock_above` places a checkpoint read above a block at or before the epoch's first slot.
  `signerHead_of_duty` gives the head on which an honest duty's signer reads its target.

- `Execution.honestTargetVotes_signed_of_checked` shows that an accepted current-target test has honest signers with two thirds of the active balance ([#2058](https://github.com/ethereum/EthLib/issues/2058), Theorem 2).
  Each signer votes for the target before the start of the next epoch, unless two honest stores collide on a block.
  It assumes the honest count, honest heads above a block of the target's epoch until then, and the caller's head at that time.

- `genesis_offset_of_slot_start` and `slot_at_start_of_genesis_offset` show that a genesis offset below one slot duration keeps the slot read at every slot start.

- `quorum_of_current_target` names the honest voters of `HonestTargetVotes` when the two-thirds test on the current target passes.
  Three times their stake is at least twice the total active balance plus the margin of the count.

- `exitReserveNear` is the active source stake already scheduled to exit within three epochs of the source, the reach of a confirmation's near window.
  `Preset.SeedLookaheadAtLeastThree` asks for a seed lookahead of at least three epochs, so that activity is fixed three epochs ahead.
  `Execution.receiverWindowExitsNear_of_sourceOnParentChain` in `FastConfirmation/ReceiverExits.lean` reads it, since the near window reaches three epochs past the source.
  `Preset.seedLookaheadAtLeastThree_mainnet` and `Preset.seedLookaheadAtLeastThree_minimal` show that both presets satisfy it.
  Under it, no other source stake leaves by then, in any later state that keeps the source's fixed activity.
  `exitReserve` keeps its value, and no theorem orders the two values.
  `SourceWindowReserveWith`, `WindowExitBoundWith` and `ReceiverWindowExitsNearWith` take the reserve as an argument.
  `SourceWindowReserve`, `WindowExitBound` and `ReceiverWindowExitsNear` are their instances at `exitReserve`, with their statements unchanged.
  `Execution.isAncestor_getHead_of_historical_anchor_with` and `Execution.source_surplus_or_historical_evidence_with` take one reserve value for the window reserve and the exit bound.
  The theorems without `_with` keep their statements and read them.

- `Execution.receiverWindowExitsNear_of_sourceOnParentChain` proves `ReceiverWindowExitsNearWith` at `exitReserveNear` when the call's balance source is on the parent's chain (`SourceOnParentChain`), or names a block collision between honest stores.
  The checkpoint's epoch is at most two epochs before the parent's, and the preset satisfies `Preset.SeedLookaheadAtLeastThree`.
  Each near receiver's head state keeps the source's activity three epochs ahead, so each full epoch of its window is bounded by `exitReserveNear`.

- `Store.Reachable.blockState_slot_eq` states that a known block's state is at the block's slot, when the anchor block is at the anchor state's slot.

- `le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch` shows that a slot at the start of an epoch is at most the first slot of the epoch of each later slot.
  `HonestVoteData.target_read`, `Store.Reachable.getCheckpointBlock_anchor`, a step of `DutySupport.lean` and `Execution.honestTargetVotes_signed_of_checked` read it.

- `DirectSafety.accountable_safety_apriori` bounds the drift of accountable safety from the reference state alone.
  For two runs that finalize conflicting checkpoints, the unslashed stake at the shared state `x` is at most three times the accountable stake plus `2 * drift x high`, or the runs show `HashEvidence`.
  `drift x high` reads only numbers at `x` and the window to the later finalized epoch, so it needs no replay of the tails.
  It takes the premises of `source_safety`.
  When its guard fails, `drift` is the unslashed active stake at `x`, and the bound says nothing.

- `Execution.honestTargetVotes_of_byzantineStakeAtMost` derives the honest target-vote count, `HonestTargetVotes`, from a bound on Byzantine stake ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  It assumes `TargetCountBounds`, which is stated for the pulled-up state of the head.
  That state has at most the threshold share of Byzantine stake in the committees of the epoch so far.
  The honest validators of the slots still to come hold the share that the rule counts for them.
  They hold a third of the margin on top of it.
  For a head whose block is two or more epochs before the current epoch it also assumes `StaleHeadVotersInWindow`.
  `HonestTargetVotes` and `quorum_of_no_conflicting_checkpoint` keep their statements.
  `le_activityFixedEpoch` is now public, for `TargetCount.lean`.

- `Execution.honestHeadsCover_of_historical_anchor` keeps a confirmed block on every honest head chain from the call to a horizon, by induction on time ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  It no longer assumes the root's own earlier coverage.
  It assumes the parent's coverage, the root's viability, the receivers' exits, and a late duty majority.
  The root's viability rules out honest justified checkpoints that conflict with the root, so it assumes the checkpoint-consistency half of safety.
  The alternatives are a block collision between honest stores and `HistoricalDirectSafetyEvidence`.
  The latter holds with no accountable key once the churn since the anchor is large enough and a justified root fails to read an earlier finalized root.
  `Config.ProposerScoreFits` bounds the proposer boost so that the score fits in 64 bits; mainnet and minimal satisfy it.

- New lemmas derive the reads of the fast confirmation rule from a held head state ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  `Store.checkpointState_justified_of_getHead` shows that, before Gloas, a head with a viable node besides the justified block has read the justified state.
  `Store.getCommitteesBetweenSlots_exists` reads every committee window before the current slot, under `Config.CommitteeWindowsFit`.
  `Store.getCommitteesBetweenSlots_ok_of_slots` reads a window whose slots read and whose end has a checked successor.
  `getBeaconCommittee_exists` cuts a committee whose index is below the count of its slot, and `beaconCommitteeOf_ok_of_lt` does so for one shuffle.
  `Config.committeeWindowsFit_mainnet` and `Config.committeeWindowsFit_minimal` show that mainnet and minimal satisfy those bounds.
  `computeSlotAtTimeMs_le` bounds the slot at a time by the largest 64-bit integer divided by the slot duration.

- `Execution.mem_supportersOf_of_duty_epoch_or_accountable` and `Execution.isAncestor_getHead_of_duty_epoch_or_accountable` add accountable companions to the honest-duty results.
  They use a proved historical finalized-prefix family instead of assumed compatibility, while preserving the original theorems.
  They retain the network and duty conditions and require deposited genesis history, preset bounds, a fixed-fork horizon, stake floors and an absent anchor parent.
  The alternative is the reference-stake inequality with derived drift, or `DirectSafety.HashEvidence`, not an a priori drift bound.

- `Execution.honestHeadsCover_of_signed_justification` derives the late half of the root's viability inside the same induction ([#2656](https://github.com/ethereum/EthLib/issues/2656)).
  A justified checkpoint after the call's epoch descends from the root, because an honest validator signed a vote for it after the call.
  It takes `EarlyJustifiedConsistent`, `RootKeepsViableLeaf` and `JustifiedHonestlySigned` instead of `RootViable`.
  `Execution.honestHeadsCover_of_historical_anchor` keeps its statement.
  `slotStart_le_clock` is now public.

- `Execution.honestHeadsCover_of_byzantine_bound` derives the honest signer of the signed-justification headline ([#2656](https://github.com/ethereum/EthLib/issues/2656)).
  It takes `ByzantineCountedStake`, Byzantine stake below two thirds in each state that counts later votes, instead of `JustifiedHonestlySigned`.
  It also takes `Preset.InclusionDelayPositive` and two conditions on the anchor: its latest header is the anchor block's, with a zero state root.
  `Execution.justifiedHonestlySigned` is the derivation; `Execution.honestHeadsCover_of_signed_justification` keeps its statement.
  The votes behind a justified checkpoint are traced in `ForkChoice/JustifiedVotes.lean`: `Store.ForwardReachableWith.justified_counted`, `held_participation` and `counted_history`, and `Execution.exists_sent_of_votesBelow`.
  `processJustificationAndFinalization_exists_voter` names a voter of a fresh justification, among `quorumVoters`.
  `isValidIndexedAttestation_of_keys` and `processBlock_attestation_checked` carry a block's attestation check to the state of its target.
  `Store.ForwardReachableWith.pubkeysDistinct_of_blockState`, `countedRun_enoughStake` and `stake_activeKeys_eq` bound the stake where a store counts votes.
  `mapM_congr` is new and holds in any lawful monad, and `lt_size_of_mem_getActiveValidatorIndices` bounds active indices by the registry.
  `RunKept.getAttestingIndices_eq` keeps attesters along a run.
  `keys_advanceSlot`, `getAttestingIndices_eq_of_seed`, `Store.getAncestor_of_isAncestor` and `Store.exists_storeTargetCheckpointState` are now public.

- `HonestVoteData.target_read` reads the target of an honest vote from its voter's head, without the reads of a duty vote.
  It needs the target block held by some store reachable from the same anchor.
  The anchor store does not tie the anchor state's latest header to the anchor block, so a read at the anchor needs that block.
  `VoteAt.data_target` follows from it, and `Store.Reachable.lookahead_history_ancestor_of_held` is the walk it reads.

- `Store.Reachable.isViableLeaf_finalized` shows that each viable leaf of a reachable store descends from the finalized block, also at a genesis finalized epoch ([#1423](https://github.com/ethereum/EthLib/issues/1423)).
  Its checkpoint block at the finalized epoch is the finalized block.
  It asks that the anchor block is not after the anchor state and that its parent root names no known block.
  `Store.isViableLeaf_checkpointBlock` gives the checkpoint block that a viable leaf reads.

- `epochIfLast_cases` splits the epoch step of a slot.
  When the next slot starts an epoch it is the epoch transition, and at any other slot it keeps the state.

- `getTotalActiveBalance_bounds` bounds a total active balance below by one increment.
  It bounds it above by the larger of one increment and the sum of the effective balances.

- `processEpoch_registryCut` splits an epoch at its registry updates: the three stages before them, the registry updates, then the rest of the epoch.

- Six epoch and deposit steps keep the inputs of a payload: `payloadInputs_applyPendingDeposit`, `payloadInputs_processInactivityUpdates`, `payloadInputs_processRegistryUpdates`, `payloadInputs_passPendingDeposits`, `payloadInputs_passPendingConsolidations` and `payloadInputs_processHistoricalSummariesUpdate`.

- `roundToIncrement_share_bounds` bounds a share of a total, raised to the least churn and rounded down to an increment.
  When the least churn is at least one increment, so is the share, and the share is at most the least churn plus the total.

- `epochs_le_div_add_one` bounds the epochs that hold an amount plus less than one churn, when the churn is at least one increment.
  They are at most the amount in increments, plus one.

- `processWithdrawals_of` carries a relation across the withdrawal step.
  It holds when the relation holds of the state to itself and across the expected withdrawals.

- `effectiveKept_parentPayload` states that the payload of the parent keeps the size of the registry and each effective balance in it.

- `EpochBaseLaws` and `EpochFrameBaseLaws` are the laws of the epoch steps without a write of the RANDAO mixes or of the lookahead of proposers.
  So a relation that keeps both can satisfy them.
  `EpochStepLaws` and `EpochFrameLaws` extend them with those two laws, and have the same fields by name.
  `payloadInputsLaws` gives the frame base laws for `PayloadInputs`.
  `payloadInputs_epochPrefix` states that the stages of an epoch before the RANDAO reset keep the inputs of a payload.

- `VotersInHeadWindow` states that, between two times, each voter below a given parent block lies in each honest head's window after that parent ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  `VoteInHeadWindow` is the vote and the window that it reads.
  `Execution.votersInHeadWindow_of_newlyActive` derives it from `NewlyActiveVotersInHeadWindow`, which asks it only of a voter activated at the target epoch of a vote two epochs after that parent.
  `Store.mem_getCommitteesBetweenSlots_of_active`, `Store.ForwardReachableWith.active_or_newlyActive_of_voteOrigin` and `Store.ForwardReachableWith.epoch_le_of_checkpointState` are the general steps.
  `fits_of_shuffledCommittee` states that a cut committee has the number of indices times one past its position below `2^64`.
  `ReceiverWindowExitsNear` asks the receivers' exit bound only of receivers within two epochs of the parent.

- `ChainStep.exit_assigned_activated` states that, from Electra, a chain step assigns an exit only to a validator that is activated at the step's start epoch.
  The pin's drift bound reads it to show that a key whose exit starts on a run was activated before its exit.

- `upgradeNext_validators_of_electra` states that, from Electra, an upgrade keeps the validators as the same sequence.
  The pin's drift bound reads it for the registry along a slot step, and `ChainStep.exit_assigned_activated` reads it for the upgrades of a slot.

- `LookaheadActive` says that, from Fulu, each entry of the proposer lookahead of a state is active in its epoch.
  Position `k` is `k / SLOTS_PER_EPOCH` epochs after the current epoch.
  `Run.lookaheadActive` states it along every run from genesis, when `MAX_SEED_LOOKAHEAD` is above `MIN_SEED_LOOKAHEAD`.
  `LookaheadActive.proposer_active` states that, under it, a successful proposer read is active in the current epoch of the state.
  The pin's whistleblower and sync bounds read it to show that a validator that exited by the finalized epoch proposes no block.

- `processBlock_proposerLookahead` states that a successful block leaves the proposer lookahead unchanged.
  `processEpoch_lookahead_cut` states that, from Fulu, an epoch draws its new last epoch of proposers from a state just before that draw.
  That state has the slot and the lookahead of the epoch's start, and the registry of the epoch's end.
  `Run.lookaheadActive` reads both.

- Up-to-date honest stores before Gloas have a head ([#2060](https://github.com/ethereum/EthLib/issues/2060), for pre-Gloas forks).
  `Store.getHead_exists` computes the head of a store that the handlers built from its anchor, under the anchor conditions of the handlers.
  The store holds its justified state, that state has at most `2 * 10^17` Gwei of active stake, and the proposer boost fits that cap.
  `Execution.honestHeadsExist_or_evidence` shows `HonestHeadsExist`: every up-to-date honest store has a head.
  The alternatives are a collision of two honest stores and `HistoricalDirectSafetyEvidence`.
  `Execution.callRolloverRead_or_evidence` derives `CallRolloverRead` with the same alternatives.
  The store holds its justified state because an honest vote for that checkpoint reaches it by the next slot (`VoteAt.accepted_at_next_slot`), and `Handles.checkpointStates_of_found` keeps it.
  `Store.getAttestationScore_eq_of_checked`, `Store.stake_supportersOf_eq_sum`, `Store.isAncestor_ok_of_orphans_le` and `Store.onAttestation_eq_of_reads` are the steps that existing proofs now share.
  `Execution.genesisTimeMs_eq_of_honest` and `Execution.getCurrentSlot_of_slot_start` read an honest receiver's genesis time and its slot at a slot start.
  `Store.nextSlotStart_le_clock` in `ForkChoice/ForwardClock.lean` shows that the slot after one before the current slot exists and starts by the store's clock.

- `FloorTrace.balance_floor_general` says that a trace from an account keeps the floor, less the penalty of a slash if the trace holds one.
  The pin's epoch floor and its floor of a slashed key read it.

- `FloorTrace.run_potential_floor_once` says that the potential floor of a run whose effective balance starts above its balance is charged once.
  The pin's segment potential reads it.

- `runScores_le` says that on a branch from Altair, each inactivity score of a state is at most the start score plus the bias for each epoch of the branch.
  It holds at the positions that the branch adds as well.
  The pin's cross-branch bound on a key's leak reads it.

- `scoresKept_processBlock` says that a block keeps the inactivity score at each position of the registry before it.
  Each score after the block, at every position, was there before it or is zero.
  The step of the branch's score bound reads it, in `runScores_le`.

- `scoresKept_processEpochAltair` says the same of the epoch pass from Altair: it keeps the score at each position of the registry before it.
  It needs no premise on the deposits or the consolidations.
  The step of the branch's score bound reads it too.

- `addValidatorToRegistry_keeps` says that, from Altair, a new validator at the end of the registry keeps each validator, the consolidations, and the balance and score at each position that holds a validator.
  The new validator takes the score zero.
  The block's proof that the balance is not raised reads it.

- `slot_events_no_withdrawals` says that a slot records no withdrawal event.
  The pin's partial-debit bound of a key reads it.

- `PartialCost` says that a cost function charges a withdrawals event at most the amounts of the queued partial withdrawals that a filter selects, and every other event nothing.
  The pin reads it for the partial debits of one key and of all keys.

- `departure_charges_le_window_electra_cap` says that, from Electra, the departures of a window spend only carry-in capacity and eligible epochs.
  If the exit churn limit at each step of the run is at most `exitCap`, the exit queue adds at most `exitCap` for each epoch of the window.
  The pin's queue-window bound reads it.

- `ScheduledEligibleBalanceElectra` says that, from Electra, an eligible key that is not yet active keeps its activation reserve.
  `run_eligible_balance` states it for the state at the end of a run.

- `run_eligible_balance` says that a key without an activation epoch keeps its effective balance funded at the end of a run from genesis.
  From Electra, the eligible keys that are not yet active also keep their activation reserve.
  The pin's bounds on a key's funding at the start of a run and at the first state of a created key read it.

- `PinPresetFacts` is public: the preset facts that the pin's drift bound needs.
  Each field is a fact about the preset alone, and a deployed preset has it.
  Its fields bound the increment, the largest effective balance, the bands, the slashings vector, the slashing and whistleblower quotients, the reward factor and the seed lookahead, and include `activation : ActivationWithinMaxEffective preset`.
  The one divisor fact the pin reads is `syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0`.
  Facts that follow from its other fields are not fields.
  A preset's witness proves each field, as `PinPresetFacts.mainnet` and `PinPresetFacts.minimal` do.

- `PinPresetFacts.mainnet` is public: the mainnet preset has the preset facts of the pin.

- `PinPresetFacts.minimal` is public: the minimal preset has the preset facts of the pin.

- `PinDrift.Setting` is public: the setting of the pin's drift bound for one call.
  It holds the runs from genesis to the finalized state, the split state, the pulled-up state and the counting state, with the fork bounds.

- `PinDrift.le_pinReserve` is public: under a `PinDrift.Setting`, it bounds the drift of the quorum from the call's pulled-up state to a counting state.
  It takes the setting and the two total active balances.

- `PinGuarded` is public: the pin's guard `pinGuardAt` at a call's finalized state, for the head that each honest store selects, within the withdrawal delay from that state.

- `justifiedPinned_of_setting` is public: the voters of a call pin the justified checkpoints of the call's epoch.
  It assumes no bound on finality lag: past the withdrawal delay the reserve already covers three times the voters' stake.

- `justifiedPinned_of_setting.mainnet` is `justifiedPinned_of_setting` on the mainnet preset, with the preset premises proved.

- `justifiedPinned_of_setting.minimal` is `justifiedPinned_of_setting` on the minimal preset, with the preset premises proved.

- `DirectSafety.Apriori.Internal.applyPendingDeposit_absent_balances` says that a pending deposit to a key that no validator has raises no balance inside the registry.
  It changes nothing, or appends one validator with its balance.
  The pin's deposit bound reads it.

- `DirectSafety.Apriori.Internal.except_dite_bind` moves a fork-conditional replay before its common continuation.
  The pin's credit bound reads it.

- `DirectSafety.Apriori.Internal.penaltyDebit_sum_zero_of_free` says that events with no penalty or inactivity source debit no key as a penalty.
  The pin's segment penalty bounds read it.

- `DirectSafety.Apriori.Internal.single_balanceEvents` reads the events of one step as the events of the one-step run.
  The pin's step bounds read it.

- `balance_le_pathCredits` (`Consensus/Proofs/Transition/EffectiveKept.lean`) says that the balance at the end of a path of states is at most the balance at its start and the increases between its states.
  The pin's step bounds read it.

- `DirectSafety.Apriori.Internal.recordFold_plain` says that a recorded fold ends at the state of the fold of its actions.
  `PinDriftBound` reads it in `blockReplay_proposer_credits` and `block_flip_balance`.

- `add_le_of_lt_of_aligned` says that a whole number of increments above another is at least one increment above it.
  The pin's effective-balance bounds read it.

- `Models.Network.voters_sum_le` says that a sum over some voters of a function of their positions is at most its sum over those positions.
  The pin's drift bound reads it.

- `activationLe_of_active` and `activationLe_of_slashable` say that an active or slashable validator was activated at or before the epoch.
  `ActivationExitOrder` reads both for its exit, slashing and consolidation steps, and `ValidatorStep` reads the first.
  `PinDriftBound` reads `activationLe_of_active` for active voters.

- `DirectSafety.Apriori.Internal.keys_debits_le` says that the debits of one event over a set of keys are at most its debits over the registry.
  The pin's debit bounds read it.

- `DirectSafety.Apriori.Internal.slashing_credits_le` says that uniform per-index bounds over the step inputs of a run pay all its slashing credits only once.
  The pin's whistleblower terms read it.

- `Internal.minimum_cap` says that the withdrawal cap of a validator is at least the maximum effective balance before Electra.
  It needs the activation balance and the compounding cap in order.
  The pin's floors for keys that upgrade read it.

- `balanceDrift_epoch` says that an epoch keeps every existing effective balance until its effective-balance update.
  Registry updates and pending deposits before it keep existing effective balances, and the stages after it keep the validators and the balances.
  The pin's floor of a key's effective balance reads it.

- `rounded_mono` in `Base.Proofs.Nat` says that rounding down to a multiple of an increment preserves order.
  `EffectiveFall` and `InactivityLeakVoterRun` use it for their rounding bounds, and the pin uses it for its effective-balance bounds.

- `Internal.assigned_of_active` is moved to `Transition.ActiveKept` and says that an active validator has an assigned activation epoch.
  `ValidatorStep`, `PinDriftBound.CreditBudgets` and `PinDriftBound.PreviousEpochRise` use it.

- In Lean, `processEffectiveBalanceUpdates_induction` (`Consensus/Proofs/Transition/EpochUpdates.lean`) is an induction principle for the update of the effective balances.
  A property holds after the update when it holds before and each successful update of one effective balance keeps it.
  The 25 proofs outside the two proof files of the update no longer read its body ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  They use this theorem, or the theorems of the update on its frame, its balances and the validator at each index.
  A step added at the end of the update that changes no field then breaks only the proof files of the update.
  A step that writes a field adds one obligation to each user of the induction principle.

- In Lean, `Engine.Node.newPayloadStep_valid_of_processExecutionPayload` (`Engine/Proofs/Node/ConsensusStep.lean`) states that a beacon payload step that passes makes an execution node answer valid.
  From Bellatrix to Fulu, the step `Consensus.processExecutionPayload` passes with the engine `executionEngine (node.chainAt parent post)`, where `parent` is the parent hash of the payload.
  The node holds `parent` as its valid head, with the state `post`, and `parent` passes the terminal block check.
  The node does not know the payload as invalid.
  Then the JSON of the payload request of the block exists.
  The node's `newPayloadStep`, at the version that the beacon chain calls, answers it valid.
  The latest valid hash of that answer is the block hash of the payload.
  `newPayloadStep_valid_of_accepts` states the same for any request that this engine accepts, from Bellatrix to Gloas.
  For a payload that the node knows at most as accepted, `newPayloadStep_valid_iff_accepts` states that the node answers valid exactly when the engine accepts.
  In `Engine/Proofs/ConsensusRoute.lean`, `payloadBlock_of_checkNewPayload` states that the checks of the method read the JSON of a request as the block of its payload.
  `header_of_payloadBlock` (`Engine/Proofs/ExecutionEngine.lean`) gives that block the parent hash of the payload, and a header that hashes to the block hash of the payload.
  `header_of_checkNewPayload` combines the two.
  `payloadBlock_eq_some_iff` (`Engine/Proofs/ExecutionEngine.lean`) states that a payload of the beacon chain has a block exactly when each step of `payloadBlock` succeeds.
  `Engine.Node.newPayloadStep_valid_of_newPayloadOnChain` (`Engine/Proofs/Node.lean`) states that a payload valid on the chain of the valid head, its parent, is valid on the node, when the node does not know it as invalid.

- In Lean, `Bls.HashToCurve.bI` (`Cryptography/Bls/HashToCurve.lean`) is the block `b_i` of step 10 of RFC 9380 §5.3.1, computed from `b_(i-1)`, for `2 <= i <= 255`.
  `Bls.HashToCurve.expandMessageXmd` calls it in its loop over `i = 2, ..., ell`, and appends each block to one output buffer, with the same output bytes.
  The proof of `Bls.HashToCurve.expandMessageXmd_eq_spec` reads that step, in place of a private copy of the loop body, and its statement is unchanged.

- In Lean, `Evm.processMessage_reads_of_error` (`Execution/Proofs/Evm/Call/Parent.lean`) says that a call that ends with an error reads as the state it is sent from.
  It states this as `State.TransactionState.ReadsAs`.
  That holds for each account, each word of storage and transient storage, and the code at each code hash.
  `Transactions.processCreateMessage_reads_of_error` (`Execution/Proofs/Transactions/Failed.lean`) says the same for a creation that ends with an error.
  `State.TransactionState.readsAs_restoreTxState` (`Execution/Proofs/State/Frame.lean`) says that a rollback to a snapshot of the same block reads as the snapshot.

- In Lean, three theorems in `Consensus/Proofs/Transition/EpochUpdates.lean` describe a successful run of the registry updates.
  `processRegistryUpdates_ok_of_lt_electra` says that before Electra it is a first pass over the registry, then a read of the activation limit.
  The update then activates the head of the queue up to that limit.
  `processRegistryUpdates_ok_of_electra` says that from Electra and before Gloas it is one pass over the registry, at the computed activation epoch.
  `processRegistryUpdates_invariant_of_electra` is an invariant principle for that pass.
  The 18 proofs outside the three proof files of the registry updates no longer read its body ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  A step added at the end of the update that changes no field then breaks only the proof files of the update.
  A step that writes a field adds one obligation to each user of the invariant principle.

- In Lean, `processAttestationAltair_eq_ok_iff` (`Consensus/Proofs/Transition/Operations.lean`) says when an attestation from Altair passes, and what each of its steps returns.
  Its five checks form one leading conjunct.
  `processAttestationAltair_reads` states the same checks and reads, and that the steps after the proposer reward write only the pending payments of the builders.
  `processAttestationAltair_reads_of_lt_gloas` states the same checks and reads before Gloas, where the proposer reward is the last step.
  `processAttestationAltair_writes` says that the attestation writes the flags of its target epoch and raises one balance.
  From Gloas it also writes the pending payments of the builders.
  `processAttestation_of_altair` and `getBeaconProposerIndex_setEpochParticipation` move to the same file from `Transition/BlockRewards.lean`, with the same statements.
  The 40 proofs outside the proof file of the attestation step no longer read its body ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  A step that a fork adds at the end of the attestation step, and that changes no field, then breaks only its own proof file.
  In an experiment, a step at the end that writes one more field broke 3 proofs outside that file, although none of them reads that field.

- In Lean, the Gloas step of the caching of a slot is its own function, `processNextPayloadAvailability` (`Consensus/Transition/StateTransition.lean`).
  Before Gloas it returns the state, and from Gloas it marks the payload of the next slot as not yet available.
  `processNextPayloadAvailability_ok` states that it changes only the availability bits, and `processNextPayloadAvailability_total` that it succeeds when a next slot exists.
  Three proofs that read the body of `processSlot` use the first lemma instead of a case split on the fork.
  The totality of `processSlot` uses the second.
  `builderFrame_processSlot` now cites `processSlot_latestBlockHeader` and no longer reads the body.
  A later step of a fork, written as its own function, then costs each proof that reads the body one binder and one line.
  It no longer adds a branch to them ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  No statement changes.

- In Lean, `processEpoch_cut` (`Consensus/Proofs/Transition/EpochDecomposition.lean`) cuts a successful epoch at any of its stages.
  It gives a trace of the stages before that stage, the result of that stage and a trace of the stages after it.
  `EpochStage.stagesBefore`, `EpochStage.stagesAfter` and `EpochStage.stagesBetween` name these parts of the schedule, so a proof does not list the stages.
  `EpochStage` derives `DecidableEq`, so `decide` checks which stages each part holds.
  `EpochTrace.cut_after` cuts the stages after a stage at a later stage, and `processEpoch_of_cut` joins the three parts into a successful epoch.
  `EpochTrace.through_payments` gives an `EpochPaymentsRun`, a named run with the state after each stage up to the builder payments.
  `EpochStage.startsAt` gives the lower fork bound of a stage, before which the stage keeps the state, and `EpochTrace.eq_of_lt_startsAt` and `EpochTrace.of_lt_startsAt` apply it to a trace.
  `processEpoch_of_altair` says that from Altair the epoch transition is the one of Altair and later forks.
  The same file also adds `EpochStage.epochStages_eq_cut`, `EpochStage.stagesAfter_eq_cut`, `EpochStage.action_of_lt_startsAt`, `EpochTrace.cut`, `EpochTrace.snoc`, `EpochTrace.eq_of_forall_ok_self`, `EpochTrace.of_forall_ok_self` and `stagesBefore_payments`.
  `EpochTrace.records` (`Transition/RegistryLifecycle.lean`) says that a trace of stages other than the six that write the records keeps the validators, the balances, the pending consolidations, the deposit carry and the slot.
  `EpochStage.records_other_of_mem` says that a stage of a list that holds none of those six is none of them.
  `EpochStage.Edge.payloadInputs` (`Transition/PayloadInputs.lean`) says which stages keep the inputs of a payload.
  `sameBalancesRegistryScores_between` (`Transition/BalanceNotRaised.lean`) says that the stages between the payments and the effective balance updates keep the balances, the registry and the scores.
  `supply_le_of_mem_stagesBetween` (`Transition/Totality/Supply.lean`) says that a stage between the rewards and the effective balance updates raises no supply.
  `balanceDrift_late` and `sameBalancesRegistryScores_tail` take the stages after the effective balance updates by name, as a list equal by definition to the one that they took.
  51 proofs outside the proof file of the epoch transition now cite these theorems instead of reading its body or listing its stages ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  In an experiment, a Heze step at the end of the epoch that writes one more field broke 15 proofs outside that file, against 38 before.
  Each of them proves a property or the success of the epoch stage by stage, so the new step must have that property.
  The same step just after the builder payments broke 20 proofs outside that file, against 36 before.

- In Lean, 15 proofs outside `Consensus/Proofs/Transition/EpochPending.lean` and `Transition/Totality/PendingDeposits.lean` unfolded `processPendingDeposits` ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  They now cite theorems about it instead.
  Thirteen carry their property across the deposits that the step applies, in order, as `processPendingDeposits_applied` states, then to its result.
  The other two read the churn and the pass from `processPendingDeposits_pass`.
  `passPendingDeposits_balanceNotLowered` keeps its statement, and now folds over the deposits that the pass applies.
  Five private lemmas on the pass go, since only those proofs used them.
  In an experiment, a Heze step was added at the end of the pending deposits, as its own function.
  It could fail, and it wrote the churn of exits left over.
  Before this change it broke 16 proofs outside those two files, and after it 4.
  Those 4 read that field, or take apart `processPendingDeposits_postponed_epochs`, which states the full result as a tuple.

- In Lean, `Consensus/Proofs/Transition/Block.lean` states the slashing rules of a block over two named runs and two equations.
  `processProposerSlashing_steps` states a successful proposer slashing over a named run, `ProposerSlashingRun`.
  The run holds the checks of the slashing, the record of the proposer and the state after the slashing, each with its fact.
  `slashValidator_of_processProposerSlashing` says that a valid proposer slashing gives the state that slashing its proposer gives.
  `slashIfSlashable_steps` states a successful step of an attester slashing over a named run, `SlashIfSlashableRun`.
  `foldlM_slashIfSlashable_of_processAttesterSlashing` says that a valid attester slashing gives the result of its steps over the indices in both attestations.
  84 of the 85 proofs outside the proof files of the proposer slashing, the attester slashing and its step that read their bodies now cite these theorems ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `processAttesterSlashing_eq_slashValidator_of_single` in `Transition/AttesterSlashingAccepted.lean` still reads them, since it states the error case too.
  The proofs outside that took `processProposerSlashing_checks` apart by position now read the run by name.
  Two proofs that read the body of `slashValidator` now read its named run.
  In an experiment, a fork adds to the proposer slashing a check that always passes.
  It then breaks no proof outside the proof files of the rules, against 35 before.
  A check that also adds a fact to the run and to `processProposerSlashing_checks` breaks none, against 36 before.
  A check in the attester slashing breaks 1, the proof that still reads its body, against 36 before.

- In Lean, `SlashValidatorRun.result_writes` (`Consensus/Proofs/Mutators.lean`) states what the result of a successful slashing keeps of the last state of its run.
  The result is `SlashValidatorWrites.apply` of the write-set `SlashValidatorRun.writes` to that state, whose fields take their values in the result.
  From Gloas the write-set holds the pending builder payments, which EIP-7732 cancels for the blocks of the slashed validator.
  `SlashValidatorRun.result_eq_last_of_lt_gloas` states that before Gloas the result is that last state.
  32 proofs outside the proof files of `slashValidator`, `Mutators.lean`, `Transition/Block.lean` and `Transition/Totality/SlashValidator.lean` under `Consensus/Proofs`, that read `SlashValidatorRun.result` through its definition now cite these theorems ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Among them, `slashValidator_eq_cancelProposerPayments` keeps its statement and is now proved from `SlashValidatorRun.result_writes` and `slashValidator_payments`.
  In an experiment, a fork adds at the end of `slashValidator` a step that writes the historical roots, and the write-set gains that field.
  It then breaks 3 proofs outside those files, against 34 before.
  No existing statement changes.

- In Lean, `Consensus/Proofs/Transition/SyncAggregate.lean` states the sync aggregate of a block over two named runs and one equivalence.
  `processSyncAggregate_ok` states a successful sync aggregate step over a named run, `SyncAggregateRun`.
  The run holds the keys, the domain, the roots, the reward, the share of the proposer, the member indices and the state after the rewards.
  Each value comes with its fact, and the run also holds the fact that the wrapper of the configured check accepted the signature.
  `processSyncAggregate_eq_result` gives the step back from a run.
  `applySyncReward_ok_of_signed` states the step of a member that signed over a named run, `SignedSyncRewardRun`.
  `applySyncReward_ok_iff_of_unsigned` says that the step of a member that did not sign succeeds exactly when the lowering of its balance does, with the same state.
  19 proofs outside that file that read the body of the sync aggregate step or of the step of a member now cite these theorems ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  In an experiment, a fork adds to the sync aggregate step a check that always passes.
  It then breaks no proof outside that file, against 13 before.
  In another, a fork adds to the step of a member a step that changes no field, and it breaks none outside, against 12 before.
  A step there that can fail and writes a field still breaks 11 outside, against 12 before.
  No existing statement changes.

- In Lean, `processBlockExecution_ok` (`Consensus/Proofs/Transition/StateTransition.lean`) gives a named run of the execution part of a block, `BlockExecutionRun`, whose `BlockExecutionRun.result` is the state after it.
  The run holds the state after the withdrawals: from Capella the withdrawals give it, and before Capella it is the state itself.
  It also holds a `BlockExecutionWrites`, the fields that the payload, or from Gloas the bid, writes after the withdrawals, and `BlockExecutionWrites.apply` writes them.
  From Gloas, the bid step returns the state after the withdrawals with those writes.
  From Bellatrix to Fulu, the payload step does, whenever it runs.
  `processBlockExecution_of_writes` says that a relation holds across the execution part when it holds across the withdrawals and across any such write.
  17 of the 20 proofs outside that file that unfolded the body of `processBlockExecution`, and all 7 that used `processBlockExecution_of`, now cite these theorems ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Of the other 3, `processBlockExecution_of` is removed.
  `processBlock_gloas_ok` names each step, and `processBlockExecution_eq_error_of_prepareExecutionPayload` reads the failure of the payload step, so they still unfold it.
  In an experiment, a fork adds a step at the end of the execution part from Gloas, as its own function.
  A step that changes no field then breaks 1 proof outside that file, against 15 before.
  A step that writes one more field breaks 4, against 22 before, and 3 of those 4 read that field.
  These counts leave out `processBlockExecution_of`, which broke in each experiment and is now removed.
  No other existing statement changes.

- In Lean, `Consensus/Proofs/Churn.lean` states the churn rules of exits and of consolidations over two named runs ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `computeExitEpochAndUpdateChurn_steps` states that a successful exit returns `run.result` for a run `ExitChurnRun`.
  The run holds the first epoch of the exit and the churn of exits of one epoch, each with its fact.
  It also holds the epoch and the churn left that the queue gives, with the fact of the queue.
  `ExitChurnRun.result` is the state with the churn left and the earliest exit epoch written, and the epoch of the exit.
  `computeExitEpochAndUpdateChurn_eq_result` states the converse, that each such run is the result of a successful exit.
  `ConsolidationChurnRun` and `ConsolidationChurnRun.result` do the same for a consolidation, and `computeConsolidationEpochAndUpdateChurn_steps` states only the forward direction.
  The 52 proofs that read the bodies of the two rules now cite these theorems.
  Of these, 46 sit outside `Consensus/Proofs/Churn.lean` and `Consensus/Proofs/ChurnReservations.lean`.
  In an experiment, a fork adds at the start of the exit rule a Heze step, as its own function, that returns the state.
  The build failed in 31 proofs outside those files, and now fails in none.
  In a second experiment, the step sets the churn of consolidations left over to zero, and can fail.
  With it, the build failed in 31 proofs and now fails in 5.
  Each of the 5 states that the exit keeps that churn, or states the full result of the exit.
  No public statement changes.

- In Lean, `SlashIfSlashableRun.result_of` and `SlashIfSlashableRun.result_cases` (`Consensus/Proofs/Transition/Block.lean`) read the result of a successful step of an attester slashing.
  `SlashIfSlashableRun.result_of` carries a property of the state through the step.
  The property must hold of the state before the step.
  It must also hold of the state that slashing the validator of the step gives, when that validator is slashable in the current epoch.
  `SlashIfSlashableRun.result_cases` states the two cases of the step.
  If the validator is slashable, the step slashes it and sets the flag.
  Otherwise the step keeps the state and the flag.
  The 35 proofs outside that file that split on the `if` of `SlashIfSlashableRun.result` now cite one of these theorems instead ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  31 of them cite `SlashIfSlashableRun.result_of`.
  The other 4 take `SlashIfSlashableRun.result_cases` apart.
  Three of those are inductions over the indices of the steps.
  Each of them passes the state after one step to the steps that follow.
  The fourth states bounds that depend on whether the validator is slashable.
  Now only the proofs of the two theorems unfold the result.
  No existing statement changes.

- In Lean, `processOperationsGloas_steps` (`Consensus/Proofs/Transition/Operations.lean`) states the operations of a block from Gloas over a named run, `OperationsGloasRun`.
  The run holds the state after each list of operations, each with its fold, and the checks of the block.
  The checks are that the block holds no deposit before Heze, and at most the limit of each list.
  `OperationsGloasRun.result` is the state after the payload attestations.
  `OperationsGloasRun.result_eq_changed` says that it is the state after the changes of BLS credentials, since a payload attestation keeps the state.
  `processOperations_steps_of_gloas` gives the same run from a successful `processOperations` at a fork from Gloas.
  The 13 proofs outside that file that read the body of the operations from Gloas now cite these theorems ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `checkBlockBodyLimits_of_onBlock` (`Consensus/Proofs/Gossip/BlockHandler.lean`) reads the limits and the absence of deposits from the run by name.
  `processOperations_no_deposit` keeps its statement, and only its Gloas branch is proved from the run.
  The hypothesis of `processOperations_folds_of` for a payload attestation is now named `_payload`, since the proof no longer uses it, and its type is unchanged.
  In an experiment, a fork adds a fold at the end of the operations from Gloas, as its own function.
  The fold checks each payload attestation and writes nothing.
  It then breaks no proof outside that file, against 13 before.
  A step that returns the state, or a check that always passes, breaks none, against 13 before.
  A check whose fact the run states breaks none either.
  A step that writes a field still breaks each of the 13, since each of them must cover the new step.

- In Lean, `slashIfSlashable_cases` (`Consensus/Proofs/Transition/Block.lean`) states the two cases of a successful step of an attester slashing, read from the step itself.
  It gives a run `SlashIfSlashableRun` of the step.
  If the validator of the run is slashable in the current epoch, slashing it gives the state after the step, and the step sets the flag.
  Otherwise the step returns the state and the flag that it was given.
  The 4 inductions over the indices of the steps that took `SlashIfSlashableRun.result_cases` apart now cite it ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  They are in `Consensus/Proofs/Transition/BlockLedger.lean` and in `IntervalBounds.lean`, `IntervalFunding.lean` and `DepartureQueue.lean` of `Consensus/Proofs/DirectSafety`.
  They no longer rewrite the state after the step with `congrArg Prod.fst`, or take the pair of the kept case apart.

- In Lean, `processBlock_gloas_ok` (`Consensus/Proofs/Transition/PayloadInputs.lean`) no longer unfolds `processBlockExecution` or `processBlock` ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  It reads the execution part of the block from the run that `processBlockExecution_ok` (`Transition/StateTransition.lean`) gives.
  The withdrawals and the bid step that it names are the fields `withdrawnOk` and `bidOk` of that run.
  It reads the steps before the operations, the operations and the sync aggregate from `processBlock_operationsInput` (`Transition/Invariants.lean`).
  No existing statement changes.

- In Lean, three named runs gain the converse of the theorem that gives them ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Each converse takes a given run and states that the step succeeds and returns `run.result`.
  `applySyncReward_eq_result_of_signed` (`Consensus/Proofs/Transition/SyncAggregate.lean`) does this for the sync reward step of a member that signed and `SignedSyncRewardRun`.
  `processBlsToExecutionChange_eq_result` (`Consensus/Proofs/Transition/Withdrawals.lean`) does this for a change of BLS credentials and `BlsToExecutionChangeRun`.
  `computeConsolidationEpochAndUpdateChurn_eq_result` (`Consensus/Proofs/Churn.lean`) does this for a consolidation and `ConsolidationChurnRun`.
  No existing statement changes.

- In Lean, two named runs of a block gain the converse of the theorem that gives them ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Each converse takes a given run and states that the step succeeds and returns `run.result`.
  `processBlockExecution_eq_result` (`Consensus/Proofs/Transition/StateTransition.lean`) does this from Bellatrix for the execution part of a block and `BlockExecutionRun`.
  `processOperationsGloas_eq_result` (`Consensus/Proofs/Transition/Operations.lean`) does this from Gloas for the operations of a block and `OperationsGloasRun`.
  With the forward theorems, the results of these runs are exactly the results of the successful steps.

- In Lean, `foldlM_slashIfSlashable_rel` (`Consensus/Proofs/Transition/Block.lean`) carries a relation across the steps of an attester slashing.
  The relation must be reflexive and transitive.
  Each slashing of a validator slashable in the current epoch must keep it, given the record of that validator.
  14 proofs that folded the steps and split each step with `SlashIfSlashableRun.result_of` now cite it ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Two are in `Consensus/Proofs/DirectSafety/DepartureQueue.lean`.
  Six are in `ActiveKept.lean`, `BalanceDrift.lean`, `BalanceNotRaisedBlock.lean`, `BuilderDebtOperations.lean`, `EffectiveFall.lean` and `ValidatorStep.lean` of `Consensus/Proofs/Transition`.
  Six are in `ExitsBlock.lean`, `RegistryLoadBlock.lean`, `ShapeBlock.lean`, `SlashedBlock.lean` and `SupplyBlock.lean` (two) of `Consensus/Proofs/Transition/Totality`.
  No existing statement changes.

- In Lean, `increaseBalance_frame` (`Consensus/Proofs/Mutators.lean`) states that a successful raise of a balance changes only the balances.
  `processSyncAggregate_kept` (`Consensus/Proofs/Transition/BlockLedger.lean`) and `processSyncAggregate_eq` (`Consensus/Proofs/Transition/RegistryLifecycle.lean`) cite it for the two raises of a member that signed, in place of a local lemma each ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `frame_increaseBalance` (`Consensus/Proofs/Transition/Invariants.lean`) is now proved from it.
  The private `syncLimits_result` in `Consensus/Proofs/DirectSafety/IntervalFunding.lean` is removed, and its one caller reads the two rewards from the run of the sync aggregate step.
  No existing statement changes.

- In Lean, `processBlsToExecutionChange_frame` (`Consensus/Proofs/Transition/Withdrawals.lean`) states that a successful change of BLS credentials changes only the registry.
  Four proofs cite it in place of one repeated block ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  That block took the run of the change apart to read the write of the validator.
  They are `coverage_bls` in `Consensus/Proofs/DirectSafety/IntervalFunding.lean`, `credentials_departureQueues` in `Consensus/Proofs/Transition/PartialWithdrawalQueue.lean`, and one private proof each in `Consensus/Proofs/Transition/BalanceDrift.lean` and `Consensus/Proofs/Transition/ProposerBalance.lean`.
  Three of them read the balances, and `credentials_departureQueues` reads the departure queues, so the theorem states every field that the change keeps.
  No existing statement changes.

- In Lean, `Account.debit_frame` and `Account.credit_frame` (`Execution/Proofs/State/Tracker.lean`) state that a successful debit or credit of an account changes only its balance.
  21 proofs about the transaction state, calls and transactions cite them, in place of a walk through the definition or a private lemma.
  The private lemmas that only took the nonce or the code hash out of a debit or a credit are removed from `CodeAvailability.lean`, `CodeOrigin.lean`, `NoncesFit.lean`, `NonceOrCodeFreshSlots.lean` and `Settled.lean`.
  No existing statement changes.

- In Lean, `SlashValidatorRun.validators_result` and `SlashValidatorRun.balances_result` (`Consensus/Proofs/Mutators.lean`) read the result of a successful slashing.
  It has the registry and the balances of the last state of its run.
  `SlashValidatorRun.writes_of_gloas` states the value of the write-set `SlashValidatorRun.writes` from Gloas.
  It holds the payments of that last state, with each payment for a block of the slashed validator cancelled.
  12 proofs read the registry or the balances of the result through `SlashValidatorRun.result_writes`, and now cite the first two theorems ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `slashValidator_payments` cites the third.
  21 other proofs named `SlashValidatorRun.result_writes` in a `have` before a rewrite, and now rewrite with it directly.
  No existing statement changes.

- In Lean, `finishSelfdestruct_eq_ok` (`Execution/Proofs/Evm/Instructions/SelfDestruct.lean`) states what a successful end of SELFDESTRUCT gives.
  The frame is not static, the move of the balance succeeds with a state, and the frame after is the frame before with that state, halted, with the substate that the step writes.
  36 proofs in 28 files that unfolded the end of SELFDESTRUCT now cite it.
  20 of them no longer take the move of the balance out of its error map with `Base.mapError_ok_iff`.
  No existing statement changes.

- In Lean, `QueueExcessActiveBalanceRun` (`Consensus/Proofs/Mutators.lean`) names the values of a successful queueing of the excess balance of a validator, from Electra ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `queueExcessActiveBalance_steps` gives a run.
  `queueExcessActiveBalance_eq_result` takes a given run and states that the queueing succeeds and returns `run.result`.
  With a balance above `MIN_ACTIVATION_BALANCE`, the result is the state with that balance lowered to `MIN_ACTIVATION_BALANCE` and the excess appended to the pending deposits.
  Otherwise the result is the state before, as `QueueExcessActiveBalanceRun.result_of_not_lt` states.
  `QueueExcessActiveBalanceRun.balances_result`, `QueueExcessActiveBalanceRun.pendingDeposits_result` and `QueueExcessActiveBalanceRun.getElem?_balances_result` read the result.
  `QueueExcessActiveBalanceRun.result_writes` and `queueExcessActiveBalance_writes` state that the queueing changes only the balances and the pending deposits.
  These fields form the write-set `QueueExcessActiveBalanceWrites`.
  `QueueExcessActiveBalanceWrites.apply` writes them into a state, and `QueueExcessActiveBalanceRun.writes` gives their values in the result.
  `SwitchToCompoundingValidatorRun` names the record, the state with the new credentials and the state after the queueing of a successful switch to compounding credentials.
  `switchToCompoundingValidator_steps` gives a run, and `switchToCompoundingValidator_eq_result` takes a given run and states that the switch succeeds and returns `run.result`.
  70 proofs outside `Consensus/Proofs/Mutators.lean` read the body of one of the two functions, at 84 places, and now cite these theorems.
  The private `queueExcess_registry` in `Consensus/Proofs/DirectSafety/DepartureQueue.lean` is removed, since it restated `queueExcessActiveBalance_validators`.
  No existing statement changes.
  In an experiment, a fork adds at the end of the queueing a Heze step, as its own function, that returns the state.
  It then breaks no proof outside `Consensus/Proofs/Mutators.lean`, against 43 before.
  A Heze rule for whether a balance has an excess breaks none, against 46 before.
  A step that writes the historical roots and can fail breaks 3, against 46 before, once the run and the write-set describe it.

- In Lean, `applyWithdrawal_cases` (`Consensus/Proofs/Transition/Withdrawals.lean`) states the two cases of one successful withdrawal, over a named run `ApplyWithdrawalRun`.
  The run holds the record of the builder that the withdrawal names.
  From Gloas, for an index with the builder flag, the lookup of that builder gives it.
  It also holds the state after the lowering of the balance of a validator, for any other index.
  `ApplyWithdrawalRun.result` is the state after the withdrawal.
  From Gloas, an index with the builder flag lowers the balance of its builder, but not below 0.
  Any other index lowers the balance of its validator, also not below 0.
  `applyWithdrawal_steps` gives the run of a successful withdrawal.
  Its converse `applyWithdrawal_eq_result` takes a given run, and states that the withdrawal succeeds and returns the result of that run.
  12 proofs outside `Withdrawals.lean`, at 12 call sites, unfolded the withdrawal and read its test of the builder flag.
  They now cite `applyWithdrawal_cases` ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Three proofs in `Withdrawals.lean` cite it too.
  In an experiment, a fork adds a step at the end of the case of a builder, as its own function.
  The step writes the exit churn.
  That step then breaks 4 proofs outside `Withdrawals.lean`, against 13 before, and a step that can fail breaks the same 4.
  A check in the case of a builder breaks no proof outside `Withdrawals.lean`, against 10 before.
  A third case for a new kind of index still breaks 15 proofs outside `Withdrawals.lean`, as before, since each proof must cover it.
  No existing statement changes.

- In Lean, `StateBeforeOperationsRun` (`Consensus/Proofs/Transition/StateTransition.lean`) names the states that a block reaches in the steps before its operations, each with the step that gives it ([#5522](https://github.com/ethereum/EthLib/issues/5522)).
  Before Gloas the state after the parent payload is the state before the block.
  Before Bellatrix the state after the execution part is the state after the header.
  From Heze the state after the vote is the state after the RANDAO reveal.
  `StateBeforeOperationsRun.result` is the state after the vote, at which the operations start.
  `stateBeforeOperations_ok` gives the run of successful steps.
  Its converse `stateBeforeOperations_eq_result` takes a given run, and states that the steps succeed and return the result of that run.
  `OperationsInput.exists_run` and `OperationsInput.of_run` (`Consensus/Proofs/Transition/Invariants.lean`) state the same for `OperationsInput`.
  `OperationsInput.step_of` and `processBlock_operationsInput` are now proved from the run.
  31 proofs in 21 files outside `StateTransition.lean` and `Invariants.lean` took these steps apart by position, built them by position, or unfolded them.
  29 of them now cite the theorems above, at 38 call sites, and the other 2 cite `OperationsInput.step_of`.
  The experiments below ran on commit 4021f2d4, which has 30 of these proofs.
  In an experiment, a fork adds a Heze step before the parent payload, as its own function, that returns the state.
  It then breaks 13 proofs outside `StateTransition.lean` and `Invariants.lean`, against 30 before.
  A step there that writes the historical roots breaks 37 proofs outside those files, against 52 before.
  A step that writes them and can fail breaks the same 37, as its own function or inline.
  Of those 37, 24 call `OperationsInput.step_of`, which gains a hypothesis for the new step.
  The other 13 are the 13 that break with the step that returns the state.
  10 of them read the parent payload step, which then starts from the state after the new step.
  3 build all the steps from the state before the block, so they must also show that the new step succeeds.
  In a last experiment, a fork skips the RANDAO reveal from Heze, in the way that EIP-8015 removes the vote.
  It then breaks 20 proofs outside those files, as many as before.
  So the run does not help with that change.
  No existing statement changes.

- In Lean, `StateTransitionRun` (`Consensus/Proofs/Transition/StateTransition.lean`) names the states of a successful transition of a signed block ([#5522](https://github.com/ethereum/EthLib/issues/5522)).
  It holds the state at the slot of the block, `advanced`, with the fact `advancedOk`.
  Its `block` is an `ApplySignedBlockRun` on that state.
  `StateTransitionRun.result` is the state after the block.
  `stateTransition_steps` gives a run, and `stateTransition_eq_result` takes a given run and states that the transition succeeds and returns `run.result`.
  `StateTransitionRun.advanced_slot` states that `advanced` is at the slot of the block.
  `StateTransitionRun.applied` states that the signed block applies to that state and returns `run.result`.
  40 proofs outside `Consensus/Proofs/Transition/StateTransition.lean` took `stateTransition_ok` apart by position, at 41 call sites, and 3 more unfolded the transition.
  These 43 proofs now cite the run theorems.
  In an experiment on commit `4021f2d4`, a fork adds a Heze check of the signed block after the signature check, as its own function.
  That experiment used the run before its block facts moved into `block`, while `applySignedBlock_ok` still existed.
  The run gains the fact of the check.
  The check then breaks 114 proofs outside `Consensus/Proofs/Transition/StateTransition.lean`, against 153 before.
  112 of the 114 cite `applySignedBlock_ok`, whose statement the check also changes.
  A Heze step after the block that writes the historical roots breaks 144 proofs outside `Consensus/Proofs/Transition/StateTransition.lean`, against 152 before.
  The same step that can also fail breaks 145, against 152 before.
  Most of these proofs take the result to be the state after the block step, which the new step changes.

- In Lean, `applyPendingDeposit_known_increase` and `applyPendingDeposit_new_cases` (`Consensus/Proofs/Transition/Operations.lean`) state a successful pending deposit by whether a validator has its key ([#5522](https://github.com/ethereum/EthLib/issues/5522)).
  For a key that validators have, the deposit raises the balance of the first of them, at the index of its position.
  For a key that no validator has, the deposit changes nothing, or adds a validator that the deposit check accepts.
  `applyPendingDeposit_cases`, `applyPendingDeposit_known` and `applyPendingDeposit_known_balances` keep their statements, and are now proved from them.
  The proof files of the deposit step are `Operations.lean` and `Totality/PendingDeposits.lean` of `Consensus/Proofs/Transition`.
  9 proofs outside them unfolded the step and read its body.
  They now cite these theorems, `applyPendingDeposit_cases` or `applyPendingDeposit_known`, at 12 call sites.
  Two are in `Consensus/Proofs/DirectSafety/Apriori/Reserved/Operations.lean`.
  Seven are in `ActiveKept.lean`, `BalanceNotRaised.lean`, `BalanceNotRaisedBlock.lean`, `Committees.lean`, `EffectiveRise.lean`, `EpochPending.lean` and `Totality/Genesis.lean` of `Consensus/Proofs/Transition`.
  In an experiment on commit 4021f2d4e, a fork adds a second skip of a new key by its withdrawal credentials, after the skip of EIP-8365.
  It then breaks no proof outside the proof files of the step, against 8 before.
  A Heze step after both branches of the deposit step, as its own function that can fail and returns the state it receives, breaks none there, against 9 before.
  No existing statement changes.

- In Lean, `AdvanceSlotRun` (`Consensus/Proofs/Transition/StateTransition.lean`) names the values of one slot step, each with the step that gives it ([#5522](https://github.com/ethereum/EthLib/issues/5522)).
  It holds the next slot `next`, the state with the slot cached `cached`, and the state after the epoch step `epoched`.
  Each comes with the fact of the step that gives it, `nextOk`, `cachedOk` and `epochedOk`.
  At a slot that does not end an epoch, the epoch step keeps the state with the slot cached.
  `AdvanceSlotRun.result` is the state after the epoch step, at the next slot.
  `AdvanceSlotRun.next_toNat` states that the next slot is the slot of the state plus one.
  `AdvanceSlotRun.liftedNextOk` states that the addition, with its errors lifted to those of the transition, gives the next slot.
  `advanceSlot_steps` gives a run, and `advanceSlot_eq_result` takes a given run and states that the slot step succeeds and returns `run.result`.
  75 proofs outside `Consensus/Proofs/Transition/StateTransition.lean` took `advanceSlot_ok` apart by position, at 75 call sites.
  25 more proofs outside it unfolded the step and read its body, at 25 call sites.
  One proof did both, so these are 99 proofs in 70 files.
  They now cite `advanceSlot_steps` or `advanceSlot_eq_result`, at 101 call sites.
  `advanceSlot_slot` follows from the run.
  The experiments below ran on commit `fa61380a1`, which has the same 99 proofs.
  In an experiment, a fork adds a Heze check after the epoch step, which writes nothing.
  It fails unless the slot of the state is below the next slot.
  The run gains the fact of the check.
  The check then breaks 2 proofs outside `Consensus/Proofs/Transition/StateTransition.lean`, against 95 before.
  Both build a run, so they must also show that the check passes.
  A Heze step after the epoch step and before the slot moves on is its own function.
  It can fail when the next slot overflows.
  It returns the state it receives with its historical roots written.
  That step breaks 92 proofs outside `Consensus/Proofs/Transition/StateTransition.lean`, against 95 before.
  The same step before the caching step breaks 97 proofs there, as many as before.
  Most of these proofs read the state after the epoch step, or the state with the slot cached, from the state before the slot.
  The new step sits between them.
  So the run does not help with a step that writes the state.

- In Lean, `ApplySignedBlockRun` (`Consensus/Proofs/Transition/StateTransition.lean`) names the state after a successful application of a signed block ([#5522](https://github.com/ethereum/EthLib/issues/5522)).
  It holds the state after the block, `processed`, with the fact of the block step, `processedOk`.
  When the result is validated, `signatureOk` and `rootOk` state that the signature check and the state root check pass.
  `ApplySignedBlockRun.result` is the state after the block.
  `applySignedBlock_steps` gives a run, and `applySignedBlock_eq_result` takes a given run and states that the signed block applies and returns `run.result`.
  In `StateTransition.lean`, `stateTransition_steps` took `applySignedBlock_ok` apart by position, and `StateTransitionRun.applied` unfolded the application and read its body.
  Both now read the run.
  119 proofs outside `Consensus/Proofs/Transition/StateTransition.lean` took `applySignedBlock_ok` apart by position, at 132 call sites in 68 files.
  131 of those call sites read the block step, and 1 read the state root check.
  `applySignedBlock_of_processBlock` (`Consensus/Proofs/HonestBlock.lean`) unfolded the application and read its body.
  These 120 proofs now cite `applySignedBlock_steps` or `applySignedBlock_eq_result`.
  In an experiment on commit `63e68dc9`, a fork adds a Heze check after the signature check, as its own function that returns no state and fails when the state is not at the slot of the block.
  The run gains the fact of the check.
  The check then breaks 2 proofs outside `Consensus/Proofs/Transition/StateTransition.lean`, against 121 before.
  Those 2 build a run or a signed block that applies, so each must show that the check passes.
  A Heze step after the block step and before the state root check, as its own function that can fail and returns the state with its historical roots written, breaks 141 proofs outside `Consensus/Proofs/Transition/StateTransition.lean`, against 152 before.
  Most of these proofs take the result to be the state after the block step, which the new step changes.

- In Lean, `AttestationAltairRun` (`Consensus/Proofs/Transition/Operations.lean`) names the values of a successful attestation from Altair, each with the step that gives it ([#5794](https://github.com/ethereum/EthLib/issues/5794)).
  It holds the facts of the five checks, `recentOk`, `slotEpochOk`, `delayOk`, `deadlineOk` and `committeesOk`.
  It holds the earned flags `earned`, the indexed form `indexed`, the total active balance `total`, the attesters `attesters`, the new flags `updated` with the numerator `numerator`, the proposer `proposer`, and the state after the proposer reward `raised`.
  Each comes with the fact of the step that gives it, `earnedOk`, `indexedOk`, `totalOk`, `attestersOk`, `foldedOk`, `proposerOk` and `raisedOk`, and `validOk` states that the signature check of the indexed form is true.
  From Gloas, `weighedOk` states that the weighing of the builder payment gives the state `weighed`, and before Gloas, `weighedBefore` states that `weighed` is `raised`.
  `AttestationAltairRun.result` is `weighed`.
  `AttestationAltairRun.result_writes` states that the result is `raised` with only the pending payments of the builders written.
  `AttestationAltairRun.weigh_ok` states that the last step gives the result: the weighing from Gloas, a plain return before.
  `processAttestationAltair_steps` gives a run, and `processAttestationAltair_eq_result` takes a given run and states that the attestation succeeds and returns `run.result`.
  `processAttestationAltair_eq_ok_iff`, `processAttestationAltair_reads`, `processAttestationAltair_writes`, `processAttestationAltair_reads_of_lt_gloas` and `sameSizes_processAttestationAltair` keep their statements, and are now proved from the run.
  36 proofs in 31 files outside `Consensus/Proofs/Transition/Operations.lean` took `processAttestationAltair_eq_ok_iff`, `processAttestationAltair_reads` or `processAttestationAltair_writes` apart by position.
  1 more proof built a successful attestation through `processAttestationAltair_eq_ok_iff`.
  These 37 proofs now cite `processAttestationAltair_steps` or `processAttestationAltair_eq_result`.
  The experiments below ran on commit `bda72f9f`, where 32 of these proofs existed.
  In an experiment, a fork adds a Heze read between the attesters and their flags, as its own function.
  It reads the validator of each attester, so it can fail, and it writes nothing.
  The equivalence, the reads and the run gain the fact of the read.
  The read then breaks 1 proof outside `Consensus/Proofs/Transition/Operations.lean`, against 15 before.
  That proof builds a run, so it must also show that the read succeeds.
  A Heze step after the weighing of the payment, as its own function that writes the next builder index of the withdrawals, breaks 5 proofs outside `Consensus/Proofs/Transition/Operations.lean`, as many as before.
  2 of them read the weighing of the payment as the last step, 2 state a frame that keeps that index, and 1 builds a run.
  No existing statement changes.

- In Lean, `ApplyBodyRun` (`Execution/Proofs/Blocks/Transition.lean`) names the values of a successful block body ([#5794](https://github.com/ethereum/EthLib/issues/5794)).
  It holds the block state after the DAO transfer, `transferred`, the body after the system calls at the start, `started`, and the output of the transactions, `txs`.
  It then holds the body after the withdrawals, `withdrawn`, the body after the requests, `requested`, with the requests, `requests`, the block state after the rewards, `rewarded`, and the hash of the block access list, `accessListHash`.
  Each comes with the fact of the step that gives it, such as `transferredOk` and `txsOk`.
  Before Shapella, `withdrawnBefore` states that the body after the withdrawals is the body after the transactions, at the next position.
  The run takes the overrides of a simulation, which the transactions and the check of the block access list read.
  `ApplyBodyRun.result` is the output of the transactions, with the body after the requests, the block state after the rewards, the requests and the hash.
  `applyBody_steps` gives a run, and `applyBody_eq_result` takes a given run and states that the body succeeds and returns `run.result`.
  14 proofs outside `Execution/Proofs/Blocks/Transition.lean` took `applyBody_eq_ok` apart by position, at 14 call sites in 13 files.
  They now cite `applyBody_steps`, and read the run by name.
  `applyBody_eq_ok` and `applyBody_toBodyOutput`, which unfolded the body, and `applyBody_receipts` and `applyBody_accessListHash` are now proved from the run.
  In an experiment on commit `bda72f9fe`, a fork adds a Hegotá check of the output of the transactions, as its own function.
  The run gains the fact of the check.
  The check then breaks 1 proof outside `Execution/Proofs/Blocks/Transition.lean`, against 14 before.
  That proof, `errorsMeet_applyBody` in `Execution/Proofs/Blocks/Failures.lean`, states which errors the body can give, so it unfolds the body.
  A Hegotá step after the requests, as its own function that writes the block state, breaks 11 proofs outside `Execution/Proofs/Blocks/Transition.lean`, against 15 before.
  10 of them start the rewards from the body after the requests, or take its builder as the builder of the output, and the new step sits between the two.
  No existing statement changes.

- In Lean, `StateTransitionRun` (`Execution/Proofs/Blocks/Transition.lean`) names what a block that passes the execution state transition gives, with the fact of each step ([#5794](https://github.com/ethereum/EthLib/issues/5794)).
  `beforeHegota` states that the fork of the block is before Hegotá, and `activeOk` that the chain activates that fork at the block.
  `checksOk` states that the checks of the block pass.
  It holds what the body gives, `body`, with the fact that the body and its roots succeed, `bodyOk`.
  `outputChecksOk` states that the header passes the checks against that output and those roots.
  `StateTransitionRun.result` is the state that the body gives.
  `stateTransition_steps` gives a run, and `stateTransition_eq_result` takes a given run and states that the transition succeeds and returns `run.result`.
  `stateTransition_eq_ok` and `stateTransition_of_runBody` keep their statements, and are now proved from the run.
  In that file, `stateTransition_parent` and `of_stateTransition` took `stateTransition_eq_ok` apart by position, and now read the run.
  31 proofs in 23 files outside `Execution/Proofs/Blocks/Transition.lean` took `stateTransition_eq_ok` apart by position, at 31 call sites.
  They now cite `stateTransition_steps`, and read the steps of the body through `runBody_eq_ok` where they need them.
  In an experiment on commit `bda72f9f`, a fork lifts the bound that makes the transition fail from Hegotá, and restates the contracts without it.
  That alone then breaks 4 proofs outside `Execution/Proofs/Blocks/Transition.lean`, against 35 before.
  With a Hegotá check of the block after its own checks, as its own function that can fail, it breaks 5, against 20 before.
  A Hegotá step after the body and before the roots writes the block state, as its own function that can fail.
  With it, the change breaks 31, against 46 before.
  25 of the 31 proofs that the step breaks cite `runBody_eq_ok`, whose statement gains a value and a fact from the step.
  No existing statement changes.

- In Lean, `FirstFrameCallRun` (`Execution/Proofs/Transactions/FirstFrame.lean`) names the values that a call computes before its first frame runs ([#5830](https://github.com/ethereum/EthLib/issues/5830)).
  It holds the fact that the message is a call to its recipient, `targetOk`, and what the authorizations of EIP-7702 leave, `done`.
  It holds the state after them and the read of the recipient if the call moves ether, `read`.
  It then holds the meter after the state gas of a new account, `meter`, and the code of the recipient, `code`.
  Next comes the delegate that this code names, if any, `delegate`.
  With a delegate, the meter after the access to it, `charged`, and its code, `delegateCode`, follow, and nothing constrains them without one.
  Each comes with the fact of the step that gives it, such as `doneOk` and `delegateOk`.
  `FirstFrameCallRun.result` is the frame of the recipient, or with a delegate the frame of the delegate.
  `FirstFrameCallRun.read_of` states that a property holds after the read of the recipient when it holds after the authorizations, with and without that read.
  `FirstFrameCallRun.result_of` states that a property holds for the frame when it holds for the frame of the recipient and for the frame of each delegate that its code names.
  `prepareFirstFrame_call_steps` gives a run, and `prepareFirstFrame_call_eq_result` takes a given run and states that the preparation succeeds and returns `run.result`.
  28 proofs outside `Execution/Proofs/Transactions/FirstFrame.lean` took `prepareFirstFrame_call_eq_ok` apart by position, at 28 call sites in 22 files.
  They now cite `prepareFirstFrame_call_steps` and `FirstFrameCallRun.result_of`, and read the run by name.
  12 of those 28 proofs also cite `FirstFrameCallRun.read_of`.
  No proof built a successful preparation through `prepareFirstFrame_call_eq_ok`.
  1 more proof, `prepareFirstFrame_of_applyAuthorizations` (`Execution/Proofs/Transactions/Process.lean`), built one by unfolding the preparation, and now cites `prepareFirstFrame_call_eq_result`.
  `prepareFirstFrame_call_eq_ok` is now proved from the run.
  In an experiment on commit `4aecd70e`, a fork adds a Hegotá check after the authorizations, as its own function that can fail and writes nothing.
  The run gains the fact of the check.
  In another, it adds a Hegotá charge of the meter after the read of the recipient, as its own function.
  The run gains the meter after that charge.
  The check then breaks 8 proofs outside `Execution/Proofs/Transactions/FirstFrame.lean`, against 36 before, and the charge breaks 6, against 33.
  The 8 proofs that the check breaks are `prepareFirstFrame_of_applyAuthorizations` and 7 that unfold the preparation.
  Those 7 state how it fails, or equate it with another form of it.
  The 6 proofs that the charge breaks are 4 of those 7, `prepareFirstFrame_of_applyAuthorizations` and `meter_prepareFirstFrame`.
  The experiments ran before `FirstFrameCallRun.read_of` and `FirstFrameCallRun.result_of` existed, and neither lemma reads a field that either experiment changes.
  No existing statement changes.

- In Lean, `BlockRun` (`Consensus/Proofs/Transition/Invariants.lean`) names the states of a successful block, each with the fact of the step that gives it ([#5830](https://github.com/ethereum/EthLib/issues/5830)).
  It holds the run of the steps before the operations, `input`.
  It holds the state after the operations, `operated`, with the fact of the operations, `operatedOk`.
  From Altair, `syncedOk` states that the sync aggregate gives the state `synced`, and before Altair, `syncedBefore` states that `synced` is `operated`.
  `BlockRun.result` is `synced`.
  `processBlock_ok` gives a run, and `processBlock_eq_result` takes a given run and states that the block succeeds and returns `run.result`.
  `BlockRun.result_of_lt_altair` states that before Altair the result is `operated`.
  `BlockRun.exists_execution` states that from Bellatrix the execution part has a run, and that the RANDAO reveal succeeds from its result.
  `BlockRun.syncAggregate_ok` states that the step after the operations gives the result.
  `BlockRun.syncedStep_of` carries a relation across that step, and `BlockRun.frame_syncAggregate` shows that it keeps the block frame.
  `processBlock_folds`, `processBlock_split`, `processBlock_gloas_ok`, `processBlock_steps` and `processBlock_gloas_steps` keep their statements, and are now proved from the run.
  44 proofs in 32 files outside `Consensus/Proofs/Transition/Invariants.lean` took `processBlock_operationsInput` apart by position.
  `processBlock_steps` and `processBlock_gloas_steps` took `processBlock_gloas_ok` apart the same way.
  `payloadTimeMatches_of_stateTransition` (`Consensus/Proofs/BuilderApi/Submit.lean`) unfolded the block and took its body apart.
  `processBlock_honestBlock_of_attested` (`Consensus/Proofs/HonestBlock.lean`) built a successful block by unfolding it.
  These 48 proofs in 34 files now cite `processBlock_ok`, at 47 call sites, or `processBlock_eq_result`, at 1.
  `processBlock_operationsInput` then had no reader left, so it is removed (see below).
  The experiments below ran on commit `4aecd70e`, which has the same 48 proofs.
  In an experiment, a fork adds a Heze check between the operations and the sync aggregate, as its own function that writes nothing.
  It fails unless the state after the operations is at the slot of the block.
  `processBlock_operationsInput`, `processBlock_gloas_ok` and the run gained the fact of the check.
  The check then breaks 2 proofs outside `Consensus/Proofs/Transition/Invariants.lean`, against 44 before.
  One builds a run, so it must show that the check passes, and the other is `processBlock_gloas_ok`, whose statement gains the fact.
  A Heze step after the sync aggregate that writes the next builder index of the withdrawals breaks 49 proofs outside `Consensus/Proofs/Transition/Invariants.lean`, 1 more than before.
  27 of the 49 proofs that the step breaks cite `BlockRun.syncedStep_of`, which then needs one more hypothesis.
  No existing statement changes.

- In Lean, `CheckInclusionRun` (`Execution/Proofs/Transactions/Inclusion.lean`) names the values and the rules of a transaction that may enter its block ([#5830](https://github.com/ethereum/EthLib/issues/5830)).
  It holds the sender, `sender`, with the fact of the signature, `senderOk`.
  The intrinsic gas, `intrinsicGas`, comes with the fact of the rules that need no state, `intrinsicGasOk`.
  The code of the sender, `code`, comes with the fact of its read, `codeOk`.
  Each other rule of the check has its fact, from `chainOk` to `eoaOk`.
  `CheckInclusionRun.result` is what the check returns, with the effective gas price at the base fee of the block and the blob gas of the transaction.
  `CheckInclusionRun.checkBlockGas_ok` and `CheckInclusionRun.checkSender_ok` state that the checks of the gas left in the block and of the sender pass.
  `CheckInclusionRun.validateTransaction_of_lt_glamsterdam` states that before Glamsterdam the rules that need no state give the intrinsic gas with any sender, as the check runs them with a stand-in.
  `checkInclusion_steps` gives a run, and `checkInclusion_eq_result` takes a given run and states that the check succeeds and returns `run.result`.
  `checkInclusion_validateTransaction` states that the rules that need no state pass with the sender that the check returns, and give its intrinsic gas.
  25 proofs outside `Execution/Proofs/Transactions/Inclusion.lean` took apart by position `checkInclusion_ok`, at 14 call sites, or `checkInclusion_eq_ok_iff`, at 12, in 13 files.
  None built a successful check through `checkInclusion_eq_ok_iff`.
  1 more proof, `checkInclusion_of_sender` (`Execution/Proofs/Blocks/AccessListAgrees.lean`), unfolded the check and read its body.
  The 25 proofs that took those statements apart now cite `checkInclusion_steps` and read the run by name, or cite `checkInclusion_validateTransaction`, and 5 of them cite both.
  `checkInclusion_of_sender` now takes the run from `checkInclusion_steps`, builds the run on the other state and cites `checkInclusion_eq_result`.
  Outside that file, the proofs now cite `checkInclusion_steps` at 24 call sites, `checkInclusion_validateTransaction` at 7 and `checkInclusion_eq_result` at 1.
  `checkInclusion_eq_ok_iff` is now proved from the run, and `checkInclusion_ok`, with no reader left, is removed (see below).
  In an experiment on commit `4aecd70e`, a fork adds a Hegotá check after the fee checks and before the rules on the sender.
  The check is its own function, and writes nothing.
  The run gains the fact of the check.
  The check then breaks 3 proofs outside `Execution/Proofs/Transactions/Inclusion.lean`, against 8 before.
  Those 3 proofs unfold the check with a sender that a simulation gives, which the run does not describe.
  A Hegotá read of a value of the sender, right after the sender, with its check, breaks 5 proofs outside that file, against 16 before.
  Of those 5 proofs, the 2 that the first experiment does not break are `checkInclusion_ne_missingCode`, which states which errors the check can give, and `checkInclusion_of_sender`.
  That second proof must show that the new read gives the same value on another state.
  No existing statement changes.

- In Lean, `weighJustificationAndFinalization_frame` (`Consensus/Proofs/Transition/EpochJustification.lean`) states that weighing the votes changes nothing but the bits of justification and the three checkpoints ([#5869](https://github.com/ethereum/EthLib/issues/5869)).
  It is the last fact of `weighJustificationAndFinalization_checkpoints`, in the same form.
  27 proofs in 22 files outside `Consensus/Proofs/Transition/EpochJustification.lean` took `weighJustificationAndFinalization_checkpoints` apart by position to read that fact.
  1 more proof, `SameSyncCommittees.processJustificationAndFinalization` (`Consensus/Proofs/Transition/SyncCommitteeProvenance.lean`), unfolded the weighing and read its body.
  These 28 proofs now cite `weighJustificationAndFinalization_frame`.
  3 of them, `processJustificationAndFinalization_finalizedSettled`, `processJustificationAndFinalization_slackBits` and `processJustificationAndFinalization_invariant`, read another fact too, and also cite `weighJustificationAndFinalization_checkpoints`.
  13 other proofs read only the first three facts, and are unchanged.
  Outside `Consensus/Proofs/Transition/EpochJustification.lean`, the proofs cited `weighJustificationAndFinalization_checkpoints` at 41 call sites, and now cite `weighJustificationAndFinalization_frame` at 28 and `weighJustificationAndFinalization_checkpoints` at 17.
  In an experiment on commit `c8e3e7c8`, a fork adds a Heze step at the end of the weighing, as its own function that writes the next builder index of the withdrawals.
  `weighJustificationAndFinalization_checkpoints` gains the fact of that field before its last fact, and its last fact and `weighJustificationAndFinalization_frame` name one more field.
  The step then breaks 5 proofs outside `Consensus/Proofs/Transition/EpochJustification.lean`, against 33 before.
  4 of those 5 unfold the weighing, and the fifth reads that index after an epoch transition.
  In another experiment, a Heze check that the new finalized epoch is at most the current epoch, as its own function that writes nothing, gives `weighJustificationAndFinalization_checkpoints` that bound before its last fact.
  It breaks the same 4 proofs outside `Consensus/Proofs/Transition/EpochJustification.lean`, against 32 before.
  No existing statement changes.

- In Lean, `ForkchoiceAnchorRun` (`Consensus/Proofs/ForkChoice/Store.lean`) names what a new store of the fork choice holds at its anchor ([#5869](https://github.com/ethereum/EthLib/issues/5869)).
  It holds the root of the anchor block, `anchorRoot`, with the fact of its hashing, `anchorRootOk`.
  It holds the facts that the store holds the anchor block and the anchor state at that root, `blocksOk` and `blockStatesOk`.
  Each of the four checkpoints of the store has its fact, from `justifiedCheckpointOk` to `unrealizedFinalizedCheckpointOk`.
  `ForkchoiceAnchorRun.anchorRoot_eq` states that a root that the hashing of the anchor block gives is the root of the run.
  `getForkchoiceStore_ok` gives a run for a new store.
  The run states facts of a given store and has no result, so it has no converse.
  33 proofs in 14 files outside `Consensus/Proofs/ForkChoice/Store.lean` took `getForkchoiceStore_anchor` apart by position, at 35 call sites.
  None built a store through it.
  They now cite `getForkchoiceStore_ok` at 35 call sites and `ForkchoiceAnchorRun.anchorRoot_eq` at 13, and read the run by name.
  13 of the 33 proofs cite both.
  `getForkchoiceStore_anchor` then had no reader left, so it is removed (see below).
  In an experiment on commit `c8e3e7c8`, a fork adds a Heze field to the store, set at the anchor.
  `getForkchoiceStore_anchor` and the run gained its fact, between the block states and the checkpoints.
  The field then breaks no proof outside `Consensus/Proofs/ForkChoice/Store.lean`, against 32 before.
  In another experiment, the fork adds a Heze check of the anchor after its root, as its own function that can fail and writes nothing.
  `getForkchoiceStore_anchor` and the run gained the fact of the check after the fact of the root.
  The check then breaks 4 proofs outside `Consensus/Proofs/ForkChoice/Store.lean`, against 36 before.
  3 of those proofs unfold the new store to read its proposer boost root or its equivocating indices, which the run leaves out.
  The fourth builds a store.
  No statement that stays changes.

- In Lean, `ApplyTransactionRun` (`Execution/Proofs/Blocks/Transition.lean`) names the values of a transaction that enters the body of a block, each with the step that gives it ([#5869](https://github.com/ethereum/EthLib/issues/5869)).
  It holds what the inclusion check returns, `included`, what the run of the transaction leaves, `out`, and the body that the run joins, `body`.
  Each comes with the fact of the step that gives it, `includedOk`, `outOk` and `bodyOk`.
  It also holds the outcome of the receipt, `outcome`.
  From Byzantium, `outcomeOk` states that the outcome is the status of the run, and before Byzantium, `outcomeBefore` states that it holds the state root of the body.
  The run takes the overrides of a simulation, which the check and the run of the transaction read.
  `ApplyTransactionRun.result` is the output with the body of the run, the gas counts and the gas used grown by those of the run, and its receipt, logs and result added.
  `applyTransaction_steps` gives a run, and `applyTransaction_eq_result` takes a given run and states that the transaction enters the body and returns `run.result`.
  30 proofs in 15 files outside `Execution/Proofs/Blocks/Transition.lean` took `applyTransaction_eq_ok` apart by position, at 30 call sites.
  5 more unfolded the transaction and read its body: `applyTransaction_simulatedLogs` (`Execution/Proofs/Blocks/SimulatedLogs.lean`), `traceTransaction_receipt` and `traceTransaction_ok` (`Execution/Proofs/Rpc/Trace.lean`), `applyTransaction_logs` (`Execution/Proofs/Rpc/Filter.lean`) and `applyTransaction_simulated_gas` (`Execution/Proofs/Rpc/SimulateBlocks.lean`).
  These 35 proofs now cite `applyTransaction_steps`, at 35 call sites in 18 files, and read the run by name.
  `applyTransaction_receipts`, `applyTransaction_results` and `applyTransaction_status`, which unfolded the transaction, keep their statements and are now proved from the run.
  `applyTransaction_eq_ok` then has no reader left, so it is removed (see below).
  In an experiment on commit `c30c67f8`, a fork adds a Hegotá check between the inclusion check and the run of the transaction, as its own function that can fail and writes nothing.
  The run gains the fact of the check.
  The check then breaks 2 proofs outside `Execution/Proofs/Blocks/Transition.lean`, against 30 before.
  Those 2 proofs, `errorsMeet_applyTransaction` (`Execution/Proofs/Blocks/Failures.lean`) and `applyTransaction_ne_senderNotEoa` (`Execution/Proofs/Rpc/SimulateBlocks.lean`), state which errors the transaction can give, so they unfold it.
  In another experiment on that commit, the body output gains a Hegotá counter, which the step sets after the gas used of the receipts, through its own function.
  `ApplyTransactionRun.result` gains the counter, and the run gains no field.
  The counter then breaks no proof outside `Execution/Proofs/Blocks/Transition.lean`, against 11 before.
  No statement that stays changes.

### Changes that break callers

- In Lean, the chain configuration moves to a folder, one module per part, and `Base/ExecutionConfig.lean` becomes `Base/ChainConfig/File.lean`.
  `Base/ChainConfig.lean` imports `ChainConfig/BlobSchedule`, `ChainConfig/Activation`, `ChainConfig/Basic`, `ChainConfig/Networks` and `ChainConfig/File`, so its importers see every declaration they saw before.
  The proofs follow under `Base/Proofs/ChainConfig/`, and `Base/Proofs/ChainConfig.lean` imports them all.
  The namespace `EthLib.Base.ExecutionConfig` becomes `EthLib.Base.ChainConfig.File`: `readExecutionConfig` becomes `File.read`, `writeExecutionConfig` becomes `File.write`, and `ConfigError` becomes `File.Error`.
  The theorems `readExecutionConfig_write`, `readExecutionConfig_ordered` and `ConfigError.code_injective` become `File.read_write`, `File.read_ordered` and `File.Error.code_injective`.
  The Python messages of the file reader and `bindings/contract/contract.json` name the error `EthLib.Base.ChainConfig.File.Error`; its codes stay 1 to 7.
  No other declaration changes its name or statement; in the reader, a local variable is renamed.
  Seven importers now import only the module they need, such as `ChainConfig/Basic` or `ChainConfig/Networks`.

- In Lean, declarations of the execution layer whose names did not say what they hold are renamed.
  No definition body and no theorem statement changes, other than the names.
  The lemmas whose names hold an old name are renamed the same way.
  - `BlockRecord.nextFork` (`Execution/Rpc/Fees.lean`) becomes `BlockRecord.submissionFork`, the fork at which the node checks a submitted transaction.
  - `BlockRecord.historyFork` (same file) becomes `BlockRecord.feeHistoryFork`, the fork that the fee history gives the next block.
  - `Blocks.onBlock` (`Execution/Blocks/Transition.lean`) becomes `Blocks.runAsTransaction`.
  - `Blocks.checkHeader` (`Execution/Blocks/Validate.lean`) becomes `Blocks.checkHeaderWithoutSeal`, every header check but the proof of work.
  - `Transaction.fork` (`Execution/Transactions/Types.lean`) becomes `Transaction.typeAddedAt`, the fork that adds the type of the transaction.
  - `ChainView.schedule?` (`Execution/Rpc/Config.lean`) becomes `ChainView.forkIdSchedule?`.
  - `Fees.Exports.scheduleOfName` (`Execution/Exports/Fees.lean`) becomes `Fees.Exports.blobScheduleOfName`.
  - The field `Tracer.authorized` (`Execution/Rpc/Trace.lean`) becomes `Tracer.authorizationRefund`.
    The callback parameter `authorized` of `processMessageCallWith`, `runTransactionWith`, `processTransactionWith` and `CallSetup.runWith` becomes `onAuthorizationRefund`.
  - `Message.kept` and `SnapMessage.kept` (`Execution/Network/Message.lean`, `Execution/Network/Snap.lean`) become `encodedItems`.
    Their predicates `Message.Kept` and `SnapMessage.Kept` (`Execution/Proofs/Network/`) become `EncodedItemsAgree`.
  - The field `BodyOverrides.itemCap` (`Execution/Blocks/Transition.lean`) and the parameter `itemCap` of `accessListHashOf` become `enforceItemCap`.
  - The field `ChainView.setup` (`Execution/Rpc/View.lean`) becomes `ChainView.kzgSetup`.
  - `SimulateCode.intrinsicGas` and `SimulateCode.blockGasLimit` (`Execution/Rpc/Simulate/Blocks.lean`) become `SimulateCode.intrinsicGasTooLow` and `SimulateCode.blockGasLimitExceeded`.
  - The field `OpenFrame.base` (`Execution/Rpc/CallTracer.lean`) and the parameters that carry it become `firstLogIndex`.
  - `Transactions.tokens` (`Execution/Transactions/Validity.lean`) becomes `Transactions.calldataTokens`.
  - `ChainView.unknown` (`Execution/Rpc/Raw.lean`) becomes `ChainView.unknownResourceError`.
  - `HeaderRequest.next` (`Execution/Network/Blocks.lean`) becomes `HeaderRequest.nextNumber`.
  - `PointEvaluation.output` (`Execution/Evm/Precompiles/PointEvaluation.lean`) becomes `PointEvaluation.successOutput`.
  - `ChainView.call` (`Execution/Rpc/Methods.lean`) becomes `ChainView.dispatchMethod`.

- In Lean, `ExecutionConfig.readSchedule` and `ExecutionConfig.scheduleJson` (`Base/ExecutionConfig.lean`) are renamed `readBlobSchedule` and `blobScheduleJson`, since each reads or writes one blob schedule.
  No body and no statement changes.

- In Lean, consensus definitions whose names did not say what they compute are renamed, with the lemmas whose names contain them.
  No body and no statement changes.
  - `forkOfDigest` (`Consensus/ForkDigest.lean`) becomes `firstEpochOfDigest`, since it returns an epoch, not a fork.
    The Python function `fork_of_digest` keeps its name, since it returns the fork with the epoch.
  - `Config.forkAtEpoch` and `Config.nextFork` (`Consensus/ForkSchedule.lean`) become `Config.consensusForkAtEpoch` and `Config.nextConsensusFork`, since they skip the forks of only the execution layer or the blob schedule.
  - `exitChurnLimit` and `depositChurnLimit` (`Consensus/Churn.lean`) become `exitChurnLimitAtFork` and `depositChurnLimitAtFork`, since they choose the churn by fork, while `getExitChurnLimit` holds only from Gloas.
  - `churnQueue` (`Consensus/Churn.lean`) becomes `placeInChurnQueue`, and `exitQueue` (`Consensus/Mutators.lean`) becomes `exitEpochAndUpdateChurnAtFork`.
  - `Store.recordEnvelope`, `Store.catchUp` and `Store.slotsBefore` (`Consensus/ForkChoice/Handlers.lean`) become `Store.recordEnvelopeInclusionListSatisfaction`, `Store.tickToSlot` and `Store.slotsUntil`.
  - `InclusionListStore.process` (`Consensus/InclusionList.lean`) becomes `InclusionListStore.processInclusionList`.
  - `totalEffectiveBalance` (`Consensus/HonestProposer.lean`) becomes `sumEffectiveBalances`: unlike `getTotalBalance`, it counts a repeated index again and has no floor.
  - `proposerDraw` (`Consensus/Accessors.lean`) becomes `proposerDrawAccepts`, and `inclusionListView` (`Consensus/HonestValidator.lean`) becomes `inclusionListKey`.
  - `epochIfLast` (`Consensus/Transition/StateTransition.lean`) becomes `processEpochIfLastSlot`, and `canRequest` (`Consensus/Transition/Requests.lean`) becomes `canRequestWithdrawal`.
  - `executionCredentials` (`Consensus/Transition/Withdrawals.lean`) becomes `eth1WithdrawalCredentials`, since it builds only `0x01` credentials.
  - `upgradeFields` and `upgradeBid` (`Consensus/Transition/Upgrade.lean`) become `upgradeGloasFields` and `upgradeBidToGloas`, like their Heze siblings.

  Migration: use the new names, and rename the lemmas the same way, such as `exitQueue_eq` to `exitEpochAndUpdateChurnAtFork_eq`.

- In Lean, seventeen names of `EthLib/Cryptography` now say what they compute, with their bodies unchanged.
  The lemmas named after them follow, such as `Merkle.multiproofRoot_binding` and `Keystore.readString_str`.
  - `Merkle.verify` becomes `Merkle.multiproofRoot`: it returns the rebuilt root, and checks nothing.
  - `Montgomery.reduce` becomes `Montgomery.finalSubtract`, the conditional subtraction of `p`, which is not a Montgomery reduction.
  - `Hash.Hmac.hmac32` becomes `Hash.Hmac.hmacSha256`, beside `Hash.Hmac.hmacSha512`, and `Hash.Hmac.hmac` becomes `Hash.Hmac.hmacSha256Bytes`.
  - `Hash.Pbkdf2.pbkdf2` becomes `Hash.Pbkdf2.pbkdf2Sha256`, beside `Hash.Pbkdf2.pbkdf2Sha512`.
  - `Bls.G1.mulModulus` becomes `Bls.G1.mulGroupOrder`: it multiplies by the group order `r`, not by the modulus of the base field.
  - `SafeGcd.check` becomes `SafeGcd.checkedInverse`, `SafeGcd.candidate` becomes `SafeGcd.inverseCandidate`, and `Secp256k1.Inverse.checkMontgomery` becomes `Secp256k1.Inverse.checkedInverse`.
  - `Secp256k1.MulAdd.zeroElement` becomes `Secp256k1.MulAdd.isZeroElement`, a test.
  - The JSON readers of `Keystore` take the prefix of their siblings `readPath` and `readUuid`: `field`, `string`, `number`, `bytes`, `fixed` and `optionalField` become `readField`, `readString`, `readNat`, `readHexBytes`, `readFixedBytes` and `readOptionalField`, and `object` becomes `requireObject`.

  The Python functions `hmac_sha256` and `pbkdf2_sha256` keep their names.

- In Lean, three definitions of `Cryptography/Word64.lean` and their two lemmas now say what they hold or compute, with their bodies unchanged.
  - `Word64.Words64` becomes `Word64.Acc4`, four words and the carry or borrow word above them, beside `Word64.Acc6` and its six words.
  - `Word64.plus` becomes `Word64.addWithCarry`, and `Word64.minus` becomes `Word64.subWithBorrow`; their lemmas `plus_spec` and `minus_spec` become `addWithCarry_spec` and `subWithBorrow_spec`.

  The `export` in `Secp256k1.Montgomery` carries the new short names.

- In Lean, `ConsolidationQueueRise.Appends` (`Consensus/Proofs/Transition/PendingConsolidations.lean`) states more: each new source was active at the current epoch, had no exit at the start of the block if it was in the registry there, and the new sources are distinct (part of [#3636](https://github.com/ethereum/EthLib/issues/3636)).
  A caller that builds an `Appends` must prove these facts, and a caller that destructures it gets two more components and a fourth fact for each new entry.
  `Run.consolidationCredits_le_charges` reads them.

- In Lean, `DirectSafety.Apriori.Internal.pendingQueue` becomes `DirectSafety.pendingQueue`, in `Consensus/Proofs/DirectSafety/ConsolidationPool.lean`, an abbreviation for `DirectSafety.fundingSources` of the state, with the same value.
  A caller outside the `DirectSafety` namespace must use the new name, and a proof that unfolds it must also unfold `DirectSafety.fundingSources`.
  `DirectSafety.fundingSources` moves from `Consensus/Proofs/DirectSafety/IntervalFunding.lean` to `Consensus/Proofs/Transition/PendingConsolidations.lean`, with the same name and definition.

- In Lean, `ExecutionConfig.scheduleOf` (`Base/ExecutionConfig.lean`) is renamed `ExecutionConfig.blobScheduleOf`, the blob schedule that a configuration keeps for a fork.

- In Lean, `Base/Proofs/Bytes.lean` drops the lemmas about byte arrays that repeat Lean core or that no proof uses.
  It keeps the facts that core lacks in one section.
  - `byteArray_getElem_eq_get!` is removed.
    The RLP proofs read one byte as `input[pos]!`, the read that Lean core states its lemmas for, and rewrite with `getElem!_pos` from right to left.
    So `extract_toList_cons` and `extract_toList_eq_cons` (`Serialization/Proofs/Rlp/Bytes.lean`) and `readItem_prefix` (`Serialization/Proofs/Rlp/RoundTrip.lean`) state `input[pos]!` in place of `input.get! pos`.
  - `byteArray_extract_eq_self_of_le` is removed; `ByteArray.extract_zero_max_size` of Lean core gives the same slice once `stop` is written `max stop b.size` with `Nat.max_eq_left`.
  - `byteArray_getElem?_extract` is removed, since no proof uses it.
  - `forIn_loop_eq_forIn_drop` is now private, and `vector_four` is removed: its two users prove the fact in place.
  - The lemmas about `get!` stay, since the BLS compression proofs read bytes with it.
    They now derive from the lemmas of Lean core about `[i]!`.

  Migration: write `b[i]!` for `b.get! i` in the RLP statements above, and use `ByteArray.extract_zero_max_size` as above.

- `BlobSchedule.ofNat?` (`Base/ChainConfig.lean`) becomes `BlobSchedule.ofNat`, which returns `Except BlobScheduleError BlobSchedule`.
  The new `BlobScheduleError` names the first bound that the numbers break: `targetAboveMax`, `maxZero`, `maxBlobGasOverflow` or `fractionZero`, checked in that order.
  `ConfigError.blobEntryOutOfBounds` takes that error as a second argument; its code stays 5.
  The lemmas `ofNat?_isSome_iff`, `target_toNat_of_ofNat?`, `max_toNat_of_ofNat?`, `baseFeeUpdateFraction_of_ofNat?` and `ofNat?_toNat` (`Base/Proofs/ChainConfig.lean`) become `ofNat_isOk_iff`, `target_toNat_of_ofNat`, `max_toNat_of_ofNat`, `baseFeeUpdateFraction_of_ofNat` and `ofNat_toNat`, with `.ok s` in place of `some s`.
  New lemmas state when each error is returned: `ofNat_eq_targetAboveMax_iff`, `ofNat_eq_maxZero_iff`, `ofNat_eq_maxBlobGasOverflow_iff` and `ofNat_eq_fractionZero_iff`.
  In Python, the messages name the bound: `a blob schedule breaks a bound: EthLib.Base.BlobScheduleError.<name>` for the chain and block readers, and the second argument of `blobEntryOutOfBounds` for the file reader.
  The error of the file reader is printed on one line.

- The errors of the execution configuration reader (`ConfigError`, `Base/ExecutionConfig.lean`) name what they reject.
  `notObject` becomes `configNotObject`, `schedulesNotObject` becomes `blobScheduleNotObject` and `timeNotNumber` becomes `forkTimeInvalid`.
  `scheduleMalformed`, `scheduleOutOfBounds` and `scheduleWithoutTime` become `blobEntryMalformed`, `blobEntryOutOfBounds` and `blobEntryWithoutTime`.
  `notOrdered` becomes `forksNotOrdered`.
  The Python messages and `bindings/contract/contract.json` carry the new names; the codes 1 to 7 stay the same.

- In Lean, `getForkchoiceStore_anchor` (`Consensus/Proofs/ForkChoice/Store.lean`) is removed ([#5869](https://github.com/ethereum/EthLib/issues/5869)).
  It restated the facts of `ForkchoiceAnchorRun` by position, and no proof read it.
  Migration: take the run with `obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made`, then read `anchorRun.anchorRoot`, `anchorRun.anchorRootOk`, `anchorRun.blocksOk`, `anchorRun.blockStatesOk` and the four checkpoint facts by name.
  A proof that compares the root with another hashing of the anchor block cites `anchorRun.anchorRoot_eq` with that hashing.

- In Lean, `applyTransaction_eq_ok` (`Execution/Proofs/Blocks/Transition.lean`) is removed ([#5869](https://github.com/ethereum/EthLib/issues/5869)).
  It restated by position the facts of the inclusion check, the run and the join, and the gas counts and the gas used of the result, and no proof read it.
  Migration: take the run with `obtain ⟨run, rfl⟩ := applyTransaction_steps h`, then read `run.includedOk`, `run.outOk` and `run.bodyOk` by name.
  The gas counts and the gas used are then `run.result.gas` and `run.result.cumulativeGasUsed`, which `dsimp only [ApplyTransactionRun.result]` unfolds.

- In Lean, the lawful map interface `DMap` (`Base/DMap.lean`) is removed, with its lemmas (`Base/Proofs/DMap.lean`).
  Only the Keccak and sponge proofs that #5469 removed used it.
  `Std.DHashMap`, `Std.DTreeMap` and `Std.ExtDHashMap` give maps with dependent values and the same laws, for a lawful equality on keys.
  `Function.update` of Mathlib is its function model.

- In Lean, the run of an inactivity leak no longer assumes that the largest effective balance of an absent validator stays fixed (#5897).
  `effectiveBalance_le_of_leakRun` and `twoThirds_of_leakRun` (`Consensus/Proofs/Transition/InactivityLeakRun.lean`) and `twoThirds_of_leakRun_start` (`InactivityLeakVoterRun.lean`) drop `largest`, `capped` and `largestAligned`.
  They take `compounding : MIN_ACTIVATION_BALANCE ≤ MAX_EFFECTIVE_BALANCE_ELECTRA` and `aligned : MaxEffectiveBalancesAligned preset`.
  `CapOrder.mainnet.compounding`, `CapOrder.minimal.compounding`, `maxEffectiveBalancesAligned_mainnet` and `maxEffectiveBalancesAligned_minimal` discharge them.
  Their `startAbove` compares the effective balance with the cap of the validator at the start of the run.
  A switch to compounding may raise that cap during the run.
  It also lowers the balance to at most the activation balance, so the update of the effective balance reads the same value.
  `updatedEffectiveBalance_of_le` (new, `Consensus/Proofs/Transition/EpochUpdates.lean`) gives the same update for two caps at least the balance.
  `withdrawalMaxEffectiveBalance_of_compounding` (new) reads the cap from whether the credentials compound.
  `withdrawalMaxEffectiveBalance_of_credentials` moves to `Consensus/Proofs/Accessors.lean`, next to it.
  `down_processBlock_parts` (new, `Consensus/Proofs/Transition/BalanceNotRaisedBlock.lean`) also bounds the balance after the payload of the parent and after the operations.
  `BlockLedger.CompoundingKept` (new, `Consensus/Proofs/Transition/BlockLedger.lean`) states that each validator keeps whether it compounds.
  `BlockLedger.ledger_processBlsToExecutionChange` (new) gives the ledger of one change of BLS credentials.
  `CompoundingSwitch`, `switch_processBlock` and `quietSteps_switch` (new, `Consensus/Proofs/Transition/InactivityLeakBetween.lean`) follow a validator from Electra.
  A block or a series of quiet steps does not raise its balance.
  The validator keeps whether it compounds, or its balance ends at most the activation balance.
  `CompoundingKept` and `CompoundingSwitch` come with `refl`, `trans`, `of_validators` and `of_ledger`.
  `CompoundingKept` also has `position`, and `CompoundingSwitch` has `of_kept`.
  The new premises cover all three caps of the preset, so a preset whose caps are out of order or not whole increments loses the theorems.

- In Lean, `processAttesterSlashing_single_slashed_or_accepted_at` (`Consensus/Proofs/DirectSafety/Includable.lean`) states, when the validator is already slashed at the turn, that the slashing fails there and the block fails.
  Its first disjunct changes from `later.slashed = true` to a conjunction whose first part is the old fact, so `Or.imp_left And.left` recovers the old disjunction.
  `processAttesterSlashing_slashable_of_ok` and `processAttesterSlashing_eq_noneSlashed_iff` (new, `Consensus/Proofs/Transition/AttesterSlashingAccepted.lean`) state when any attester slashing is accepted, and `processBlock_ne_ok_of_processAttesterSlashing` (new, `Consensus/Proofs/Transition/Invariants.lean`) that a block fails with a failing one.

- In Lean and Python, from Gloas a progressive list of a block, a payload, an attestation, a column or an inclusion list keeps a limit, and decoding refuses a list past it (#5829).
  `ForkList`, `ForkBitlist` and `RootedForkList` (`Serialization/Ssz/Typed/`) take the limit of the progressive side as a new parameter `progressive : Option Nat`, and their `bound` reads `forkLimit`.
  `ForkList.size_le`, `ForkList.size_le_limit` and `withinBound_forkLimit_none` (new) give and build the bounds; a list of the state takes `none`.
  The deposits of a Gloas block have the limit 0, a transaction and the deposit requests have none, and every other list keeps its limit from before Gloas.
  `BuilderDepositRequests`, `BuilderExitRequests` and `PayloadAttestations` become `LimitedProgressiveList`s, so the first two take the preset.
  The operations, the parent payload and gossip no longer check these counts: `checkCount`, `TransitionError.tooManyOperations` (code 80), `checkBlockBodyLimits` and `checkExecutionRequestsLimits` are removed, and so is the Gloas length clause of `isValidIndexedAttestation`.
  `MAX_SIGNED_AGGREGATE_AND_PROOF_SIZE`, `MAX_ATTESTER_SLASHING_SIZE`, `MAX_SIGNED_EXECUTION_PAYLOAD_BID_SIZE` and `MAX_SIGNED_EXECUTION_PAYLOAD_BID_SIZE_HEZE` leave the preset and the beacon API configuration; the gossip bound of those topics now comes from their types.
  `updatePayloadExpectedWithdrawals` fails on more than `MAX_WITHDRAWALS_PER_PAYLOAD` withdrawals, and the column builder on more cells than the limit.
  `Deposits.size_of_gloas`, `AttesterSlashings.size_le` and `Attestations.size_le` (new, `Consensus/Proofs/Transition/Block.lean`) read the counts from the types.
  `InclusionList`, `SignedInclusionList`, `InclusionListEntry`, `InclusionListStore` and `SignedInclusionLists` take the preset, since the transactions of an inclusion list keep the limit of those of a payload; `getSignedInclusionList` fails past it with `ValidatorDutyError.tooManyTransactions` (new, code 15).
  The theorems that took a Gloas bound on the attesters or the attestations drop that premise, and the honest aggregate theorems take the bound at every fork.

- In Lean, `ProofTrie.obj` (`Execution/Trie/Proof.lean`) is removed.
  `ProofTrie.tree : ProofNode` (new, same file) holds the root node as its proofs see it: along each path, the encodings that a proof lists.
  `prepareProof` builds it in the same pass as the root node, and `ProofTrie.proof` walks it.
  A proof then makes no hash call when the trie keeps its keys, and one call, on the key, in a secured trie.
  `getProof` is still `prepareProof` followed by `ProofTrie.proof`.
  `getProof` then costs about one node composition, not one per node on its path, and `ProofTrie.proof` on a prepared trie only walks the path.
  `ProofTrie.proof` no longer fails: `prepareProof` finds every encoding error.
  Proofs that unfold `prepareProofM` see `proofTreeAuxM` in place of `patricializeM`, and proofs that unfold `ProofTrie.proofM` see `ProofNode.proofBelow` in place of `proofBelowM`.
  `proofBelowM` is removed, and `proofBelow` moves to `Execution/Proofs/Trie/Proof.lean`.
  It recomposes each node from the keys, and only `getProof_eq` and the range proofs state it.
  `evalWithAnswerFn_proofBelowM` (`Execution/Proofs/Trie/RandomOracle.lean`) is removed with it.
  No other theorem statement changes.

- In Lean, the node composition step is one definition, `composeStepM` (`Execution/Trie/Root.lean`), that builds a value beside each node.
  `patricializeStepM` is that step with nothing beside each node, and `proofTreeAuxM` is the step with the proof node beside each node.
  How a parent holds a child is `encodeChildM` (same file).
  It also returns the encoding of a child held by hash, and `encodeInternalNodeM` is its first component.
  Proofs that unfold `patricializeStepM` or `encodeInternalNodeM` see these definitions.
  `encodeInternalNode_eq`, `patricializeStep_cons_cons` and the random-oracle lemmas keep their statements.

- In Lean, `toU256_SYSTEM_ADDRESS` (`Execution/Proofs/Blocks/SystemCall/Contract.lean`) is now private, and `toU256_ne_of_ne_SYSTEM_ADDRESS` is removed.
  A system contract checks its caller with the EQ of the word `0xff…fe` and the word of the caller.
  Two new lemmas give the result of that check.
  `equal_SYSTEM_ADDRESS_self` gives 1 for the system address, and `equal_SYSTEM_ADDRESS_of_ne` gives 0 for any other address.
  Migration: read the result of EQ with one of them, such as `rw [hcaller, equal_SYSTEM_ADDRESS_self]` after the EQ step.

- In Lean, a rooted vector and a rooted list have an SSZ type only when their element type bounds its counts ([#5559](https://github.com/ethereum/EthLib/issues/5559)).
  Each count that the element type mixes in must have a declared limit below 2^256.
  Without that bound, an element whose root is refused became a zero leaf, so the rooted sequence gave a root where the SSZ root is refused.
  The zero leaf remains only for an element type that is not lawful.
  - `SszType.CountsBounded α` (`Serialization/Ssz/Typed/Class.lean`) is new: `(desc α).countsBounded = true`.
    The `SszType` instances of `RootedVector` and `RootedForkList` require it.
  - The basic types, `Vector UInt8 n`, `Vector α n` of such an `α`, `Validator` and `BuilderPendingPayment` have instances.
    A caller with another element type adds one, usually `⟨by decide⟩`.
  - `Desc.countsBounded` and `Desc.allCountsBounded` move from `Serialization/Proofs/Ssz/Codec/RootDomain.lean` to `Serialization/Ssz/Type/Desc.lean`, with the same names and bodies.
  - `RootedVector.root_eq`, `RootedForkList.root_eq` and the lawful instances of both types take `[CountsBounded α]` instead of `[AlwaysSized α]`.
    A new instance in `Proofs/Ssz/Typed/Root.lean` derives `AlwaysSized α` from `CountsBounded α`.
  - The explicit `AlwaysSized` instances of `Validator` and `BuilderPendingPayment` are removed, since that instance derives them.

- In Lean, `checkInclusion_ok` (`Execution/Proofs/Transactions/Inclusion.lean`) is removed ([#5830](https://github.com/ethereum/EthLib/issues/5830)).
  It restated 11 facts of the run and its result by position, and no proof read it.
  Migration: take the run with `obtain ⟨run, rfl⟩ := checkInclusion_steps h`, then read its fields by name, such as `run.senderOk`, `run.gasOk` and `run.balanceOk`.

- In Lean, `processBlock_operationsInput` (`Consensus/Proofs/Transition/Invariants.lean`) is removed ([#5830](https://github.com/ethereum/EthLib/issues/5830)).
  It restated part of `BlockRun` by position, and no proof read it.
  Migration: take the run with `obtain ⟨run, rfl⟩ := processBlock_ok computed`, then read `.of_run run.input`, `run.operatedOk`, `run.frame_syncAggregate` and `run.syncAggregate_ok`.

- In Lean, `Node.executeOn_forkchoice`, `Node.executeOn_transition`, `Node.executeOn_builds`, `Node.executeOn_config`, `Node.validateChain_transition`, `Node.validateChain_forkchoice` and `Node.validateChain_builds` (`Engine/Proofs/Node.lean`) are removed (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  Use `Node.executeOn_with_blocks` for a run and `Node.validateChain_with_blocks` for a validation, with `congrArg` on the field.
  Each states that the step changes only the known blocks, so it gives every removed equation.
  `Node.validateChain_config` keeps its statement.

- In Lean and Python, the custody requirement of a node skips a validator index outside the registry, as consensus-specs#5918 asks, in place of failing (part of [#3633](https://github.com/ethereum/EthLib/issues/3633)).
  `EthLib.Consensus.totalEffectiveBalance` and `EthLib.Consensus.getValidatorsCustodyRequirement` (`Consensus/HonestProposer.lean`) add no balance for such an index, where they failed with `ProposerError.accessor`; a repeated index is still counted again.
  `EthLib.Consensus.totalEffectiveBalance_eq_ok_iff` (`Consensus/Proofs/HonestProposer.lean`) loses its first conjunct, that every index is in the registry; its sum, unchanged, already counts such an index as zero.
  The C export `eth_consensus_get_validators_custody_requirement` no longer returns the error result with code 2 for the missing index.
  `consensus.get_validators_custody_requirement` no longer raises `ProposerError` for that lookup.
  An index of exactly `2^64` is still rejected with code 0 by the conversion to `UInt64` in Lean, before the requirement is computed.
  An index of `-1` still raises `ValueError` in C, before Lean.
  Migration: drop the in-registry conjunct where `EthLib.Consensus.totalEffectiveBalance_eq_ok_iff` is used with `.mp` or `.mpr`, and expect no error for an index outside the registry.

- In Lean, the a priori evidence of the fast confirmation rule's start theorems reads the drift of the anchor at the horizon, with no existential epoch (part of [#2059](https://github.com/ethereum/EthLib/issues/2059)).
  `AnchorAprioriEvidence` (`Consensus/Proofs/ForkChoice/FastConfirmation/AnchorApriori.lean`) now states `AnchorAprioriBound` at the horizon: `U ≤ 3 * A + 2 * drift anchor (max horizon (anchorEpoch - 1))`, or hash evidence on the runs.
  It no longer states the bound at some honest justified epoch at most the horizon, and `HonestJustifiedEpoch` is removed.
  `AnchorAprioriBound.mono` (new) states that the bound at an epoch gives the bound at every later epoch: under the guard of the later epoch the drift grows (`driftWith_mono`), and otherwise the drift is the unslashed stake, so the bound holds outright.
  The four `.apriori` conversions and the two start theorems keep their hypotheses; their alternative is informative only when the guard of the drift holds at the later of the horizon and `anchorEpoch - 1`, and twice the drift there is below `U`.
  The old evidence implies the new one by `AnchorAprioriBound.mono`, not conversely: the alternative no longer holds where the guard holds at the honest justified epochs but fails at the horizon.
  Migration: a caller that destructured the epoch, its `HonestJustifiedEpoch` and its bound by the horizon now reads the bound at the horizon directly.

- In Lean, the fast confirmation proofs take the anchor facts and the network timing facts as two contexts (part of [#3602](https://github.com/ethereum/EthLib/issues/3602)).
  `AnchorCtx` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/Contexts.lean`) bundles that the anchor state and block initialize the anchor store, the anchor block's slot is the anchor state's and starts an epoch, and every honest store starts at the anchor store.
  `DutyCtx` (new) bundles synchrony with delay `Δ`, a positive slot duration and `DelayFits`, with `BlocksAdmitted` and `Prompt` up to a time.
  The theorems of `DutySupport.lean`, `SourceWindowMargin.lean`, `RootViability.lean` and `HistoricalCoverage.lean` (`Consensus/Proofs/ForkChoice/FastConfirmation/`) take `AnchorCtx` where they took all four anchor facts and `DutyCtx` where they took all five timing facts; no theorem gains or loses a hypothesis.
  `CallsCtx` now extends `AnchorCtx`, and `StepCtx` also extends `DutyCtx`, with unchanged field names.
  The intermediate theorems of `HonestHeads.lean` and `HistoricalAnchor.lean` and `sourceOnParentChain_of_walk` (`ConfirmedCalls.lean`) take the contexts by the same rule, whatever the name of their time bound; the end theorems of `ConfirmedCallStep.lean` and `FastConfirmationSafety.lean` keep their separate premises.
  Migration: pass `⟨sync, slots, admitted, fits, prompt⟩` where `prompt` was and `⟨anchored, anchorSlot, anchorBoundary, start⟩` where the start premise was, drop the other seven arguments, and pass `sound`, when the theorem takes it, right after the anchor context.
  Build `CallsCtx` as `⟨⟨anchored, anchorSlot, anchorBoundary, start⟩, sound, …⟩`; `StepCtx` takes `sync`, `admitted`, `fits` and `prompt` through its `DutyCtx` parent.

- In Lean, the fast confirmation rule's quorum drift bound holds before Altair too, so its endpoints no longer assume it (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `effectiveRise_le` (`Consensus/Proofs/Transition/EffectiveRise.lean`), `quorumDrift_le_quorumReserve` and `Execution.quorumDriftWithin` (`Consensus/Proofs/ForkChoice/FastConfirmation/`) drop `.altair ≤ fork` and take a positive least inclusion delay; `Execution.quorumDriftWithin` takes it as `InclusionDelayPositive`.
  Before Altair, `quorumReserve` (`QuorumReserve.lean`) counts `3 * SLOTS_PER_EPOCH` proposers in place of `2 * SLOTS_PER_EPOCH`, and its transfers add `includerCredit`: the proposer share of the base rewards of the validators active in the previous epoch, which the end of a Phase 0 epoch pays to includers; from Altair it is unchanged.
  `Execution.callInvariant_of_run`, `Execution.segmentMembers_cover_of_run`, `Execution.confirmedRoot_covers` (`ConfirmedCallStep.lean`) and `Execution.confirmedWalk_end_on_honest_heads` (`Consensus/Proofs/ForkChoice/FastConfirmationSafety.lean`) drop their premise `fork < .altair → QuorumDriftWithin`.
  `Genesis.hysteresis` and `processRewardsAndPenalties_credit_le_of_lt_altair` (new, `Consensus/Proofs/Transition/RiseBeforeAltair.lean`) state that a genesis state built from deposits is within the bands of hysteresis, and bound the gain of one balance at the end of a Phase 0 epoch with the includer shares that the reserve counts.
  They read `getTotalBalance_increments_le` (`Consensus/Proofs/Transition/EpochReads.lean`), `mem_of_getMatchingTargetAttestations` and `mem_of_getMatchingHeadAttestations` (`Consensus/Proofs/Transition/Totality/SupplyBeforeAltair.lean`), which are now public with unchanged statements.
  Migration: in place of the Altair argument, pass a positive least inclusion delay to `effectiveRise_le` and `quorumDrift_le_quorumReserve` (`delay.delay` from `InclusionDelayPositive`) and `delay` to `Execution.quorumDriftWithin`; drop the drift premise of the four endpoints.

- In Lean, the a priori evidence of the fast confirmation rule's start theorems holds at every fork, Gloas included (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `AnchorAprioriBound` (`Consensus/Proofs/ForkChoice/FastConfirmation/AnchorApriori.lean`) reads the drift with the churns of Gloas exactly when the anchor's fork is Gloas or later; before Gloas it is unchanged.
  `CrossStoreDirectSafetyEvidence.apriori`, `CrossStoreJustifiedEvidence.apriori`, `HistoricalDirectSafetyEvidence.apriori`, `HeldStateFinalityEvidence.apriori`, `Execution.finalized_ancestor_of_heads_or_apriori` and `Execution.observedRestart_covers_or_apriori` drop `fork < .glamsterdam` and take, from Gloas, `AnchorRegistryRoom` at the horizon and `VALIDATOR_REGISTRY_LIMIT ≤ 2^40`.
  `Execution.heldState_epoch_le_horizon` and `Execution.heldState_registry_small` (new) bound a held state's epoch by the horizon and, from Gloas, its registry by `2^40` keys; `AccountableOrHashEvidence.aprioriWith_of_any` (new, `Consensus/Proofs/DirectSafety/Apriori.lean`) is the any-epoch form of `AccountableOrHashEvidence.aprioriWith`, and `AccountableOrHashEvidence.apriori_of_any` is now its instance with the flag off.

- In Lean, the confirming walk of the fast confirmation rule holds at every fork, Gloas included (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `Execution.confirmedWalk_end_on_honest_heads` (`Consensus/Proofs/ForkChoice/FastConfirmationSafety.lean`) drops `fork < .glamsterdam` and takes, from Gloas, the three premises of `Execution.callInvariant_of_run`: the anchor's registry room through the epoch after the horizon, `Config.HeadWeightsFit` and `CheckpointHeadWeightCeiling`.

- In Lean, the fast confirmation rule's pin of the justified checkpoints holds from Altair at every fork, Gloas included (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `justifiedPinned_of_setting`, its `.mainnet` and `.minimal` instances and `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinJustified.lean`) drop `fork < .glamsterdam` and take, from Gloas, that the anchor's registry plus `MAX_PENDING_DEPOSITS_PER_EPOCH` validators for each epoch through the one after the horizon is within `VALIDATOR_REGISTRY_LIMIT`.
  `PinPresetFacts` (`PinDriftBound/Band.lean`) gains `registryLimit : VALIDATOR_REGISTRY_LIMIT ≤ 2^40`, which mainnet and minimal meet; `setting_runs_of_call` (`QuorumDrift.lean`) also gives a run from the anchor state to the finalized state.
  The call-invariant endpoints of `ConfirmedCallStep.lean` split their pin premises at Altair only: `pinned` holds before Altair and `pinOrGuard` from Altair; their `room` premise takes the same registry room through the epoch after the horizon, from which they derive `AnchorRegistryRoom` at the horizon.

- In Lean, the setting of the fast confirmation rule's pin drift bound is stated at every fork from Altair (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Setting` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) drops its field `early : fork < .glamsterdam`, so `PinDrift.le_pinReserve` bounds the drift from Gloas too, under the setting's `room`.

- In Lean, the heads endpoint of the Beacon API lists each leaf node of the shown tree with its payload status, as ethereum/beacon-APIs#673 asks (part of [#3619](https://github.com/ethereum/EthLib/issues/3619)).
  From Gloas a block can be listed twice, as its empty node and as its full node.
  The optimistic flag of each row reads its own node, and a leaf before Gloas is listed as full.
  `BeaconApi.ChainHead` (`Consensus/BeaconApi/Debug.lean`) has the new field `payloadStatus`, so its constructor changes, and `ChainHead.toJson` adds the key `payload_status`.
  `chainHeads` gives one row per leaf node, in place of one row per block root, and `chainHeadsResponse` gives those rows as its JSON list.
  In `Consensus/Proofs/BeaconApi/Debug.lean`, `mem_chainHeads_iff` takes a status after the root and states `(root, status) ∈ heads.map (fun head => (head.root, head.payloadStatus)) ↔ ∃ node ∈ viewNodes store config, node.root = root ∧ viewStatus store config node = status ∧ isViewLeaf store config node = .ok true`.
  `chainHeads_nodup` states `(heads.map fun head => (head.root, head.payloadStatus)).Nodup`, in place of `(heads.map (·.root)).Nodup`.
  `chainHeads_head` also states that the chain head has the status that `viewStatus` names for the head, and `chainHeads_preGloas_parent` keeps its statement.
  In Python, each row of `consensus.api_chain_heads` gains the key `payload_status`, and from Gloas a root can appear in two rows.
  Migration: give `payloadStatus` when building a `ChainHead`, and allow the same root twice when both of its nodes are leaves.
  A caller of `chainHeads_nodup` that needs distinct roots gets them only for blocks before Gloas.

- In Lean, more of the fast confirmation rule's pin reads hold at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.created_start` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/CreditBudgets.lean`) drops the conjunct `z.fork < .glamsterdam` from its conclusion, and `prefix_deposits_clean` (`Whistleblower.lean`) drops its argument `aEarly`, and its proof no longer reads `fork < .glamsterdam`; the setting still takes that premise.
  The deposit events of the window fit the pin's deposit term from Gloas too: from Gloas each epoch's deposit churn is at most `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS`, the cap that the term reads.

- In Lean, the keys that the fast confirmation rule's pin credits fit its proposer, seat and deposit sets at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.credited_piece`, `credited_pieces_seated` and `credited_pieces` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) drop the premise that the run ends before Gloas, and their proposer witnesses drop the conjunct `u.fork < .glamsterdam`.
  `PinDrift.Internal.seat_union_card` takes the proposer exclusion of a key at every state reached from the finalized state, at every fork, not only before Gloas.

- In Lean, the partial payments that the fast confirmation rule's pin reads fit the due entries of the queue at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Run.partialDebit_net` and `Run.partialDebit_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Band.lean`) take that the registry at the end of the run fits 64-bit indices in place of `y.fork < .glamsterdam`; they read `run_partial_queue_net_any_fork` with `partialCostGloas_key`.
  `PinDrift.Setting.indexable_of_fin` (new, `Setting.lean`) gives 64-bit registry positions to every state reached from the finalized state; `PinDrift.Internal.Run.steps_indexable` moves from `Setting.lean` to `Band.lean`, with its statement unchanged.

- In Lean, `PinDrift.Internal.Run.balanceFloor_events_of_route` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Band.lean`) takes that from Gloas the registry at the end of the run has at most `2^40` keys, in place of `y.fork < .glamsterdam`; it reads `FloorTrace.run_of_le_cap_of_route_any_fork` (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The balance floors of the fast confirmation rule's pin read the any-fork floor traces of the a priori bound with the `2^40` bound of `Setting.small`.

- In Lean, more of the fast confirmation rule's pin reads hold at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Run.syncDebits_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/SeatDebits.lean`) drops the premise that the run ends before Gloas, which it never read.
  `PinDrift.Internal.c_ceiling_abstract` (`BalanceBounds.lean`) and `key_credit_ceiling` (`ExitCharges.lean`) take that the registry at the end of the run fits 64-bit indices in place of `y.fork < .glamsterdam`; a caller before Gloas passes `indexable_of_early early`, and a run from genesis gives it through `run_justified_separated`.

- In Lean, the consolidation credits that the fast confirmation rule's pin reads fit the due entries of the finalized state's queue at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Run.consolidation_credits_le_X_targets` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) takes that the run ends before Gloas or stays in the fork of its start, in place of `y.fork < .glamsterdam`.
  `PinDrift.Internal.cons_due_bound` (`CreditBudgets.lean`) drops the premise `fork < .glamsterdam`, since its runs stay in one fork.

- In Lean, the deposit events that the fast confirmation rule's pin reads keep their facts at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Step.deposit_input` and `Run.events_kept` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/EventsKept.lean`) drop the premise that the slot ends before Gloas; from Gloas the builder payments of the epoch keep the validators.
  `Run.exiting_deposit_credit_zero` and `Run.charge_deposit_credit_zero` (`Keys.lean`) drop the premise that the run ends before Gloas, and `short_in_fin` (`Whistleblower.lean`) drops its setting, which it did not read; callers now name `pulled` and `anc`.

- In Lean, more reads of the fast confirmation rule's pin hold at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.creditScan_bounds` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) drops the premises that the run and its quiet steps end before Gloas.
  `PinDrift.Internal.syncCr_gross` and `depPreAt_le_scan` drop the premise that the run ends before Gloas, and `syncCr_gross_shared` drops its setting (`CreditBudgets.lean`, `Setting.lean`).
  `PinDrift.Internal.rate_of_guard` (`ExitCharges.lean`) keeps its statement and reads the previous-epoch stake under the flagged guard from Gloas.

- In Lean, the floor of a key that the fast confirmation rule's pin activates in its window holds from Gloas too, with the flagged floor of the guard (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Run.new_key_effective_floor` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) no longer takes `y.fork < .glamsterdam`: it takes that the tail ends before Gloas when it starts before Gloas, and that from Gloas each state reached from `x` up to the fork of `y` and the epoch after `high` has at most `2^40` keys.
  `PinDrift.Internal.epochFloor` (`SlashFloor.lean`) takes the `2^40` bound at the end of the run from Gloas in place of `n.fork < .glamsterdam`.
  `Run.effective_floor_pair`, `Run.effective_floor_rounded` and `Run.effective_ceiling_of_balance_ceiling` (`Keys.lean`) take that the registry at the end of the run fits 64-bit indices in place of `y.fork < .glamsterdam`; `indexable_of_early` gives it before Gloas.

- In Lean, `PinDrift.Internal.Run.charge_of_exit` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) drops the premise that the run ends before Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).

- In Lean, the pin's guard `pinGuardAt` of the fast confirmation rule reads the a priori guard with the churns of Gloas from Gloas, and its band holds at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `pinGuardAt` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Band.lean`) reads `aprioriGuardAtWith config (decide (.glamsterdam ≤ x.fork))`; before Gloas it is unchanged, and `pinGuardAt.apriori` reads the old guard from it.
  `pinGuardAt_of_electra` takes the flagged guard; `ratio_of_pinGuard` and `PinDrift.Internal.first_floor_of_guard` conclude on the flagged ceiling and floor.
  `PinDrift.Internal.total_within_guard` and `total_band_of_guard` take `pinGuardAt` and, for each bounded state, the premise that it is before Gloas when the guarded state is, and a `2^40` registry bound from Gloas, in place of the premise that it is before Gloas.
  `PinDrift.Setting` (`PinDriftBound/Setting.lean`) gains the field `room`, and `PinDrift.Internal.total_band_of_setting` takes `.glamsterdam ≤ m.fork → m.fork ≤ fork` in place of `m.fork < .glamsterdam`.
  `PinDrift.Internal.ratio_of_guard` is renamed `ratio_of_guardWith` and takes the flag `gloas`.
  New: `stakeCeilingAtWith_mono`, `stakeFloorAtWith_anti`, `pinFlag_eq_false` (`Band.lean`) and `PinDrift.Internal.Setting.small` (`Setting.lean`); `run_validators_size_le_of_gloas` (`Consensus/Proofs/ForkChoice/BlockRuns.lean`) is no longer private.

- In Lean, the pin drift of the fast confirmation rule reads the events of a block step at every fork, through the Gloas block replay from Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `blockStep_unconditional`, `blockStep_noConsolidations` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`), `gloasBlockReplay_sync_split` and `blockStep_sync_split` (new, `PinDriftBound/SeatDebits.lean`) state the block facts it reads on the block step.
  `PinDrift.Internal.step_topUp_of_electra`, `topUpScan_of_electra`, `topUpC_of_electra`, `topUpC_eq_or_pre`, `step_credit_le_sources`, `block_balance_le_gross`, `block_credit_le_gross`, `block_gross_keys`, `block_step_gross_keys`, `credits_le_sources`, `flip_credits_le_sources` (`PinDriftBound/Setting.lean`), `run_located`, `Run.exiting_deposit_credit_zero_of_exited` (`PinDriftBound/Keys.lean`), `block_deposit_zero`, `slot_noSync`, `slot_syncDebit_zero` (`PinDriftBound/SeatDebits.lean`) and `Run.flip_split` (`PinDriftBound/ExitCharges.lean`) drop the premise that the run or step ends before Gloas.
  `epochRewards_le` (`PinDriftBound/Keys.lean`) and `step_flip_min` (`PinDriftBound/ExitCharges.lean`) take `RegistryIndexable` of the step's first state in its place.

- In Lean, `Evm.callInstruction_decreases` (`Execution/Evm/Call/Instructions.lean`) and `Evm.createInstruction_decreases` (`Execution/Evm/Call/Create.lean`) are removed (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  Use `callStep_decreases` and `createStep_decreases`, or `messageInstruction_decreases`, which keeps its statement.

- In Lean, `Evm.memoryAligned_callInstruction` (`Execution/Proofs/Evm/Call/Instructions.lean`) and `Evm.memoryAligned_createInstruction` (`Execution/Proofs/Evm/Call/Create.lean`) are removed (part of [#3635](https://github.com/ethereum/EthLib/issues/3635)).
  Use `memoryAligned_callStep` and `memoryAligned_createStep`, or `memoryAligned_messageInstruction`, which keeps its statement.

- In Lean, `PinDrift.Internal.segment_passDebit_le_guarded` and `PinDrift.Internal.Run.passDebit_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Band.lean`) take the end state's `RegistryIndexable` in place of the premise that the run ends before Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The pin drift reads the registry bound of its states from runs from genesis instead of from the fork, and adds `Setting.splitIndexable`; the drift bound itself still holds only before Gloas.

- In Lean, `PinDrift.Internal.step_balance_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) and `PinDrift.Internal.step_flip_epoch` (`PinDriftBound/ExitCharges.lean`) drop the premise that the step ends before Gloas, which they did not read (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The pin drift reads its replays through the any-fork forms.

- In Lean, from Gloas, the fast confirmation rule's pin reserve reads the deposit churn at `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS` and the exit carry at the larger of the finalized state's carry and the window's exit churn (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `pinTerms` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) changes only from Gloas, so `pinReserve` is unchanged before it.

- In Lean, the voters of a call pin the justified checkpoints of its epoch from Altair, not only from Electra, which completes the pin drift's step from Electra to Altair (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinGuarded` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinJustified.lean`) now asks the pin's guard `pinGuardAt`: the a priori guard, and before Electra twice the ceiling and previous-only stake at most three times the floor; from Electra the two guards agree (`pinGuardAt_of_electra`).
  `justifiedPinned_of_setting`, its mainnet and minimal instances and `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting` take `.altair ≤ fork` in place of `.pectra ≤ fork`.
  The `pinned` and `pinOrGuard` premises of `Execution.callInvariant_of_run` and the other endpoints of `FastConfirmation/ConfirmedCallStep.lean`, and of `Consensus/Proofs/ForkChoice/FastConfirmationSafety.lean`, now split at Altair instead of Electra: from Altair to before Gloas the pin may follow from the guard.

- In Lean, the fast confirmation rule's pin drift bound `PinDrift.le_pinReserve` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound.lean`) holds at every fork of its setting, from Altair and before Gloas, and drops `.pectra ≤ fork` (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra the credits of a key of R's registry before its slashing read its cut block deposits, so `PinDrift.Internal.registry_frozen` (`PinDriftBound/ActiveRise.lean`) and `registry_bounds` (`PinDriftBound/PreviousEpochRise.lean`) drop `.pectra ≤ fork` too.
- In Lean, the fast confirmation rule's pin drift bounds the credits of its classes by the credit budget at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra a block deposit has no upper bound, so the shares of the keys that C slashes read `PinDrift.Internal.depPreAt` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) in place of `depPre`: the deposits before the slashing from Electra, the cut block deposits `topUpC` before.
  `whistleSlackBase`, `created_credC_le`, `budget_whistle_of`, `slack_le`, `whist_count` and `flow_whist_of` (`PinDriftBound/Whistleblower.lean`) read it; `budget_whistle_of` drops its separate share of the created slashed keys' `topUpC`.
  `PinDrift.Internal.budget_credits` (`PinDriftBound/CreditBudgets.lean`) drops `.pectra ≤ fork`; before Electra it pays the deposits within one cap for each deposit that the window's blocks can hold.
  `depPre_pos_scan` is replaced by `depPreAt_le_scan`.

- In Lean, the fast confirmation rule's pin drift bounds the whistleblower credits of every set of keys by its whistleblower budget at every fork of its setting, given the bounds of R's registry keys, which still take Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The keys that a deposit credits on C's branch and the created keys that C slashes are now read at `drawCap preset fork`, the largest effective balance of the fork, instead of `MAX_EFFECTIVE_BALANCE_ELECTRA`, and counted against `depthFin * depositRecipients`.
  `PinDrift.Internal.flow_whist_of` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Whistleblower.lean`) takes its `count` and `slack` premises in those terms, and `PinDrift.Internal.flow_split_of` (`PinDriftBound/PreviousEpochRise.lean`) drops `.pectra ≤ fork`.

- In Lean, the fast confirmation rule's pin drift bounds the whistleblower rewards of the keys that C slashes at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra a block deposit credits a key even after its slashing, so `PinDrift.Internal.budget_whistle_of` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Whistleblower.lean`) drops `.pectra ≤ fork` and gains the term `wShare preset fork (∑ v ∈ createdSlashed counted split, topUpC tailC highC v.toNat)`, the share of the created slashed keys' cut block deposits.
  That term is zero from Electra (`topUpC_of_electra`); `le_pinReserve` still takes Electra and proves the term zero there.

- In Lean, the fast confirmation rule's pin drift charges the new keys of its cap budget at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  At a high gain rate each joined key beyond R's registry and each created key that C slashes and that is active at C is now read at `drawCap preset fork`, the largest effective balance of the fork, instead of `MAX_EFFECTIVE_BALANCE_ELECTRA`; before Electra that is `MAX_EFFECTIVE_BALANCE`.
  At a high gain rate the reserve's cap budget is the deposit recipients of the window at that cap at every fork, so `PinDrift.Internal.budget_capSlots` and `budget_csUnits` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/PreviousEpochRise.lean`) drop `.pectra ≤ fork`.
  `PinDrift.Internal.capUse` (`PinDriftBound/CreditBudgets.lean`) and the created-slashed terms of `budget_whistle_of` (`PinDriftBound/Whistleblower.lean`) read `drawCap`; the new `PinDrift.Internal.effectiveAt_le_drawCap` bounds every effective balance on a run from genesis by it, and `PinDrift.Internal.drawCap_le_of_le` says it grows with the fork.

- In Lean, the fast confirmation rule's pin drift bounds C's proposer credits at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  It reads the epoch credit bound through `DirectSafety.Apriori.epoch_credits_data_of_altair`, which takes Altair.
  `PinDrift.Internal.proposer_rewards_le`, `budget_exitingCredits` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/CreditBudgets.lean`) and `slack_le` (`PinDriftBound/Whistleblower.lean`) drop `.pectra ≤ fork`; `le_pinReserve` and `budget_credits` still take Electra as a premise.

- In Lean, the fast confirmation rule's pin drift bounds its previous-only, staying and joined keys at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.previousOnlyCost_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/PreviousEpochRise.lean`) reads a previous-only key with no departure charge on C's run at the new `PinDrift.Internal.exitingBalance`, what the reserve's scheduled-exit charge reads for it: its balance at R from Electra, and the larger of that balance and its cap before.
  Before Electra a block deposit can top such a key up on C's run, and the cap bounds its effective balance there; `PinDrift.Internal.budget_exiting` (`PinDriftBound/ExitCharges.lean`) reads the same term.
  The created-key ceiling `PinDrift.Internal.created_ceiling` and `created_band` (`PinDriftBound/Whistleblower.lean`) count the block deposits before Electra, so `stayingRiseCost_le` (`PinDriftBound/ActiveRise.lean`), `joinedCost_le` and the lemmas between them drop `.pectra ≤ fork`.
  The reserve does not change; `le_pinReserve` still takes Electra as a premise.

- In Lean, two budgets of the fast confirmation rule's pin drift hold at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.cV_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/BalanceBounds.lean`), the fall of the keys of `V` and the stake of those that left C's active set, reads a leaving key charged on C's run at its charge's price; before Electra that price is `MAX_EFFECTIVE_BALANCE`, which bounds the key's effective balance at R.
  `PinDrift.Internal.budget_branchR` (`PinDriftBound/HeaderSupplies.lean`), R's credits to the voters, reads the reserve's deposit recipients per epoch at every fork in place of `MAX_PENDING_DEPOSITS_PER_EPOCH`.
  Both drop `.pectra ≤ fork`; `le_pinReserve` still takes Electra as a premise.

- In Lean, the balance floors of the fast confirmation rule's pin drift that bound a key's balance by its debits and one slashing penalty read the slashing quotient of the setting's fork, so they hold at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra the a priori guard reads the least quotient of the forks before Electra, which is at most the fork's, and the run stays at one fork, so it records no crossing event; the slashing charge of a key at R is the fork's largest effective balance over its quotient, which bounds the key's cap over that quotient, since before Electra every cap is `MAX_EFFECTIVE_BALANCE`.
  `le_pinReserve` still takes Electra as a premise, and so does the floor of a key charged an exit, `existing_low_explicit`.
  `PinDrift.Internal.key_floorR_from`, `slashed_floor`, `segment_potential`, `cfloor_balance`, `cfloor_endpoint`, `cfloor_endpoint_slash` and `floorC_at` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/ExitCharges.lean`), `slash_floor_across`, `slash_floor_from_slashed`, `voter_floorAt`, `kc_envelope` and `envelope_of_voter` (`PinDriftBound/CreditBudgets.lean`), `lowEB_slashed` (`PinDriftBound/BalanceBounds.lean`), `envelope_of_clean_fin` (`PinDriftBound/Whistleblower.lean`) and `budget_syncLeak` (`PinDriftBound/ActiveRise.lean`) drop `.pectra ≤ fork`.
  New: `quotient_le_fork` (`PinDriftBound/ExitCharges.lean`).

- In Lean, the fast confirmation rule's pin drift sums its consolidation credits against the reserve's consolidation charge, and bounds a key's queued partial withdrawals, at every fork of its setting, no longer only from Electra; before Electra there is no queue, so the due entries, the consolidation charge and the queued payments are zero (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `le_pinReserve` still takes Electra as a premise.
  `PinDrift.Internal.budget_consolidations_base`, `budget_consolidations`, `cons_keys_le` and `consolidationsX_aligned` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/CreditBudgets.lean`), `debits_le_top`, `path_ceiling` and `prefix_envelope` (`PinDriftBound/BalanceBounds.lean`), and `budget_units` (`PinDriftBound/ActiveRise.lean`), which uses them, drop `.pectra ≤ fork`.
  New: `consolidationsX_of_pre` and `dueList_caps_le` (`PinDriftBound/CreditBudgets.lean`), and `partials_zero_of_pre` (`PinDriftBound/BalanceBounds.lean`).

- In Lean, two lemmas of the fast confirmation rule's pin drift hold at every fork of its setting, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.passRate_le_leakAt` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/ExitCharges.lean`), which bounds the inactivity penalty rate of a key by the reserve's leak, and `PinDrift.Internal.bands_seats` (`PinDriftBound/CreditBudgets.lean`), which fits the bands of the classes of keys into the seats and slots, drop `.pectra ≤ fork`; they used it only for Altair, or for a run that stays on one side of Electra.

- In Lean, a key that is absent at the split and activated by C has a deposit credit on C's run at every fork of the setting of the fast confirmation rule's pin drift, no longer only from Electra; before Electra it can be a block deposit (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.created_start` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/CreditBudgets.lean`) and `PinDrift.Internal.created_deposit` (`PinDriftBound/Whistleblower.lean`) drop `.pectra ≤ fork`; the balance bound of `created_start` and the conclusion of `created_deposit` add the key's block deposits `topUpScan`, which is zero from Electra and before Gloas.

- In Lean, the fast confirmation rule's pin drift reads a departure charge at its price, so the bound of each charged key holds at every fork of its setting, no longer only from Electra; the lemmas that sum these bounds still take Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.chargePrice` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) is a charge's amount from Electra and `MAX_EFFECTIVE_BALANCE` before it, with `PinDrift.Internal.chargePrice_of_electra` and `PinDrift.Internal.chargePrice_of_pre` (new); `PinDrift.Internal.exitQ` (`Setting.lean`) and `PinDrift.Internal.chargeAmt` (`PinDriftBound/ExitCharges.lean`) read the charge at that price, at the fork of the run's start, so `PinDrift.Internal.slash_exit_charge` bounds the key by the price and `PinDrift.Internal.exitQ_cases` concludes with the price instead of the amount.
  `PinDrift.Internal.sum_exitQ_le_queueWindow`, `PinDrift.Internal.card_charged_mul_le_pre`, `PinDrift.Internal.exitFloor_le_cap`, `PinDrift.Internal.effectiveAt_le_cap_pre` and `PinDrift.Internal.chargeAmt_of_pre` (new, `ExitCharges.lean`) state that the window of the queues pays these prices at every fork and that the cap bounds a key before Electra; `PinDrift.Internal.earlier_charge` (`PinDriftBound/HeaderSupplies.lean`) drops `.pectra ≤ fork`.
  The pin reserve is unchanged.

- In Lean, the count of the keys that C's run charges, in the fast confirmation rule's pin drift, holds from Altair, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.charges_count_le_queueWindow_pre` and `PinDrift.Internal.card_charged_le_pre` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/ExitCharges.lean`) state that before Electra the window's count churn pays one `MAX_EFFECTIVE_BALANCE` for each departure charge of C's run, so the charged keys are at most `queueWindow / exitFloor`.
  `PinDrift.Internal.charged_count_of` (`PinDriftBound/CreditBudgets.lean`) drops `.pectra ≤ fork`, and so do `PinDrift.Internal.budget_exitingBands`, `PinDrift.Internal.budget_queueRise` and `PinDrift.Internal.card_previousOnlyKeys_le`.

- In Lean, the floor of a key that activates on the run, in the fast confirmation rule's pin drift, holds from Altair, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Run.new_key_effective_floor` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) takes the pin's guard `pinGuardAt` and `fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork)` instead of `aprioriGuardAt` and `.pectra ≤ x.fork`, and reads the slashing quotient of `x.fork` instead of that of Fulu; `PinDrift.Internal.Run.funded_at_start` drops `.pectra ≤ x.fork`.
  `PinDrift.Internal.first_floor_of_guard` (`PinDriftBound/Band.lean`) takes `pinGuardAt` and `caps : CapOrder preset` instead of `aprioriGuardAt` and `.pectra ≤ x.fork`, and reads the slashing quotient of `x.fork`.
  `PinDrift.Internal.epochFloor` (`PinDriftBound/SlashFloor.lean`) takes `fits : .pectra ≤ m.fork ∨ (.altair ≤ m.fork ∧ n.fork ≤ m.fork)` instead of `.pectra ≤ m.fork`, and the slashing quotient it asks to be positive is that of `m.fork`.
  `Step.slashed_activated` (`Consensus/Proofs/Transition/SlashedExit.lean`) takes `.altair ≤ a.fork` instead of `.pectra ≤ a.fork`.

- In Lean, the debug view of the fork choice reads the payload status of each node from the fork of its block, no longer from the fork of the store.
  The Beacon API gives each block before Gloas a single full node.
  Before this fix, a block before the Gloas fork epoch in a Gloas store showed a pending, an empty and possibly a full node.
  It now shows its pending node alone, as full, and its parent status, committee counts, execution block hash and validity follow the fork of the block too.
  The heads endpoint lists the leaves of the tree that the view shows: a block before Gloas is a head when no block builds on it.
  It reads the optimistic flag of a head at the status of the view, and the head event takes its payload status from the view.
  In `Consensus/BeaconApi/Debug.lean`, `blockFork`, `isGloasBlock`, `viewStatus`, `isViewNode`, `viewNodes` and `viewParentStatus` are new, and `nodeViews` lists `viewNodes`.
  `isViewLeaf` and `viewLeaves` are new and replace `treeLeaves`.
  `nodeBlockHash` takes the status instead of the node, `ptcCounts`, `chainHeads` and `chainHeadsResponse` take the configuration, and `apiPayloadStatus` is removed in favour of `viewStatus`.
  In `Consensus/Proofs/BeaconApi/Debug.lean`, `nodeViews_nodes` follows `viewNodes` with `viewStatus`, and `mem_chainHeads_iff` follows `viewNodes` and `isViewLeaf`.
  `chainHeads_head` takes a store before Gloas, a head block from Gloas, or a head block that no block builds on.
  `nodeView_parent` is split into `nodeView_parentStatus` and `nodeView_parentRoot`, which takes a shown node and the parent link.
  `mem_viewNodes`, `viewParentStatus_preGloas`, `viewParentStatus_gloas`, `nodeView_execution`, `nodeViews_block`, `nodeViews_preGloas_block`, `nodeViews_gloas_block`, `chainHeads_preGloas_parent` and `ptcCounts_preGloas_block` are new.
  `nodeViews_preGloas_block` shows that a block before Gloas has exactly one view, which is full, in a store of any fork.
  In `Consensus/Proofs/BeaconApi/ChainEvents.lean`, `chainEvents_head` states the payload status as `viewStatus` of the head node.
  Migration: pass a status to `nodeBlockHash` and the configuration to `ptcCounts` and `chainHeads`, use `viewStatus` for `apiPayloadStatus`, and `viewLeaves` for `treeLeaves`.

- In Lean, a chain step assigns an exit only to a validator activated by the step's start epoch from Altair, no longer only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `ChainStep.exit_assigned_activated` (`Consensus/Proofs/Transition/ActiveKept.lean`) takes `.altair ≤ forked.fork` instead of `.pectra ≤ forked.fork`: before Electra the registry updates eject only active validators, and the upgrades from Altair keep every exit epoch.
  `PinDrift.Internal.charge_activated` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/BalanceBounds.lean`) takes `.altair ≤ x.fork` instead of `.pectra ≤ x.fork`.

- In Lean, the count of the keys that a deposit credits on C's run, in the fast confirmation rule's pin drift, holds from Altair to before Gloas, and before Electra it counts the block deposits (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.depPre_pos_scan` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) takes `fork < .glamsterdam` in place of the pin drift's setting, drops its premises `.pectra ≤ fork` and on the run's last epoch, and concludes that the deposit scan of the epoch passes plus the block-deposit scan `topUpScan` is positive.
  `PinDrift.Internal.deposit_scan_card_le` and `PinDrift.Internal.whist_count` (`PinDriftBound/Whistleblower.lean`) read that sum of scans for their keys and bound them by `depthFin` times the pin's `depositRecipients`, instead of `MAX_PENDING_DEPOSITS_PER_EPOCH`; `whist_count` drops its premises `.pectra ≤ fork` and on the run's last epoch.

- In Lean, the count of the keys that the fast confirmation rule's pin drift credits holds from Altair, and before Electra it counts the keys that a block deposit credits (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.block_gross_keys`, `PinDrift.Internal.block_step_gross_keys`, `PinDrift.Internal.credited_piece`, `PinDrift.Internal.credited_pieces_seated` and `PinDrift.Internal.credited_pieces` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) take `.altair ≤ fork` instead of `.pectra ≤ fork`; the conclusion of `block_gross_keys` leaves deposit events out.
  `PinDrift.Internal.credited_keys_le` (same file) and `PinDrift.Internal.credited_slots_le` (`PinDriftBound/CreditBudgets.lean`) drop their premise `.pectra ≤ fork`, add the block-deposit scan `topUpScan` to the keys they count, and read the pin's `depositRecipients` instead of `MAX_PENDING_DEPOSITS_PER_EPOCH`.
  `PinDrift.Internal.credited_classes_le` (same file), which drops `.pectra ≤ fork` too, and `PinDrift.Internal.slack_le` (`PinDriftBound/Whistleblower.lean`) read `depositRecipients` likewise.
  `PinDrift.Internal.slotDeposit_zero_pre` (new, `Setting.lean`) states that no pending-deposit pass of a run before Electra credits a key.
  `PinDrift.Internal.creditedKey_of_electra` (`PinDriftBound/CreditBudgets.lean`) is removed; `PinDrift.Internal.seat_union_card`, `PinDrift.Internal.debit_keys_le` and `PinDrift.Internal.deposit_scan_card_le` drop their unused premise `.pectra ≤ fork`.

- In Lean, the head event reads its payload status and its version from the fork of its head block, no longer from the fork of the store.
  The Beacon API asks a head block before Gloas to read `full`.
  Before this fix, a Fulu head in a Gloas store could read `empty` or `pending`.
  Its version, which the source leaves open, now follows the head block too.
  `HeadEvent` (`Consensus/BeaconApi/ChainEvents.lean`) gains the field `fork`, the fork of the epoch of the head block, and `headEvent` takes the configuration as its first argument.
  `ChainEvent.data` and `ChainEvent.toApiEvent` drop their fork argument, since only the head event wrote it, and `ChainEvent.headFields` (new) gives the fields of a head event.
  `chainEvents_head` (`Consensus/Proofs/BeaconApi/ChainEvents.lean`) also states the fork of the event.
  `headEvent_fork` (new) shows that the event takes the fork of the epoch of its head block.
  `headEvent_full_before_gloas` (new) shows that a head block before Gloas reads `full`, whatever the fork of the store.
  `headEvent_fulu_head` (new) shows that a Fulu head block reads `full` with the version `fulu`, so also in a Gloas store.
  Migration: pass the configuration to `headEvent`, and call `toApiEvent` and `data` with no fork.

- In Lean, a lemma of the fast confirmation rule's pin drift bounds a key that exited before the finalized state, and that C slashes and R does not slash recently, at every fork; its callers still take Electra as a premise for their other steps (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.registry_exited` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/ActiveRise.lean`) drops its premise `.pectra ≤ fork`; before Electra the key is exited and slashable at R, and its bound holds its cap.
  `PinTerms.exitedCap` (new, `Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) is a key's cap before Electra when `PinTerms.exitedSlashable` holds, and zero otherwise and from Electra.
  The pin reserve changes before Electra: the whistleblower base of `otherCredits` in `pinTerms` reads each key at least at `PinTerms.exitedCap`, so a reserve before Electra can grow; from Electra it is unchanged.
  `PinDrift.Internal.whistleEnv` (`PinDriftBound/Whistleblower.lean`) reads an exited, slashable key at least at `PinTerms.exitedCap`.
  `PinDrift.Internal.flow_whist_of` (same file) reads its premise `Sx` with `PinTerms.exitedCap`, as `otherCredits` does; it still takes Electra, where that term is zero.
  `PinDrift.Internal.cons_due_bound` and `PinDrift.Internal.consAmt_zero` (`PinDriftBound/CreditBudgets.lean`) drop their premise `.pectra ≤ fork`: before Electra a run has no consolidation event (`Run.no_consolidation_event_before_electra`), so the consolidation credits are zero.

- In Lean, three bounds of the fast confirmation rule's pin drift cut a key's block deposits once, over the whole run, and their block-deposit step no longer reads Electra; the bounds still take Electra as a premise for their other steps (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The first conjunct of `PinDrift.Internal.credits_le_sources` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) adds the cut block deposits `topUpC` on its left side, since `credC` holds them on its right.
  `PinDrift.Internal.topUpC_eq_or_pre` (new, same file) states that the cut block deposits of a run are its uncut ones, or `MAX_EFFECTIVE_BALANCE` on a run that starts before Electra.
  In the second case, on a run that stays before Electra, the cap bounds the key's effective balance (`effective_le_max_pre`), so a bound that charges `topUpC` holds at once.
  The ceiling of a key that rises on C's run, of a key created there, and of a created key whose exit C's run starts read the block deposits this way.

- In Lean, `CumulativeFunding` and `SelectedCapacity` (`Consensus/Proofs/DirectSafety/Apriori/Ownership.lean`) are now abbreviations of `CumulativeFundingWith false` and `SelectedCapacityWith false`.

- In Lean, the now-unused fork premise of `recent_inactive_same_epoch` (`Consensus/Proofs/DirectSafety/Cohorts.lean`), `run_queue_provenance` (`Apriori/Reserved/Epoch.lean`) and `endpointDemand_of_reserveCut` (`Apriori/Assembly.lean`) is named `_early`, so a caller that passes it by name must use the new name; its type is unchanged.

- In Lean, `NewCohortAllocation` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Cohorts.lean`) is now an abbreviation of `NewCohortAllocationWith false`, so its constructor and fields are named `NewCohortAllocationWith.mk` and `NewCohortAllocationWith.<field>`; statements that mention `NewCohortAllocation` keep their text.

- In Lean, `RoundLedger` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`) is now an abbreviation of `RoundLedgerWith false`, so its constructor and fields are named `RoundLedgerWith.mk` and `RoundLedgerWith.<field>`; statements that mention `RoundLedger` keep their text.
  The slot hypothesis of `run_partial_paid_card_le` (`DepartureQueue/PartialFunding.lean`) is now unused and named `_slot_no_withdrawals`, so a caller that passes it by name must use the new name; its type is unchanged.

- In Lean, `DirectSafety.Run.departureCharges_epoch_ge_start` (`Consensus/Proofs/Transition/DepartureQueue/Sites.lean`) is removed: `Run.departureCharges_epoch_ge_start_of_lt_glamsterdam` states it with no premise on the first fork, and every caller uses it.

- In Lean, the block credits of the fast confirmation rule's pin drift are read at every fork before Gloas, with the block deposits apart, and its departure charge epochs drop Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra a block deposit credits its key at once; from Electra it only queues.
  `PinDrift.Internal.block_credit_le_gross` and `block_balance_le_gross` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) drop their `electra` argument and add the block deposits of the step to their bound, and `step_credit_le_sources` does the same.
  `PinDrift.Internal.credits_le_sources` drops its `electra` argument, and its second conjunct reads `netScan ≤ grossScan + topUpScan`: the block deposits enter uncut, since the cut at `MAX_EFFECTIVE_BALANCE` bounds only effective balances.
  A caller from Electra rewrites the deposit term to zero with `topUpScan_of_electra` or `step_topUp_of_electra`.
  `PinDrift.Internal.blockReplay_noConsolidations` (`Keys.lean`) drops its `electra` argument.
  The pin drift reads `Run.departureCharges_epoch_ge_start_of_lt_glamsterdam` in place of the Electra form, and 17 lemmas that read Electra only through these drop their `electra` argument.

- In Lean, the effective-balance bounds of the fast confirmation rule's pin drift hold from Altair, where a key's cap does not rise (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra the cap of a key in the registry is `MAX_EFFECTIVE_BALANCE` (`PinDrift.Internal.capAt_of_found_pre`, new, `Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/ExitCharges.lean`), so a cap rises on a run within one fork only from Electra (`PinDrift.Internal.electra_of_cap_rise`, new, `BalanceBounds.lean`).
  `PinDrift.Internal.Run.effective_floor_pair`, `Run.effective_floor_rounded` and `Run.effective_ceiling_of_balance_ceiling` (`Keys.lean`) and `c_ceiling_abstract` (`BalanceBounds.lean`) take `fits : .pectra ≤ x.fork ∨ (.altair ≤ x.fork ∧ y.fork ≤ x.fork)` in place of `electra : .pectra ≤ x.fork`: the run starts from Electra, or stays in one fork from Altair, where every upgrade it meets keeps the registry and the balances.
  A caller with Electra passes `.inl electra`.
  `effective_ceiling_flip`, `key_stay_to` and `c_ceiling` (`BalanceBounds.lean`) drop their `electra` argument.

- In Lean, the partial withdrawal debit of the a priori bound reads what a block pays from Gloas (part of [#5627](https://github.com/ethereum/EthLib/issues/5627)).
  `DirectSafety.Apriori.Internal.floorPartialDebit` moves to `Consensus/Proofs/DirectSafety/DepartureQueue/PartialFunding.lean`, with the same value before Gloas.
  From Gloas it is 0 after a parent without its payload, where the withdrawals pay nothing, and otherwise reads the queued partial withdrawals after the builder withdrawals, as the payload does.
  `run_joint_partial_window`, `run_partial_queue_trace` and `run_partial_paid_card_le` (`PartialFunding.lean`) state their bound for that debit and drop the arguments `partialDebit` and `partialDebit_eq`, which copied its definition; each held only for that function.
  `getExpectedWithdrawals_sweep_floor_builders` (new, `Consensus/Proofs/Transition/BalanceCappedWithdrawals.lean`) states the floor of the sweep from Gloas with the queued partial withdrawals read after the builder withdrawals.
  `Step.balanceEvents_withdrawals_parentEmpty` (new, `Consensus/Proofs/DirectSafety/IntervalBounds.lean`) states that from Gloas a withdrawals event keeps every balance after a parent without its payload.

- In Lean, at every fork before Gloas a step leaves the validators it appends with no assigned epoch, and the fast confirmation rule's pin drift charges each exit that a run assigns (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `Step.new_validators_unassigned` (`Consensus/Proofs/Transition/RegistryLifecycle.lean`) drops its `electra` argument.
  The new `upgradeNext_rel` there carries any registry relation that three moves keep through an upgrade; `registryLifecycle_upgradeNext` and the new `UnassignedKept.upgradeNext` are its instances.
  The upgrade to Electra rewrites validators that are not yet active, but not their activation or exit epochs, so every upgrade keeps the validators with no assigned epoch unassigned.
  `PinDrift.Internal.Run.charge_of_exit` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) drops its `electra` argument and reads `Step.new_validators_unassigned`, in place of a private copy of the same argument for exit epochs alone.
  `PinDrift.Internal.created_first_state` (`HeaderSupplies.lean`), `exit_charged`, `previousOnlyKeys_charged`, `previousOnlyKeys_exiting_of_not_charged` and `budget_exiting` (`ExitCharges.lean`) and `budget_exitingRise` (`CreditBudgets.lean`) drop their `electra` argument too.
  A caller drops it.

- In Lean, `stepTotal_le_ceiling` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`) takes the flag `gloas` and `gloas = false → y.fork < .glamsterdam` in place of the hypothesis that the fork is before Gloas, and reads the guard, the ceiling, the floor and the whistleblower allowance with that flag; its two bounds take `gloas = false → u.fork < .glamsterdam` in place of `u.fork < .glamsterdam`.
  With `gloas = false` it is the previous statement.
  `stopped_partial_occurrences_any_fork` (new) states `stopped_partial_occurrences` with no premise on the fork, and `stopped_partial_occurrences` keeps its statement and follows from it.
  `ceilingAtWith_mono` (new, `Apriori/Ceiling.lean`) states that the ceiling read with the flag grows with the epoch from Electra, and `ceilingAt_mono` is its instance with `gloas = false`.

- In Lean, the caps, the slashing quotient and the exit queue budget of the fast confirmation rule's pin drift hold at every fork (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.capAt_le_capMax` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/BalanceBounds.lean`) drops its `electra` argument; before Electra a cap is `MAX_EFFECTIVE_BALANCE`, at most the largest cap.
  `PinDrift.Internal.capAt_aligned` (`ExitCharges.lean`) drops its `electra` and `found` arguments; a key outside the registry has cap zero.
  `PinDrift.Internal.card_big_charges_le` and `charge_amounts_le_queueWindow` (`ExitCharges.lean`) bound the exit charges before Electra too, through the count churn of the window.
  They, `PinDrift.Internal.ebUp_aligned` (`BalanceBounds.lean`), `key_of_kept` and `flow_key` (`Whistleblower.lean`) drop their `electra` argument.
  A caller drops it.

- In Lean, the sync committee bounds of the fast confirmation rule's pin drift hold from Altair, and the sync credits of a run at every fork before Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.Run.syncDebits_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/SeatDebits.lean`) takes `altair : .altair ≤ x.fork` in place of `electra`.
  `PinDrift.Internal.creditScan_bounds` (`Keys.lean`) bounds the credits of a source from any fork `lo`, given as the first argument of its second part, in place of Electra; a caller passes `.pectra` for the old statement.
  `PinDrift.Internal.syncCr_gross`, `syncCr_gross_shared` and `syncDebits_window_le` (`CreditBudgets.lean`), `syncCredits_le` (`HeaderSupplies.lean`) and `flow_sync` (`Whistleblower.lean`) drop their `electra` argument.
  A caller drops it, or passes Altair to `Run.syncDebits_le`.

- In Lean, the fast confirmation rule's pin drift reads the due consolidation entries and the due partial withdrawals at every fork; there are none before Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinTerms.dueAmount` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) and `PinDrift.Internal.dueList` (now in `PinDriftBound/Setting.lean`) drop their `electra` argument and are zero, or empty, before Electra; `pinTerms` reads `dueAmount` directly, with the same values at every fork.
  `PinDrift.Internal.dueAt` (`Setting.lean`) is now the length of `dueList`, with the same values.
  `PinDrift.Internal.dueAt_eq`, `dueList_sum_mono`, `bandX_sum` and `effective_fin_le_ebUp` (`CreditBudgets.lean`), `ebUp_eq` (`BalanceBounds.lean`), `high_eq` (`HeaderSupplies.lean`), `finalized_start` (`ActiveRise.lean`) and `short_in_fin` (`Whistleblower.lean`) hold at every fork and drop that argument too.
  A caller drops the argument.

- In Lean, the setting of the fast confirmation rule's pin drift holds from Altair (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Setting` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) takes `altair : .altair ≤ fork` in place of `electra`, and its guard is `pinGuardAt`, which adds the ratio of the stake ceiling to the floor before Electra.
  `justifiedPinned_of_setting` builds it from the a priori guard with `pinGuardAt_of_electra`, so its statement is unchanged.
  The lemmas under the setting that still read Electra take `electra : .pectra ≤ fork` as their own argument, right after the setting; `PinDrift.le_pinReserve` is one of them.
  A caller passes that argument.
  The others now hold from Altair: `PinDrift.Internal.total_band_of_setting` and `Internal.rate_of_guard` read the guard's ratio, and `Internal.pin_rate_exists`, `Internal.key_rate_forked`, `Internal.key_rate_pre` and `Internal.riseQ_le` follow from them.
  `Internal.seat_union_card` reads Altair from the setting and drops its argument `altairF`.
  `Internal.effective_fin_le_ebUp`, `Internal.finalized_start` and the private `short_end` drop the setting, which they did not read beyond Electra.

- In Lean, the pending-deposits bound that `funding_before_of` (`Consensus/Proofs/DirectSafety/FundingEpoch.lean`) asks for may also use that the registry of its state fits 64-bit indices (`RegistryIndexable`) when the epoch input does.
  This only adds a hypothesis that the bound receives, so the statement is stronger; a caller that writes the bound as a lambda takes one more argument.

- In Lean, the C-side credit scans of the fast confirmation rule's pin drift read the block deposits, which credit a key at once before Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.Internal.credC` and `PinDrift.Internal.credN` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) add `topUpC`, the block deposits of the key cut at `MAX_EFFECTIVE_BALANCE`, and `credN_split` states that addend.
  `PinDrift.Internal.bandC` (`Setting.lean`) and `PinDrift.Internal.creditedKey` (`CreditBudgets.lean`) count a key with a block deposit as credited.
  From Electra and before Gloas a block deposit credits no key, so every value is unchanged there: `PinDrift.Internal.step_topUp_of_electra`, `topUpScan_of_electra` and `topUpC_of_electra` (`Setting.lean`) and `creditedKey_of_electra` (`CreditBudgets.lean`) state it.
  The cut bounds only the rise of an effective balance from a run's start to its end; a bound on actual balances needs the uncut `topUpScan`.
  `PinDrift.Internal.topUpC_sum_le_pre` and `topUpC_sum_le_window_pre` (`Setting.lean`) bound the cut block deposits of a run before Electra by `MAX_DEPOSITS` times `MAX_EFFECTIVE_BALANCE` for each block, or for each slot of its epochs.

- In Lean, `Internal.guarded_fork_regime` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) takes the guard with or without Gloas, `aprioriGuardAtWith config gloas x high`, with `gloas` implicit.
  The bounds on the inactivity scores of a branch (`Internal.runScores_le`, `Internal.runScore_le_start`, `Internal.referenceScores_le`, `Internal.ScoresBelow.step`, `Branch.lean`) and `Internal.slashing_credits_le` (`Whistleblower.lean`) drop the premise that the fork is before Gloas: the upgrades to Gloas and Heze carry the scores.
  A caller drops that argument.
  `Internal.otherCredit_le_allowanceWith_electra` (new, `Whistleblower.lean`) bounds the other funding credits by `whistleblowerAllowanceWith preset config gloas …`, for a flag `gloas` with `gloas = false → y.fork < .glamsterdam` and the guard with that flag.
  `Internal.otherCredit_le_allowance_electra` keeps its statement, as the instance with `gloas = false`.

- In Lean, `windowAssignments_le_budget` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) and `Run.unassigned_assignment_resources` (`IntervalFunding.lean`) hold at every fork.
  They take a flag `gloas` with `gloas = false → u.fork < .glamsterdam` in place of the premise that the fork is before Gloas, and the deposit cap `depositCapFor config gloas` in place of `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.
  With `gloas = false` the cap is that constant by `depositCapFor_false`, so a caller with `early` passes `false` and `fun _ => early`.
  `Run.unassigned_assignment_resources_of_pending_law` (`ActivationReserve.lean`) and `Internal.preKeyCharge_run` (`ValidatorStep.lean`) take any cap `cap`, and laws for the forks up to that of `u`, in place of the pre-Gloas premise and laws.
  `Internal.run_eligible_balance`, `Internal.run_unassigned_eligible_balance` and `Internal.run_scheduled_reserve` (`ValidatorStep.lean`), and `PinDrift.Internal.Run.funded_at_start` (`Keys.lean`), drop the premise that the fork is before Gloas, and so does the last conjunct of `Internal.CapStep.run`.
  `Internal.CapStep.epoch` and `Internal.CapStep.slot` take, for their fact on unassigned keys, 64-bit registry positions (`RegistryIndexable`) in place of the premise that the fork is before Gloas.
  `EpochStage.Edge.registryIndexable` (new, `RegistryLifecycle.lean`) states that every epoch stage keeps the registry positions 64-bit indices.

- In Lean, the cap steps of `Transition/ValidatorStep.lean` keep the queues of the validators assigned at every fork.
  The `proposers` and `targets` fields of `Internal.CapStep` drop their premise that the later state is before Gloas.
  From Gloas the upgrade carries the lookahead and both queues, and the payload of the parent runs the requests of the execution layer, as the operations did before.
  `Internal.CapStep.block` drops its premise that the fork is before Gloas from all four of its block facts: the partial withdrawals stay assigned, an unassigned key keeps its funded effective balance, the charge of the keys not yet active does not grow, and a scheduled key keeps its reserve.
  `Internal.CapStep.upgrade` drops the premise from its facts on queued partial withdrawals and on unassigned keys, and `Internal.CapStep.run` from the one on queued partial withdrawals.
  `Internal.CapStep.proposerSlashing` and `Internal.CapStep.attesterSlashing` drop it from the charge.
  A caller that passed `early` there drops that argument.
  `Internal.CapStep.slashed_exit_assigned`, `PotentialShape.of_capStep` and `PotentialRise.of_capStep` take the stronger cap step; every cap step that the library builds provides it.
  `ActivationExitOrder.processParentExecutionPayload` (new, `ActivationExitOrder.lean`) keeps the order of activations and exits across the payload of the parent, and `upgradeToGloas_proposerLookahead` and `upgradeToGloas_pendingPartialWithdrawals` (new, `Upgrade.lean`) state that the Gloas upgrade keeps the lookahead and the queued partial withdrawals.

- In Lean, `PinDrift.Internal.stakeCeilingAt_mono` and `total_within_guard` no longer take `electra`, and `total_band_of_guard` takes `pinGuardAt` in place of `electra` and the a priori guard; `pinGuardAt_of_electra` gives it from Electra.

- In Lean, `step_balance_le_events` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys.lean`) drops its unused hypothesis that the fork is before Gloas: the balance events of a step chain at every fork since `Step.balanceChain` lost that hypothesis.

- In Lean, `RunBalanceRiseWithin` (`Consensus/Proofs/ForkChoice/FastConfirmation/MarginDrift.lean`) counts only the positions unslashed in the later state.
  The new `RunSlashedRiseWithin` counts the slashed ones, and `runRiseWithin_of_balanceRise` and `runDriftReserve_of_balances` take it and add its bound to the rise.
  The direct-safety gain budget does not cover positions slashed in the later state, while the window weights still count them.

- In Lean, `Run.slashed_activation_assigned` (`Consensus/Proofs/Transition/SlashedExit.lean`) keeps only the run, the genesis, the validator read and its slashed flag: a slashing requires a slashable validator, whose activation epoch is assigned, and no step unassigns it.
  It drops its cap order, aligned balances, pre-Gloas fork and finite epoch hypotheses.
  `Run.slashed_activated` (new, `ActivationExitOrder.lean`) gives a slashed validator an assigned activation epoch no later than the current epoch, at every fork.
  `newly_slashed_count_le` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) drops its aligned balances, pre-Gloas fork and finite epoch hypotheses.
  `Internal.assigned_of_slashable` moves from `ValidatorStep.lean` to `ActiveKept.lean` and is now public.

- In Lean, `advanceSlot_ok`, `applySignedBlock_ok` and `stateTransition_ok` (`Consensus/Proofs/Transition/StateTransition.lean`) are removed ([#5598](https://github.com/ethereum/EthLib/issues/5598)).
  Use `advanceSlot_steps`, `applySignedBlock_steps` and `stateTransition_steps` in their place.
  Each gives a run and the equation `after = run.result`; substitute it with `obtain ⟨run, rfl⟩ := stateTransition_steps computed`.
  The `advanced.slot` conjunct of `stateTransition_ok` is now `run.advanced_slot`, and its block facts are the fields of `run.block`.
  The `next.toNat` conjunct of `advanceSlot_ok` is now `run.next_toNat`.
  `StateTransitionRun`, unreleased, now keeps its block facts in the field `block`, an `ApplySignedBlockRun` on the state at the slot.
  To rewrite that state in `run.block.processedOk`, rewrite only its left side, because the type of `run.block` names that state.

- In Lean, `Step.balanceChain` (`Consensus/Proofs/DirectSafety/IntervalFunding.lean`) drops its hypothesis that the fork is before Gloas: from Gloas the events of a block run in order from the payload of the parent, and those of a slot pass the builder payments, which keep the balances.
  `coverage_run`, `balance_le_add_balanceDrop` and `balance_le_add_balanceRise` (same file) and `Run.balanceEvents_conserved` (`ConsolidationPool.lean`) drop the same hypothesis.
  `step_linked_any_fork` (new, `IntervalBounds.lean`) links the events of a step at every fork; `step_linked` keeps its statement and follows from it.
  `FloorTrace.step_general_of_route` and `FloorTrace.step` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) take, in place of that hypothesis, the bound of `2^40` validators on the registry at the end of the step from Gloas.
  A caller with `early : y.fork < .glamsterdam` passes `fun gloas => absurd early (Nat.not_lt_of_le gloas)`.

- In Lean, `runDriftReserve_of_within` and `runDriftReserve_of_balances` (`Consensus/Proofs/ForkChoice/FastConfirmation/MarginDrift.lean`) take `indexable`: each state that the runs reach within four epochs has registry positions that fit 64-bit indices (`RegistryIndexable`).
  The premise was `within`, a registry within the preset's limit (`RegistryWithinLimit`), which the type gives only before Gloas.
  A caller with the old premise passes `fun s r g => (within s r g).indexable`.

- In Lean, the supporter and vote lemmas of the fork choice take `RegistryIndexable` (each registry position fits a 64-bit index) instead of `RegistryWithinLimit` (the registry fits the preset's limit).
  From Gloas the type of the registry gives no limit, but the indices of a reachable state still fit 64 bits.
  In `Consensus/Proofs/ForkChoice/`: `mem_unslashedActiveBalances_iff`, `Store.stake_supportersOf_eq_sum`, `Store.stake_supportersOf` and `Store.isActiveAt_of_mem_supportersOf` (`Supporters.lean`), `stake_honest_supportersOf_eq_of_staticPair` and `stake_supportersOf_le_of_staticPair` (`StaticValidators.lean`), and the four sibling caps of `SiblingCap.lean`.
  In `FastConfirmation/`: `Store.isAncestor_getHead_of_duty_support` (`Supporters.lean`), the three `lt_two_mul_honest_supportersOf_*` of `Sets.lean`, `Store.ForwardReachableWith.lt_two_mul_honest_supportersOf_of_partialRange` (`Committees.lean`), `Execution.lt_two_mul_honest_supportersOf_of_isOneConfirmed` (`ConfirmedCalls.lean`), `runFallWithin_of_balanceFall` (`MarginDrift.lean`), `active_at_slot_of_committeeWindow` (`HistoricalTransport.lean`), and the theorems of `SourceWindowMargin.lean`, `HistoricalCoverage.lean` and `HistoricalAnchor.lean` that take `registry`.
  A caller with `within : s.RegistryWithinLimit` passes `within.indexable`.

- In Lean, `Step.consolidation_withdrawable` and `Step.block_balanceEvents_slashed_nondebit` (`Consensus/Proofs/DirectSafety/IntervalBounds.lean`) drop their hypothesis that the fork is before Gloas; the first never used it.
  `FloorTrace.step_events` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) takes, in place of that hypothesis, the bound of `2^40` validators on the registry at the end of the step from Gloas.

- In Lean, `slashing_step_count_le`, `floorSlash_step_bound`, `slot_delayed_slashing_nondebit` and `FloorTrace.excess` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) drop their hypothesis that the fork is before Gloas.
  A slashing debits only the key it slashes at every fork: from Gloas it also cancels the pending payments of a builder, which changes no balance.
  `FloorTrace.excess` reads the clause on consolidation requests, which holds at every fork.
  `Step.balanceEvents_sites_any_fork` (new, `Consensus/Proofs/DirectSafety/IntervalBounds.lean`) reads the balance events of a step per key at every fork; its withdrawals clause lets the payload of the parent run before the header from Gloas.
  `Step.balanceEvents_sites` keeps its statement and follows from it before Gloas.

- In Lean, `source_safety_of_weakSubjectivityPeriod_of_guard`, `source_safety_of_weakSubjectivityPeriod_before_electra_of_guard` (`Consensus/Proofs/DirectSafety/WeakSubjectivity.lean`) and `source_safety_of_weakSubjectivityPeriod_of_settled` (`ExitCarry.lean`) charge the losses with `lossBudget x (high + 1)`, which reads only `x` and the window, instead of `leakBudget x (high + 1) events`.
  `leakBudget`, `lossCorrection_le_leakBudget`, `lossCorrection_le_leakBudget_of_guard`, `referenceCredits` and `slashingCredits` (`LeakBudget.lean`) are removed; use `lossBudget`, `lossCorrection_le_lossBudget` and `lossCorrection_le_lossBudget_of_guard`.

- In Lean, `Run.withdrawnConsolidationCredit_eq_zero` and `Step.slot_deposit_site` (`Consensus/Proofs/DirectSafety/Apriori/Branch.lean`) and `otherCredit_sum_electra` (`Apriori/Ceiling.lean`) drop their hypothesis that the fork is before Gloas.
  A block from Gloas records no deposit credit, as before Gloas from Electra.
  `pre_current_ceiling` and `pre_increment_le_ceiling` (`Apriori/Penalties.lean`) become public, with their statements unchanged.

- In Lean, the proposer and sync credits of one epoch (`epoch_credits_data`, `epoch_sync_data`, `epoch_total_transport`, `Consensus/Proofs/DirectSafety/Apriori/Credits.lean`) and `epoch_prefix_issuance_le` (`Apriori/Ceiling.lean`) drop their hypothesis that the fork is before Gloas.
  From Gloas the payload of the parent runs before the attestations of a block, and it keeps the effective balances and the active validators that the flag potential reads.

- In Lean, `activeStake_prefix_witness` and `activeStake_le_ceiling` (`Consensus/Proofs/DirectSafety/Apriori/Ceiling.lean`) take a flag `gloas` and the hypothesis `gloas = false → y.fork < .glamsterdam` instead of a fork before Gloas, and read the guard, the ceiling, the floor and the whistleblower allowance with that flag (`aprioriGuardAtWith`, `stakeCeilingAtWith`, `stakeFloorAtWith`, `whistleblowerAllowanceWith`).
  Their premises on the other credits and on the floor take `gloas = false → u.fork < .glamsterdam` instead of a fork before Gloas.
  With the flag unset they are the previous statements.
  `previousStake_le_ceiling` (`Apriori/Branch.lean`) takes the same flag and charges the deposit cap of the flag (`depositCapFor`), and `ceiling_ge` takes any rate per epoch instead of `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.

- In Lean, the contract `SlotStepReplay` (`Consensus/Proofs/DirectSafety/Apriori/Assembly.lean`) drops its hypothesis that the fork is before Gloas.
  `reservedReplay_epochNext_lowered` (`Apriori/Baseline.lean`) takes a registry whose positions fit a 64-bit validator index (`RegistryIndexable`) instead of a fork before Gloas: from Gloas the payments of builders keep the validator registry and the validator balances, so the effective-balance update still reads the output of the pending consolidations.

- In Lean, the contract `BlockReplay` (`Consensus/Proofs/DirectSafety/Apriori/Assembly.lean`) drops its hypothesis that the fork is before Gloas, and `blockReplay_proved` (`BlockFold.lean`) proves it at every fork from Electra.
  From Gloas the replay runs the payload of the parent first: its settlement, its deposit and withdrawal requests, then its consolidation requests, each at a site of the block (`Step.consolidationSites_of_parent_request`, new, `Consensus/Proofs/Transition/DepartureQueue/Sites.lean`), then the requests of builders and the record of the payload.
  `FrameStep` (`Apriori/Ownership.lean`) gains the constructors `settle`, `builderDeposit`, `builderExit` and `payloadRecord`, one for each of these steps of the parent payload that leave the validator registry and the validator balances unchanged.
  `queueConsolidation_call` (`Sites.lean`) and `payloadInputs_parentSteps` (`Consensus/Proofs/Transition/PayloadInputs.lean`) become public.

- In Lean, the replay of a block from Gloas (`gloasBlockBalanceReplay`, `Consensus/Proofs/DirectSafety/IntervalFunding.lean`) records one `.excess` event for each consolidation request of the parent payload, with the limit of a request before Gloas: the balance of its source above `MIN_ACTIVATION_BALANCE`.
  It recorded one event for the whole payload, charged with the excess of its switches, and `parentSwitchLimits` is removed.
  So `Step.balanceEvents` changes value from Gloas.
  `parentBalanceReplay` is the new replay of the parent payload; `parentBalanceReplay_parent` states that it ends at the state after the real step, and `parentBalanceReplay_result` that a step the transition accepts has a replay.
  `parentBalanceReplay_sources` states that each event it adds is an `.excess` event.
  The reason is that the replay of the pending consolidations lets one event queue at most one consolidation, and a payload can queue several.

- In Lean, the contracts `ProposerSlashingReplay` and `AttesterSlashingReplay` (`Consensus/Proofs/DirectSafety/Apriori/Assembly.lean`) drop their hypothesis that the fork is before Gloas, and `reservedReplay_proposerSlashing` and `reservedReplay_attesterSlashing` prove them at every fork from Electra.
  From Gloas a slashing also cancels the builder payments of the slashed proposer, which neither the slashing step nor the operation replay reads.

- In Lean, the funding bounds hold at every fork: the churn of each epoch is at most the deposit cap `depositCapFor config gloas`, whose flag must be set from Gloas on.
  `depositCapFor` and `depositChurnLimit_le_depositCapFor` move from `GloasChurn.lean` to `Consensus/Proofs/DirectSafety/ChurnBounds.lean`, under the same names.
  `funding_step_of_run` (`IntervalBounds.lean`), `funding_slot` (`FundingSlot.lean`), `funding_epoch` (`FundingEpoch.lean`), `funding_pending_balances`, `funding_pending_funded_extra`, `funding_run_bound` and `funding_run_bound_of` (`IntervalFunding.lean`) and `funding_le_ceiling` (`Apriori/Branch.lean`) take the flag `gloas` and `gloas = false → … < .glamsterdam` in place of the hypothesis that the fork is before Gloas, and charge `depositCapFor config gloas` per epoch.
  With `gloas = false` each is the previous statement; `funding_slot` and `funding_epoch` also take that the registry positions fit 64-bit indices (`RegistryIndexable`), which every reachable state meets, and every state before Gloas by its registry limit, so with `gloas = false` the previous statement still follows.
  `funding_slot_of`, `funding_epoch_of` and `funding_before_of` (`FundingSlot.lean`, `FundingEpoch.lean`) take any cap in place of the activation and exit cap and drop the hypothesis that the fork is before Gloas; the slashings bound of `funding_before_of` may also use that the registry keeps its size.
  `funding_epoch_prefix` drops the same hypothesis, and `funding_deposit_run_rate` and `funding_deposit_capacity_rate` drop it too, their churn bound taking that the step starts at a fork at most that of the end of the run.

- In Lean, `PaymentFacts` (`Consensus/Proofs/Transition/PaymentReleaseRun.lean`) gains the field `queued`, that each queued builder withdrawal has a positive amount.
  A caller that builds one with the anonymous constructor adds it as the last field.
  `amount_le_owedBy` moves from `Consensus/Proofs/Transition/BuilderDebtWithdrawals.lean` to `Consensus/Proofs/Builders.lean`, and `BuilderWithdrawalsInside` from `Consensus/Proofs/Transition/WithdrawalsPass.lean` to `Consensus/Proofs/Transition/BuilderDebt.lean`.
  Both old modules import the new ones, so their importers still see the two declarations.

- In Lean, `Invariant.withdrawalsReady` (`Consensus/Proofs/Transition/WithdrawalsPass.lean`) takes `QueuedWithdrawalsFunded`, that each queued builder withdrawal has a positive amount, in place of `BuilderWithdrawalsInside`.
  It derives from that fact and `BuilderDebtCovered` that each queued builder withdrawal names a builder of the registry.
  Migration: a caller that holds `PaymentFacts` passes its field `queued`; a caller that holds only `BuilderWithdrawalsInside` builds `WithdrawalsReady` with the anonymous constructor.

- In Lean, `departure_charges_le_window_electra_cap` (`Consensus/Proofs/Transition/DepartureQueue/Window.lean`) holds at every fork from Electra: it takes, for each step of the run, that the registry positions where the step starts fit 64-bit indices (`RegistryIndexable`), in place of the hypothesis that the run ends before Gloas.
  The contracts `VoluntaryExitsReplay` and `WithdrawalRequestsReplay` (`Consensus/Proofs/DirectSafety/Apriori/Assembly.lean`) drop their unused hypothesis that the fork is before Gloas.

- In Lean, `Step.consolidationSites` and `Run.consolidationSites` (`Consensus/Proofs/Transition/DepartureQueue/Sites.lean`) also list, from Gloas, the states at which the consolidation requests of a full parent payload run.
  Before Gloas they are unchanged.
  `departure_charges_le_window_electra_cap` and `queueCarry_le_of_tail` read them at every fork from Electra; every other public theorem that reads them still assumes a fork before Gloas.

- In Lean, the departure-queue frames hold at every fork from Electra, so these theorems drop their hypothesis that the fork is before Gloas (`… < .glamsterdam`): `processUpgrades_validators_of_electra` and `processUpgrades_retained_data` (`Consensus/Proofs/Transition/DepartureQueue/Frames.lean`), `advanceSlotAcross_consolidationQueue` (`Consensus/Proofs/Transition/DepartureQueue/Sites.lean`), `processRegistryUpdates_ok_of_electra` (`Consensus/Proofs/Transition/EpochUpdates.lean`), `step_decrease_of_regime` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/FirstDrop.lean`), `reservedReplay_upgrades` (`Consensus/Proofs/DirectSafety/Apriori/Assembly.lean`) and `step_flip_not_slot` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/ExitCharges.lean`).
  The upgrades to Gloas and Heze carry both departure queues, the registry, the balances and the pending consolidations.

- In Lean, the proofs that read the active validators need only 64-bit registry positions (`RegistryIndexable`), not the registry limit of the preset, so they no longer depend on the bound that the registry type gives before Gloas.
  `mem_getActiveValidatorIndices_of_indexable`, `getActiveValidatorIndices_sorted_of_indexable` and `toNat_toUInt64_of_indexable` (`Consensus/Proofs/Accessors.lean`) state the reads under `RegistryIndexable`; the forms that take `RegistryWithinLimit` remain.
  These theorems take `RegistryIndexable` in place of `RegistryWithinLimit`: `markIndices_getD_iff`, `getFlagIndexDeltas_getD`, `getValidator_toUInt64`, `getInactivityPenaltyDeltas_getD_of_altair`, `getAttestationComponentDeltas_getD`, `getInactivityPenaltyDeltas_getD_of_lt_altair` and `penaltyEntries_le` (`Consensus/Proofs/Transition/RewardDeltas.lean`); `getFlagIndexDeltas_reward`, `getFlagIndexDeltas_rewards_le` and the `processRewardsAndPenalties_measure_le` and `processRewardsAndPenalties_balanceSum_le` families (`Consensus/Proofs/Transition/EpochRewards.lean`); `processSlashings_balances_of_electra` (`Consensus/Proofs/Transition/EpochUpdates.lean`).
  `DirectSafety.mem_keysAt_epoch_of_within` is renamed `mem_keysAt_epoch_of_indexable` and takes `RegistryIndexable`.
  `preActivation_waiting` (`Consensus/Proofs/Transition/RegistryLifecycle.lean`) and `funding_active_le` (`Consensus/Proofs/DirectSafety/IntervalFunding.lean`) take `RegistryIndexable` in place of their hypothesis `fork < .glamsterdam`, and `stake_le_add_referenceLoss` drops that hypothesis, since it holds a run from genesis.
  Migration: a caller that holds `within : state.RegistryWithinLimit` passes `within.indexable`; a caller that held the fork bound passes `(state.validators.bound early).indexable`, or the `registryIndexable` field of the transition invariant of a run from genesis.

- In Lean, the steps that charge only execution gas have one proof for every relation of frames: `ChargeRules` (`Execution/Proofs/Evm/Call/ChargeSteps.lean`) holds a transitive relation that every static step with the same meter and error, every charge of execution gas, every write of transient storage and every log keep.
  `ChargeRules.stackOnlyStep_keeps` and the other family theorems give it for each such instruction.
  `surplusKept_chargeRules` and `MeterRules.toChargeRules` are its two instances; the theorems that remain in `SlotSurplusParts.lean` and `MeterSteps.lean` keep their statements.
  Gone from `SlotSurplusParts.lean`: `surplusKept_unaryOp`, `surplusKept_binaryOp`, `surplusKept_ternaryOp`, `surplusKept_popStep`, `surplusKept_pushN`, `surplusKept_dupN`, `surplusKept_swapN`, `surplusKept_dupnStep`, `surplusKept_swapnStep`, `surplusKept_exchangeStep`, `surplusKept_expStep`, `surplusKept_keccak256Step`, `surplusKept_readFrame`, `surplusKept_readNumber`, `surplusKept_jumpStep`, `surplusKept_jumpiStep`, `surplusKept_jumpdestStep`, `surplusKept_mloadStep`, `surplusKept_mstoreStep`, `surplusKept_mstore8Step`, `surplusKept_mcopyStep`, `surplusKept_calldataloadStep`, `surplusKept_copyToMemory`, `surplusKept_returndatacopyStep`, `surplusKept_haltWithOutput`, `surplusKept_blockhashStep`, `surplusKept_blobhashStep`, `surplusKept_balanceStep`, `surplusKept_extcodesizeStep`, `surplusKept_extcodecopyStep`, `surplusKept_extcodehashStep`, `surplusKept_tloadStep`, `surplusKept_tstoreStep`, `surplusKept_popTopics`, `surplusKept_logStep` and `running_haltWithOutput`.
  Gone from `MeterSteps.lean`: `MeterRules.popTopics_keeps`, `MeterRules.unaryOp_keeps`, `MeterRules.binaryOp_keeps`, `MeterRules.ternaryOp_keeps`, `MeterRules.popStep_keeps`, `MeterRules.pushN_keeps`, `MeterRules.dupN_keeps`, `MeterRules.swapN_keeps`, `MeterRules.dupnStep_keeps`, `MeterRules.swapnStep_keeps`, `MeterRules.exchangeStep_keeps`, `MeterRules.expStep_keeps`, `MeterRules.keccak256Step_keeps`, `MeterRules.stackOnlyStep_keeps`, `MeterRules.readFrame_keeps`, `MeterRules.readNumber_keeps`, `MeterRules.jumpStep_keeps`, `MeterRules.jumpiStep_keeps`, `MeterRules.jumpdestStep_keeps`, `MeterRules.controlFlowStep_keeps`, `MeterRules.mloadStep_keeps`, `MeterRules.mstoreStep_keeps`, `MeterRules.mstore8Step_keeps`, `MeterRules.mcopyStep_keeps`, `MeterRules.calldataloadStep_keeps`, `MeterRules.copyToMemory_keeps`, `MeterRules.returndatacopyStep_keeps`, `MeterRules.memoryDataStep_keeps`, `MeterRules.haltWithOutput_keeps`, `MeterRules.returnOpStep_keeps`, `MeterRules.blockhashStep_keeps`, `MeterRules.blobhashStep_keeps`, `MeterRules.environmentStep_keeps`, `MeterRules.balanceStep_keeps`, `MeterRules.extcodesizeStep_keeps`, `MeterRules.extcodecopyStep_keeps`, `MeterRules.extcodehashStep_keeps`, `MeterRules.accountStep_keeps`, `MeterRules.sloadStep_keeps`, `MeterRules.tloadStep_keeps`, `MeterRules.tstoreStep_keeps`, `MeterRules.transientStorageStep_keeps`, `MeterRules.logStep_keeps` and `MeterRules.logOpStep_keeps`.
  Migration: apply the theorem of `ChargeRules` with the same instruction to the instance, as in `surplusKept_chargeRules.unaryOp_keeps` for `surplusKept_unaryOp` and `rules.toChargeRules.stackOnlyStep_keeps` for `rules.stackOnlyStep_keeps`; for `running_haltWithOutput h`, use `(haltWithOutput_stops h).2`; for `MeterRules.returnOpStep_keeps`, take the relation from either disjunct of `rules.toChargeRules.returnOpStep_keeps`.

- In Lean, the batch checks of KZG openings and of cells read the Miller lines of their two fixed G2 points instead of computing them on each call ([#2479](https://github.com/ethereum/EthLib/issues/2479)).
  Every check returns the same value, and every theorem keeps its statement.
  - `Kzg.TrustedSetup` has three new fields of lines: `negSLines`, `cellSLines` and `negOneLines`.
    They default to the lines of `-[s]_2`, `[s^64]_2` and `-[1]_2` from the setup.
    The fields `negSLines_eq`, `cellSLines_eq` and `negOneLines_eq` state these equations.
  - `Kzg.generatorLines` holds the lines of `[1]_2`.
    `verifyKzgProofBatch` and `verifyCellKzgProofBatchImpl` call `pairingCheckLines`.
  - `pairingCheckLines_pair` (`Proofs/Bls/PairingMap.lean`) is new: the check of two pairs given the lines of their points is `pairingCheck` of the pairs.

- In Lean, the doubling step of the BLS12-381 Miller loop shares `X^2`, `Y^2`, `3 X^2` and `2 Y Z` between its line and the doubling of `T` ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  Every point, pairing and check over `Fp` returns the same value, and every theorem keeps its statement.
  - `G1.doubleOf` (`Cryptography/Bls/G1.lean`) is new: the `dbl-2009-l` doubling from the squares `A`, `B` and `E = 3 A`.
    `G1.double` calls it, so a proof that unfolds `double` now also unfolds `doubleOf`.
  - `doubleLine` (`Cryptography/Bls/Pairing.lean`) doubles `T` by `doubleOf`, unless `T` is at infinity, and its coefficient `c3` is the `Z` of `2T` times `Z^2`.

- In Lean, the Miller loop of BLS12-381 computes the lines of `Q` apart from their evaluation at `P`, and the KZG proof check computes the lines of its two G2 points once ([#2479](https://github.com/ethereum/EthLib/issues/2479)).
  Every pairing and check returns the same value, and every theorem about `pairing`, `pairingCheck` and the KZG checks keeps its statement.
  - `MillerLine` (`Cryptography/Bls/Pairing.lean`) holds the coefficients of a line, and `MillerLine.eval` multiplies by it at `P`.
    `doubleLine` and `addLine` replace `millerDouble` and `millerAdd`, and `MillerState` is gone.
  - `millerLinesFrom` and `millerLinesOf` list the lines of `Q`, one group per bit.
    `millerLines` and `millerSteps` take the remaining lines and the point `P` of each pair, and `millerSteps` no longer takes `s`.
  - `pairingLines` gives the lines of a point of `G2`, and `pairingCheckLines` checks pairs of a point and lines.
    `pairingCheck` runs it on the lines of its points.
  - `Kzg.TrustedSetup` has two new fields, `sLines` and `sLines_eq`, which default to the lines of `[s]_2`.
    `Kzg.negGeneratorLines` and `Kzg.verifyKzgProofLines` are new; `verifyKzgProofWith` and `verifyKzgProofImpl` call the latter.
  - `doubleLine_eval` and `addLine_eval` (`Proofs/Bls/MillerLoop.lean`) replace `millerDouble_snd` and `millerAdd_snd`.
    `finalExponentiation_millerDouble`, `finalExponentiation_millerAdd`, `millerSteps_succ`, `finalExponentiation_millerSteps` and `millerSteps_eq_prod` are restated on the lines.
  - In `Proofs/Bls/PairingMap.lean`, `map_doubleLine` and `map_addLine` replace `map_millerDouble` and `map_millerAdd`, and `millerPairMap` replaces `MillerState.map`.
    `map_millerLines` and `map_millerSteps` are restated on the lines; `MillerLine.map`, `MillerLine.map_eval`, `map_millerLinesFrom` and `map_millerLinesOf` are new.
  - `pairingCheck_eq_millerLoopAll` (`Proofs/Bls/PairingMap.lean`), `Kzg.verifyKzgProofWith_eq` and `Kzg.verifyKzgProofImpl_eq` (`Proofs/Kzg/Verify.lean`) are new.

- In Lean, the chain theorem charges the attestation rewards of an epoch only for active validators, at a bound that grows as the root of the budget, and those of each validator that leaves the active set once ([#2601](https://github.com/ethereum/EthLib/issues/2601)).
  So `chainConditions_mainnet` and the mainnet corollaries of `ChainRun.lean` cover 6,500 epochs, up from 995.
  - `BlockStep` (`Totality/ChainHolds.lean`) has two new fields: `departures`, a bound on what the blocks of the whole chain pay for the attestations of validators that leave the active set, and `cap`, a bound on what the attestations of one block can pay at the budget.
    `RunStart.afterChain` adds both to the supply, and `RunStart.potentialTop` adds `departures`.
  - `Preset.departureReward` is new: the weight of one leaving validator (`Preset.departureWeight`) over 448, rounded up.
  - `ChainCharge` and the bound of the supply and the potential count `departureReward` for each validator that left since the start of the chain (`departedSince`), and cap the weight of the flags at the rewards of one epoch plus `departureReward` for each validator that leaves at it (`departingAt`).
    `ChainCharge.le_top` takes that these shares fit `BlockStep.departures`.
  - `BlockStep.Covers.rewards` now covers `attestationWeightBound`; the new fields `departures` and `cap` cover the shares at the top of the registry load and `flagWeightBound`.
  - `BlockStep.mainnet` charges 6 ETH of attestation rewards an epoch, down from 70,315 ETH, with `departures` of 19 million ETH and a `cap` of 70,315 ETH.
    The binding condition is now `effectiveStart`, at 6,597 epochs.

- In Lean, the facts of a run and of a chain also carry that flags are set only at active validators ([#2601](https://github.com/ethereum/EthLib/issues/2601)).
  - `RunHolds` and `ChainHolds` (`Totality/Run.lean`, `Totality/ChainHolds.lean`) have a new field `flagged`: each validator with a participation flag set is active at the epoch of the flag (`FlagsActive`).
  - `FlagsActive.of_processUpgrades` (`Totality/FlagsActive.lean`) is new: the upgrades due at a slot keep it, for well-formed pending attestations.

- In Lean, the chain theorem derives its bound on the slashings from the supply potential, in place of an allowance of named validators ([#2601](https://github.com/ethereum/EthLib/issues/2601)).
  - `ChainSpend` (`Totality/ChainHolds.lean`) loses the field `slashings`, and `blockSpend` (`Totality/ChainBlock.lean`) no longer counts the validators that the slashings of a block name.
  - `BlockStep.whistle` is now a bound on the whistleblower rewards of the whole chain, and `BlockStep.slashed` is new: a bound on the rise of the slashed balances over the whole chain and one more block.
    `RunStart.afterChain` raises the supply by the first and the slashed balances by the second; `RunStart.spend` no longer reads the preset and the step.
  - `RunStart.potentialTop` and `RunStart.potentialTop_spend` are new: the top of the potential without the slashed balances, plus their rise, over a chain.
  - `BlockStep.Covers` loses `slashings`, `whistle` and `whistleRoom`, and gains `quotient` (each whistleblower quotient is at least 512), `whistle` and `slashed`, which ask the two bounds to cover that top and the slashings of one block.
  - `ChainCharge` is new: the whistleblower rewards and the rise of the slashed balances so far, with the supply and the potential within their bounds.
    `ChainHolds.rewarded` is replaced by `ChainHolds.charged`, which carries one; `ChainCharge.zero` and `ChainCharge.le_top` are new.
  - `RunBounded.raise` is new, `increment_pos` (`Totality/RunStep.lean`) is public, and `RunHolds.toChainHolds` and `RunHolds.toChainHolds_step` take that the effective balances are within the budget.
  - `sharedPotential_le_supply` (`Totality/PotentialEpochSteps.lean`), `slashedExcess_le_balanceSum` (`Totality/PotentialUpgrades.lean`), `upgradeNext_supply_le` and `processUpgrades_supply_le` (`Totality/RunUpgrades.lean`) and `altairWitness_effective` (`Totality/AltairWitness.lean`) are new.
  - `BlockStep.mainnet` has a whistle bound of 778,000 ETH and a slashed bound of 400 million ETH, and no allowance of named validators.
    `blockStep_covers_mainnet`, `chainConditions_mainnet` and the mainnet corollaries of `ChainRun.lean` cover 995 epochs, down from 1000.

- In Lean, the facts of a run and of a chain carry two invariants, for the bound on the slashed balances of a chain ([#2601](https://github.com/ethereum/EthLib/issues/2601)).
  - `RunHolds` and `ChainHolds` (`Totality/Run.lean`, `Totality/ChainHolds.lean`) have two new fields: `exiting`, each slashed validator has an assigned exit, and `queued`, the pending consolidations are sound.
  - `PendingConsolidationsSound` (`Transition/PendingConsolidations.lean`) is new: the pending consolidations are ordered at the current epoch, and each names two different validators, its target in the registry.
    `PendingApart` is now public.
    `PendingConsolidationsSound.processBlock`, `.advanceSlot` and `.processUpgrades` state that a block, a slot and the upgrades keep it, and `.invariant` gives `PendingConsolidationInvariant`.
  - `Internal.CapStep.processBlock`, `Internal.CapStep.advanceSlot` and `Internal.CapStep.processUpgrades` (`Transition/ValidatorStep.lean`) state that a block, a slot and the upgrades are cap steps.
  - `RunConditions` (`Totality/RunStep.lean`) has a new field `withdrawable`: the withdrawal delay is positive.

- In Lean, the chain theorem charges the deposits, the slashings and the load over the whole chain, not in each block ([#2601](https://github.com/ethereum/EthLib/issues/2601)).
  It also bounds the effective rise of a block by its deposits.
  So `chainConditions_mainnet` and the mainnet corollaries of `ChainRun.lean` cover 1000 epochs, up from 64, for a chain within the mainnet allowance.
  - `processBlock_effectiveBalanceSum_le_deposits` (`Totality/EffectiveBlock.lean`) states that a block raises the sum of the effective balances by at most the Gwei of its deposits and deposit requests.
    The supply bound already counts that Gwei, so `BlockStep.Covers` loses the field `ratio`, and `BlockStep.mainnet` charges a block 1 ETH of supply, down from 384 ETH.
    `effectiveBalanceSum_addValidatorToRegistry_le` and `effectiveBalanceSum_applyPendingDeposit_le` (`Totality/Supply.lean`) are now public.
  - `ChainSpend` (`Totality/ChainHolds.lean`) is new: the deposits, the named validators and the load that blocks spend.
    `blockSpend` (`Totality/ChainBlock.lean`) is what one block body spends.
  - `BlockStep` loses the fields `load` and `slashed`, and gains `whistle`, `allowance` and `reserve`.
    `RunStart.afterBlocks` no longer raises the load and the slashed balances.
    `BlockStep.spend`, `RunStart.spend` and `RunStart.chainTop` are new, with `BlockStep.spend_zero`, `BlockStep.spend_spend`, `RunStart.spend_zero`, `RunStart.spend_spend`, `RunStart.spend_afterChain` and `RunStart.chainTop_spend`.
  - `ChainConditions.run` reads the start at `RunStart.chainTop`; `ChainConditions.atSpend` and `ChainConditions.spend` are new.
  - `BlockStep.Covers` asks the reserve to cover the deposit, slashing and load limits of one block, and the whistle step to cover the whistleblower reward of a named validator.
    `Covers.supply` covers only the sync rewards, and `Covers.spend` is new.
  - `ChainReaches` has a new index, what its blocks spend.
    `ChainHolds.of_chainReaches`, `ChainHolds.of_stateTransitionAcross` and `processSlotsAcross_exists_ok_of_chain` take that it is within the allowance, and their conclusions move it into the start.
  - `BlockStep.mainnet` charges 384 ETH a block and 70,315 ETH an epoch, with an allowance of a million ETH of deposits, `2^16` named validators and a load rise of `2^24`.

- In Lean, the drift bound of the fast confirmation rule's pin no longer charges the deposits that the call's branch credits to the voters (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  The fall of a voter starts from its effective balance at the call's state, which already holds a deposit credited on the call's branch.
  Such a deposit can only lower the voter's floor, so the fall already counts it, and the charge for it was slack.
  `cV_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/BalanceBounds.lean`) loses the term of those deposits, and `budget_deposits` and `credDepR`, which charged them at weight three against the deposit queue, are removed.
  Before Electra the deposit queue charge is 0 and a deposit's amount has no bound, so that charge would be false there; the drift bound still assumes Electra.
  The reserve is unchanged.

- In Lean, the pin reserve of the fast confirmation rule charges block deposits before Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra a block deposit credits its key at once, with no churn, so it can top up any key, an exiting or exited one included.
  `pinTerms` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) now charges one deposit budget there, `MAX_DEPOSITS` deposits in each slot of the window counted at `MAX_EFFECTIVE_BALANCE`, in place of the deposit churn and the new-key terms.
  The budget enters the credits at eleven tenths, the attesters' excess increments, the whistleblower base and the cap charge of the gains.
  The deposit recipients per epoch are `SLOTS_PER_EPOCH * MAX_DEPOSITS` there, in the credited and rounded keys; `PinTerms` gains the field `depositRecipients`.
  The deposit queue charge `queueDep` is 0 before Electra.
  Each key whose exit the call reads, and each exited key that can be slashed, is charged at least its cap.
  A deposit's amount has no bound there, but it raises an effective balance by at most `MAX_EFFECTIVE_BALANCE`.
  On mainnet, with four epochs from the finalized block's state through the epoch after the call's, the budget is 65,536 ETH and the reserve grows by about 78,000 ETH, 0.24% of 32,000,000 ETH, plus the cap shortfall of the exiting keys.
  The reserve is unchanged from Electra on; the drift bound still assumes Electra.
  `PinDrift.Internal.creditUnits_eq` and `PinDrift.Internal.branchR_split` count `depositRecipients` in place of `MAX_PENDING_DEPOSITS_PER_EPOCH`; `PinDrift.Internal.depositRecipients_of_electra` gives it from Electra.

- In Lean, the pin reserve of the fast confirmation rule charges the exit queue of its fork before Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Before Electra the exit churn is a count of validators, the larger of `MIN_PER_EPOCH_CHURN_LIMIT` and the active count over `CHURN_LIMIT_QUOTIENT`, and each exit leaves with at most `MAX_EFFECTIVE_BALANCE`.
  There are no consolidations and no exit carry.
  So before Electra `pinTerms` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) charges per epoch the larger of 1 and the churn of a computed count bound, times `MAX_EFFECTIVE_BALANCE`, and no consolidation churn or exit carry.
  The count bound is the count path of the validators active or scheduled at the finalized block's state, over the epochs from that state to two past the call's epoch.
  With a count bound of 1,000,000 that is 15 exits of 32 ETH, 480 ETH per epoch.
  The reserve is unchanged from Electra on.
  The drift bound still assumes Electra.
  `PinDrift.Internal.charges_le_queueWindow_pre` (`PinDriftBound/ExitCharges.lean`) bounds the departures of a branch by that charge before Electra, without the drift bound's setting; the drift bound reads it once its setting starts at Altair.
  `pre_electra_charges_le_window` (`Consensus/Proofs/Transition/DepartureQueue/PreElectra.lean`) is now public.

- In Lean, the pin reserve of the fast confirmation rule charges each slashing on the call's branch by the increments that the fork's penalty can drop (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  From Bellatrix to Deneb the penalty is a thirty-second of the effective balance, so with the downward band a slashing can drop two increments, not one.
  `PinTerms.slashPenaltyAt` and `PinTerms.slashUnitsAt` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) give the largest penalty of a fork and those increments; `PinTerms` gains the fields `slashPenalty` and `slashUnits`, and `slashedR` counts each slashed key once per increment.
  On mainnet and minimal the reserve is unchanged from Electra, where one slashing drops one increment.
  The drift bound still assumes Electra; a later change of the same issue extends it to Altair.
  `PinPresetFacts` (`PinDriftBound/Band.lean`) states `slash`, `quotient` and `margin` for every fork, replaces `slashBand` by `slashGain`, `slashRound` and `whistleSlash`, and derives `PinDrift.Internal.PinPresetFacts.slashBand` from the definitions.
  In `PinDrift.Internal`, `slashR`, `slashW`, `whistleEnv`, `whistleSlack` and `newlySlashedWhistleReward` charge the fork's units, `slashedR_eq`, `slashR_le` and `slashW_add_downwardBand_le` state them, and `inducedR_le` drops its premise `slack`; `slashW_gain_lt`, `slashUnits_eq` and `slashPenalty_eq` are new.
  Migration: a caller that builds `PinPresetFacts` proves the new fields by `cases fork <;> decide`, as `PinPresetFacts.mainnet` does, and passes `.fusaka` to the fields that now take a fork.

- In Lean, what a run keeps of the registry holds at every fork, not only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `withdrawableKept_processRegistryUpdates` (`Consensus/Proofs/Transition/PendingConsolidations.lean`), `EpochStage.Edge.registryKept` and `Run.registryKept` (`Consensus/Proofs/Transition/RegistryKept.lean`) drop their premise `(electra : .pectra ≤ _)`.
  `PinDrift.Internal.slot_noSync` and `PinDrift.Internal.slot_syncDebit_zero` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/SeatDebits.lean`) drop it too.
  Migration: delete the Electra argument.

- In Lean, the quorum drift bound of the fast confirmation rule and the effective-balance bounds that it reads hold from Altair, not only from Electra (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `effectiveFall_le` (`Consensus/Proofs/Transition/EffectiveFall.lean`) drops its premise `(electra : .pectra ≤ P.fork)` and holds at every fork.
  `effectiveRise_le` (`EffectiveRise.lean`), `quorumDrift_le_quorumReserve` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumDriftBound.lean`) and `Execution.quorumDriftWithin` (`QuorumDrift.lean`) take `(altair : .altair ≤ _)` in place of `(electra : .pectra ≤ _)`, with the same position.
  `Execution.callInvariant_of_run`, `Execution.confirmedRoot_covers` (`ConfirmedCallStep.lean`) and `Execution.confirmedWalk_end_on_honest_heads` (`FastConfirmationSafety.lean`) take their quorum drift premise for `fork < .altair` in place of `fork < .pectra`; in `ConfirmedCallStep.lean` it is named `beforeAltair` in place of `beforeElectra`.
  Migration: delete the Electra argument of `effectiveFall_le`, and pass `Nat.le_trans (by decide : Fork.altair ≤ .pectra) electra` to the other three.
  For the endpoints, with `old` the former premise, pass `fun h => old (Nat.lt_of_lt_of_le h (by decide))`.

- In Lean, `Frame`, `Invariant` (`Consensus/Proofs/Transition/Invariants.lean`) and `UpgradeFrame` (`Consensus/Proofs/Transition/Upgrade.lean`) gain the field `registryIndexable`.
  A caller that builds one with the anonymous constructor adds it as the last field.
  `Frame.of_registry`, `Frame.of_validators` and `UpgradeFrame.of_carried` derive it, since they keep the registry.
  `delayed_slashing_bounds` (`Consensus/Proofs/DirectSafety/BalanceSources.lean`) and `processSlashings_balances_toNat_of_electra` (`Consensus/Proofs/Transition/EpochUpdates.lean`) take `RegistryIndexable` in place of `RegistryWithinLimit`.
  Migration: a caller that holds `within : state.RegistryWithinLimit` passes `within.indexable`.

- SSZ paths step into a container or a progressive container by field name, as the SSZ specification's paths do.
  `PathStep.field` (`Serialization/Ssz/Type/Paths.lean`) names a field, and a position on a struct names the field whose name its number spells.
  A name inside a sequence or a union is refused with `NOT_A_POSITION`, and an unknown field is reported with its name: `Err.noSuchField` carries a `String` in place of an ordinal.
  Every gindex statement of the consensus specification now names its fields, among them the light client gindices, the blob commitment gindices, the execution payload and block hash gindices, and the Gloas bid path; their values do not change.
  The light client lemmas `idxOf_executionPayload`, `idxOf_blockHash` and `idxOf_signedBid` become `idxOf?_executionPayload`, `idxOf?_blockHash` and `idxOf?_signedBid`.
  `compatible_named_field_index` is removed: `getGeneralizedIndex_stable` (`Serialization/Proofs/Ssz/Type/CompatiblePaths.lean`) states for every path that two compatible types (EIP-8016) select the same generalized index.
  In Python, a path takes a field name for a struct, and the fault message of an unknown field names it, as `noSuchField "c"`.

- In Lean, a block passes the one-confirmation check of the fast confirmation rule only when it is valid under optimistic sync.
  `Store.isOneConfirmed` (`Consensus/ForkChoice/FastConfirmation.lean`) takes an `OptimisticStore` and returns false when the pending node of the block is optimistic.
  `OptimisticStore.isPendingOptimistic` (`Consensus/ForkChoice/OptimisticSync.lean`) gives that status: from Bellatrix to Fulu the block itself, from Gloas the payload that its bid builds on.
  The rule can still keep, or start from, the stored, finalized or observed justified block without that check, as the specification does.
  `isConfirmedChainSafe`, `findLatestConfirmedDescendant`, `getLatestConfirmed` and `onFastConfirmation` take the optimistic store too.
  `isOneConfirmed_eq_ok_true_iff` (`Consensus/Proofs/ForkChoice/FastConfirmation/Indicators.lean`) states the status in its right side, and `exists_threshold_lt_of_isOneConfirmed` keeps the support and the threshold.
  A run of calls (`CallAt`, `CallObligations`) and a run of the honest model (`ConfirmingMoves.confirms`) read any optimistic store at each call.
  The Python binding does not change: the fork choice vectors run the rule with no optimistic block.

- In Lean, the frame of the call tracer for a CREATE or CREATE2 whose address collides names that address in its error, `.halt (.addressCollision address)`.
  It named the creator, while a creation transaction names the address that it targets.
  The text of `error` names no address, so the JSON answer does not change.
  `StepCharge.collision` (`Execution/Evm/Interpreter.lean`) takes the address of the creation, then the gas that the collision burns.
  `launchCreateUsing`, `genericCreateUsing` and `createStepUsing` (`Execution/Evm/Call/Create.lean`) give their handler the address and the gas of a collision.
  `createStepWithCharges` and `createInstructionWithCharges` give that pair too.
  `createStepWithCharges_collision` (`Execution/Proofs/Evm/Call/Create.lean`) states that the address is the one that the creation computes from the current account, its nonce, the salt and the init code.
  It also states that the address has code or a nonce.
  `stepWithCharges_collision` (`Execution/Proofs/Evm/Interpreter.lean`) states that a step that gives a collision ran CREATE or CREATE2.
  `skippedCreateFrame_of_collision` (`Execution/Proofs/Rpc/CallTracer.lean`) states the whole frame, with that address.
  `createStepUsing_eq_ok` (`Execution/Proofs/Evm/Call/Create.lean`) and `genericCreateUsing_eq_ok` (`Execution/Evm/Call/Create.lean`) state `createStep_eq_ok` and `genericCreate_eq_ok` for any handler.
  Migration: match `.collision address burned` where you matched `.collision burned`, and give a handler of a creation a pair `(address, burned)`.

- In Lean, the balances of a block and of a branch inside one epoch are read at every fork, not only from Electra.
  `Run.balanceCorrections_of_same_epoch` (`Consensus/Proofs/Transition/BranchLedger.lean`) and `Run.withdrawableKept_of_same_epoch` no longer take `.pectra ≤ y.fork`; their conclusions are unchanged.
  `BlockCredits.block_balances` (`Consensus/Proofs/Transition/BlockCredits.lean`) no longer takes `.pectra ≤ fork`.
  It names the deposit credits before Electra, at most `MAX_DEPOSITS` recipients each with its own deposit index, and states that before Altair no sync committee and no attestation credits a balance.
  Its counts of withdrawals and conversions now depend on the fork.
  `BlockLedger.ledger_processDeposit` (`Consensus/Proofs/Transition/BlockLedger.lean`) no longer takes `.pectra ≤ fork`; it gives one recipient and an amount at most that of the deposit, zero from Electra.
  `BlockLedger.lives_processDeposit` no longer takes `.pectra ≤ fork`.
  Migration: drop the fork argument; a caller of `ledger_processDeposit` or `block_balances` reads the new deposit terms, which are zero from Electra.

- In Lean, the fast confirmation endpoints derive `JustifiedPinned` from Electra up to Gloas, with `justifiedPinned_of_setting`.
  `Execution.callInvariant_of_run` and `Execution.confirmedRoot_covers` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCallStep.lean`) assume `JustifiedPinned` only outside `pectra ≤ fork < glamsterdam`.
  `Execution.confirmedWalk_end_on_honest_heads` (`Consensus/Proofs/ForkChoice/FastConfirmationSafety.lean`) assumes it only before Electra.
  From Electra up to Gloas, each takes instead `JustifiedPinned`, or `PinGuarded` within the limit and `PinPresetFacts` of the preset.
  `PinPresetFacts.mainnet` and `PinPresetFacts.minimal` prove the preset facts.
  The conclusions are unchanged.
  Migration: pass the proof of `JustifiedPinned` as a function of the fork condition, and after it the left alternative of the new premise, also as a function of the fork conditions.

- The Keccak and sponge proofs that served only the leanVM statement are removed.
  They proved that a verifier with Keccak-256 and duplexing calls keeps its random-oracle bound after an adversary of the permutation.
  They also proved that a store of the sponge graph finds the only rooted message of a length with a digest.
  In Lean, `Proofs/Sponge/Duplex/` (with `Seeded/`) is removed, with `Proofs/Sponge/MapGraph.lean`, `Proofs/Sponge/MapGraphReplay.lean` and `Proofs/Sponge/Replay.lean`.
  So are `Proofs/Hash/Keccak/Duplex.lean`, `Extract.lean`, `Transcript.lean`, `Unfold.lean` and `Verifier.lean`.
  Three modules that only these proofs used are removed too: `Proofs/Derandomization.lean`, `Proofs/DerivationTable.lean` and `Proofs/LoggedUntilBad.lean`.
  The functional correctness of Keccak against FIPS 202 stays, and so does the indifferentiability of the sponge and of Keccak-256 from a random oracle.
- In Lean, `MemberObligations` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCalls.lean`) assumes a weaker drift bound of the member's margin.
  `WindowMarginDriftNear` (`FastConfirmation/HistoricalStatements.lean`) replaces `WindowMarginDrift`.
  It asks the bound only of an up-to-date receiver whose head descends from the tested block's parent.
  The receiver's epoch is at most two epochs after the parent's, and the window starts at the slot after the parent.
  The old premise failed for far receivers under any excess read from the source alone, since later deposits raise a far window's weight by up to one activation churn per epoch.
  `ancestor_head_of_window_margin` (`FastConfirmation/HistoricalTransport.lean`) takes the receiver's up-to-date store as a new argument.
  Migration: pass `WindowMarginDriftNear` with the tested block's parent root and parent where `WindowMarginDrift` was passed, and narrow a proof of it with `WindowMarginDriftNear.of_le`.

- In Lean, `CallObligations` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCalls.lean`) no longer assumes the source reads of the later windows.
  `Execution.sourceWindowReadsAbove_of_sourceOnParentChain` (`FastConfirmation/ReceiverExits.lean`) derives them, or names a block collision between honest stores.
  It reads the call's source on the parent's chain, `CheckpointStakeCeiling` and `Preset.SeedLookaheadAtLeastThree`, which the endpoints already take.
  `SourceWindowReadsAbove` (`FastConfirmation/HistoricalStatements.lean`) replaces `SourceWindowReads`.
  It asks the reads only of receivers whose head descends from the parent, for the window that starts at the slot after the parent.
  The old premise could fail for a validator deposited after the source state and active in a far later window.
  Migration: drop the first conjunct of a proof of `CallObligations`.
  Pass `SourceWindowReadsAbove` with the tested block's parent root and parent where `SourceWindowReads` was passed.
- In Lean, `exitWindow` and `departure_charges_le_funded_window` (`Consensus/Proofs/DirectSafety/IntervalBounds.lean`) charge the Electra exit and consolidation churn only from where each queue opens at the reference state.
  `exitHorizon` and `consolidationHorizon` count those epochs; the old forms charged every epoch of the window, and the new bounds are smaller.
  `envelopeExcess` (`DirectSafety/WeakSubjectivity.lean`) reads `exitCarryExcess` in place of the scheduled exits and queue balances.
  Migration: a proof that unfolds `exitWindow` now meets `exitHorizon x high * MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT` and `consolidationHorizon x high * consolidationRate _` in place of the gated `driftHorizon` product.

- The signature aggregation interface is removed, with its proofs.
  The leanVM formalization, which used it, now lives in [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM).
  In Lean, `EthLib/Cryptography/Aggregation/Interface.lean`, `EthLib/Cryptography/Proofs/Aggregation/Correctness.lean` and `EthLib/Cryptography/Proofs/Aggregation/Unforgeability.lean` are removed, with the roots `Cryptography/Aggregation.lean` and `Proofs/Aggregation.lean` that gathered them.
  No binding or export used them.

- The VRF tree is removed, with its specification, its proofs and its bindings.
  The post-quantum work now lives in [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM).
  In Lean, `EthLib/Cryptography/Vrf/`, `EthLib/Cryptography/Proofs/Vrf/` and `EthLib/Cryptography/Exports/Vrf.lean` are removed, with their roots.
  In Python, the module `ethlib.cryptography.vrf`, the error `VrfError` and the native functions `vrf_verify`, `vrf_secret`, `vrf_evaluate` and `vrf_mix` are removed.
  The vectors under `tests/cryptography/vrf` are removed, with their entries in `tests/sources.toml` and `tests/generators.toml`.
  `Proofs/LogKeys.lean`, which only the VRF proofs used, is removed too.

- leanSPHINCS is removed, with its specification, its proofs and its bindings.
  The leanVM formalization, which used these modules, now lives in [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM).
  In Lean, `EthLib/Cryptography/Sphincs/`, `EthLib/Cryptography/Proofs/Sphincs/` and `EthLib/Cryptography/Exports/Sphincs.lean` are removed.
  In Python, the module `ethlib.cryptography.sphincs`, the error `SphincsError`, the native functions `sphincs_key_gen`, `sphincs_sign` and `sphincs_verify`, and the `SPHINCS_*` constants are removed.
  The vectors under `tests/cryptography/sphincs` are removed, with the leanVM pin of `tests/sources.toml` that they read.
  The proof shard `crypto-pq` of CI is removed, since no module is left in it.
  With both hash-based signatures gone, the modules that only they used are removed too.
  - The shared frame: `Cryptography/HashSig.lean` and `Cryptography/Wots.lean`, with their proofs `Proofs/HashSig.lean`, `Proofs/HashSig/`, `Proofs/Wots.lean` and `Proofs/Wots/`.
  - The generic strong-unforgeability game: `Proofs/SufCma.lean` and `Proofs/SufCma/`.
  - `Proofs/AllPathsSatisfy.lean`, `Proofs/QueryAvoidance.lean`, `Proofs/RandomOracleDisjoint.lean`, `Proofs/SupportSim.lean` and `Proofs/HashSig/CachedReads.lean`.
  - In Base, `Proofs/ByteOrder/Bits.lean` and `Proofs/Bytes/Equiv.lean`.

- leanXMSS is removed, with its specification, its proofs and its bindings.
  The leanVM formalization, which used these modules, now lives in [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM).
  In Lean, `EthLib/Cryptography/Xmss/`, `EthLib/Cryptography/Proofs/Xmss/` and `EthLib/Cryptography/Exports/Xmss.lean` are removed.
  So are four modules that only the XMSS proofs used: `Proofs/SufCmaMultiKey.lean`, `Proofs/SupportBind.lean`, `Proofs/Wots/AcceptedScan.lean` and `Proofs/Hash/Keccak/LastBlock.lean`.
  In Python, the module `ethlib.cryptography.xmss`, the error `XmssError`, the native functions `xmss_key_gen`, `xmss_sign`, `xmss_verify` and `xmss_signature_index`, and the `XMSS_*` constants are removed.
  The vectors under `tests/cryptography/xmss` are removed.
  The import rule that kept the XMSS and SPHINCS modules apart is removed with it, since one scheme is left.

- In Lean, `NetworkError` (`Execution/Transactions/Network.lean`) gains `blobsNotElided`, code 106, for a form of eth/72 that holds blobs.

- An eth session refuses to send a Transactions message that holds a blob transaction.
  The Networking section of EIP-4844 says that nodes must not automatically broadcast one.
  `execution.network.session` reports such a send as `refused`, where it reported `sent`.
  In Lean, `sendEth` (`Execution/Network/Session.lean`) reads the type of each transaction with `mayBroadcastWire` (`Execution/Network/Transactions.lean`).
  `mayBroadcastWhole` (`Execution/Network/Pool.lean`) and `mayBroadcastWire` both read the type through `mayBroadcastType`.

- `engine.get_inclusion_list` leaves out a candidate of type `0x03`, a blob transaction, or `0x06`, a frame transaction of EIP-8141.
  EIP-7805 at `edba685` skips both in step 2 of its check, and says the method should omit them; `bogota.md` asks the same for blob transactions.
  A skipped candidate takes no bytes, so a later one can still join the list.
  In Lean, `skippedByInclusionList` (`Engine/GetInclusionList.lean`) states the rule, and `not_skipped_of_getInclusionList` (`Engine/Proofs/GetInclusionList.lean`) states that no answer holds such a transaction.
  `selectInclusionList_of_valid` gains the hypothesis that no candidate is skipped.

- A JSON-RPC object without an identifier whose `params` is neither an array nor an object gets the error `-32600`.
  The response has the identifier `null`, alone or in a batch.
  Section 4.2 of JSON-RPC 2.0 asks for structured parameters, so such an object is no notification.
  It used to get no response.
  In Lean, `isNotification` (`Execution/Rpc/Methods.lean`) also reads the parameters.

- A falling answer of BlockHeaders that goes on past block 0 fails with `pastGenesis`, code 207, with the numbers of the two headers.
  It failed with `wrongNumber`, code 204, with 0 in place of an expected number, where none follows.
  In Lean, `HeadersError` (`Execution/Network/Blocks.lean`) gains `pastGenesis`.

- `execution.trie.verify_account_proof` rejects an answer or a slot with a key outside the `AccountProof` or `StorageProof` schema of execution-apis, which allow no other property.
  It raises `TrieError` code 0 with `answer: unknown key` or `slot: unknown key`, followed by the key, where it ignored that key.
  In Lean, `accountProofOfJson` and `storageProofOfJson` (`Execution/Rpc/Proof.lean`) reject such an object, where they accepted it.
  In Lean, `onlyKeys` moves from `Execution/Rpc/Simulate.lean` to `Serialization/JsonRpc.lean`, so its name is `EthLib.Serialization.JsonRpc.onlyKeys`.
  It and `hasOnly` both read `outsideField`, new in the same module, the first field whose name is none of the given names.

- `serialization.ssz.get_generalized_index` names the SSZ fault of a path that it cannot read, with the code of `Err`, where it raised code 0 with "path: no field".
  A field name that a container does not declare, or a position given for a field, is `noSuchField`, code 45; a name on a basic value is `noParts`, code 40; a name on another shape is `notAPosition`, code 22.
  These are the names that the ssz-specs release v0.2.0 gives these paths.

- The gossipsub router follows libp2p/specs at `dbb98ec`, where the gossipsub v1.1 fixes are merged.
  A received message is no longer forwarded back to the peer that sent it, as gossipsub v1.0 now says, so `networking.gossip.router.receive_rpc` leaves the sender out of `forward`.
  `ScoreParams` (`Networking/Gossip/Score.lean`) gains `behaviourPenaltyThreshold`: `P₇` is the square of the amount by which its counter exceeds it, and zero up to it.
  `score_antitone_behaviourPenalty` drops its hypothesis that the counter is not negative.
  A yamux Window Update with RST carries an error code in its length, so it no longer adds to a window.

- `history.decode_ere` refuses an ere file that holds history before the Merge but no total difficulties, with `EreError` code 25, `totalDifficultyMissing`.
  The ere document of eth-clients/e2store-format-specs at `09453d5` requires them in every block of such a file, and forbids them in a file without such history.
  A file holds such history when its first block other than block 0 has a nonzero difficulty, since the genesis block of a network that starts as proof of stake may carry one.
  An era-0 file of block 0 alone, of nonzero difficulty, is accepted with or without total difficulties.
  So an era-0 file of such a network with total difficulties now fails with `totalDifficultyAfterMerge`, code 20, where it was accepted.
  In Lean, `preMergeHistory` and `checkTotalDifficulties` (`Execution/History/Ere.lean`) state the rule, and `EreError` gains `totalDifficultyMissing`.

- Hoodi activates Glamsterdam at time 1797361944, the `amsterdamTime` of its genesis file at eth-clients/hoodi `615af5e` (`ChainConfig.hoodi`, `Base/ChainConfig.lean`).
  `chain.hoodi_active_fork` answers `glamsterdam` from that time, where it answered `bpo2`.

- `networking.snappy.compress` refuses an input of more than 2^32 - 1 bytes with `SnappyError` code 9, `inputTooLarge`, as the reference compressor of google/snappy does at the pinned commit.
  It used to write a block that decompression rejects.
  In Lean, `compressChecked` (`Networking/Snappy/Compress.lean`) is the checked compressor, and `SnappyError` gains `inputTooLarge`.

- The consensus layer reads every fork of the timeline from Phase 0 as the consensus fork in force at it, `Fork.consensus` (`Consensus/ForkSchedule.lean`).
  BPO1 to BPO5 read as Fusaka, and a fork of only the execution layer as the consensus fork before it.
  `Config.forkVersion` and `Fork.consensusVersion?` read through it, with the same values as before.
  `forkOf`, the fork reader of most consensus exports, returns that consensus fork, so those exports answer at `bpo1` to `bpo5` as at `fusaka`.
  So a block or a state named by a BPO fork runs as one of Fusaka, up to and across the fork epoch of Gloas, where it failed with `blockForkMismatch` or never upgraded.
  `consensus.upgrade_state` still refuses a BPO name, and a name before Phase 0 now fails with "no upgrade to" in place of "is not a fork of the beacon chain", both with code 0.
  `consensus.initialize_genesis` at `london`, a fork of only the execution layer after Phase 0, now gives the genesis state of Phase 0, where it failed with "no genesis at london".
  `stateTransitionAcross` (`Consensus/Transition/ForkBoundary.lean`) refuses a block whose fork is not a consensus fork, with `blockForkMismatch`.
  In Lean, `stateTransitionAcross_of_before` gains the condition that the fork is a consensus fork.

- The debug trace methods serve the call tracer of execution-apis, and `debug_traceCall` is new ([#5347](https://github.com/ethereum/EthLib/issues/5347)).
  A request with `tracer` set to `callTracer` used to fail with -32602, and now returns the call trace; `debug_traceCall` was an unknown method.
  In Lean, `traceConfig` (`Execution/Rpc/TraceView.lean`) reads a `TracerChoice`, and `ChainView.traceTransactionByHash` and `ChainView.traceBlockByParam` take one and return JSON.
  `traceBlock` and `traceTransactionAt` are now instances of `traceBlockWith` and `traceTransactionAtWith`, and `ChainView.prepareCall` of `prepareCallIn`.

- An observer of the interpreter, `RunObserver` (`Execution/Evm/Interpreter.lean`), was `StepObserver`, a function of a step.
  It is now a function of a `RunEvent`: a step as before, or the frame that ends a message that a step ran.
  An observer that ignores the new event, such as `fun _ => pure ()`, runs as before, and the opcode logger ignores it.
  `BodyObserver.ofSteps` is now `BodyObserver.ofRun`.
  In Lean, the observed-run theorems, such as `processTransactionWith_modify` and the `_map` theorems, take a record of events.
  The invariant theorems of the depth, such as `processTransactionWith_inv_of_depth_le`, take a hypothesis `ends` for the new event.

- Every export that reads a fork of the beacon chain by name now accepts `bpo3`, `bpo4` and `bpo5`, as it accepts `bpo2`.
  A BPO fork of EIP-7892 changes only blob parameters, so it holds the rules of the fork before it.
  Before, the consensus exports, such as `consensus.parameters`, and `enr.consensus_entries` failed on these names with code 0, and every other export accepted them.

- `POST /eth/v1/keystores` of the Keymanager API refuses slashing protection data whose genesis validators root is not that of the client's record.
  Each keystore that decrypts to a key not active then gets the status `error`, with the message "the slashing protection data is of another chain", and the call imports no key.
  Neither source states a rule on the root, so this is EthLib's reading of the schema of EIP-3076, which says that the root identifies the chain.
  In Lean, `importKeystore_eq_imported_iff` (`Consensus/Proofs/KeymanagerApi/LocalKeys.lean`) gains the condition `file.all state.protection.sameChain = true`.
  `Interchange.sameChain` (`Consensus/SlashingProtection.lean`) is new, and the import of a file alone, `Interchange.importChecked`, now tests the root through it.
  The new theorems are `Interchange.sameChain_iff`, `importKeystore_of_sameChain_eq_false`, `importAll_of_sameChain_eq_false`, `genesisValidatorsRoot_importKeystore`, `genesisValidatorsRoot_importAll` and `eq_of_importKeystores_of_genesisValidatorsRoot_ne`.

- An aggregate signature at the point at infinity now gives no aggregate to broadcast or include.
  Valid signatures of one message add up to that point when the keys of their signers do, and fast aggregate verification rejects such keys.
  `blsAggregateSignatures` (`Consensus/HonestValidator.lean`) is the aggregate of the validator guide, with none at that point.
  `getAggregateSignature` returns `Option BLSSignature`, and `computeOnChainAggregate` returns `Option (Attestation preset fork)`: none means that nothing is broadcast or included.
  `constructAggregate`, `constructAggregateOfSingleAttestations` and `constructSyncCommitteeContribution` fail with the new `ValidatorDutyError.aggregateAtInfinity`, code 14.
  `processSyncCommitteeContributions` gives the sync aggregate with no bit set and the point at infinity as its signature.
  In Python, `get_aggregate_signature` and `compute_on_chain_aggregate` return `None` at that point.
  In Lean, `fastAggregateVerify_getAggregateSignature`, `honestAttestation_exists_ok` and `honestSlotAggregate_exists_ok` assume that the honest signatures do not aggregate to that point, with the new `Signatures.Apart` (`Cryptography/Proofs/Bls/SignaturesCorrect.lean`).
  The fields `committeeKeys` and `slotKeys` of `ProposalConditions` (`Consensus/Proofs/LivenessBlock.lean`) assume the same of the honest signatures of each vote, at every fork for a committee; `sum_ne_zero_of_apart` derives the former sums of keys from them.
  `constructAggregate_spec`, `computeOnChainAggregate_spec`, `committeeBits_computeOnChainAggregate`, `processSyncCommitteeContributions_spec`, `exists_constructAggregate_eq_error_iff` and `exists_constructAggregateOfSingleAttestations_eq_error_iff` take or give the new forms; `computeOnChainAggregate_eq_ok_none` is new.
  `aggregateAttestation_internal_iff_faults_of_lt_electra`, `aggregateAttestation_internal_iff_faults_of_electra` and `produceSyncCommitteeContribution_internal_iff` gain the fault at infinity.

- A KZG input that the checks of a sidecar cannot read now rejects the sidecar, instead of failing with an error.
  `verifyDataColumnSidecarKzgProofs` and `verifyPartialDataColumnSidecarKzgProofs` (`Consensus/DataAvailability/Column.lean`) return `Bool`, and give false on such input.
  The gossip checks of a blob sidecar, of a column sidecar and of a partial column sidecar (`Consensus/Gossip/Sidecar.lean`) reject it with the reason of a failed proof, and from Fulu the data availability check of the fork choice gives false.
  In Python, `verify_data_column_sidecar_kzg_proofs` and `verify_partial_data_column_sidecar_kzg_proofs` return `False` on such input; an input that does not decode still raises.
  The theorems on these checks take their result as a `Bool`; `verifyDataColumnSidecarKzgProofs_of_size_ne`, `verifyPartialDataColumnSidecarKzgProofs_of_missing`, `blobSidecarProofs_of_error` and `blobSidecarProofs_of_invalid_commitment` state the new cases.

- The light client rules read a finalized genesis block by the root zero or by the empty header, not by the genesis slot.
  `validateFinality` (`Consensus/LightClient/Sync.lean`) reads the root zero for the empty finalized header, and checks any other header as valid for its fork.
  `createLightClientUpdate` (`Consensus/LightClient/FullNode.lean`) gives the header of the finalized block unless the finalized root is zero, and then needs that block at the genesis slot.
  From Gloas, `rebuildLcExecutionRoot` takes whether the header is the empty one, in place of its slot.
  `validateFinality_proves` and the theorems built on it state the leaf by the empty header; `validateFinality_beacon_of_genesis` is removed: a finalized header at the genesis slot can now differ from the empty header.
  For two empty headers, `LightClientHeader.beacon_eq_of_sameSszValue` gives one beacon header.
  `FinalityClaim` (`Consensus/Proofs/LightClient/FinalityRandomOracle.lean`) carries whether each header is the empty one, and the leaf of the experiment reads that flag.

- In Lean, `effectiveKept_refl` and `effectiveKept_trans` are renamed `EffectiveKept.refl` and `EffectiveKept.trans` (`Consensus/Proofs/Transition/EffectiveKept.lean`), in the namespace of the relation, so that `one.trans two grows` reads.
  Their statements do not change.

- `AnyLightClientUpdate`, an update with its fork, moves from `EthLib.Consensus.BeaconApi` to `EthLib.Consensus` (`Consensus/LightClient/FullNode.lean`), since the best updates of a full node now use it.

- `bestUpdatesByPeriod` and `recordBestUpdate` take a `Config` and `AnyLightClientUpdate`s, and return `Except LightClientError`, since an upgrade for a comparison can fail.
  Their theorems move from `Consensus/Proofs/LightClient/FullNode.lean` to `Consensus/Proofs/LightClient/BestUpdates.lean`, and take the success of `bestUpdatesByPeriod` as a hypothesis.
  `bestUpdatesByPeriod_not_better` now states that no counted candidate has a higher `updateRank`; `bestUpdatesByPeriod_not_isBetterUpdate` gives the former form for a candidate of the same fork.

- `TopicScoreParams` (`Networking/Gossip/Score.lean`) has the new field `meshMessageDeliveriesWindow`, the window of near-first deliveries in milliseconds.

- Each step of the gossipsub router (`Networking/Gossip/Router.lean`) now names the events of the peer score that it saw.
  They are in the new field `events` of `Out`, each with its peer, and of the new type `ScoreEvent`.
  A peer joins or leaves a mesh, delivers the first or a repeated message of an ID on a joined topic, or sends a GRAFT within its backoff.
  `receiveMessage` takes the sender, and `receivePrune` folds over the state and the events so far.
  `join_out` and `leave_out` (`Networking/Proofs/Gossip/Membership.lean`) now state the events of the mesh too.
  `receiveRpc_events_src` (`Networking/Proofs/Gossip/Router.lean`) shows that an RPC names only events of its sender.
  `receiveRpc_graft_event` and `receiveRpc_prune_event` show that it names each change of a mesh, and `receiveRpc_first_event` each first delivery of a new ID on a joined topic.
  `receiveRpc_graft_penalty` shows that it names a GRAFT for a joined topic within the backoff, from a sender neither explicit nor graylisted, for a penalty.
  `heartbeat_graft_event` and `heartbeat_prune_event` (`Networking/Proofs/Gossip/Heartbeat.lean`) cover the heartbeat.
  It names every peer that it adds to a mesh or removes from the mesh of a joined topic.
  In Python, `Out` has the field `events`, and the type `ScoreEvent` (`ethlib.networking.gossip.router`).

- `isWithinWeakSubjectivityPeriod` (`Consensus/WeakSubjectivity.lean`) now accepts the state at the checkpoint when that state is at the first slot of the epoch.
  Such a state does not hold the root of its own slot yet, so the check failed for it before.
  `checkpointBlockRoot` gives the root that the check compares: from the latest block header at the first slot, and from the buffer of block roots after it.
  The check now compares the epoch first, so a state at another epoch fails with `epochMismatch`, even when its block roots do not match.
  `WeakSubjectivityError` has the new constructor `ssz`, with code 6, for a root that cannot be computed.
  `isWithinWeakSubjectivityPeriod_eq_ok_iff` (`Consensus/Proofs/WeakSubjectivity.lean`) now states the root through `checkpointBlockRoot`; `isWithinWeakSubjectivityPeriod_eq_ok_iff_of_lt` keeps the old form after the first slot.
  `isWithinWeakSubjectivityPeriod_of_stateTransition` and `isWithinWeakSubjectivityPeriod_of_processSlots` (`Consensus/Proofs/Transition/WeakSubjectivityCheckpoint.lean`) accept the post state of a block at the first slot and a state at an empty first slot, each with the root of its checkpoint block.

- The gossipsub router now honours IDONTWANT: when `receiveRpc` (`Networking/Gossip/Router.lean`) relays a message, it skips each peer that sent an IDONTWANT for its ID.
  The IDONTWANT counts when it came in an earlier RPC that the graylist did not drop, within the cap `maxIDontWantMessages` and the lifetime of the seen cache.
  `ClientChoices` has the new field `maxIDontWantMessages`, and `RouterState` and `GossipCounts` the new fields `dontSend` and `idontwants`.
  In Python, `ClientChoices` requires `max_idontwant_messages`; zero keeps the earlier behaviour of ignoring every IDONTWANT.

- In Lean, HMAC and PBKDF2 take the hash as an argument, a `Hmac.HashFunction` with its block size, output size and input bound.
  Its fields also state that an output fits in a block, and that the hash admits a block followed by an output.
  `Hmac.mac` and `Pbkdf2.derive` are the generic forms; `Hmac.hmac`, `Hmac.hmac32` and `Pbkdf2.pbkdf2` keep their names and meanings as the SHA-256 instances.
  `Hmac.blockKey` and the PBKDF2 steps `prf`, `iterate`, `block` and `blocks` take the hash first, and so do `blockKey_of_le`, `blockKey_of_lt`, `blockKey_append_zeros` and `blocks_size`.
  `blockKey_size` takes the hash in place of its hypothesis that the output fits in a block.
  `Padding.pad` and `Padding.paddingZeros` (`Cryptography/Hash/Padding.lean`) take the block size and the size of the length field first, and the padding theorems take both.
  The round-constant checks of SHA-256 moved to `Cryptography/Proofs/Hash/PrimeRoots.lean`, with the number of fractional bits as an argument.

- In Lean, the five digits of an era in the name of a file moved from `EthLib.Consensus.History.eraDigits` to `EthLib.Serialization.E2store.eraDigits`, which era and ere files share.

- Before Amsterdam, the `traceTransfers` logs of `eth_simulateV1` include a move of ether from an account to itself, by a transaction, a call or SELFDESTRUCT, since the notes of `eth_simulateV1` list no such exception; only EIP-7708 skips it, from Amsterdam.
  A CALLCODE with value logs nothing, since its value stays with the current account; the notes are silent on it, so this is EthLib's choice.
  In Lean, `Message` (`Execution/Evm/Machine/Frame.lean`) gains the field `isCallCode`, false by default, which `callMessage` sets for CALLCODE.
  `pushSimulatedTransferLog` (`Execution/Evm/TransferLog.lean`) takes a last argument `callCode`, and so does `pushSimulatedTransferLog_of_glamsterdam` (`Execution/Proofs/Evm/Call/TransferLog.lean`).
  `pushSimulatedTransferLog_of_lt` drops its hypothesis that the sender is not the recipient, and states the case of a move that is not by CALLCODE.
  `pushSimulatedTransferLog_eq_self` is removed: `pushSimulatedTransferLog_of_zero` gives a move of 0 wei, and `pushSimulatedTransferLog_of_callCode` a move by CALLCODE.

- From Fusaka to BPO5, `eth_simulateV1` without validation lifts the cap at `2^24` of EIP-7825 on the gas limit of a call.
  A call that named more gas got `-32602`, and a call without gas got at most `2^24`.
  A call that names more gas now runs with it, and a call without gas gets the gas that its block has left; this is EthLib's reading, since the notes lift a cap at `2^24` only from Amsterdam.
  With validation, the cap and the default of at most `2^24` stay, as in a real block.
  In Lean, `validateTransaction` (`Execution/Transactions/Validity.lean`) skips that cap when `lifted.gasCap` holds, and `defaultCallGas` (`Execution/Rpc/Simulate/Blocks.lean`) caps the default at `2^24` only with validation.
  `validateTransaction_of_gasCap` (`Execution/Proofs/Transactions/Validity.lean`) shows that before Glamsterdam rules that keep the caps give the check of a real block, and `validateTransaction_gas_le_of_gasCap` that they keep the cap of EIP-7825.

- From Deneb, a remote signer signs a voluntary exit at the Capella fork version (EIP-7044), whatever versions its fork info carries.
  A fork info is from Deneb on when its fork epoch is at least `DENEB_FORK_EPOCH`; before that, an exit keeps the version that its fork info gives at the epoch of the exit.
  Before, a request with the fork of a chain from Deneb on got a root that the chain rejects.
  Now it gets the root that the chain checks, and a request that also sends a root computed at the version of its fork info gets 400.
  In Lean, `exitForkVersion` (`Consensus/RemoteSigningApi/SigningRoot.lean`) gives that version, and `requestDomain` signs an exit at it.
  `voluntaryExitDomain_of_requestSigningRoot` (`Consensus/Proofs/RemoteSigningApi/SigningRoot.lean`) takes its version hypothesis on `exitForkVersion`, in place of the version that the fork info gives at the epoch of the exit.
  `exitForkVersion_ofState` meets that hypothesis for the fork info of the state, and `exitForkVersion_of_capella` gives the Capella version for a fork info whose version at the epoch of the exit is that of Capella.

- `eth_simulateV1` rejects a block whose number or time is at or above `2^64`, the bound of a 64-bit override.
  The code is `-38020` for a number and `-38021` for a time.
  A time override of `2^64 - 1` followed by a block without a time was accepted, with a time past `2^64 - 1`.
  A request reaches such a number only through a gap of about `2^64` blocks, which the limit of blocks rejects first with `-38026`.
  In Lean, `checkOrder` (`Execution/Rpc/Simulate.lean`) checks both bounds.
  `checkOrder_planBlocks_of_none` (`Execution/Proofs/Rpc/Simulate.lean`) takes the facts that the last number and the last time stay below `2^64`, and `checkOrder_planBlocks_iff` adds the bound to its right side.
  `lt_two_pow_of_checkOrder`, `checkOrder_error_code` and `checkOrder_error_of_two_pow_le` state the bound and the codes, and `planSimulate_lt_two_pow` (`Execution/Proofs/Rpc/SimulateBlocks.lean`) the bound of each block of the request in a plan.

- The `refund` of each entry of an opcode trace holds the refund of the EIP-7702 authorizations, as the counter of the transaction does in `opcode-tracer.yaml` of execution-apis at `32fae20` (closes [#5341](https://github.com/ethereum/EthLib/issues/5341)).
  In Lean, `Rpc.Tracer` (`Execution/Rpc/Trace.lean`) gains the field `authorized`, which `Tracer.authorize` sets and `Tracer.record` keeps (`record_authorized`, `Execution/Proofs/Rpc/Trace.lean`).
  `processMessageCallWith`, `runTransactionWith` and `processTransactionWith` (`Execution/Transactions/Process.lean`) take a last argument `authorized`, which sees that refund before the first frame runs; by default it does nothing.
  `processMessageCallWith_modify`, `runTransactionWith_modify`, `processTransactionWith_modify` and the three `_map` theorems (`Execution/Proofs/Transactions/Observe.lean`) take the record of that refund, and the `_map` theorems a map fact for it.
  `processTransactionWith_inv_of_depth_le`, `processTransactionWith_inv_of_gasAtDepth` and `processTransactionWith_inv_of_fusaka` (`Execution/Proofs/Transactions/Depth.lean`) take that record and the fact that it keeps the invariant.
  Migration: a caller with no record of the refund passes `fun _ s => s`, with `fun _ _ => rfl` for the map fact or `fun _ _ h => h` for the invariant fact; the run then unfolds to the run with the default argument.
  The lines of EIP-3155 come from the same trace, so their `refund` holds that refund too.

- In Lean, `Frame`, `Invariant` (`Consensus/Proofs/Transition/Invariants.lean`) and `UpgradeFrame` (`Consensus/Proofs/Transition/Upgrade.lean`) gain the field `partialWithdrawalsInside`.
  A caller that builds one with the anonymous constructor adds it as the last field.
  A write of an arbitrary queue of partial withdrawals no longer forms a frame.
  `Frame.of_registry` takes the fact that the step keeps `PartialWithdrawalsInside` after the two facts on the sweeps.
  `UpgradeFrame.of_carried` takes a last argument for the queue from Electra.
  That argument says the upgrade carries the entries of the queue, or leaves it empty when the fork before is earlier.
  `EpochFrameLaws.requestPartialWithdrawal` and `frame_requestPartialWithdrawal` take the fact that the index of the request is below the size of the registry, just before the computation.
  Migration: a caller that holds the `WithdrawalAccepted` of the request passes `accepted.lt_size`.

- `SubmitBlockRequest.servable` (`Consensus/RelayApi.lean`) now takes a proof that the fork is in Bellatrix to Fulu, as `SubmitBlockRequest.bid` does.
  So it no longer answers at forks where the relay rules do not apply.
  `servable_of_lt_deneb`, `servable_iff`, `servable_proposerFeeRecipient` and `servable_payloadFeeRecipient` (`Consensus/Proofs/RelayApi.lean`) take that proof too.

- `SubmitBlockRequest.servable` (`Consensus/RelayApi.lean`) now takes the proposer's registration, and checks the bid value against the payment to its fee recipient, as [ethereum/builder-specs#197](https://github.com/ethereum/builder-specs/pull/197) says.
  It read the proposer's fee recipient of the bid trace, which the builder writes.
  `SubmitBlockRequest.servable_iff` and `servable_of_lt_deneb` (`Consensus/Proofs/RelayApi.lean`) take the registration, and `servable_proposerFeeRecipient` and `servable_payloadFeeRecipient` show that neither address of the submission changes the answer.

- From Gloas, a proposer validates a fetched bid as the Builder API now asks ([ethereum/builder-specs#198](https://github.com/ethereum/builder-specs/pull/198), [#199](https://github.com/ethereum/builder-specs/pull/199), [#200](https://github.com/ethereum/builder-specs/pull/200), [#201](https://github.com/ethereum/builder-specs/pull/201)).
  `BuilderApi.validateBid` now takes the proposer's fork choice store, the parent hash that the proposer requested, its preferences by proposal slot and dependent root, and the execution requests of the parent payload, and no longer takes a fee recipient.
  It reads the preferences under the dependent root of the epoch of the bid, on the chain of the parent root of the bid, and checks the fee recipient and the gas limit target against them.
  The bid must build on the requested parent hash, not on either parent of the state.
  On the parent with its payload, it is refused when the requests of that payload ask its builder to exit from the builder's own address.
  The signature is now a rule like the others: `validateBid` returns `Except ValidateBidError Unit`, and a signature that does not verify gives `badSignature`.
  `ValidateBidError` gains `unknownPreferences`, `parentExitsBuilder` and `badSignature`, `wrongParentHash` gives the requested hash and that of the bid, and `fault` carries a `ForkChoiceError`.
  `BuilderApi.isEligibleForBidGloas` takes the builder's store and its preferences by slot and dependent root, on the chain of the requested parent root, and fails with a `ForkChoiceError`.
  `ExecutionRequests.exitsBuilder` (`Consensus/Gossip/Bid.lean`) is the exit check that the gossip rule of a bid and the proposer now share.
  `validateBid_ok_true_iff` becomes `validateBid_ok_iff` (`Consensus/Proofs/BuilderApi/GloasBid.lean`), with one conjunct per rule; `validateBid_unknownPreferences`, `validateBid_wrongParentHash`, `validateBid_parentExitsBuilder` and `validateBid_badSignature` state each new refusal.
  `pendingPayment_of_validateBid` (`Consensus/Proofs/BuilderApi/GloasFlow.lean`) now pays the fee recipient of the preferences that the check read.
  The Python bindings `consensus.validate_bid` and `consensus.is_eligible_for_bid_gloas` take a fork choice case that builds the store, raise `ForkChoiceError`, and name the new refusals `unknown_preferences`, `parent_exits_builder` and `bad_signature`.
  The pinned Builder API source moves from `92855c7` to `4dc458e`.

- From Gloas, a proposer refuses a fetched bid whose builder is not a payload builder, as the Builder API now requires ([ethereum/builder-specs#196](https://github.com/ethereum/builder-specs/pull/196)).
  It also refuses a bid with more commitments than the blob limit of the blob schedule at the current epoch.
  `BuilderApi.ValidateBidError` gains `notPayloadBuilder`, which gives the builder index and its version, and `tooManyBlobCommitments`, which gives the count and the limit.
  `BuilderApi.validateBid` checks both right after the builder is active.
  `BuilderApi.validateBid_ok_true_iff` (`Consensus/Proofs/BuilderApi/GloasBid.lean`) gains the two conjuncts, and `validateBid_notPayloadBuilder` and `validateBid_tooManyBlobCommitments` state each refusal.
  The Python binding `consensus.validate_bid` names the new refusals `not_payload_builder` and `too_many_blob_commitments`.
  From Fulu, the proofs of a Builder API blobs bundle are bounded by `CELLS_PER_EXT_BLOB * MAX_BLOB_COMMITMENTS_PER_BLOCK`, as [ethereum/builder-specs#195](https://github.com/ethereum/builder-specs/pull/195) sets.
  The bound was `FIELD_ELEMENTS_PER_EXT_BLOB * MAX_BLOB_COMMITMENTS_PER_BLOCK`, so the root of every such bundle changes, and a bundle with more proofs is rejected.
  The pinned Builder API source moves from `bbd815e` to `92855c7`.

- In Lean, `ConsolidationRun` (`Consensus/Proofs/Transition/Requests.lean`) replaces its fields `epoch`, `rest` and `churned` by one field `churn : ConsolidationChurnRun config state electra source.effectiveBalance`.
  `withdrawalOk` reads the exit epoch as `churn.epoch`.
  `writtenOk` writes the source into `churn.result.1`, the state that the consolidation churn returns.
  So a fork that adds a write to the consolidation churn changes `ConsolidationChurnRun.result` (`Consensus/Proofs/Churn.lean`), and `ConsolidationRun` follows it with no edit to its fields ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `ConsolidationRun.churned` is now a theorem: the consolidation churn of the run returns `run.churn.result`.
  Migration: read `run.churn.epoch` where a caller read `run.epoch`, and `run.churn.left` where it read `run.rest`.
  A caller that reads `run.churned` keeps working, since the theorem has the name and the meaning of the old field.
  Its type is stated through `run.churn.result`, which unfolds to the old pair.
  A caller that builds a `ConsolidationRun` with the anonymous constructor passes the churn run first.
  The withdrawable epoch, the written state, the queue and the three facts follow.

- The message expansion of RFC 9380 §5.3.1 rejects an empty domain separation tag, since [RFC 9380 §3.1](https://www.rfc-editor.org/rfc/rfc9380#section-3.1) requires a tag of nonzero length.
  `bls.expand_message_xmd` and `bls.hash_to_g2` raise `BlsError` with the message `expand_message_xmd empty DST` and the new code 17.
  In Lean, `HashToCurve.expandMessageXmd` returns the new error `BlsError.expandMessageEmptyDst`, and `expandMessageXmd_of_size_eq_zero` and `hashToG2_of_size_eq_zero` (`Cryptography/Proofs/Bls/HashToCurveValidity.lean`) state the rejection.
  The model `Spec.expandMessageXmd` (`Cryptography/Proofs/Bls/ExpandMessage.lean`) rejects the empty tag too.
  With an empty tag, `Signatures.coreSign` fails, and `coreVerify` and `coreAggregateVerify` return `false`.
  The theorems that the hash to `G2` succeeds take the hypothesis `dst.size ≠ 0`: `hashToFieldFp2_two_ok`, `hashToG2_total`, `hashToG2_total_inSubgroup`, `hashToG2_eq_affine`, `hashToG2_toAffine_eq_affine`, `coreSign_ok` and `coreVerify_coreSign`.
  `hashRepWith`, `hashRepWith_spec`, `hashPointWith` and `byteVerify_hashPointWith` (`Cryptography/Proofs/Bls/Security/Refinement.lean`) take it after the tag.
  `Signatures.DST_size_ne_zero` and `Signatures.POP_DST_size_ne_zero` (`Cryptography/Proofs/Bls/Signatures.lean`) discharge it for the two tags of the ciphersuite.
  Migration: pass `DST_size_ne_zero` or `POP_DST_size_ne_zero` after the tag, or a proof that your tag is not empty.

- An error of the execution JSON-RPC API carries `data` only where execution-apis declares it, as its error groups require at `32fae20` ([execution-apis#967](https://github.com/ethereum/execution-apis/pull/967)).
  Only the revert, code 3, keeps its data, the output of the revert.
  Every other error puts its detail in its message, after the message of its code, such as `Invalid params: missing parameter`.
  The Engine API keeps its `null` data.
  In Lean, `ErrorCode.toRpcError` (`Execution/Rpc/Errors.lean`) takes the detail as a string, where it took the data as JSON.
  The errors of the Python readers keep the reason alone as their message.

- In Lean, the bounds on the number of points of the curves and twists of BLS12-381, alt_bn128 and secp256k1 now come from one bound for every short Weierstrass curve over a finite field (`ShortWeierstrass.natCard_point_le`, in `Cryptography/Proofs/ShortWeierstrass.lean`).
  The bound over `ZMod p` follows from it, so `ShortWeierstrass.card_point_le` no longer takes the hypothesis that `p` is odd.
  The instance that the points over a finite field are finite replaces the one over `ZMod p`.
  The point codes that only those proofs read are removed: `chosenY`, `pointCode` and `pointCode_injective` of `Bls.G1` and of `Bls.G2`, and `Fp2.sign`, `Fp2.sign_neg`, `Point2.pointCode` and `Point2.pointCode_injective` of `AltBn128`.

- The opcode trace of the debug methods and the lines of EIP-3155 follow `opcode-tracer.yaml` of execution-apis at `32fae20` ([execution-apis#986](https://github.com/ethereum/execution-apis/pull/986)).
  A step that halts its frame exceptionally has a `gasCost` of 0, where it had all the gas left.
  A CREATE or CREATE2 leaves out of its `gasCost` the gas that it passes on to its initcode.
  On an address collision, it also leaves out the initcode gas that the collision burns.
  A call that starts no message, for its value or its depth, counts in its `gasCost` the gas that it would pass on, without the stipend.
  A byte that is no opcode at the fork is named `opcode 0x<byte> not defined`, and only `0xfe` is `INVALID`.
  In Lean, `mnemonicOf` (`Execution/Rpc/Trace.lean`) takes the byte of the opcode after the fork.
  In Lean, `launchCreateUsing`, `genericCreateUsing` and `createStepUsing` (`Execution/Evm/Call/Create.lean`) give the step and the gas that a collision burns to a handler.
  `launchCreate`, `genericCreate` and `createStep` apply them, so a proof that unfolds one of these also unfolds its counterpart.
  `createStepWithCharges` and `createInstructionWithCharges` give the step with that gas.
  In Lean, `stepWithCharges` (`Execution/Evm/Interpreter.lean`) gives a `StepCharge` where it gave a `CallCharge`.
  A `StepCharge` holds the charges of a call, or the gas that a colliding creation burns.
  `stepWithCharges_charge` (`Execution/Proofs/Evm/Interpreter.lean`) now takes the charges of a call.
  In `Execution/Rpc/Trace.lean`, `returnedGas` is removed.
  There, `returnedCallGas` gives the grant and stipend of a call that starts no message, and `collisionGas` the gas that a colliding creation burns.

- In Lean, `accountCode_error` (`Execution/Proofs/Evm/OpTables/FailsState.lean`) is removed.
  It stated that a failed read of the code of an account aborts the run, as `aborts_of_accountCode` did in `Execution/Proofs/Evm/Call/Reads.lean`.
  `aborts_of_accountCode` keeps its statement and now sits in `Execution/Proofs/Evm/Instructions/AccountData.lean`, which `FailsState.lean` now imports.
  Migration: cite `aborts_of_accountCode` in place of `accountCode_error`.

- In Lean, two theorems that no proof calls are removed ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `frame_processExecutionPayload` (`Consensus/Proofs/Transition/Invariants.lean`) and `randaoMixes_processExecutionPayload` (`Transition/PayloadInputs.lean`) each stated a fact of the payload step before Gloas.
  `processExecutionPayload_ok` (`Consensus/Proofs/Transition/Execution.lean`) states the state after that step as the state before with a new latest payload header.
  Migration: for the payload step, substitute the state after it with `obtain ⟨_, _, _, rfl⟩ := processExecutionPayload_ok computed`.
  Then cite `BlockFrame.of_validators ⟨rfl, rfl⟩` (`Invariants.lean`) for the frame, or `rfl` for the RANDAO mixes.
  For the whole execution part of a block, cite `frame_processBlockExecution` (`Invariants.lean`) or `randaoMixes_processBlockExecution` (`PayloadInputs.lean`).
  `Invariants.lean` no longer imports `Consensus/Proofs/Transition/Execution.lean`, so a caller that used the lemmas of `Execution.lean` through it imports that file directly.

- In Lean, `computeExitEpochAndUpdateChurn_first` and `computeConsolidationEpochAndUpdateChurn_first` (`Consensus/Proofs/Churn.lean`) no longer take the first epoch of the exit and its fact as arguments.
  Each one reads the bound from the successful step alone.
  Its first conjunct now states that bound on natural numbers.
  The bound is that the current epoch plus one plus the seed lookahead is at most the epoch that the step returns.
  Its second conjunct is unchanged.
  7 proofs, at 8 call sites, obtained a run of the churn only to pass its first epoch to these theorems.
  They now cite them on the step alone ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: drop the first argument.
  A caller that needs `firstEpoch ≤ epoch` gets it from `UInt64.le_iff_toNat_le`, the new first conjunct, the value that `computeActivationExitEpoch_ok_iff` (`Consensus/Proofs/Time.lean`) gives to `firstEpoch`, and `omega`.

- In Lean, `processOperations_folds_of` (`Consensus/Proofs/Transition/Invariants.lean`) no longer takes the hypothesis `_payload` for a payload attestation ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  A payload attestation keeps the state, so the proof does not use that hypothesis.
  Migration: delete the argument for a payload attestation, the last one before the hypothesis that the operations succeed.
  A caller that passes it by name as `_payload` deletes that named argument.

- In Lean, `applyPendingDeposit_cases` (`Consensus/Proofs/Transition/Operations.lean`) also gives, when the deposit adds a validator, that the deposit check accepts it.
  That case is now `(fresh ∧ accepted) ∧ added`, so a caller that names the fresh key matches `⟨⟨fresh, -⟩, added⟩`.
  `applyDeposit_cases` gives, from Electra, the proof of Electra as a witness, the accepted check when the deposit adds a validator, and the queue with the deposit at its end.
  A caller that matched `⟨_, _, _, rfl | added, rfl⟩` matches `⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩`.

- In Lean, `Frame`, `Invariant` (`Consensus/Proofs/Transition/Invariants.lean`) and `UpgradeFrame` (`Consensus/Proofs/Transition/Upgrade.lean`) gain the field `builderSweepStartInside`.
  A caller that builds one with the anonymous constructor adds it as the last field.
  A write of an arbitrary `nextWithdrawalBuilderIndex`, or of a shorter registry of builders, no longer forms a frame.
  A step that writes the builders cites `frame_setBuilders` or `frame_putBuilder`.
  `Frame.of_registry` takes the fact that the step keeps `BuilderSweepStartInside` after the one for `SweepStartInside`.
  `UpgradeFrame.of_carried` takes a last argument for the sweep of builders from Gloas.
  It says that the sweep starts at zero, or carries its start from a fork before that is Gloas or later.
  In the second case, the registry of builders does not shrink.
  `applyExpectedWithdrawals_of_updates` needs the write of the start of the sweep of builders only for a start inside their registry.
  Its argument `setBuilderIndex` now takes the proof of Gloas and the new start as a `BuilderIndex`.
  It then takes the proof that the start is below the number of builders.
  Migration: a caller whose relation holds for every start writes `fun s _ _ _ => ...` where it wrote `fun s _ => ...`.
  `applyExpectedWithdrawals_of_setters` and `applyExpectedWithdrawals_of` keep their statements.

- In Lean, `Frame`, `Invariant` (`Consensus/Proofs/Transition/Invariants.lean`) and `UpgradeFrame` (`Consensus/Proofs/Transition/Upgrade.lean`) gain the field `sweepStartInside`.
  A caller that builds one with the anonymous constructor adds it as the last field.
  A write of an arbitrary `nextWithdrawalValidatorIndex` no longer forms a frame: `frame_setSweepStart` gives the frame of a write inside the registry.
  `UpgradeFrame.of_carried` takes a last argument: from Capella the upgrade carries `nextWithdrawalValidatorIndex`, and it sets zero when the fork before is earlier.
  `applyExpectedWithdrawals_of_updates` needs the write of the start of the sweep only for a start inside the registry.
  Its argument `setValidatorIndex` now takes the new start as a `ValidatorIndex`, then the proof that it is below the size of the registry.
  Migration: a caller whose relation holds for every start writes `fun s _ _ => ...` where it wrote `fun s _ => ...`.
  `applyExpectedWithdrawals_of_setters` and `applyExpectedWithdrawals_of` keep their statements.

- In Lean, `Xmss.Unforgeability.trialInput` and `Xmss.Unforgeability.codeword_messageDigest_queryH` move to `Cryptography/Proofs/Xmss/CodewordSearch.lean` and become `Xmss.trialInput` and `Xmss.codeword_messageDigest_queryH`.
  Code outside the `Xmss` namespace names them in full, or opens `Xmss`.

- In Lean, `processOperationsGloas_counts` (`Consensus/Proofs/Transition/Operations.lean`) is removed, since the run of the operations from Gloas states each of its bounds.
  Migration: obtain the run with `obtain ⟨run, -⟩ := processOperationsGloas_steps computed`, or with `processOperations_steps_of_gloas gloas computed` from `processOperations`.
  Then read the six bounds by name, in the order of the old conjuncts: `run.proposerSlashingsBounded`, `run.attesterSlashingsBounded`, `run.attestationsBounded`, `run.voluntaryExitsBounded`, `run.blsToExecutionChangesBounded` and `run.payloadAttestationsBounded`.
  A caller that passes the payload attestation hypothesis of `processOperations_folds_of` by name now names it `_payload`.

- In Lean, `processBlsToExecutionChange_ok` (`Consensus/Proofs/Transition/Withdrawals.lean`) now states the result of a change of BLS credentials as `run.result`, for some `run : BlsToExecutionChangeRun config checks state signed`.
  `BlsToExecutionChangeRun` holds four values, each with the fact that gives it, and the three checks of the change.
  The values are the record of the validator, the domain, the signing root and the state after the change.
  `run.result` is the state with the new credentials of the validator.
  A fork that adds a check with a fact to the change adds that fact to `BlsToExecutionChangeRun`.
  A proof outside `Withdrawals.lean` that reads the contract by field name then keeps working ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  In an experiment, such a check breaks no proof outside `Withdrawals.lean`, against 32 before.
  A step at the end that writes a field still breaks the same 32 proofs.
  Each of them reads `run.nextOk` as a fact about the state after.
  Migration: destructure the contract as `obtain ⟨run, h⟩ := processBlsToExecutionChange_ok computed`, where it had three witnesses and seven facts, and read each fact by name, as `run.nextOk`.

- In Lean, `DirectSafety.Apriori.roundingBudget` (`Consensus/Proofs/DirectSafety/Apriori/Bound.lean`) adds a fourth bound in its minimum, using the new `DirectSafety.Apriori.partialSweepBudget` (part of [#2707](https://github.com/ethereum/EthLib/issues/2707)).
  That bound divides the slack and penalties by `downwardBand` and adds the validators that pending partial withdrawals can pay.
  From Electra, that count adds the entries already queued at `x` that are due by `horizonEnd x high` and before new requests can mature.
  It also adds at most `MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP` validators per slot from that cutoff through `horizonEnd x high`.
  Before Electra, that count is zero.
  `roundingBudget`, `gainBudget` and `drift` are each at most their former value, so `accountable_safety_apriori` keeps its statement and implies the former one.
  `DirectSafety.Apriori.AccountableDriftBound` and `DirectSafety.Apriori.AccountableWindowBound` conclude with the smaller `drift`, so a proof of either by another route must show the stronger bound.
  `stakeMargin` (`Consensus/Proofs/StakeMovement.lean`) is twice that `drift` plus a term that does not change, so it is at most its former value.
  The theorems that take a premise on `stakeMargin` take a weaker one, but a proof that unfolds `stakeMargin` may need the new `roundingBudget`.
  Nine declarations of `DirectSafety.Apriori.Internal` bound a quantity by `roundingBudget`, `gainBudget` or `drift` in a premise or a field.
  A caller outside this repository that builds or proves one must show the stronger bound; the builders in this repository needed no change.
  The theorems that take these as premises also conclude the stronger bound, so a caller that only reads one gains.
  Migration: show the bound at the new budget, using `DirectSafety.run_partial_paid_card_le` (`Consensus/Proofs/DirectSafety/DepartureQueue.lean`) and `DirectSafety.Apriori.Internal.carrier_sweep_count_le` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`) as `LedgerCuts.roundLedger_regime` does.
  The nine declarations:
  - The structure `RoundLedger` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`), by `roundingBudget` in its rounding fields.
  - The structure `NewCohortAllocation` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Cohorts.lean`), by `roundingBudget` in its field `debitBudget`.
  - `StateProducer`, `DerivedProducer` and `CommonLedger` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Producers.lean`), by `drift`.
  - `SelectedReleaseProducer` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Producers.lean`), by `gainBudget` and `roundingBudget`.
  - `CumulativeFunding` (`Consensus/Proofs/DirectSafety/Apriori/Ownership.lean`), by `roundingBudget`.
  - `nonreference_boundary_le` (`Consensus/Proofs/DirectSafety/Apriori/Common.lean`), by `gainBudget` in its premise `funded`.
  - `composition_conditional_of_call_ledger` (`Consensus/Proofs/DirectSafety/Apriori/Common.lean`), by `drift` in its premise `callLedger`.

- In Lean, `Networking.Discv5.portItem` and `Networking.Discv5.portOfItem` (`Networking/Discv5/Message.lean`) are removed: they repeated the RLP codec of `UInt16`.
  The PONG encoder and the message decoder call `Codec.toItem` and `Codec.ofItem` at `UInt16` instead, with the same bytes and the same accepted and refused ports.
  `Networking.Proofs.Discv5.Message.portOfItem_portItem` and `Networking.Proofs.Discv5.Message.portOfItem_eq_ok_iff` (`Networking/Proofs/Discv5/Message.lean`) are removed with them.
  Migration: write `Codec.toItem port` for `portItem port` and `Codec.ofItem item` for `portOfItem item`.
  Cite `LawfulCodec.ofItem_toItem port` for `portOfItem_portItem port`, and `Codec.ofItem_eq_ok_iff` at `UInt16` for `portOfItem_eq_ok_iff` (`Serialization/Proofs/Rlp/Codec.lean`).

- In Lean, the step of a frame and the step of a call now run through shared cores that also give the charges of a call.
  A proof that unfolds `EthLib.Execution.Evm.step` also unfolds `EthLib.Execution.Evm.stepWith`.
  A proof that unfolds `callStep`, `payCall` or `finishCall` rewrites with `callStep_eq` or `payCall_eq`, or also unfolds `finishCallUsing`.
  A proof that unfolds `messageCallGas`, `callInstruction` or `accessDelegation` also unfolds `messageCallGasUsing`, `callInstructionFor` or `bindDelegation`.
  `callExtraGas` now names `callNewAccountExecutionGas`.

- In Lean, `Transactions.TransactionOutput` records how the refund counter compares with its cap, before the call data floor, as a `Transactions.Refund`.
  Supply the new `refund` field when constructing it.
  `Transactions.gasRefund` is now the amount of `Transactions.refundOf`, so unfolding it no longer gives the minimum of the cap and the counter.
  Proofs that need that minimum rewrite with `Transactions.gasRefund_eq_min` from `EthLib.Execution.Proofs.Transactions.Settlement`.

- In Lean, three theorems that no proof calls are removed ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  `registryLifecycle_passPendingDeposits` (`Consensus/Proofs/Transition/RegistryLifecycle.lean`) and `passPendingDeposits_departureQueues` (`Transition/PartialWithdrawalQueue.lean`) each stated a fact of one pass over the pending deposits.
  That pass runs only inside `processPendingDeposits`, and `registryLifecycle_processPendingDeposits` and `pendingDeposits_departureQueues` state the same facts for the whole step.
  `processProposerSlashing_checks` (`Transition/Block.lean`) listed the checks of a valid proposer slashing, which are fields of the run that `processProposerSlashing_steps` gives.
  Migration: for the pending deposits of an epoch, cite `registryLifecycle_processPendingDeposits` or `pendingDeposits_departureQueues`.
  For one pass, apply `passPendingDeposits_of` (`Transition/EpochPending.lean`), with the relation, its `refl` and `trans`, to `registryLifecycle_applyPendingDeposit` or to `pendingDeposit_departureQueues`.
  For a proposer slashing, take the run from `processProposerSlashing_steps` and read its fields `sameSlot`, `sameProposer`, `distinct`, `proposer`, `proposerOk`, `slashable`, `firstSigned` and `secondSigned`.

- In Lean, `SourceWindowReads` (`Consensus/Proofs/ForkChoice/FastConfirmation/HistoricalStatements.lean`) requires only the committee weight in the caller's source state.
  A proof of the premise now returns `⟨weight, weightOk⟩` for each later window, instead of `⟨weight, score, weightOk, scoreOk⟩`.
  The safety threshold of the confirming call already reads the source proposer score.
  The surplus case of the conclusion still gives that score and its successful read.
  This weakens the source-read premise of `Execution.source_surplus_or_historical_evidence_with`, `Execution.source_surplus_or_historical_evidence`, `Execution.isAncestor_getHead_of_historical_anchor_with`, `Execution.isAncestor_getHead_of_historical_anchor`, `Execution.honestHeadsCover_of_viableAt`, `Execution.honestHeadsCover_of_historical_anchor`, `Execution.honestHeadsCover_of_signed_justification`, `Execution.honestHeadsCover_of_byzantine_bound`, `Execution.honestHeadsCover_of_checked_call` and `Execution.rootViable_of_checked_call`.
  The same change to the first conjunct of `CallObligations` weakens the premise of `ConfirmedCalls.walk_inputs`, `ConfirmedCalls.walk_holds`, `ConfirmedCalls.walkMembers_cover`, `Execution.callInvariant_of_run`, `Execution.confirmedRoot_covers` and `Execution.confirmedWalk_end_on_honest_heads`.

- In Lean, `isSyncMessageDue` returns `.ok false` when the slot starts after the clock plus the maximum gossip disparity, where it could return an arithmetic error.
  For example, light client finality and optimistic update gossip of an update whose signature slot is `2^64 - 1` now return the too-early IGNORE instead of an overflow.
  It compares the slots with `isFutureSlotAt` (`Consensus/Gossip/Clock.lean`), the check that `Store.isFutureSlot` now runs from the genesis time of the store, and `isSyncMessageDue_of_isFutureSlotAt` states the result.
  Its deadline compares as natural numbers, so it no longer overflows, and a zero slot duration is a division error, as for `Store.isFutureSlot`.

- In Lean, `processBlockExecution_of` (`Consensus/Proofs/Transition/Invariants.lean`) is removed, since `processBlockExecution_ok` and `processBlockExecution_of_writes` (`Consensus/Proofs/Transition/StateTransition.lean`) supersede it ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  It took one hypothesis for each step of the execution part, so a step that a fork adds changed its statement.
  Migration: carry a relation across the execution part with `processBlockExecution_of_writes`, from the withdrawals and from any write of a `BlockExecutionWrites`.
  For a relation that holds only across the payload step or the bid step, take those steps from the run that `processBlockExecution_ok` gives, as `run.payloadOk` and `run.bidOk`.
  Such a proof splits on the fork and on `isExecutionEnabled`, and before Capella uses `run.withdrawnBefore` and `run.payloadSkipped`.

- In Lean, `frame_slashValidatorLast` (`Consensus/Proofs/Transition/Invariants.lean`) is removed, since it had no caller left.
  A proof of the frame of the last step of a slashing cites `SlashValidatorRun.result_writes` instead.

- In Lean, `slashValidator_last` (`Consensus/Proofs/Mutators.lean`) is removed, since its hypothesis restated the last step of a slashing.
  The five proofs that cited it, in `Mutators.lean`, `DirectSafety/Cohorts.lean` and `Transition/RegistryLifecycle.lean` under `Consensus/Proofs`, now cite `SlashValidatorRun.result_writes` ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: from a successful slashing, take the run and the equation of `after` with `slashValidator_ok`, rewrite `after` with that equation and `SlashValidatorRun.result_writes`, then read the registry and the balances by `rfl`.
  From the hypothesis of the old theorem alone, simplify `pure` away, substitute `after`, split on the fork and close each case by `rfl`.

- In Lean, `SlashValidatorRun.result_writes` (`Consensus/Proofs/Mutators.lean`, added earlier in 0.4.0) names its write-set, `SlashValidatorRun.writes`, in place of an existential.
  It now states `run.result = run.writes.apply run.last`, where each field of the write-set takes its value in the result.
  Migration: replace `obtain ⟨writes, written⟩ := run.result_writes` by `have written := run.result_writes`, and write `run.writes` for `writes`.

- In Lean, proofs that unfold `intrinsicGas`, `baseCost`, `dataCost`, `createCost` or `accessListCost` to their old formulas, by `rfl`, `unfold` or `simp`, now rewrite with `intrinsicGas_eq`, `baseCost_eq`, `dataCost_eq`, `createCost_eq` or `accessListCost_eq_sum` from `EthLib.Execution.Proofs.Transactions.Validity`.

- In Lean, `Store.isFutureSlot`, `Store.isWithinSlotRange` and `Store.isPastSlot` now compare the message slot with the slot of the adjusted clock before converting any slot to milliseconds.
  For example, block gossip can now return `IGNORE` instead of an overflow when the start time of the block's slot does not fit in 64 bits.
  `Store.isFutureEpoch` returns true instead of an underflow when the clock plus the maximum gossip disparity is before genesis.

- In Lean, `EthLib.Cryptography.HashSig.le_snd_of_mem_support_run_romImpl` moves to `Cryptography/Proofs/RandomOracleWithCoins.lean` from `Cryptography/Proofs/HashSig/Interchange.lean`, as `EthLib.Cryptography.le_snd_of_mem_support_run_romImpl`, with its statement.
  A caller imports that module, and inside `EthLib.Cryptography` it finds the theorem by its short name.

- In Lean, `XmssSecurity.xmssRom_cache_le` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/Execution.lean`) is removed.
  It stated the same fact as `EthLib.Cryptography.le_snd_of_mem_support_run_romImpl` (`Cryptography/Proofs/RandomOracleWithCoins.lean`) at `HashSpec`, which takes only the computation and the membership; call that theorem instead.

- In Lean, `XmssSecurity.romImpl_query_cache_le` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/Execution.lean`) is removed.
  The same fact follows from `EthLib.Cryptography.le_snd_of_mem_support_run_romImpl` at the computation `liftM (OracleWorld.query input)`, once `simulateQ_spec_query` rewrites the membership.

- In Lean, `XmssSecurity.Bridge.lift_hash_romImpl` is `XmssSecurity.lift_hash_romImpl`, next to the random-oracle semantics in `Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/RandomizedStatement.lean`.
  The proofs of the bounded signing loops now rewrite a lifted sign attempt with it.
  A caller inside `XmssSecurity.Bridge` still finds it by its short name.

- In Lean, `Sphincs.Unforgeability.Bridge.toList_adrs` is `Sphincs.Unforgeability.Bridge.toList_adrs_fieldBytes` (`Cryptography/Proofs/Sphincs/Unforgeability/Bridge/Address.lean`), since `Sphincs.toList_adrs` now lists the plain bytes of an address.

- In Lean, the two Keccak-256 calls of the leanSPHINCS message digest are definitions of the specification (`Cryptography/Sphincs/Digest.lean`).
  `Sphincs.hMsgInput` is the 84 bytes that call `i` hashes, and `Sphincs.hMsgCalls` returns both 32-byte outputs, call 0 first.
  `Sphincs.hMsg` keeps the first 34 bytes of those outputs, with the same value as before.
  A statement about a circuit that checks the other 30 bytes can now name them.
  `Sphincs.Unforgeability.digestInput` is removed; use `Sphincs.hMsgInput`, which has the same bytes.
  `Sphincs.Unforgeability.size_digestInput` is `Sphincs.size_hMsgInput` (`Cryptography/Proofs/Sphincs/Digest.lean`).
  `Unforgeability.H_digestInput_isQueryBoundP_trial` and `Unforgeability.H_digestInput_isQueryBoundP_seedLength` are `Unforgeability.H_hMsgInput_isQueryBoundP_trial` and `Unforgeability.H_hMsgInput_isQueryBoundP_seedLength`, and `Unforgeability.Bridge.toList_digestInput` is `Unforgeability.Bridge.toList_hMsgInput`.
  A proof that unfolds `hMsg` now also unfolds `hMsgCalls`.
  `Sphincs.Internal.digits` is `Sphincs.digits`, since statements about the target-sum code read the digits of a digest.

- In Python, `serialization.rlp.decode` returns an `rlp.Item`, a byte string or a list of items, where it returned `Any`.
  `rlp.decode_as` returns the type of its kind: `int` for `nat`, `u256` and `uint64`, `bool` for `bool`, `bytes` for `address`, `bytes | None` for `recipient` and `list[int]` for `list_nat`.
  The kind must be one of these seven literals: any other kind, or a kind typed only as `str`, is now a type error.
  Only type checkers see the change: a caller narrows a decoded item to a list or to bytes, with `isinstance` or `match`, before it indexes it.

- In Python, `execution.blocks.state_transition` returns the state root and the state after the block as bytes.
  That state is the RLP list of its accounts, which the `state` argument of the next block takes.
  It returned the decoded accounts, which a caller encoded again to run the next block.
  `execution.blocks.make_receipts` now raises `BlockError` with code 0 for an argument of the wrong type, as `state_transition` does, where it raised `TypeError`.

- In Python, the results with a fixed set of keys are `TypedDict` records, where they were `dict` or `dict[str, Any]`.
  `lake exe gen-bindings` writes them from the Lean table of bindings.
  `discv5.decode_packet` returns a `discv5.Packet`, told apart by its `flag`, `discv5.decode_message` a `discv5.Message`, told apart by its `type`, `discv5.read_whoareyou` a `discv5.Challenge` and `discv5.open_handshake` a `discv5.Handshake`.
  `dnsdisc.parse_entry` returns a `dnsdisc.Entry`, told apart by its `type`: a `RootEntry`, a `BranchEntry`, a `LinkEntry` or an `EnrEntry`.
  `consensus.fork_choice` gives each read as a `consensus.StepRead`: a `StoreRead` or a `FastConfirmationRead`, which `consensus.is_store_read` tells apart.
  An `ApiAnswer` holds an `ApiRead`.
  `consensus.remote_signer_public_keys` returns `list[str]`, and the arguments that take any JSON value are typed `object`.
  Only type checkers see these changes: a key read without narrowing the union to the kind that has it is now a type error.
  In `bindings/contract/contract.json`, the key `aliases` becomes `types`, and a record lists its `fields` and its `source` structure.

- In Python, the type stub of the extension marks the parameters of every method positional-only, as the extension reads them, and types each integer constant as `Final[int]`.
  A name that the extension lacks is now a type error, where the stub typed it `int`.
  Each shared type has one definition, and `lake exe gen-bindings` writes those of the Lean table of bindings.
  `ethlib.consensus` gains `ApiAnswer` and exports `ApiQuery`, `ForkChoiceStep` and `api_resolve`, and `ethlib.networking.discv5` gains `LocalNode`, `Randoms`, `Session`, `SentChallenge`, `PendingRequest` and `NodeState`.
  Only type checkers see the change: `discv5.node_step` and `discv5.node_send` take and return a `NodeState` where they took any tuple, `consensus.api_resolve` returns `list[ApiAnswer]`, and `engine.new_payload_on_chain` returns both encodings or neither.

- An mplex session keeps only its open streams, in one tree map per opener, and a stream leaves once both directions are closed, by a close each way or by a reset of either side (part of [#5105](https://github.com/ethereum/EthLib/issues/5105)).
  Each side's new stream IDs must be at least one above every ID it opened, so a NewStream on a closed ID, or below a later one, is `reusedId`.
  A frame of the peer on a closed stream is dropped, and a frame of this side on one raises the new error `closedStream`, code 104.
  So a frame of the peer after its own reset is dropped where it raised `writeAfterClose`, and so is its data after its close once this side has reset the stream.
  A frame of the peer on a stream closed each way, data or a close included, is dropped where it raised `writeAfterClose`.
  `mplex_session` lists the open streams only, in order of ID, the stream that this side opened first for one ID.
  In Lean, `Mplex.Streams` is a structure with `ours`, `theirs`, `ourNext` and `theirNext`, and `Streams.next`, `Streams.start`, `Streams.closed` and `StreamState.finished` are new.
  `find?_set_self` gives `none` for a finished stream, and `run_receive_writeAfterClose` (`Networking/Proofs/Libp2p/MplexSession.lean`) now starts from an empty table and concludes that the data is refused, or the stream has closed and the data is dropped.
  `Blocked`, `blocked_step`, `blocked_foldlM` and `blocked_of_end` are removed; `closed_of_reset`, `closed_of_closes`, `run_open`, `run_next_mono` and `run_closed_stays` are new.

- A yamux session keeps only its open streams, keyed by ID, and a stream leaves once both directions are closed, by FIN each way or by a RST of either side (part of [#5105](https://github.com/ethereum/EthLib/issues/5105)).
  Each side's new stream IDs must exceed every ID it opened, so a closed ID never opens again: a SYN at or below that mark is `reusedId`.
  A frame of the peer without SYN on a closed stream is dropped, and a frame of this side on it raises the new error `closedStream`, code 110.
  So `afterReset`, code 106, is gone: a frame of this side after a RST now raises `closedStream`, and a frame of the peer after its own RST is dropped.
  After both FINs, a frame of this side, which a Window Update, an empty Data or a RST could be, raises `closedStream`, and every frame of the peer is dropped, where late data or FIN raised `afterFin` and a Window Update or RST changed the stream.
  A frame without SYN on an ID that its opener passed over raised `unknownStream`; it now raises `closedStream` from this side and is dropped from the peer.
  `yamux_session` lists the open streams only, in order of ID, so a closed or reset stream no longer appears.
  In Lean, `Session` no longer derives `DecidableEq` and `Repr`, `Session.streams` is a `Std.TreeMap UInt32 Stream`, `Session` gains `localMax`, `remoteMax` and a counted `backlog`, `Stream.refused` and `Session.set` are removed, and `Session.put`, `Session.mark`, `Session.closed` and `Stream.finished` are new.
  In `Networking/Proofs/Libp2p/YamuxSession.lean`, `closed_iff` now states which IDs are closed, `closed_of_fin`, `closed_of_rst`, `run_open`, `run_marks_mono` and `backlog_eq` are new, and `step_window` and `run_window` measure the room of a stream by `sendRoom` and take `TableOpen`.
  `find?_set_self`, `find?_set_of_ne`, `isClient_set`, `FlagStep`, `step_flags`, `run_mono`, `run_prov`, `run_rst`, `run_fin_sent`, `run_fin_recv`, `state_eq_closed_iff` and `run_keys` are removed; `run_backlog` drops its hypothesis on distinct keys.

- A yamux session refuses a stream that the peer opens past the ACK backlog of 256 streams ([#5104](https://github.com/ethereum/EthLib/issues/5104)).
  The stream is reset, its later frames from the peer are dropped, and `yamux_session` replies with a Window Update that carries RST.
  In Lean, `Networking.Libp2p.Yamux.Stream` gains the field `refused`, and `reply` takes the session before the frame as its first argument, so `receive` may now return that RST.
  `ackBacklog`, `Stream.pending`, `Session.backlog` and `Session.refuses` are new; `run_backlog`, `run_backlog_empty` and `run_keys` prove that a run keeps the backlog at most 256.
  `state_eq_closed_iff`, `run_mono`, `run_rst`, `run_fin_recv` and `FlagStep` (`Networking/Proofs/Libp2p/YamuxSession.lean`) gain `refused` in their statements; `run_fin_recv` also takes the hypothesis that the final stream is not refused.

- RLP rejects a scalar whose byte string is longer than any value below its bound before it reads the value, with the new error `scalarTooLong size bits` (closes [#5086](https://github.com/ethereum/EthLib/issues/5086)).
  A byte string of more than `(bits + 7) / 8` bytes used to fail with `scalarTooLarge value bits` once read; the 9 bytes of `2^64` as a 64-bit field now fail with `scalarTooLong 9 64`.
  `scalarTooLarge` stays for a scalar of an allowed length whose value is still too big, such as `2` for a boolean.
  In Lean, `Serialization.Rlp.RlpError` gains the constructor, with code 15, so a match on it needs a new case.
  The RLPx message ID is read below `2^64`, an EthLib choice.
  A longer ID fails as RLP, where it used to fail later, or to reach a capability whose IDs extend past `2^64`.
  `splitFrame_append` and `decodeMessage_tooLarge` (`Networking/Proofs/Devp2p/P2p.lean`) take the hypothesis that the ID is below `2^64`.
  The new `lt_of_splitFrame_append` states that an ID the reader accepts is below `2^64`.

- In Lean, DER validation walks offsets into one buffer, and the sibling reader reads headers first ([#5107](https://github.com/ethereum/EthLib/issues/5107)).
  `Serialization.Der.children.go`, `children.goAt` and `validate.go` are removed; `headerAt`, `Header`, `headers`, `encodingLe`, `ascending`, `primitive`, `components` and `validate.walk` are new.
  In `Serialization/Proofs/Der.lean`, `children_go_zero` and `children_go_succ` are removed: use `children_eq`.
  `exists_of_children_go_eq_ok_cons`, `isEmpty_of_children_go_eq_ok_nil`, `children_go_succ_eq_ok_of_read`, `children_go_empty` and `children_go_sizes` become `exists_of_children_eq_ok_cons`, `isEmpty_of_children_eq_ok_nil`, `children_eq_ok_cons_of_read`, `children_empty` and `children_sizes`, with no fuel.
  `validate_go_boolean_ok_iff`, `validate_go_bitString`, `validate_go_bmpString_ok_iff` and `validate_go_universalString_ok_iff` are removed: use the `validate_*` theorems of the same tags.
  `validate_sequence_ok_iff` and `validate_set_ok_iff` drop the hypothesis `header`; omit it.
  `validate` now sets its budget from the contents, not the encoding, so a value built by hand with an encoding shorter than its contents may now pass where it failed with `value`.
  Every value that the reader returns gives the same answer as before.

- The libp2p QUIC TLS steps refuse a handshake message longer than 64 KiB, its header included, with the new error `cryptoBufferExceeded`, code 0x0d ([#5109](https://github.com/ethereum/EthLib/issues/5109)).
  In Lean, `Networking.Quic.Tls.Handshake.Error` gains that constructor, so a match on it needs a new case.
  `clientStep_ticket` (`Networking/Proofs/Quic/Tls/Handshake.lean`) takes the hypothesis `small : input.data.size ≤ maxMessageSize`.

- In Lean, `Networking.Encoding.Protobuf.readRecord` takes the step budget of a group as its first argument, `fuel`, in place of measuring the rest of the input ([#5108](https://github.com/ethereum/EthLib/issues/5108)).
  Pass a budget at least the length of the input after its first byte, as the record loop does.
  `readRecord_group` and `readRecord_encodeRecord` (`Networking/Proofs/Encoding/Protobuf.lean`) take that budget and the bound `hfuel` on it.
  An input that ends between the records of a group now fails with `truncated 1 0` whatever budget is left, where it could fail as a varint error before.

- In Lean, `ByteOrder.ofBE` (`Base/ByteOrder.lean`) and the JSON-RPC readers `uint` and `quantity` (`Serialization/JsonRpc.lean`) cost `n log n` bit operations on `n` bytes or digits, not `n^2` (part of [#5086](https://github.com/ethereum/EthLib/issues/5086)).
  They accept the same inputs and give the same numbers and errors.
  - `ofBE` splits the bytes in halves down to 64 bytes, and reads each half seven bytes at a time; unfolding it now gives `ofBE.split`.
    `ofBE.split` and the theorems `ofBE.split_eq` and `ofBE.horner_append` are new; `ofBE_eq_foldl` keeps its statement.
  - `JsonRpc.uintDigits` checks the digits of a number, and `JsonRpc.hexNumber` reads them by halves with `Base.ofHexDigits` (`Base/HexDigits.lean`, [#5140](https://github.com/ethereum/EthLib/issues/5140)); `uint` is now these two.
    `Exports.natOfHexDigits` reads the digits of a Python `int` with the same function.
    `Base.ofHexDigits_eq` states its fold for any digit values, and `Base.foldl_shift` is the step lemma of that fold.
    `JsonRpc.hexNumber_eq` (`Serialization/Proofs/JsonRpc.lean`) states the fold of the digits.
  - `quantity` rejects more than `bits / 4 + 1` digits before it reads them.
    `JsonRpc.quantity_eq` states its old body, `uint` and then the bound; rewrite with it where a proof unfolded `quantity`.

- EthLib builds with VCVio commit `de1c84d`, on its main branch, in place of the tag `v4.36.0`.
  The PolyFun that this VCVio pins moves with it, to commit `7f64d8b`.
  A Lean package that depends on EthLib moves to the same VCVio.
  In this PolyFun, the predicate that a free-monad computation can return a value is inductive.
  So membership in the support of `pure x` is no longer equality with `x` by definition; rewrite with `mem_support_pure_iff` or `support_pure` first.

- In Lean, `OracleComp.prEvent_bind_le_add_of_forall_le_of_support` (`Cryptography/Proofs/EvalDistEq.lean`) is removed.
  VCVio now has `prEvent_bind_le_add_of_forall_le_of_support`, which states the same fact for every monad with a distribution semantics and takes the same arguments in the same order; call that theorem instead.

- In Lean, `HashSig.evalDist_simulateQ_run_bind_swap` and its module `Cryptography/Proofs/HashSig/Commute.lean` are removed.
  VCVio now has `randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap`, which has the same statement and takes the same arguments in the same order; call that theorem instead.
  `HashSig.evalDist_simulateQ_run_bind_discard` moves to `Cryptography/Proofs/HashSig/Interchange.lean` with the same statement; import that module instead.

- In Lean, `OracleComp.isChargeBound_run_simulateQ` (`Cryptography/Proofs/ChargeBound.lean`) is renamed `OracleComp.isChargeBound_run_run_simulateQ`.
  VCVio now declares `OracleComp.isChargeBound_run_simulateQ` for a handler with a state and no log, so a file that imported both would not build.
  The statement is unchanged.

- In Lean, `SphincsSecurity.FiniteGraphSampling.bind_bind_swap` (`Cryptography/Proofs/Sphincs/Security/SphincsSecurity/Base/Prelude.lean`) is removed.
  It stated the same fact as `OracleComp.EvalDistEq.bind_bind_swap` of VCVio, which takes the same arguments; call that theorem instead.

- In Lean, `XmssSecurity.CappedChain.simulate_sequenceFin_run_eq_pure` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/CappedChain/CausalSigningKeygenCoupling.lean`) is removed.
  It stated the same fact as `XmssSecurity.sequenceFin_run_eq_pure` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/CausalTreeCoupling.lean`), which takes the same arguments; call that theorem instead.

- In Lean, `justifiedPinned_of_setting`, its `.mainnet` and `.minimal` theorems, and `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting` derive the pin at each fork from Electra to before Gloas, for a run within that fork, under the setting's hypotheses (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  These four theorems in `Consensus/Proofs/ForkChoice/FastConfirmation/PinJustified.lean` take `(electra : .pectra ≤ fork)` in place of the Fulu floor, in the same position.
  For an old Fulu call, pass `Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) fulu`, where `fulu` is the former floor proof.
  Named calls use `electra :=` in place of `fusaka :=`.
  In `QuorumDrift.lean`, `setting_runs_of_call` has no fork floor: omit the former floor, `bands`, `caps` and `activation` arguments.
  The four theorems and `setting_runs_of_call` also drop `slots : 0 < config.SLOT_DURATION_MS`, which they derive from a successful slot read; omit it.

- In Lean, the pin's deposit-credit and one-epoch balance bounds hold from Electra to before Gloas (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  `PinDrift.le_pinReserve` gives the same reserve inequality in that range.
  `PinDrift.Setting.electra` replaces `PinDrift.Setting.fulu`.
  For a Fulu call, pass `Nat.le_trans (by decide : Fork.pectra ≤ Fork.fusaka) fusaka` to the constructor.
  `Setting.mk` takes `electra` in place of `fulu`, and the generated `Setting.rec`, `Setting.recOn` and `Setting.casesOn` change with it.
  `PinDrift.Internal.c_ceiling` and `PinDrift.Internal.path_ceiling` read `h.electra` in their due amounts, in place of `Nat.le_trans _ h.fulu`.
  Their callers need no edit, nor do the callers of `PinDrift.le_pinReserve`.
  In `PinDrift.Internal.key_floorR_from`, omit the initial unslashed proof but keep the final one and the retention condition.
  In `PinDrift.Internal.debits_le_top`, pass only the tail replay; the proof obtains the finalized prefix replay from the run.
  In `PinDrift.Internal.cons_due_bound`, pass genesis, the run to the finalized state, cap order and the fork bounds instead of the setting.
  Replace the bound on the horizon by `high + 2 ≤ epoch(fin) + delay`.
  `Consensus.Run.registryKept` replaces `PinDrift.Internal.kept_run`.
  Its new home is `Consensus/Proofs/Transition/RegistryKept.lean`.
  It starts from Electra rather than Fulu and drops the ceiling on the run's end fork.
  It takes the starting state invariant instead of genesis history.
  For a start reached from genesis, pass `shared.invariant genesis.invariant`.
  Use `Consensus.RegistryKept` in place of `PinDrift.Internal.Kept`.
  Its `life`, `slashed` and `withdrawable` fields are unchanged.
  `RegistryKept.trans` composes transports; `RegistryKept.of_data` uses equal validator arrays.
  `Consensus.processPendingDeposits_getElem?` preserves an existing validator at its index.
  It lives in `Consensus/Proofs/Transition/EpochPending.lean` and is shared with `EffectiveRise`.
  `EpochStage.Edge.registryKept` gives the transport for one epoch stage from Electra.
  `PinDrift.Internal.Step.deposit_input` and `PinDrift.Internal.Run.events_kept` start from Electra.
  In `PinDriftBound/EventsKept.lean` both give equal event-input and slot-input registry sizes.
  `Run.events_kept` now puts the event epoch strictly before the run's end epoch.
  Its pre-Gloas bound applies to the contained slot's end instead of the run's end.
  Derive it from the former bound by suffix fork monotonicity.
  Use `.le` where only a weak conclusion is needed.
  `Run.events_kept`, `PinDrift.Internal.Run.exiting_deposit_credit_zero` and `PinDrift.Internal.Run.charge_deposit_credit_zero` take the state invariant at the run's start in place of a run from genesis.
  For a start reached from genesis, pass `shared.invariant genesis.invariant`.
  `PinDrift.Internal.Run.exiting_deposit_credit_zero` takes an Electra floor instead of Fulu.
  So does `PinDrift.Internal.Run.charge_deposit_credit_zero` in `PinDriftBound/Keys.lean`.
  Both allow the run's end epoch to equal the key's withdrawable epoch.
  The latter drops the premise that the first step starts by epoch `high + 1`.
  The replay still keeps only steps whose input epoch is at most `high + 1`.
  `Consensus.minSlashingPenaltyQuotient_of_electra` replaces `PinDrift.Internal.mspq_fusaka`.
  Its new home is `Consensus/Proofs/Preset.lean`, the proof module for `Consensus/Preset.lean`.
  Its right side is the Electra preset field, not a fork-specific parameter read.
  To compare two forks at or after Electra, rewrite both reads.
  `PinDrift.Internal.epochFloor` in `PinDriftBound/SlashFloor.lean` now starts from Electra.
  It takes an assigned activation or a Fulu-or-later start.
  Only an initially clean key needs a positive slashing-vector length, formerly at least four.
  For an initially slashed key, test the delayed penalty at the starting rather than ending epoch.
  The cap bounds the lesser of the initial balance and `C`, not `C` alone.
  The floor conclusion is unchanged.
  Migration: for each replaced Fulu input floor, pass `Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) fulu`.
  In `PinDriftBound/Keys.lean`, `PinDrift.Internal.Run.effective_floor_pair`, `PinDrift.Internal.Run.effective_floor_rounded` and `PinDrift.Internal.Run.effective_ceiling_of_balance_ceiling` accept runs from Electra to before Gloas.
  `Run.effective_ceiling_of_balance_ceiling` and the third conjunct of `Run.effective_floor_pair` no longer give the same-epoch equality or the epoch order; use `Run.effectiveKept_of_same_epoch` and `currentEpoch_le_of_chainSteps`.
  The fourth conjunct of `Run.effective_floor_pair`, and the rate premise of `PinDrift.Internal.key_credit_ceiling`, take inactivity or the rate bound at each step's source.
  Drop the Fulu argument to `PinDrift.Internal.Run.new_key_effective_floor`; keep its Electra argument.
  In `ExitCharges.lean`, `key_credit_ceiling`, `PinDrift.Internal.step_flip_not_slot`, `PinDrift.Internal.step_flip_min`, `PinDrift.Internal.step_flip_epoch` and `PinDrift.Internal.Run.flip_split` accept that fork window.
  `step_flip_min` takes `BalancesMatch` in place of the state invariant.
  `Run.flip_split` bounds the balance after the switching step by the lesser of its balance before that step and the activation balance, plus the step's credits.
  In `BalanceBounds.lean`, `PinDrift.Internal.c_ceiling_abstract` takes `electra : .pectra ≤ n.fork` in place of `fulu : .fusaka ≤ n.fork`, and no longer takes a positive-increment proof.
  It takes inactivity or the rate bound at each step's source, not a rate proof at every balance-path state.
  New: `Consensus.Run.source_mem_balancePath` (`Transition/BalanceDrift.lean`) puts the source of each step of a run on its balance path.
  New: `Consensus.slashedFlagAt_advanceSlotAcross` and `Consensus.Step.slash_same_epoch` (`Transition/SlashedFlags.lean`) hold at every fork.
  Migration: for each replaced Fulu floor of these declarations, pass `Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) fulu`.
  For a rate premise on the balance path, pass `fun {z _} _ src => rate z (Run.source_mem_balancePath src)`, with `.inr` for `c_ceiling_abstract`.
  For `step_flip_min`, pass `invariant.balancesMatch`; weaken the bound of `Run.flip_split` with `Nat.min_le_right`.

- In Lean, the message of a transaction reads no state.
  A call starts with no code, and its first frame reads the code of its recipient once, after the authorizations.
  `transactionMessage` (`Execution/Transactions/Process.lean`) and `transactionStart` (`Execution/Rpc/Call.lean`) take no state.
  On a state that holds every code, a transaction runs as before.
  On a state that lacks the code of a recipient, the run no longer aborts before the authorizations.
  It aborts only when the first frame reads that code, so a run that halts earlier, in the authorizations, ends as a failed transaction.
  `eth_call` on such a state answers with the internal error of an aborted execution, where it named a missing code.
  `runTransaction_agrees`, `processTransaction_agrees` and `processTransaction_agrees_of_tracker` (`Execution/Proofs/Transactions/NoninterferenceRun.lean`) no longer assume that the other block state holds the code of every account.
  Nor does `stateTransition_transaction_agrees` (`Execution/Proofs/Blocks/AccessListAgrees.lean`).
  Migration: drop the state argument of `transactionMessage` and `transactionStart`, and the `HasCodes` argument of the four theorems.

- An eth/71 BlockAccessLists response may hold fewer lists than its request asked for, a prefix in the order of the request ([#5042](https://github.com/ethereum/EthLib/issues/5042)).
  EIP-8159 lets the peer stop appending lists at its 2 MiB soft limit, so `Message.accessListsResponse` no longer refuses a response cut at the tail.
  `Message.accessListsResponse_eq_true_iff` (`Execution/Proofs/Network/Message.lean`) asks for no more entries than expected hashes, in place of exactly one entry per hash.
  The Python binding `execution.network.access_lists_answer` accepts such a response.

- In Lean, the replay helpers of the pin's drift bound hold from Electra to before Gloas, not only from Fulu (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  With `LookaheadActive`, a successful proposer read returns a validator active in the state's current epoch at every fork.
  Before Fulu the invariant is vacuous, and the proposer is sampled from the active indices.
  From Fulu the invariant constrains the cached proposer indices.
  `PinDrift.Internal.block_gross_keys` and `PinDrift.Internal.block_step_gross_keys` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting.lean`) take `(electra : .pectra ≤ _)` in place of `(fulu : .fusaka ≤ _)`, with the same position, other premises and conclusion.
  `PinDrift.Internal.credited_pieces_seated` and `PinDrift.Internal.credited_pieces` (`Setting.lean`) take `.pectra ≤ x.fork` in place of `.fusaka ≤ x.fork` for the start of the run.
  `PinDrift.Internal.credited_piece` (`Setting.lean`) takes `(electra : .pectra ≤ x.fork)` in place of `(fulu : .fusaka ≤ x.fork) (altair : .altair ≤ x.fork)`, and reads the starting committee at the Altair floor that Electra gives.
  `PinDrift.Internal.Run.syncDebits_le` (`Consensus/Proofs/ForkChoice/FastConfirmation/PinDriftBound/SeatDebits.lean`) takes `(electra : .pectra ≤ x.fork)` in place of `(fulu : .fusaka ≤ x.fork)`.
  Its total premise, and the apartness premise of its movement bound, take a selection argument and cover only the blocks that start by epoch `high + 1`.
  `LookaheadActive.proposer_active` (`Consensus/Proofs/Transition/LookaheadActive.lean`) drops its premise `(fulu : .fusaka ≤ fork)`.
  Migration: with `fulu` the former proof of `.fusaka ≤ _`, pass `Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) fulu` in place of it to `block_gross_keys`, `block_step_gross_keys`, `credited_pieces_seated`, `credited_pieces` and `Run.syncDebits_le`.
  For `Run.syncDebits_le`, pass `fun step member _ => band step member` for the old `band`, and the same form for the movement bound's apartness.
  For `credited_piece`, pass the Electra term in place of `fulu` and delete the `altair` argument.
  For `LookaheadActive.proposer_active`, delete the `fulu` argument.

- From Gloas, a proposer refuses a fetched bid whose block hash equals its parent hash, as the Builder API now requires ([#5025](https://github.com/ethereum/EthLib/issues/5025)).
  `BuilderApi.ValidateBidError` gains `repeatsParentHash`, which gives that hash, and `BuilderApi.validateBid` checks the rule after the parent hash.
  `BuilderApi.validateBid_ok_true_iff` (`Consensus/Proofs/BuilderApi/GloasBid.lean`) gains the conjunct that the block hash differs from the parent hash.
  The Python binding `consensus.validate_bid` names the new refusal `repeats_parent_hash`.
  The pinned Builder API source moves from `0911550` to `bbd815e`.

- In Lean, the inverse of the alt_bn128 field `Fp` takes the divsteps of Bernstein and Yang in place of the extended Euclidean algorithm ([#5027](https://github.com/ethereum/EthLib/issues/5027)).
  `AltBn128.Fp.inv` unfolds to `SafeGcd.inverseFin`, and `AltBn128.Point.mulNat` inverts with it in place of `Fin.inverse`.
  `AltBn128.Fp.inv_eq_inverse` and `AltBn128.Fp.inv_eq_fin_inverse` (`Cryptography/Proofs/AltBn128/Field.lean`) state that it is the Euclidean inverse, and `AltBn128.Fp.toZMod_inv` keeps its statement.
  The kernel still computes the pairing of the generators with the Euclidean inverse.
  `AltBn128.euclidOps` and `AltBn128.euclidTwist` (`Cryptography/Proofs/AltBn128/Fp2.lean`) are the operations of `Fp` and the twist with the Euclidean inverse, and `AltBn128.instFieldOps_eq_euclidOps` and `AltBn128.instTwistParams_eq_euclidTwist` rewrite to them before a computation in the kernel.
  `ShortWeierstrass.Point.Representation.of_eq_inverse` (`Cryptography/Proofs/Jacobian.lean`) makes `Fin m` a representation for any inverse equal to the Euclidean one, for alt_bn128 and secp256r1.

- In Lean, the inverses of the secp256r1 fields `Fp` and `Fn` take the divsteps of Bernstein and Yang in place of the extended Euclidean algorithm ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `SafeGcd.inverseFin` (`Cryptography/SafeGcd.lean`) keeps the candidate of `SafeGcd.candidate` when it is below the modulus and its product with the input is one mod the modulus, and otherwise takes the extended Euclidean algorithm.
  `SafeGcd.candidate`, `SafeGcd.negInverseWord` (`-m^(-1) mod 2^64` by Newton's iteration) and `SafeGcd.inverseFin_eq` are new.
  The secp256k1 inverse mod `n` uses it too, so `Secp256k1.Inverse.check` moves to `SafeGcd.check`, and `Secp256k1.Inverse.check_eq` to `SafeGcd.check_eq` (`Cryptography/Proofs/Inverse.lean`).
  `Secp256r1.Point.mulNat` and `Secp256r1.Montgomery.inv` invert with the inverse of `Fp`.
  `Secp256r1.Fp.inv_eq_inverse` and `Secp256r1.Fn.inv_eq_inverse` (`Cryptography/Proofs/Secp256r1/Field.lean`) state that each inverse is the Euclidean inverse, and `toZMod_inv` keeps its statement.

- In Lean, the inverses of the BLS12-381 fields `Fp` and `Fr` take the divsteps of Bernstein and Yang in place of the power `a ^ (p - 2)` ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Montgomery.inv` (`Cryptography/Montgomery.lean`) keeps the candidate of `Montgomery.Modulus.invCandidate` when its product with the input is one, and otherwise takes the extended Euclidean algorithm; `Montgomery.toZMod_inv` keeps its statement.
  `Montgomery.Modulus` loses `pm2` and `pm2_spec`, and gains `invCandidate`, which defaults to no candidate.
  A modulus with no candidate, such as the proof models of the secp256k1 and secp256r1 fields, now inverts by the extended Euclidean algorithm.
  The divsteps of `Secp256k1.Inverse` move to `SafeGcd` (`Cryptography/SafeGcd.lean`), with the class `SafeGcd.Signed` of the signed integers of five and seven words (`SafeGcd.Words7`); `Bls.Fp.invCandidate` and `Bls.Fr.invCandidate` are new.
  `Montgomery.Modulus.neZero` moves from `Montgomery/Fin.lean` to `Montgomery.lean`, with an unchanged full name.

- In Lean, the lemmas under the refund theorems assume only what they use of the block state ([#5017](https://github.com/ethereum/EthLib/issues/5017)).
  `Transactions.clearedSlots_eq_empty` and `Transactions.nonceOrCodeClearedSlots_eq_empty` (`Execution/Proofs/Transactions/Refund.lean`) take `Transactions.WipesHideZeros` of the state in place of `Rebuildable` of the block state; `Evm.RebuildEnd.wipesHideZeros` gives it from `Rebuildable`.
  `Transactions.buyGas_refundReady` and `Transactions.TransactionRun.refundReady` take the codes of the block state in place of `Rebuildable`; pass `valid.code` for a `valid : Rebuildable block`.

- In Lean, the final exponentiation of BLS12-381 runs its powers by `|x|` and `|x| + 1` on four of the six coefficients of each square ([#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Bls.Fp12.compressedPow` (`Cryptography/Bls/Fp12.lean`) squares the coefficients of `w`, `w^2`, `w^4` and `w^5` only (`Bls.Fp12.Compressed`, `Bls.Fp12.compress`, `Bls.Fp12.Compressed.square`, `Bls.Fp12.Compressed.squares`).
  It rebuilds the selected powers with one inversion for all (`Bls.Fp12.Compressed.numerators`, `Bls.Fp12.Compressed.decompress`, `Bls.Fp12.suffixProducts`, `Bls.Fp12.batchInverse`), and takes `Bls.Fp12.cyclotomicPow` when a denominator vanishes.
  `Bls.finalExponentiation` unfolds to it; `Bls.finalExponentiation_eq_pow` keeps its statement.
  `Bls.Fp12.compressedPow_eq_pow` (`Proofs/Bls/FinalExponentiation.lean`) and `Bls.Fp12.map_compressedPow` (`Proofs/Bls/BaseFieldMap.lean`) are new.

- In Lean, the quorum drift bound and the effective-balance bounds that it reads hold from Electra, not only from Fulu (part of [#2056](https://github.com/ethereum/EthLib/issues/2056)).
  Eight theorems take `(electra : .pectra ≤ _)` in place of `(fulu : .fusaka ≤ _)`, with the same position, other premises and conclusion.
  They are `block_balances` and `processOperations_floor` (`Consensus/Proofs/Transition/BlockCredits.lean`), and `Run.withdrawableKept_of_same_epoch` and `Run.balanceCorrections_of_same_epoch` (`BranchLedger.lean`).
  They are also `effectiveFall_le` (`EffectiveFall.lean`), `effectiveRise_le` (`EffectiveRise.lean`), `quorumDrift_le_quorumReserve` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumDriftBound.lean`) and `Execution.quorumDriftWithin` (`QuorumDrift.lean`).
  `Execution.confirmedRoot_covers` (`ConfirmedCallStep.lean`) takes `(beforeElectra : fork < .pectra → QuorumDriftWithin (e := e) horizon limit)` in place of `(fusaka : .fusaka ≤ fork)`.
  It derives quorum drift from Electra, and before Electra takes it as an assumption that no theorem discharges.
  `ConfirmedCalls.StepCtx` drops its field `fusaka`.
  `BlockCredits.compoundingKept_beforeConsolidations` (`BlockCredits.lean`) drops its unused binder `(fulu : .fusaka ≤ fork)` and holds from Electra and before Gloas.
  Migration: with `fulu` the former proof of `.fusaka ≤ _`, pass `Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) fulu` to each of the eight.
  For `Execution.confirmedRoot_covers`, pass `beforeElectra := fun h => absurd h (Nat.not_lt_of_ge (Nat.le_trans (by decide : Fork.pectra ≤ .fusaka) fulu))`, build a `StepCtx` without `fusaka`, and delete the `fulu` argument of `compoundingKept_beforeConsolidations`.

- In Lean, the rebuild property of a transaction state no longer speaks of storage words ([#4989](https://github.com/ethereum/EthLib/issues/4989)).
  `Evm.RebuildEnd` (`Execution/Proofs/Evm/Call/Rebuild.lean`) loses `emptyStorage`; its `plain` field, moved from `Evm.RebuildState`, loses the balance, and its `clears`, like `RebuildState.created`, now says that the account had no nonce or code in the block state.
  `Evm.RebuildState.ofBlock`, `Blocks.systemCall_rebuildState` and `Transactions.processTransaction_rebuildEnd` take the codes of the block state in place of `Rebuildable`, and `Evm.RebuildEnd.getStorage_of_slot_eq_none` and `Evm.RebuildEnd.followable` take an assumption on the wipes.
  `Transactions.clearedSlots_eq_empty`, `Transactions.nonceOrCodeClearedSlots_eq_empty`, `Transactions.prepareFirstFrame_refundCounter_nonneg`, `Transactions.processMessageCall_refundCounter_nonneg` and `Transactions.runStack_refundCounter_nonneg` take `Rebuildable` of the block state as a separate hypothesis.
  `Evm.PlainKept`, `Evm.RebuildReady`, `Evm.WipeAllowed`, `State.Rebuildable.wipeAllowed`, `Evm.RebuildReady.start`, `Evm.RebuildEnd.wipes_zero`, `Evm.RebuildEnd.rebuildReady`, `Blocks.keepsFollowable_rebuildReady`, `Blocks.withdrawalState_rebuildState` and `Blocks.exists_rebuildReady_systemCall` are new.
  `Evm.RebuildEnd.toRebuildInvariant`, `Evm.RebuildState.blockStorage_of_not_hasNonceOrCode`, `Evm.RebuildEnd.rebuildableBlock`, `Blocks.keepsFollowable_rebuildableBlock`, `Blocks.exists_rebuildable_systemCall`, `Blocks.systemCall_followable`, `Blocks.systemCall_rebuildable`, `Blocks.systemCall_delegationsHaveNonce`, `Blocks.getStorage_withdrawalState`, `Blocks.withdrawalState_followable`, `Blocks.withdrawalState_rebuildable`, `Blocks.withdrawalState_delegationsHaveNonce`, `State.RebuildInvariant.getStorage_createEther`, `State.RebuildInvariant.createEther` and `State.RebuildInvariant.ofBlock_incorporateTxIntoBlock` are removed.

- In Lean, the general case of `k P + l Q` runs one chain of doublings on the non-adjacent forms of both scalars, with no fuel, on every short Weierstrass curve ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `ScalarProduct.joint` (`Cryptography/ScalarProduct.lean`) runs `ScalarProduct.jointSteps`, and `ScalarProduct.naf` is now its case `l = 0`, with an unchanged signature.
  The steps read the bits of the scalars from their limbs below `2^62` (`ScalarProduct.limbs`, `ScalarProduct.bit`, `ScalarProduct.addDigit`), with the same value on every input.
  `ScalarProduct.joint_spec`, `ScalarProduct.map_joint`, `ScalarProduct.map_jointSteps`, `ScalarProduct.map_addDigit` and `ScalarProduct.bit_limbs` (`Cryptography/Proofs/ScalarProduct.lean`) are new; `ScalarProduct.naf_spec` and `ScalarProduct.map_naf` keep their statements.
  `ScalarProduct.nafSteps`, `ScalarProduct.valid_nafSteps` and `ScalarProduct.map_nafSteps` are removed.
  `Jacobian.Coords.mulAdd` and `Jacobian.mulAdd` (`Cryptography/Jacobian.lean`) take no fuel argument: `mulAdd a k p l q` in place of `mulAdd a fuel k p l q`.
  `Jacobian.Coords.map_mulAdd`, `Jacobian.Coords.onCurve_mulAdd`, `Jacobian.Coords.toPoint_mulAdd`, `Jacobian.onCurve_mulAdd` and `Jacobian.toPoint_mulAdd` (`Cryptography/Proofs/Jacobian.lean`) take no fuel and no hypothesis `k, l < 2 ^ fuel`.
  `Jacobian.Coords.mulAdd_spec` is new, and `Jacobian.map_mulAdd` is new in place of `Jacobian.map_mulAddAux`.
  `Jacobian.Coords.mulAddBits`, `Jacobian.Coords.mulAddAux`, `Jacobian.mulAddAux`, `Jacobian.Coords.mulAddBits_succ_start`, `Jacobian.Coords.mulAddAux_succ`, `Jacobian.Coords.map_mulAddAux`, `Jacobian.Coords.onCurve_mulAddAux`, `Jacobian.Coords.toPoint_mulAddAux`, `Jacobian.mulAddAux_zero`, `Jacobian.mulAddAux_succ`, `Jacobian.map_mulAddAux`, `Jacobian.onCurve_mulAddAux`, `Jacobian.toPoint_mulAddAux` and `Jacobian.mulAdd_eq` are removed.
  `Secp256k1.Point.mulAdd_eq_jacobian` and `Secp256r1.Point.mulAdd_eq_jacobian` state the chain without the fuel `256`.
  `Word64.Raw.bit`, `Word64.Raw.bit_iff` and `Word64.Raw.bit_eq_testBit`, which only P-256 used, are removed.
  `Bls.G1.mulAdd` (`Cryptography/Bls/G1.lean`) is new, with `G1.Law.valid_mulAdd`, `G1.Law.toPoint_mulAdd`, `G1.valid_mulAdd`, `G1.toPoint_mulAdd` and `G1.Represents.mulAdd`; `Kzg.verifyKzgProofWith` computes `[-y] g1 + [z] proof` with it.

- In Lean, the rebuild of the state from the block access list can assume a property of the wipes of storage in the block ([#4989](https://github.com/ethereum/EthLib/issues/4989)).
  `Blocks.KeepsFollowable` (`Execution/Proofs/Blocks/AccessListRebuild.lean`) takes a predicate `W` on addresses.
  The builder must follow a call only if `W` holds at each address whose storage the call wiped (`Blocks.KeepsIf`).
  `Blocks.applyBody_tracks`, `Blocks.stateTransition_rebuild` and `Blocks.stateTransition_rebuild_nonce` take the hypothesis that `W` holds at each address whose storage the body wiped.
  `Blocks.keepsFollowable_rebuildableBlock` (`Execution/Proofs/Blocks/BodyFollow.lean`) gives `KeepsFollowable` with `W` true everywhere, and each of its fields gives a `Blocks.KeepsIf` in place of a pair.
  `Blocks.stateTransition_rebuild_of_rebuildableBlock` and `Blocks.stateTransition_rebuild_nonce_of_rebuildableBlock` keep their statements, with `W` true everywhere.

- In Lean, the pairing check of BLS12-381 runs one Miller loop for all its pairs, which squares its accumulator once per bit ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Bls.millerSteps` (`Cryptography/Bls/Pairing.lean`) now walks a list of `Bls.MillerState`, a new structure that holds a pair and its point `T`, and `Bls.millerLines` runs one bit for each pair.
  `Bls.millerDouble` no longer squares `f`: the loop squares it once per bit.
  `Bls.millerLoopAll` is the loop of a list of pairs, and `Bls.millerLoop` is its case of one pair, with an unchanged signature.
  `Bls.pairingCheck` runs `Bls.millerLoopAll` on the pairs without a point at infinity, and `Bls.pairingCheck_eq_finalExp_prod` keeps its statement.
  `Bls.millerSteps_eq_prod` and `Bls.millerLoopAll_eq_prod` (`Proofs/Bls/PairingCongr.lean`) prove that the joint loop is the product of the loops of its pairs.
  `Bls.millerDouble_snd` and `Bls.finalExponentiation_millerDouble` (`Proofs/Bls/MillerLoop.lean`, `MillerChain.lean`) no longer include the square of `f`.
  `Bls.millerSteps_succ` and `Bls.finalExponentiation_millerSteps` (`MillerChain.lean`) state the loop on a list of one pair, with the square first.
  `Bls.map_millerSteps` (`Proofs/Bls/PairingMap.lean`) takes the list of pairs; `Bls.MillerState.map`, `Bls.map_millerLines` and `Bls.map_millerLoopAll` are new.

- In Lean, every short Weierstrass curve computes `k P` with one scalar product, left to right on the non-adjacent form of `k` ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  `ScalarProduct.naf` (`Cryptography/ScalarProduct.lean`) takes the doubling, the addition, the point at infinity, the point and its negation of a curve.
  `ScalarProduct.nafSteps` runs its steps, and `ScalarProduct.naf_spec`, `ScalarProduct.valid_nafSteps`, `ScalarProduct.map_naf` and `ScalarProduct.map_nafSteps` (`Cryptography/Proofs/ScalarProduct.lean`) prove it once, from the group law of a curve or a change of representation.
  `G1.mulNat` (`Cryptography/Bls/G1.lean`) and the checker's `G1.TorsionCheck.mulNat` on naturals (`Proofs/Bls/G1NatCheck.lean`) run it.
  The fuel-based double and add of `Cryptography/Jacobian.lean` is removed: `Jacobian.Coords.mulBits`, `Jacobian.mulBits` and `ShortWeierstrass.Point.mulBits` become `Jacobian.Coords.mulNat`, `Jacobian.mulNat` and `ShortWeierstrass.Point.mulNat`, with no fuel argument.
  So do the `mulBits` of alt_bn128 (`Point`, `Point2`), secp256k1 and secp256r1.
  Every declaration whose name contains `mulBits` is renamed with `mulNat`, with no fuel argument and no hypothesis `k < 2 ^ fuel`: for instance `toPoint_mulBits`, `isOnCurve_mulBits_field`, `mulBits_eq_jacobian`, `mulBits_order_eq_infinity_iff`, `exists_eq_mulBits_generator` and `exists_mulBits_generator_of_decodePair`.
  `Jacobian.Coords.mulBits_scalar_zero`, `Jacobian.Coords.mulBits_succ`, `Jacobian.mulBits_zero` and `Jacobian.mulBits_succ` are removed.
  `Jacobian.Coords.neg`, `Jacobian.Coords.neg_spec`, `Jacobian.Coords.map_neg` and `Jacobian.Coords.mulNat_spec` are new.
  The subgroup check of SEC 1 (`Sec1.validatePublicKey`) and the ECMUL and ECPAIRING precompiles return the same results.

- In Lean, the KZG opening check multiplies the proof by `z` in `G1`, in place of the generator of `G2` ([#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Kzg.verifyKzgProofWith` (`Cryptography/Kzg/Core.lean`) checks `e(P - [y] + [z] proof, -[1]) * e(proof, [s]) = 1`, which is the former check by bilinearity.
  `Kzg.verifyKzgProofWith_iff` keeps its statement; a proof that unfolds the definition sees the new pairs.

- In Lean, the scalar product of `G1` and `G2` runs left to right on the non-adjacent form of the scalar, so it adds about a third as often as the bits, and with the mixed formulas on a point with `Z = 1` ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  `G1.mulNat` (`Cryptography/Bls/G1.lean`) runs `ScalarProduct.naf` by structural recursion, so the kernel evaluates it, and it gives the same points as before with other Jacobian coordinates.
  `G1.mulNat_def`, `G1.mulNatAux`, `G1.mulNatAux_eq` and `G1.map_mulNatAux` (`Cryptography/Proofs/Bls/CurveMap.lean`), and their `G2` names, are removed.
  `G1.TorsionCheck.mulNatAux` and `coords_mulNatAux` become `mulNat` and `coords_mulNat` (`Cryptography/Proofs/Bls/G1NatCheck.lean`, `G1TorsionCheck.lean`).
  `CofactorCertificate.negXAux`, `clearAux`, `map_negXAux`, `map_clearAux`, `negXAux_eq` and `clearAux_eq` (`Cryptography/Proofs/Bls/CofactorCertificateHelpers.lean`) are removed: the kernel checks run `HashToCurve.clearCofactor` itself.
  The certificates `nsmul_zero_cert` (`G1Rotation.lean`, `CofactorCertificateHelpers.lean`), `nsmul_ne_cert` (`G1Rotation.lean`) and `not_nsmul_cert` (`CofactorIndependence.lean`) lose their fuel argument and its bound.
  The `*_clear_zero` witnesses (`CofactorPoints.lean`) and `cofactor_zero_cert` state their check on `HashToCurve.clearCofactor` in place of `clearAux`.
  `G1.Law.mulNat_one`, `G1.mul_one` and `G2.mul_one` (`Cryptography/Proofs/Kzg/CeremonyChecks.lean`) no longer assume a finite point.

- In Lean, the endomorphisms `psi` and `psi2` of the twist read Jacobian coordinates, so the cofactor clearing of G2 and the subgroup check of G2 invert no element that depends on the point ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  `G2.psi` (`Cryptography/Bls/G2.lean`) maps a finite point `(X, Y, Z)` to `(c1 conj(X), c2 conj(Y), conj(Z))`, and `HashToCurve.psi2` (`Cryptography/Bls/HashToCurve.lean`) maps it to `(c1Psi2 X, -Y, Z)`, in place of affine points with `Z = 1`.
  They give the same points of the curve as before, with other Jacobian coordinates.
  `psi2_cube_noninf` (`Cryptography/Proofs/Bls/CofactorAlgebra.lean`) now states that, on a finite point, three applications of `psi2` give `G2.neg P`, and `psi2_neg_y` (`Cryptography/Proofs/Bls/HashToCurveValidity.lean`) that `psi2` negates the Jacobian `y`.
  `G2.rep_eq_smul`, `G2.toAffine_eq_mul_inv` and `G2.rep_eq_smul_toAffine` (`Cryptography/Proofs/Bls/G2Group.lean`) are new, and the private copy of the first in `Isogeny.lean` is gone.
  `HashToCurve.rep_psi` and `Fp2.conjugate_zero`, `conjugate_one`, `conjugate_inv` and `conjugate_isZero` (`Cryptography/Proofs/Bls/Fp2.lean`) are new.

- In Lean, the square root in `Fp2` from a root of the norm no longer inverts an element of the base field that depends on its input ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  The base-field operation `BaseField.sqrtCandidate` (`Cryptography/BaseField.lean`) becomes `BaseField.invSqrtCandidate`, the power `r = a^((q - 3) / 4)`, from which `a r` is a candidate root and `a r r^2` its inverse.
  `Fp2.sqrtOfNormRoot` (`Cryptography/Fp2.lean`) reads it, and `HashToCurve.sqrtRatio` reads it in place of `BaseField.powNat` by the removed constant `HashToCurve.rootExponent`.
  `Bls.Fp.sqrtExponent` becomes `Bls.Fp.invSqrtExponent`, and its lemma `val_sqrtExponent` becomes `val_invSqrtExponent`, which moves from `Cryptography/Bls/Fp.lean` to `Cryptography/Proofs/Bls/FpZMod.lean`.
  `Bls.Fp.invSqrtCandidate` is new.
  `Bls.Fp.sqrtCandidate` is now `a` times `Bls.Fp.invSqrtCandidate a`, with the same value.
  `BaseField.Hom.map_sqrtCandidate` becomes `map_invSqrtCandidate`, `Fp.baseField_sqrtCandidate` becomes `Fp.baseField_invSqrtCandidate`, and `Fp.powLimbs_sqrtExponent` becomes `Fp.sqrtCandidate_eq_powNat` and `Fp.invSqrtCandidate_eq_powNat`.
  `Fp2.sqrt_eq_some_cases` (`Cryptography/Proofs/Fp2.lean`) states the new steps, and `Fp.mul_invSqrtCandidate` and `Fp.inverse_two_mul_sqrtCandidate` are new.
  Over `Fp` and its model, the roots, the hash to G2 and the decompression of G2 return the same values as before.

- In Lean, the rules of a relation of frames see the refund counter ([#4951](https://github.com/ethereum/EthLib/issues/4951)).
  `Evm.StaticStep` has a new field, `refund`: a static step keeps the refund counter, so an anonymous constructor needs one more argument.
  The rules split: `Evm.FrameStepRules` holds the rules of one frame, and `Evm.OrdinaryStepRules` extends it with the rule for a caller that takes in a child.
  The rule for SSTORE names the refund of the write, from the original, current and new words, in place of any gain, so it takes one argument less.
  The rule for a nonce raises the nonce of the account of the frame only, the account that CREATE and CREATE2 raise, so it takes no address.
  `Evm.nonceOrCodeFreshSlots` now unfolds to `Evm.nonceOrCodeSlots` of the fresh slots.
  `Transactions.keptOrWiped_applyAuthorization` and `Transactions.keptOrWiped_foldlM_applyAuthorization` are gone; `Transactions.rel_applyAuthorization` and `Transactions.rel_foldlM_applyAuthorization` prove the same for any relation of states that each write keeps.

- The consensus vectors move to consensus-specs `v1.7.0-beta.5` ([#1368](https://github.com/ethereum/EthLib/issues/1368)).
  In Lean, `Config.INCLUSION_LIST_DUE_BPS` is 7500 basis points in both configurations, in place of 6667: that is 9 s of a 12-second slot, as EIP-7805 states.
  The new field `Config.MIN_TRANSACTION_GAS`, 4096 in both configurations, is a lower bound on the gas of one transaction from Gloas, and the Beacon API lists it.
  The upgrade to Gloas clears the availability bit of the payload of the fork slot ([#3515](https://github.com/ethereum/EthLib/issues/3515)).
  `upgradeToGloas_executionPayloadAvailability` (`Consensus/Proofs/Transition/Upgrade.lean`) shows that every other bit is set.
  From Heze, the store that starts from an anchor records the payload of the anchor as satisfying its inclusion lists.
  `getForkchoiceStore_heze` (`Consensus/Proofs/ForkChoice/Store.lean`) states it.
  At Fulu, the data of a block is available only when each sampled column carries its header and an inclusion proof to its body.
  `columnsAvailable_ok_iff`, `validateDataAvailability_ok_of_fulu` and `validatePayloadData_ok_iff` (`Consensus/Proofs/ForkChoice/Handlers.lean`) state the new check.
  From Gloas, the proposer decides whether to build on the full head at the slot of its state, not at the current slot of the store.
  `payloadParentGloas_eq_ok` (`Engine/Proofs/PreparePayload.lean`) no longer states a current slot, and its two cases read the decision at the slot of the state.
  From Gloas, envelope gossip rejects a payload with more transactions than its highest gas limit allows, divided by `MIN_TRANSACTION_GAS`.
  The chain theorems of the envelope topic (`Consensus/Proofs/Gossip/Payload.lean`) take that limit and the division as hypotheses.
  From Gloas, bid gossip ignores a bid that arrives before the payload votes of the slot before it are due.
  It also ignores a bid on the parent of the head unless the bid is for the next slot and the head is late or its proposer equivocated.
  `isBidCompatibleWithHead_eq_ok_iff` (`Consensus/Proofs/Gossip/Bid.lean`) states these results, and the chain theorems of the bid topic take the deadline as a hypothesis.
  From Gloas, envelope gossip rejects a payload whose block hash is not the hash of its execution header.
  The consensus rule takes that hash as a parameter (`BlockHashOf`), and the Engine layer computes it with `envelopeBlockHash`.
  `envelopeBlockHash_eq_of_toBlock` (`Engine/Proofs/ExecutionEngine.lean`) shows that it is the block hash of a payload whose block, built by `ExecutionPayload.toBlock` at the fork of the envelope, passes the block hash check.
  `validateExecutionPayloadEnvelope`, `GossipMessage.validate`, `validateGossipMessage`, `validateGossipInput`, `gossipValidationOf` and `apiPostOf` take a new `blockHashOf` argument, and `SubmitContext` has a new field `blockHashOf`.
  `gossipValidationExport` and `apiPostExport` move from `EthLib.Consensus.Exports` to `EthLib.Engine.Exports` (`Engine/Exports/Gossip.lean`), with the same C symbols.

- In Lean, the MODEXP output (`Evm.Precompiles.Modexp.compute`) reads the modulus first, and reads the base and the exponent only for a modulus other than 0 ([#4950](https://github.com/ethereum/EthLib/issues/4950)).
  Its value is unchanged, and `compute_data` keeps its statement, but a proof that unfolds the definition sees the new order.
  Before Fusaka, such a call costs the least price, whatever the exponent length.
  The definition no longer relies on the compiler to skip reading the exponent.

- A creation at an address with storage but no code and nonce 0 now succeeds and wipes that storage, at every fork ([#4960](https://github.com/ethereum/EthLib/issues/4960)).
  `State.TransactionState.accountDeployable` reads only the nonce and the code, by EIP-684, since no fork activates EIP-7610.
  `accountHasStorage`, `accountHasStorage_eq_true_iff`, `accountHasStorage_congr`, `AgreesOn.accountHasStorage_eq` and `AgreesOn.accountDeployable_eq_of_tracker` are removed, `accountDeployable_eq_true_iff` loses its storage conjunct, and `accountDeployable_congr` and `AgreesOn.accountDeployable_eq` lose their storage hypothesis.
  The rebuild property of a block access list (`State.RebuildInvariant`, `Evm.RebuildEnd`) now asks that no account with nonce 0 and no code hold storage, not only no empty account, since a creation wipes such storage and the list does not record it.
  `RebuildState.blockStorage_of_empty` becomes `RebuildState.blockStorage_of_not_hasNonceOrCode`, and `Evm.not_hasNonceOrCode_iff` is new.
  The noninterference proofs lose the sets that a creation read under EIP-7610: `CandidatesIn`, `TransactionState.candidateStorage`, `TransactionState.NoNewCandidate` and its lemmas, `BlockAccessList.NamesCandidate`, the files `Proofs/Evm/Call/Candidate.lean` and `Proofs/Transactions/Candidate.lean`, and the `allStorage` set of `AgreesOn`, `FrameAgrees`, `StepAgrees` and `CoversBlock`.
  `step_agrees`, `messageInstruction_agrees`, `processMessage_agrees`, `processCreateMessage_agrees`, `prepareFirstFrame_agrees`, `prepareFirstFrame_agrees_error` and `processMessageCall_agrees` lose their hypothesis on those sets.
  `Logic.createKind_stored`, `Logic.create_stored` and `Logic.create2_stored` lose their hypothesis that no slot fact gives the new address a word.

- In Lean, the relation that a state reads as another moves from `Logic.ReadsAs` (`Execution/Proofs/Evm/Logic/Keeps.lean`) to `State.TransactionState.ReadsAs` (`Execution/Proofs/State/Frame.lean`), with its definition unchanged.
  Its lemmas `refl`, `trans`, `recordAccountRead` and `recordStorageRead` move with it, and `routeState` keeps its file under the new namespace.
  The theorems on a failed call, in files that `Logic/Keeps.lean` imports, then state it by name.

- In Lean, a run with no frame at an account keeps its storage, or wipes it only from an account that was empty at its start ([#4793](https://github.com/ethereum/EthLib/issues/4793)).
  `KeptOrWipedEmpty` and `EmptyAt` (`Execution/Proofs/State/Wiped.lean`) state it, with the fact that an account empty at the end was empty at the start.
  `RunBurns.keptOrWipedEmpty`, `keptOrWipedEmpty_processMessage_of_away` and `keptOrWipedEmpty_processCreateMessage_of_away` (`Execution/Proofs/Evm/Call/StorageAway.lean`) replace `RunBurns.keptOrWiped`, `keptOrWiped_processMessage_of_away` and `keptOrWiped_processCreateMessage_of_away`.
  They also show that the run does not mark the account for deletion unless it was marked at its start.
  They ask `BurnStart.Funded` of the start: `SenderHasNonce` of the first message, and no code address for a creation.
  `keptOrWipedEmpty_processMessageCall_of_away`, `keptOrWipedEmpty_runTransaction_of_away` and `keptOrWipedEmpty_processTransaction_of_away` (`Execution/Proofs/Transactions/StorageAt.lean`) replace the `keptOrWiped` theorems of the same names, and ask `CodelessAtZero` of the authorizations.
  `keptOrWipedEmpty_systemCall_of_away` (`Execution/Proofs/Blocks/StorageAt.lean`) replaces `keptOrWiped_systemCall_of_away`, with the same hypotheses.
  The form over transactions without `CodelessAtZero` is dropped; `KeptOrWipedEmpty.keptOrWiped` gives the old conclusion from the new one.
  `step_eq_child_caller` (`Execution/Proofs/Evm/Call/StepRules.lean`) shows that a message that a step sends moves value only from the account of the frame.
  `message_depositCode` moves to `Execution/Proofs/Evm/Call/ToDelete.lean` and `caller_transactionMessage` to `Execution/Proofs/Transactions/Process.lean`, both now public.

- In Lean, the invariant of the storage of a contract no longer assumes that no other code has the Keccak-256 hash of its code ([#4794](https://github.com/ethereum/EthLib/issues/4794)).
  `CodeHyp.hashOnly` (`Execution/Proofs/Evm/Call/StorageInvariant.lean`), which is believed false for Keccak-256 as a function, is removed.
  The theorems instead assume that the runs they cover output and set no code that collides with the code: `Collides` and `NoCollision` (`Execution/Proofs/Evm/Call/StorageInvariant.lean`), and `CallApart`, `TransactionApartWith` and `TransactionApart` (`Execution/Proofs/Transactions/StorageInvariant.lean`), `SystemCallApart`, `BodyApart` and `BlockApart` (`Execution/Proofs/Blocks/StorageInvariant.lean`).
  `keepsAt_setCode`, `keepsAt_applyAuthorization`, `keepsAt_foldlM_applyAuthorization`, `prepareFirstFrame_keepsAt`, `goodAt_runFrame`, `goodAt_processMessage`, `goodAt_processCreateMessage` and the `goodAt` theorems over transactions, system calls, blocks and chains take these hypotheses.
  `goodAt_processMessageCall` also asks that a creation run the code of no account, and `prepareFirstFrame_keepsAt` also says that a creation keeps the code address of its message.
  `CallGood` and `CreateGood` also carry a certificate of the run, and `FramesKeepCode` gives the frame `NoCollision` and its runner `CallGood` and `CreateGood`.
  `BlockChain.Reaches` (`Execution/Proofs/Blocks/Reaches.lean`) takes a predicate on the chain, the fork and the block of each step instead of a set of forks.
  `HistoryStorage.codeHyp_CODE` takes no hypothesis: the kernel computes that the hash of the code is not that of the empty code.
  `ReachesAll`, `CallAll` and `TransactionAll` generalize `RunsAway`, `CallAway` and `TransactionAway`, which now unfold to them.
  `RunBurns.reaches_of_frame`, `RunBurns.reaches_of_call`, `step_eq_child_codeAddress`, `codeAddress_transactionMessage`, `CodeHyp.not_collides_empty`, `goodAt_depositCode`, `runBurns_of_childGood`, `FoldVisits` and `foldlM_ok_invariant_of_visits` are new.

- In Lean, the invariant of the storage of a contract no longer needs the account to have a nonce ([#4794](https://github.com/ethereum/EthLib/issues/4794)).
  `CreatesFresh` (`Execution/Proofs/Evm/Call/Fresh.lean`) now says that an account that a message creates had nonce 0 and no code at its start.
  Its new field `kept` says that an account with code keeps code, and `NoNewCode` states that an account has no code after a step exactly when it had none before.
  `CreatesFresh.trans` asks that an account that the second run allows have nonce 0 and no code in the first state, or be allowed there.
  A transaction then never creates an account that holds code, so `LiveAt` and `nonceLe_buyGas` are removed, and the theorems take `GoodAt` instead.
  `liveAt_processMessageCall`, `liveAt_runTransaction`, `liveAt_processTransaction`, `liveAt_incorporate`, `liveAt_join`, `liveAt_onBlock`, `liveAt_systemCall`, `liveAt_applyBody`, `liveAt_stateTransition` and `BlockChain.Reaches.liveAt` are renamed with `goodAt` in place of `liveAt`.
  `keepsAt_foldlM_createEther`, `keepsAt_payRewards` and `keepsAt_applyDaoFork` no longer give `NonceLe`.
  So `HistoryStorage.ring_of_reaches` also covers a contract with nonce 0.

- In Lean, the hash to G2 and the map to G2 of EIP-2537 no longer invert the denominator of the SSWU map nor those of the isogeny ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  The map follows RFC 9380, Appendices F.2 and G.1.
  `HashToCurve.simpleSwu` (`Cryptography/Bls/HashToCurve.lean`) returns `(xn, xd, y)` for the point `(xn / xd, y)` and no longer fails.
  It takes its root from the new `HashToCurve.sqrtRatio`, with the new constants `rootExponent` and `sqrtNegNormZ`.
  `sqrtNegNormZ` was a private constant over `Fp` in the proofs, and is now public at any base field.
  `sqrtRatio` inverts no element of `Fp2`, but its root takes two inversions of `Fp` through `Fp2.sqrtOfNormRoot`.
  `HashToCurve.isoMapG2` takes that triple and returns a Jacobian point whose `z` is in general not 1.
  `hashToG2` and `MapToCurve.mapToG2` give the same points as before, with other Jacobian coordinates.
  `Fp2.sqrtOfNormRoot` (`Cryptography/Fp2.lean`) is new: the complex method from a root of the norm, which `Fp2.sqrt` now calls.
  The previous definitions are now `HashToCurve.Affine.simpleSwu`, `Affine.isoMapG2`, `Affine.hashToG2` and `MapToCurve.Affine.mapToG2`, in the proof modules.
  They are the maps of RFC 9380 §6.6.2 and Appendix E.3 as written.
  `hashToG2_eq_affine`, `mapToG2_eq_affine`, `hashToG2_toAffine_eq_affine` and `mapToG2_toAffine_eq_affine` (`Cryptography/Proofs/Bls/HashToCurveAffine.lean`) state that both give valid points with the same group element and the same affine coordinates.
  `simpleSwu_ok`, `isoMapG2_curve_eq` and `isoMapG2_valid` become `Affine.simpleSwu_ok`, `Affine.isoMapG2_curve_eq` and `Affine.isoMapG2_valid`.
  The previous `simpleSwu_curve_eq` and `simpleSwu_isoMapG2_valid` become `Affine.simpleSwu_curve_eq` and `Affine.simpleSwu_isoMapG2_valid`.
  `simpleSwu_curve_eq` and `simpleSwu_isoMapG2_valid` now take `u` alone, and `map_simpleSwu` and `map_isoMapG2` state the maps of the new forms.
  The theorems `sqrtRatio_fst`, `sqrtRatio_snd`, `sqrtNegNormZ_sq`, `simpleSwu_eq_affine`, `simpleSwu_xd_ne_zero`, `isoMapG2_valid_toPoint`, `toPoint_isoMapG2_simpleSwu`, `map_sqrtRatio` and `map_sqrtNegNormZ` are new, as are `Fp2.sqrtOfNormRoot_mul_self` (`Cryptography/Proofs/Bls/Fp2.lean`) and `Fp2.map_sqrtOfNormRoot` (`Cryptography/Proofs/Bls/BaseFieldMap.lean`).
  `hashToFieldFp2_two_ok` is now public.
  `Bls.Fp.powNat` reads an exponent below `p` as twelve limbs, four bits at a time.
  `Fp.toZMod_powNat` and `Fp.powNat_eq_pow` keep their statements, but `powNat_eq_pow` no longer holds by `rfl`.

- In Lean, the product of the quadratic extension takes three products of its base field instead of four, by the Karatsuba method ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Fp2.mul` (`Cryptography/Fp2.lean`) computes the coefficient of `i` as `(a0 + a1)(b0 + b1) - a0 b0 - a1 b1`, over BLS12-381 and alt_bn128.
  The generic `Fp2.mul_c1` (`Cryptography/Proofs/Fp2.lean`) states that form, holds by `rfl`, and is no longer a simp lemma.
  `Fp2.mul_c1_eq` (same file) is new: the form `a0 b1 + a1 b0`, for a base field with an embedding into a field.
  `Bls.Fp2.mul_c1` and `AltBn128.Fp2.mul_c1` keep their statements and their simp attribute, through `Fp2.mul_c1_eq`.

- In Lean, the line of each Miller step over BLS12-381 takes fewer products of `Fp` ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `millerDouble` and `millerAdd` (`Cryptography/Bls/Pairing.lean`) square with `FieldOps.square`, write the products by 2 and 3 as sums, and multiply by the coordinates of `P` with `Fp2.mulFp`, so a proof that unfolds them sees these forms.
  `Fp2.mulFp` (`Cryptography/Fp2.lean`) is new: the product by an element of the base field, with two products of it.
  `Fp2.mulFp_eq`, `Fp2.mulFp_c0` and `Fp2.mulFp_c1` (`Cryptography/Proofs/Fp2.lean`) and `Fp2.map_mulFp` (`Cryptography/Proofs/Bls/BaseFieldMap.lean`) are new.
  Every public statement about the pairing is unchanged.

- In Lean, the field operations have a square, and `Fp2` squares with two products of its base field instead of four ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `FieldOps.square` (`Cryptography/BaseField.lean`) is a new field of the class, which defaults to `a * a`, and `Fp2.square` (`Cryptography/Fp2.lean`) sets it for the extension.
  `FieldOps.Hom` and `FieldOps.Embedding` (`Cryptography/Proofs/BaseField.lean`) gain the law `map_square`, so a caller that builds one gives that law too.
  `G1.double`, `G1.addGeneral` and `G1.addMixed` (`Cryptography/Bls/G1.lean`) square with `FieldOps.square`, so they unfold to it, over `Fp` and over `Fp2` for G2.
  `Fp2.square_eq` (`Cryptography/Proofs/Fp2.lean`) states that the square is `a * a`, for a base field with an embedding into a field.
  `Fp2.map_square` (`Cryptography/Proofs/Bls/BaseFieldMap.lean`) and the lemmas `Fp2.fieldOps_square`, `Fp2.square_c0` and `Fp2.square_c1` (`Cryptography/Proofs/Fp2.lean`) are new.
  Every public statement about the curves is unchanged.

- In Lean, the inverse of `Fp` is `a ^ (p - 2)` on the Montgomery form, by Fermat's little theorem, as for `Fr` ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Bls.Fp.inverse` (`Cryptography/Bls/Fp.lean`) unfolds to `Montgomery.inv` instead of the extended Euclidean algorithm, so `Bls.Fp.inverse_eq_inv` holds by `rfl`.
  `Bls.Fp.toZMod_inverse` and every other statement about `Fp` are unchanged.
  `Bls/Fp.lean` and `Proofs/Bls/FpZMod.lean` no longer import the Euclidean inverse, so a user of `euclid` or `Fin.inverse` imports `Cryptography/Inverse.lean` or its proofs directly.

- In Lean, the rows of the `Fp` product on six 64-bit words keep no word above the six ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)).
  `Word64.row6` and `Word64.reduce6` (`Cryptography/Word64/Six.lean`) now take and return `Word64.Words6` instead of `Word64.Acc6`.
  `Word64.row6_spec` asks for `2 * p.val < 2^384`, and `Word64.reduce6_val` no longer does.
  `Word64.mul6_spec` and every statement about `Fp` are unchanged.

- In Lean, the scalar field `Fr` of BLS12-381 multiplies, adds and subtracts on four 64-bit words ([#2478](https://github.com/ethereum/EthLib/issues/2478), [#2479](https://github.com/ethereum/EthLib/issues/2479)), through `Word64.mul4`, `Word64.addMod4` and `Word64.subMod4` (`Cryptography/Word64/Four.lean`), with the laws `Word64.mul4_spec`, `Word64.addMod4_spec` and `Word64.subMod4_spec`.
  `Bls.Fr.mulWords`, `Bls.Fr.addWords` and `Bls.Fr.subWords` set the fields of `Bls.Fr.params`, and `Bls.Fr.mulWords_eq`, `Bls.Fr.addWords_eq` and `Bls.Fr.subWords_eq` state that they agree with the 32-bit limbs, so every statement about `Fr` is unchanged.
  The eight limbs of `Montgomery.Limbs 8` are stored two to a word in `Word64.Raw`, so the structure `Montgomery.Limbs8` is removed, and the literals of `Fr` and of the secp256k1 and secp256r1 constants on eight limbs are four 64-bit words.
  `Bls.Fr.pLimbs`, `Bls.Fr.val_pLimbs`, `Bls.Fr.pinv`, `Bls.Fr.pinvWord`, `Montgomery.Limbs.val_raw`, `Word64.Raw.limb`, `Word64.Raw.limb_lt`, `Word64.Raw.val_eq_sum`, `Word64.Raw.val_lt`, `Word64.Raw.mask`, `Word64.Raw.val_mask`, `Word64.row4`, `Word64.row4_spec`, `Word64.reduce4`, `Word64.reduce4_val`, `Word64.addBack4` and `Word64.addBack4_val` are new.
  `Montgomery.Internal.eq_of_radix_mul_mod` replaces the private lemma of `Fp` that cancels the radix.
  `Montgomery.mulCore_eq` is removed, since no specification uses it any more: the default product of `Montgomery.Modulus` unfolds `Montgomery.mulCore` directly.
  `Word64.low_clear`, `Word64.pairLimbs`, `Word64.pairLimbs_toNat`, `Word64.pairLimbs_low`, `Word64.pairLimbs_high` and `Word64.eq_of_halves` move from `Cryptography/Word64/Six.lean` to `Cryptography/Word64.lean`, and `low_clear` becomes public.
  In `Cryptography/Proofs/Word64.lean`, `wide` and `narrow` are now the conversions `Raw.words` and `Raw.fromWords` on `Limbs.T 8`, and `join` is removed.

- In Lean, the bridge from one counter of gas to the state gas meter of EIP-8037 accepts GAS right before a call ([#4790](https://github.com/ethereum/EthLib/issues/4790)).
  `Evm.Logic.SupportedCode` (`Execution/Proofs/Evm/Logic/MeterReach.lean`) accepts GAS when the next opcode is a call, and `Evm.Logic.meterSupported_of_supportedCode` gives that case.
  Right after GAS, each frame holds its own execution gas left on its stack (`Evm.Logic.GasPending`, `MeterCall.lean`).
  The call then asks the state gas meter for more gas, by exactly its excess of execution gas (`Evm.Logic.AsksMore`), and `Evm.Logic.callStep_asks` lifts that step.
  `Evm.Logic.messageCallGas_mono`, `Tracks.chargeCall` and `Tracks.payCall` take a request of more gas, within that excess.
  GAS pushes a word, so the lifts ask that the execution gas held under the state gas meter fit a word.
  `Evm.Logic.Reaches.followsMeter` and `Reaches.followsMeter_revert` take that bound, and `Reaches.followsMeter` asks for a stopped frame.
  `Evm.Logic.Covered` adds the bound, and `Evm.Logic.Reaches.meterCovers` lifts a run to a frame that follows or waits for its call (`Evm.Logic.MeterCovers`).

- In Lean, the sum and the difference of the BLS12-381 base field run on six 64-bit words, through `Word64.add6` and `Word64.sub6` (`Cryptography/Word64/Six.lean`), with the laws `Word64.add6_spec` and `Word64.sub6_spec`.
  `Word64.sum6`, `Word64.diff6`, `Word64.Words6.mask` and `Word64.addBack` are the steps they share, with `Word64.sum6_val`, `Word64.diff6_val`, `Word64.Words6.val_lt`, `Word64.Words6.val_mask` and `Word64.addBack_val`.
  `Word64.reduce6` now reads its difference from `Word64.diff6`.
  `Montgomery.Modulus` gains the fields `add` and `sub`, whose defaults are the sum and the difference on 32-bit limbs, so the other moduli keep their arithmetic.
  `add_spec` and `sub_spec` state that a modulus's own choice agrees with them on inputs below `p`.
  `Bls.Fp.addWords` and `Bls.Fp.subWords` set them for `Fp`: `Bls.Fp.addWords_eq` and `Bls.Fp.subWords_eq` state that they agree with the 32-bit limbs, and `Bls.Fp.addWords_val` and `Bls.Fp.subWords_val` give their values.
  `Montgomery.addLimbs_spec`, `Montgomery.subLimbs` and `Montgomery.subLimbs_spec` are removed: use `Montgomery.Modulus.add_val` and `Montgomery.Modulus.sub_val`, or the new `Montgomery.addCore_val` and `Montgomery.subCore_val` for the limbs of any modulus.

- In Lean, the bridge from one counter of gas to the state gas meter of EIP-8037 covers the four calls ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `Evm.Logic.callStep_bridge` (`Execution/Proofs/Evm/Logic/MeterCall.lean`) lifts the step of CALL, CALLCODE, DELEGATECALL and STATICCALL, with no hypothesis on the gas they ask for or on the reservoir.
  When the step sends a message, the message under the state gas meter has at least its gas (`Evm.Logic.MessageCovers`), and the two callers resume alike (`Evm.Logic.ResultLifts`, inside `Evm.Logic.StepLifts`).
  `Evm.Logic.meterSupported` (`MeterReach.lean`) now accepts the calls, so `Evm.Logic.Reaches.followsMeter` carries a run of code that holds calls.
  GAS and the creations stay out.
  `Evm.Logic.instruction_isSome_of_meterSupported` takes a proof that the opcode is no call (`Evm.Logic.callKindOf`), and `Evm.Logic.step_of_callKindOf` gives the step of a call.

- In Lean, the byte checks of the request contracts are one function, `holdsExcept` with `getElem_of_holdsExcept` (`Execution/Proofs/Blocks/SystemCall/RequestQueue.lean`) ([#4796](https://github.com/ethereum/EthLib/issues/4796)).
  `feePathNat` (`FeePath.lean`), `DequeueTailCode.holdsNat` (`DequeueTail.lean`) and `AddPathCode.holdsExcept` (`AddPath.lean`) are removed; `FeePathCode.byte_ofNat` and `DequeueTailCode.byte_ofNat` take the check of `holdsExcept`.

- From Gloas, the aggregate endpoint and the events of the head, of a reorganization and of a finalized checkpoint read the node of the fork choice that they resolve to, not a block root ([#4627](https://github.com/ethereum/EthLib/issues/4627)).
  The aggregate reads the full node when the index of its data is 1, so an aggregate that votes for an optimistic payload gets code 503; other data reads the pending node, EthLib's choice.
  The head and the reorganization read the head node with its payload status, and the finalized checkpoint reads the pending node of its block.
  In Lean, `BeaconApi.attestationNode` (`Consensus/BeaconApi/ValidatorData.lean`) gives the node of attestation data, and `chainEvents` and `headEvent` (`ChainEvents.lean`) take an `OptimisticStore` instead of a function on roots.
  In `Consensus/Proofs/BeaconApi/ValidatorData.lean`, `aggregateAttestation_matching` states `isNodeExecutionOptimistic optimistic (attestationNode fork aggregate.data) = false`, and the theorems on the aggregate from Electra state it of `first.data`.
  `checkVerified` now checks the pending node of the block through `checkNodeVerified`, one implementation of the check.
  The Python `api_chain_events` reads `optimistic_roots` as the blocks whose own payload is not verified, so from Gloas a head event of such a block is optimistic only for its full node.
  Migration: pass the optimistic store to `chainEvents`, and read the node of the data where the theorems read its block root.

- In Lean, the rules of CALL with a value (`Execution/Proofs/Evm/Logic/Call.lean`, `Effect.lean`) hold at every fork from Berlin, with one counter of gas ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `callStep_value`, `callStep_value_low`, `callValue`, `callValueLow` and `callValue_stored` lose the hypothesis `fork < .glamsterdam`.
  They state the price of a new account as `callNewAccountGas`, which adds the state gas of EIP-8037 from Glamsterdam to `callNewAccountCost`.
  `callValue_stored` asks for `callBaseCost fork true` in place of 2600.
  Migration: drop the hypothesis, and rewrite with `callNewAccountGas_of_lt` and `callBaseCost_of_berlin` before Glamsterdam.

- In Lean, `spec_add` of the withdrawal and consolidation request contracts (`Execution/Proofs/Blocks/SystemCall/WithdrawalRequests.lean`, `ConsolidationRequests.lean`) holds at every fork from Shapella, Glamsterdam included, on the one-counter meter ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  It loses the hypothesis `fork < .glamsterdam`, and its gas hypothesis becomes `200000 * storageGasScale fork + 100 * m ≤ gas`.
  `AddPathCode.spec_add` (`AddPath.lean`) loses `fork < .glamsterdam` as well, and scales its budget and its bound by `storageGasScale fork`.
  Its steps `head_then`, `word_then`, `words_then` and `last_then` lose `fork < .glamsterdam` and scale their budgets the same way.

- In Lean, the product of the BLS12-381 base field runs on six 64-bit words, through `Word64.mul6` (`Cryptography/Word64/Six.lean`), with the law `Word64.mul6_spec`.
  `Bls.Fp.mulWords` is that product on the constants `Bls.Fp.pLimbs`, now `@[noinline]` so that its words stay in memory, and `Bls.Fp.pinvWord`.
  `Bls.Fp.mulWords_eq` states that it equals the twelve-limb CIOS product, so the field and every statement above it are unchanged.
  `Word64.low_toNat`, `Word64.high_toNat` and `Montgomery.Limbs.val_words6` are new.
  `Bls.Fp.mulLow` and `Bls.Fp.mulHigh` are removed, and so are the generic `Montgomery.mulRows`, `mulLow`, `mulHigh`, `mulHigh_mulLow`, `Internal.load_zero`, `Internal.load_pack` and `Internal.loop_add`, which only they used.
  The twelve limbs of `Montgomery.Limbs 12` are stored two to a word in `Word64.Words6`, so the structure `Montgomery.Limbs12` is removed, and the literals of `Fp` are six 64-bit words.
  `Montgomery.Internal.eq_of_num_eq` and `Montgomery.Limbs.val_injective` move from `Cryptography/Proofs/Montgomery/Core.lean` to `Montgomery/Words.lean` and `Montgomery/Limbs.lean`, with their statements unchanged.

- In Lean, the rules of a frame that knows slots for the calls that send no value of their own (`Execution/Proofs/Evm/Logic/Effect.lean`) hold at every fork from Berlin, with one counter of gas ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `callKind_stored`, `call_stored`, `staticcall_stored`, `delegatecall_stored` and `callcode_stored` lose the hypothesis `fork < .glamsterdam`, and ask for `callBaseCost fork true ≤ gas` in place of `2600 ≤ gas`.
  `callCost` and `callGas` state the price of the access as `callBaseCost fork cold`, in place of `if cold then 2600 else 100`.
  `callValue_stored` keeps `fork < .glamsterdam`, and its terms change through `callCost` and `callGas`.
  Migration: drop the hypothesis, and rewrite with `callBaseCost_of_berlin` before Glamsterdam.

- In Lean, the words and the log data of a request of the withdrawal and consolidation request contracts are defined once, as `requestWordsOf` and `requestLog` (`Execution/Proofs/Blocks/SystemCall/AddPath.lean`) ([#4796](https://github.com/ethereum/EthLib/issues/4796)).
  `requestWords` and `logData` of each contract keep their names and values, and now unfold to them.

- In Lean, the rules of the calls that send no value of their own (`Execution/Proofs/Evm/Logic/Call.lean`) hold at every fork from Berlin, with one counter of gas ([#4788](https://github.com/ethereum/EthLib/issues/4788), [#4790](https://github.com/ethereum/EthLib/issues/4790)).
  `callKindWith`, `callWith`, `call`, `staticcallWith`, `staticcall`, `delegatecallWith`, `callcodeWith`, `staticcall_noCode` and `staticcall_noCode_returndatasize` lose the hypothesis `fork < .glamsterdam`.
  They state the price of the access as `callBaseCost fork cold`, in place of `if cold then 2600 else 100`, so a cold access costs 3000 from Glamsterdam by EIP-8038.
  Migration: drop the hypothesis, and rewrite with `callBaseCost_of_berlin` before Glamsterdam.

- From Gloas, the Beacon API reads whether a response is optimistic from the node of the fork choice that the request resolves to, as consensus-specs v1.7.0-beta.5 states ([#4627](https://github.com/ethereum/EthLib/issues/4627)).
  The attestation data reads the head node, with its payload status; a request for a block resolves to the pending node of the block, which reads the payload that the block builds on, EthLib's choice.
  A payload that no known block names counts as verified, and a node of a block that the store does not know reads its root.
  In Lean, `BeaconApi.isNodeExecutionOptimistic` and `checkNodeVerified` (`Consensus/BeaconApi/Identifiers.lean`, `ValidatorData.lean`) read a node, and `isExecutionOptimistic` reads the pending node of a block.
  The theorems on the attestation data of `Consensus/Proofs/BeaconApi/ValidatorData.lean` state `isNodeExecutionOptimistic optimistic head`.
  Migration: read the head node where the theorems read its root.

- In Lean, `Evm.Logic.NoCodeSucceeds` (`Execution/Proofs/Evm/Logic/Call.lean`) also asks that a call to no code returns no output ([#4790](https://github.com/ethereum/EthLib/issues/4790)).
  A runner that meets it, such as the interpreter by `meets_process_noCode`, now gives both facts.

- In Lean, `Evm.Logic.opWidth` (`Execution/Proofs/Evm/Logic/MeterReach.lean`) gives 2 bytes to DUPN, SWAPN and EXCHANGE, in place of 1 ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `Evm.Logic.nextOpcode_eq` now takes a proof that the opcode is not DUPN, SWAPN or EXCHANGE.

- From Gloas, the latest verified ancestor walks the nodes of the fork choice and returns a node, as consensus-specs v1.7.0-beta.5 does ([#4627](https://github.com/ethereum/EthLib/issues/4627)).
  An optimistic node reads as the pending node of its block, and an optimistic pending node climbs to the node of its parent.
  The walk stops at a node that is not optimistic, or at a node of the genesis block, where it failed before.
  `latest_verified_ancestor` of `ethlib.consensus` returns the root and the status code of the node; before Gloas the status is the one given.
  In Lean, `OptimisticStore.latestVerifiedAncestor` (`Consensus/ForkChoice/OptimisticSync.lean`) returns a `ForkChoiceNode`, through the new `latestVerifiedNode` from Gloas.
  `OptimisticStore.isNodeOptimistic` gives the optimism of any node, and the head rule reads it.
  `ForkChoiceNode.heldPayloads`, `latestVerifiedAncestor_eq_error_of_optimistic`, `latestVerifiedAncestor_eq_error_of_payloadChain` and `latestVerifiedAncestor_ne_root` are removed.
  `latestVerifiedAncestor_of_lt_glamsterdam`, `latestVerifiedAncestor_spec` and `latestVerifiedAncestor_of_glamsterdam` (`Consensus/Proofs/ForkChoice/OptimisticSync.lean`) state the node; `latestVerifiedNode_spec`, `latestVerifiedNode_of_not_optimistic`, `latestVerifiedNode_of_full_optimistic` and `latestVerifiedNode_climb` are new.
  Migration: read the root of the returned node.

- In Lean, the rules of `Execution/Proofs/Evm/Logic/Known.lean` for MSTORE, MSTORE8, MCOPY, CALLDATACOPY and CODECOPY keep the parts of a fact outside the range they write, as `keep start length facts`.
  Before, they kept only the facts apart from the range, `facts.filter (Apart start length)`, and dropped a fact that the write overlaps in part.
  `known_of_write` changes the same way, and `holdsAll_memoryWrite_keep` is the new form of `holdsAll_memoryWrite`, which still holds.
  `mload_known_read` and `keccak256_known_read` read a range along adjacent facts, or within one, through `readFacts`, and `evm_stepK` applies them, with the tactic `evm_read`.
  `revert_none` reverts with no output from any memory ([#4789](https://github.com/ethereum/EthLib/issues/4789)).

- In Lean, the fee of the withdrawal and consolidation request contracts is defined once, on the structure of a request contract (`Execution/Proofs/Blocks/SystemCall/RequestQueue.lean`) ([#4796](https://github.com/ethereum/EthLib/issues/4796)).
  `WithdrawalRequests.fee` and `ConsolidationRequests.fee` are removed: use `WITHDRAWAL_REQUEST.fee` and `CONSOLIDATION_REQUEST.fee`.
  `getFeeResult` and `pays` of each contract now unfold to the same functions of the structure.

- A churn limit fails with a division by zero when its quotient from the configuration is 0, as the source does ([#4579](https://github.com/ethereum/EthLib/issues/4579), [#4580](https://github.com/ethereum/EthLib/issues/4580)).
  Before, Lean's `x / 0 = 0` gave the least churn, so the transition and the weak subjectivity period went on.
  The quotients are `CHURN_LIMIT_QUOTIENT` (the validator churn before Electra, the balance churn from Electra), and `CHURN_LIMIT_QUOTIENT_GLOAS` and `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` (from Gloas).
  The error is `AccessorError.arith .divisionByZero`, inside `TransitionError.accessor` or `WeakSubjectivityError.accessor`.
  In Lean, `getValidatorChurnLimit` and `getValidatorActivationChurnLimit` return `Except AccessorError UInt64`.
  The theorems that read the validator churn limit as a number take it from a hypothesis `getValidatorChurnLimit config state = .ok limit`.
  Those are `exitQueueEpoch_churn`, `computeWeakSubjectivityPeriodPhase0_le`, `accountable_safety_of_weakSubjectivityPeriod_of_lt_electra`, `validatorChurnLimit_le_of_active` and `validatorChurnLimit_le_cohortCap`.
  `getValidatorActivationChurnLimit_le` takes the activation limit from a hypothesis, and gives the churn limit that it caps.
  The three `processRegistryUpdates` theorems of `Consensus/Proofs/Transition/EpochUpdates.lean` name the limit of activations.
  Before Electra, the totality theorems of the registry updates, the exits, the epoch and the upgrade to Electra take `config.CHURN_LIMIT_QUOTIENT ≠ 0`, and `upgradeNext_exists_ok` takes it for a Deneb state.
  From Electra, those of the registry updates and the exits, `depositChurnLimit_exists_ok`, `processPendingDeposits_total` and `processPendingBalances_total` take the quotient of exits of their fork: `CHURN_LIMIT_QUOTIENT_GLOAS` from Gloas, and `CHURN_LIMIT_QUOTIENT` before.
  `getValidatorChurnLimit_of_exitQueueEpoch` and `getValidatorChurnLimit_of_computeWeakSubjectivityPeriodPhase0` give the churn limit from a successful exit queue or Phase 0 period.
  The run-level totality theorems keep their statements, since `RunConditions.configPositive` gives these quotients.
  Migration: pass the field `churn` of `Config.divisorsPositive_mainnet` or `Config.divisorsPositive_minimal`, or `Config.DivisorsPositive.exitQuotient`.
- From Gloas, the head of an optimistic node reads a payload by its block hash, as consensus-specs v1.7.0-beta.5 does ([#4627](https://github.com/ethereum/EthLib/issues/4627)).
  A full head reads the block hash of its bid, and an empty or pending head the parent block hash.
  A payload is optimistic when an optimistic root names a block whose bid has that block hash.
  A pending head read the payload of its own block first, so a block whose own payload alone was optimistic made the node optimistic.
  A head that builds on a payload that no known block names still fails, where the source reads its block hash; a store of one fork cannot know a payload of Fulu.
  `is_optimistic_node` of `ethlib.consensus` changes with it.
  In Lean, `OptimisticStore.isOptimisticPayload` and `knowsPayload` (`Consensus/ForkChoice/OptimisticSync.lean`) read a payload by its block hash, and `buildsOnOptimistic` is removed.
  `isHeadOptimistic_of_full` and `isHeadOptimistic_of_not_full` (`Consensus/Proofs/ForkChoice/OptimisticSync.lean`) take the head block and state the read by block hash.
  `isHeadOptimistic_of_not_full_of_unknown_payload`, `isHeadOptimistic_of_unknown`, `isOptimisticPayload_eq_true_iff` and `isOptimisticPayload_eq_isOptimistic` are new.
  `isHeadOptimistic_eq_buildsOnOptimistic_of_empty`, `isHeadOptimistic_of_empty`, `isHeadOptimistic_of_empty_of_named`, `isHeadOptimistic_of_empty_of_unnamed`, `isHeadOptimistic_of_pending_of_optimistic` and `isHeadOptimistic_of_pending_of_not_optimistic` are removed.
  Migration: give the head block, and relate the read by block hash to the read by root with `isOptimisticPayload_eq_isOptimistic`.
- In Lean, the checks of a block body take their hash in any monad: `checkTransactions`, `checkWithdrawals`, `checkOmmers` and `checkBody` are the new `checkTransactionsM`, `checkWithdrawalsM`, `checkOmmersM` and `checkBodyM` with Keccak-256, in the identity monad.
  `Execution.Blocks.withdrawalsRoot` is likewise the new `withdrawalsRootM` with Keccak-256.
  The checks and the root are unchanged.
  `TransactionsBound`, `WithdrawalsBound` and `OmmersBound` take the hash as their first argument.
  `checkTransactions_binding`, `checkWithdrawals_binding`, `checkOmmers_binding` and `checkBody_binding` take the hash, and their hypotheses are the checks with that hash.
  `checkBody_binding` also gives the parts that each body is read as, and its withdrawals as parts of the bodies.
  `checkBody_eq_ok` is replaced by `checkBodyM_eq_ok`, which takes the hash and gives the parts of the body in place of the items and the encodings.
  Migration: pass `keccak256`, whose checks are `checkBody` and the others; read the items of the parts with `Encoded.item_of_parts`, and their encodings with `Encoded.parts_eq_ok_iff`.

- From Altair, gossip and the validator choose the sync committee from the slot of a message, not from the slot after the state, as consensus-specs v1.7.0-beta.5 does ([#4625](https://github.com/ethereum/EthLib/issues/4625)).
  The committee that signs in a slot `s` is the one of the period of `s + 1`.
  A head state behind a missed last slot of a period now gives the next committee for that slot, which block processing expects.
  `compute_subnets_for_sync_committee` of `ethlib.consensus` takes the slot of the message before the validator index, and raises `ValidatorDutyError` code 6 when the state holds no committee of that period.
  A sync committee message or contribution whose committee the head state does not hold is ignored, where consensus-specs takes the next committee (reported as ethereum/consensus-specs#5870).
  In Lean, `syncCommitteeAtNextSlot` is replaced by `syncCommitteeAtSlot` (`Consensus/Gossip/SyncCommittee.lean`), which takes the slot and returns an `Option`, and `syncCommitteeOfPeriod` gives the committee of a period.
  `getSyncSubcommitteePubkeys` takes the committee, and `computeSubnetsForSyncCommittee` takes the slot.
  `getSyncSubcommitteePubkeys_eq` states the slice of the committee, and the two honest contribution theorems of `Consensus/Proofs/HonestContributionSignatures.lean` take `seats` in place of `members`.
  `BeaconApi.syncCommitteeOf` reads the committee of a period from `syncCommitteeOfPeriod`, with the same answers.
  The theorems on the two gossip checks, the pool submission and the contribution answer take `syncCommitteeAtSlot state altair slot = some committee`.
  `syncCommitteeAtNextSlot_eq` becomes `syncCommitteeAtSlot_of_period`, for any slot of the period of the state.
  Migration: pass the slot of the message.
- In Lean, `Execution.Blocks.indexedRoot` is the new `indexedRootM` with Keccak-256, in the identity monad, so that a random oracle experiment can run it.
  `findIndexedCollision`, `findIndexedCollision_valid`, `findIndexedCollision_self` and `valueAt_of_indexedEntries` take the hash as their first argument.
  `indexedRoot_binding`, the typed root bindings, `TransactionsBound` and `WithdrawalsBound` pass Keccak-256.
  Migration: pass `keccak256` to the search and its lemmas, and rewrite an unfolded `indexedRoot` with `indexedRootM_eq`.

- In Lean, the block step of a chain (`Consensus/Proofs/Transition/Totality/ChainBlock.lean`) charges each new validator `MAX_EFFECTIVE_BALANCE` in place of the largest cap, and bounds the sync rewards by the root of the budget.
  `processBlock_effectiveBalanceSum_le` bounds the rise of the effective balances by `MAX_EFFECTIVE_BALANCE` for each new validator, in place of the largest cap, and takes no hypothesis on the caps.
  `BlockStep.Covers.effective` asks `limits.joins * MAX_EFFECTIVE_BALANCE ≤ step.effective`.
  `syncRewardBound` reads `BASE_REWARD_FACTOR * (√budget + 2)` in place of `budget / EFFECTIVE_BALANCE_INCREMENT * largestPerIncrement`.
  `BlockStep.mainnet` charges 15,000 ETH of supply and 512 ETH of effective balances a block, down from 25,000 ETH and 32,768 ETH.

- In Lean, the bridge from one counter of gas to the state gas meter of EIP-8037 covers every instruction other than GAS, the calls, the creations, DUPN, SWAPN and EXCHANGE ([#4788](https://github.com/ethereum/EthLib/issues/4788)).
  `Evm.Logic.meterSupported` (`Execution/Proofs/Evm/Logic/MeterReach.lean`) accepts them, so `Evm.Logic.Reaches.followsMeter` carries to Glamsterdam a run of code that hashes memory, copies memory, and uses the bitwise, arithmetic, environment and account instructions.
  `Evm.Logic.Bridge` (`MeterSimulation.lean`) states the bridge of one instruction, and `Evm.Logic.instruction_bridge` (`MeterReach.lean`) gives it for each supported opcode.
  The module `MeterBoundary`, the lemmas `*_followsMeter` and `*_meterFields` of single instructions, `instruction_followsMeter`, `instruction_meterFields` and `Step.followsMeter` are removed.
  `charge_followsMeter`, `chargeState_followsMeter` and `refill_followsMeter` stay.
  Migration: use `instruction_bridge`, or `Reaches.followsMeter`, which keeps its statement.
  `spec_getFee` of the request contracts of EIP-7002 and EIP-7251, and `spec_get` of the contracts of EIP-2935 and EIP-4788, drop a hypothesis `fork < .glamsterdam` that their proofs did not use.
  From Glamsterdam, their runs with no error carry to the state gas meter through `Reaches.followsMeter`.
  Migration: drop that argument.

- From Heze, `Consensus.Store.onExecutionPayloadEnvelope` returns the store unchanged for an envelope of a block whose payload the store already holds, before any other check.
  So a second delivery of an envelope no longer records its answer on the inclusion lists again.
  `Store.onExecutionPayloadEnvelope_ok`, `Store.onExecutionPayloadEnvelope_inclusionListSatisfied`, `Store.onExecutionPayloadEnvelope_ne_ok_of_invalidated` and `Store.isPayloadInclusionListSatisfied_of_notValidated` take a hypothesis that the payload is new from Heze.
  `Store.onExecutionPayloadEnvelope_of_known` gives the unchanged store, and `Store.onExecutionPayloadEnvelope_changes` the fields that an accepted envelope can change.
  `Store.onExecutionPayloadEnvelope_isPayloadVerified_iff` gives the verified payloads after an envelope, and `Store.onExecutionPayloadEnvelope_isPayloadInclusionListSatisfied_of_known` states that the handler never changes the answer for a payload that the store holds.

- In Lean, a run from genesis stays on the fork schedule at every ordered configuration, Altair at epoch zero included, whenever the upgrades due at genesis succeed ([#4624](https://github.com/ethereum/EthLib/issues/4624)).
  `Run.onSchedule_of_genesis` (`Consensus/Proofs/Transition/Schedule.lean`) takes the run from the state after the upgrades due at the slot of genesis, in place of a run from genesis itself.
  It no longer assumes that Altair starts after epoch zero, nor that the genesis fork is Phase 0, which every genesis now is.
  Migration: pass `processUpgrades config checks g = .ok launched` and a run from `launched`; when Altair starts after epoch zero, `launched` is `g`.

- In Lean, the genesis rule is defined at Phase 0 only ([#4623](https://github.com/ethereum/EthLib/issues/4623)).
  - `initializeBeaconStateFromEth1` (`Consensus/Transition/Genesis.lean`) takes a last argument `phase0 : fork = .phase0` in place of `before : fork < .altair`.
    Its value at Phase 0 is the same.
  - `lt_altair_of_phase0` (`Consensus/Transition/Genesis.lean`) states that Phase 0 comes before Altair.
  - `Genesis` (`Consensus/Proofs/Transition/Trace.lean`) holds the new proof, `Genesis.phase0` reads it, and `Genesis.before` still gives the fact that the fork comes before Altair.
  - Each theorem about the genesis rule takes the new proof as an implicit argument.
  - In Python, `initialize_genesis` at Berlin or London now raises an error of code 0, `no genesis at <fork>`, in place of returning a state.
  Migration: pass a proof of `fork = .phase0` to the genesis rule, and use `lt_altair_of_phase0` where the old proof was used.

- In Lean, the `sstore` rule of `Evm.StepRules` (`Execution/Proofs/Evm/Call/StepRules.lean`) covers only a write to the storage of the account of the frame, the only storage that SSTORE writes.
  It takes no address, so each instance drops that argument.

- In Lean, `Execution.State.storageRoot`, `stateEntries` and `stateRoot` are the new `storageRootM`, `stateEntriesM` and `stateRootM` with a plain hash, in the identity monad.
  The monadic forms let the random oracle experiments run these roots with a hash that queries the oracle.
  The roots are unchanged, but the three definitions unfold to the monadic forms.
  Migration: rewrite with `storageRoot_eq`, `stateEntries_eq` and `stateRoot_eq` (`Execution/Proofs/State/Root.lean`), which state the former bodies.

- In Lean, `ConfirmedCalls.anchorState_hash_nonzero` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCalls.lean`) is now `anchorState_hash_nonzero` in the namespace `EthLib.Consensus.Models.Network` (`Consensus/Proofs/ForkChoice/FastConfirmation/HistoricalStatements.lean`), with the same statement.

- In Lean, `ConfirmedCalls.finalized_read` (`Consensus/Proofs/ForkChoice/FastConfirmation/ConfirmedCalls.lean`) is now `Store.Reachable.finalized_read` (`Consensus/Proofs/ForkChoice/CheckpointBlocks.lean`), with the same statement.

- In Lean, `DirectSafety.Apriori.withdrawalBudget` counts the exit capacity of a window only up to a withdrawal delay before its end (part of [#2707](https://github.com/ethereum/EthLib/issues/2707)).
  A call scheduled after `horizonEnd x high - MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is not withdrawable within the window, so it moves no balance there.
  The capacity now starts at the epoch after the queue's start, where it started at the queue's start; the carry covers that epoch.
  The exit carry and the capacity both count only if the queue's start plus the delay is in the window.
  The due partial withdrawals and the gate before Electra are unchanged.
  `withdrawalBudget`, `roundingBudget`, `gainBudget` and `drift` are each at most their former value, so `accountable_safety_apriori` keeps its statement and implies the former one.
  Eleven declarations of `DirectSafety.Apriori.Internal` bound a quantity by the budget, or by `roundingBudget`, `gainBudget` or `drift`, in a premise or a field.
  A caller outside this repository that builds or proves one must show the stronger bound; the builders in this repository needed no change.
  The theorems that take these as premises also conclude the stronger bound, so a caller that only reads one gains.
  Migration: show the bound at the new budget, as `run_partials_le_paid_of_endpoint_floor` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`) now states it for the partials.
  `DirectSafety.Apriori.dueExitCarry` is removed, since the new budget tests the carry itself and nothing else read it.
  Migration: use `if exitQueueStart x ≤ horizonEnd x high then exitBalanceCarry x else 0`.
  The eleven declarations:
  - `LedgerCuts.roundLedger_regime` and `LedgerCuts.roundLedger_electra` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Cohorts.lean`), by `withdrawalBudget` in a premise.
  - The structure `RoundLedger` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Ledger.lean`), by `withdrawalBudget` in its fields `pBound` and `sourcePBound`, and by `roundingBudget` in its rounding fields.
  - The structure `NewCohortAllocation` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Cohorts.lean`), by `roundingBudget` in its field `debitBudget`.
  - `StateProducer`, `DerivedProducer` and `CommonLedger` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Producers.lean`), by `drift`.
  - `SelectedReleaseProducer` (`Consensus/Proofs/DirectSafety/Apriori/Contracts/Producers.lean`), by `gainBudget` and `roundingBudget`.
  - `CumulativeFunding` (`Consensus/Proofs/DirectSafety/Apriori/Ownership.lean`), by `roundingBudget`.
  - `nonreference_boundary_le` (`Consensus/Proofs/DirectSafety/Apriori/Common.lean`), by `gainBudget` in its premise `funded`.
  - `composition_conditional_of_call_ledger` (`Consensus/Proofs/DirectSafety/Apriori/Common.lean`), by `drift` in its premise `callLedger`.

- A part of a slot, given in basis points, rounds to the nearest millisecond, a half up, where it rounded down, as consensus-specs v1.7.0-beta.5 does ([#4145](https://github.com/ethereum/EthLib/issues/4145)).
  Before Gloas, on mainnet, an attestation and a sync committee message are due 4000 ms into the slot, up from 3999 ms.
  Before Gloas, on the minimal configuration, they are due at 2000 ms, up from 1999 ms.
  In Lean, `getSlotComponentDurationMs_ok_iff` (`Consensus/Proofs/Time.lean`) states the sum `b * SLOT_DURATION_MS + 5000` and its quotient by `10000`, and `getSlotComponentDurationMs_ok_of_le` assumes that sum fits in 64 bits.
  `getSlotComponentDurationMs_lt` and `gloas_deadlines_ordered` assume `5000 < (10000 - b) * SLOT_DURATION_MS` for the last part `b`, where they assumed `b < 10000` and a nonempty slot.
  A part just below the whole of a short slot can otherwise round up to the whole slot.
  Migration: pass that bound, which `decide` proves for the mainnet and minimal configurations.

- The light client exports `api_light_client_updates`, `api_light_client_updates_ssz` and `api_light_client_decode_updates` of `ethlib.consensus` give each chunk error a code, from `BeaconApi.ChunkError.code` (`Consensus/BeaconApi/LightClient.lean`).
  Before, every chunk error had code 0.
  `api_light_client_updates` raises codes 1 and 2, `api_light_client_updates_ssz` codes 1 to 4, and `api_light_client_decode_updates` codes 1, 3, 5, 6 and 7, and the contract lists them.
  A digest that names no fork, which only `api_light_client_decode_updates` refuses, now has the code of the response chunk and gossip decoders.
  The code is 305 when no epoch has the digest, and 306 when only the far future epoch has it.
  The message of a refused digest is the message of `Consensus.BoundsError`, after `chunk rejected: `.
  An update of the decoded body that does not serialize again now has code 0, like an input that does not decode.
  Migration: read the code of the `ConsensusError` instead of its message.

- The decoder of the SSZ updates answer of the light client takes the fork of each chunk's digest from `Consensus.forkOfScheduledDigest`.
  The response chunk and gossip decoders already do so.
  A digest that only the far future epoch has is refused with `BeaconApi.ChunkError.bounds (.unscheduledDigest d)`.
  On a preset with two or more slots in an epoch, such a digest failed before too, later, on the digest check or the payload.
  On a preset with one slot in an epoch, an update whose attested header is at slot `2^64 - 1` decoded before and is now refused.
  `BeaconApi.ChunkError.unknownDigest d` is now `BeaconApi.ChunkError.bounds (.unknownDigest d)`.
  The message of `api_light_client_decode_updates` of `ethlib.consensus` changes with them.
  In Lean, `decodeUpdateChunks_encode` (`Consensus/Proofs/BeaconApi/LightClient.lean`) assumes that the epoch of each update's attested header is not the far future epoch.
  Migration: match `ChunkError.bounds`, and derive that fact from `computeEpochAtSlot_succ_lt` (`Consensus/Proofs/BeaconApi/ChainEvents.lean`) on a preset with two or more slots in an epoch.

- In Lean, proofs that restated a shared lemma are removed; each line gives the lemma to use.
  - `Serialization.Ssz.zip_pairwise`: `Base.pairwise_zip_of_pairwise`, since `Nodup` is `Pairwise (· ≠ ·)`.
  - `Serialization.Ssz.mapM_readable_list`: `Base.mapM_exists_ok`.
  - `Serialization.Ssz.mapM_readable`: `Base.mapM_ok_of_mem`.
  - `Consensus.exists_mapM_hashTreeRoot`: `Base.mapM_exists_ok` with `SszType.hashTreeRoot_total`.
  - `Consensus.Models.Network.PinDrift.Internal.sum_map_sync`: `Base.sum_map_ite_eq_sum_filter` with the test `(·.source = .sync)`.
  - `Consensus.toUInt64_lt_of_lt` and `Consensus.Proofs.Gossip.Topics.ofNat_lt`: `Base.Uint64.toUInt64_lt_of_lt`.

- In Lean, `processSlot_ok` (`Consensus/Proofs/Transition/StateTransition.lean`) now states the result of the caching of a slot as `w.apply state`, for some `w : SlotWrites preset fork`.
  `SlotWrites` holds the four fields that the caching of a slot writes.
  They are the state roots, the block roots, the latest block header and, from Gloas, the payload availability bits.
  A fork that writes another field adds it to `SlotWrites`, so the proofs that use `processSlot_ok` keep working ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: destructure the contract with one witness, as `obtain ⟨_, h⟩ := processSlot_ok computed`, where it had four.

- In Lean, `slashValidator_ok` (`Consensus/Proofs/Mutators.lean`) now states the result of a slashing as `run.result`, for some `run : SlashValidatorRun config state slashedIndex whistleblowerIndex`.
  `SlashValidatorRun` holds the twelve values that a slashing computes, each with the fact that gives it.
  Five of them are the states after the exit, the marking, the penalty and the two payments.
  The others are the record of the validator, the current epoch plus `EPOCHS_PER_SLASHINGS_VECTOR`, the slashed balance of the epoch before and after, the slashings vector, the proposer and its reward.
  `run.result` is the state after the whistleblower is paid, with the pending builder payments of the validator cancelled from Gloas.
  A fork that adds a step to a slashing adds its value and its fact to `SlashValidatorRun`, so the proofs that use `slashValidator_ok` keep working ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: destructure the contract as `obtain ⟨run, h⟩ := slashValidator_ok computed`, where it had twelve witnesses and thirteen facts, and read each fact by name, as `run.markedOk`.

- In Lean, `processRandao_eq` (`Consensus/Proofs/Transition/Block.lean`) now states the result of the RANDAO step of a block as `run.result`, for some `run : RandaoRun config checks state body`.
  `RandaoRun` holds the six values that the step computes, each with the fact that gives it, and the fact that the reveal verifies against the key of the proposer.
  The values are the index and the record of the proposer, the domain, the signing root, the old mix and the new mixes.
  `run.result` is the state with the new mixes.
  A fork that adds a computation to the RANDAO step adds its value and its fact to `RandaoRun`, so the proofs that use `processRandao_eq` keep working ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: destructure the contract as `obtain ⟨run, h⟩ := processRandao_eq computed`, where it had six witnesses and eight facts, and read each fact by name, as `run.randaoMixesOk`.

- In Lean, `processPendingDeposits_applied` (`Consensus/Proofs/Transition/EpochPending.lean`) now states the result of the pending deposits of an epoch as `run.result`, for some `run : PendingDepositsRun config checks state electra`.
  `PendingDepositsRun` holds the seven values of the step and the seven facts that link them.
  Four of them are lists: the prefix of the queue that the epoch reads, the rest of the queue, and the applied and the postponed deposits of the prefix.
  The others are the state after the applied deposits, the new queue and the churn left over.
  `run.result` is the state after the applied deposits, with the new queue and churn.
  A fork that adds a step to the pending deposits adds its value and its fact to `PendingDepositsRun`, so the proofs that use `processPendingDeposits_applied` keep working ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: destructure the contract as `obtain ⟨run, h⟩ := processPendingDeposits_applied computed`, where it had seven witnesses and eight facts, and read each fact by name, as `run.applies`.

- In Lean, `queueConsolidation_steps` (`Consensus/Proofs/Transition/Requests.lean`) now states the result of queueing a consolidation as `run.result`, for some `run : ConsolidationRun config state electra sourceIndex source targetIndex`.
  `ConsolidationRun` holds the five values that the step computes and the four facts that give them.
  The values are the exit and the withdrawable epochs of the source, the churn left over, the state with the source exiting and the new queue.
  `run.result` is that state with the new queue.
  A fork that adds a computation to the queueing of a consolidation adds its value and its fact to `ConsolidationRun`, so the proofs that use `queueConsolidation_steps` keep working ([#4594](https://github.com/ethereum/EthLib/issues/4594)).
  Migration: destructure the contract as `obtain ⟨run, h⟩ := queueConsolidation_steps computed`, where it had five witnesses and five facts, and read each fact by name, as `run.writtenOk`.

- In Lean, the capacity term of the sponge indifferentiability bound is `(N^2 + N) / |C|`, down from `(N (2N + 1) + N (N + 1)) / |C|` ([#4716](https://github.com/ethereum/EthLib/issues/4716)).
  - `Sponge.spongeIndiffBound cardS cardC N` (`Cryptography/Proofs/Sponge/Indifferentiability.lean`) is `N.choose 2 / cardS + (N * N + N) / cardC`, and `Sponge.Indiff.prEvent_visRun_le` and `prEvent_foldIdeal_diff_le` state `(N * N + N) / |C|`; `keccak256_indifferentiable` and the leanXMSS transfer to the random-permutation model get the smaller bound.
  - `prEvent_bad_le_of_weightBudget` and `size_le_of_mem_support_run_weightBudget` (`Cryptography/Proofs/BadOnBudget.lean`) are removed: use `tsum_le_of_isQueryBound`, which charges a potential on the budget and the state and a final charge for a good end.

- In Lean, leanXMSS verification is charged its `172` calls of `H`, down from `384`, so the slack of its strong unforgeability for the adversary's own calls is `318`, down from `530`, and `319` in the random-permutation model, down from `531`.
  Each layer hashes a digest, walks the `68` chain steps a codeword leaves, hashes a leaf and climbs `16` nodes.
  - `Xmss.isQueryBoundP_otsLeaf`, `isQueryBoundP_layerRoot` and `isQueryBoundP_verifyWith` (`Cryptography/Proofs/Xmss/QueryBound.lean`) bound `70`, `86` and `172` calls, down from `176`, `192` and `384`.
  - `Xmss.Unforgeability.stronglyUnforgeable` states slack `318`; `stronglyUnforgeable_randomPermutationModel` and `stronglyUnforgeable_randomPermutationModel_stateless` state slack `319`.
  - `XmssSecurity.CappedChain.capped_forgeAdvantage_le_of_adversaryBound` bounds the model by `(2q + 634) / 2^128`, lane 1 is `q + 172 + forgeryProbeCount` and `XmssSecurity.hasSecondLaneBound_of_adversaryBound` states `HasSecondLaneBound (q + 172)`.
  - `Xmss.Unforgeability.verifyQueries` is `172`, so `gameQueries` is `212` smaller, and `lifetimeQueries_eq` ends in `+ 173`.

- In Lean, leanXMSS and leanSPHINCS share one count of hash calls, `HashSig.countHashQueries` (`Cryptography/Proofs/HashSig/Counted.lean`), stated with `SufCma.IsHashCall` and `SufCma.hashCost` ([#4744](https://github.com/ethereum/EthLib/pull/4744)).
  - `XmssSecurity.countHashQueries` and `SphincsSecurity.Security.SeedCoupling.countHashQueries` and their lemmas are removed; `_lift_prob` and `_sampling_bind` are `HashSig.countHashQueries_liftM` and `_liftM_bind`, and `HashSig.simulateQ_countHashQueries` takes the handler first.
  - `XmssSecurity.countedRomImpl` and `SphincsSecurity.Security.countedOracle` are removed: write `romImpl.withAddCost SufCma.hashCost`.
  - `XmssSecurity.IsHashQuery`, `XmssSecurity.Seeded.queryCost`, `XmssSecurity.CappedChain.verifierHashQueryCost` and `SphincsSecurity.Security.Prefix.SourceHash` are removed: use `SufCma.IsHashCall HashSpec` and `SufCma.hashCost`.

- In Lean, the first items of a zip are a prefix of the first list, not only a sublist.
  - `Base.map_fst_zip_sublist` (`Base/Proofs/List.lean`), which stated `((xs.zip ys).map Prod.fst).Sublist xs`, is renamed `Base.map_fst_zip_prefix` and states `(xs.zip ys).map Prod.fst <+: xs`.
  - `blockBlobs_sublist` (`Consensus/Proofs/BeaconApi/Blocks.lean`), `ReservedReplay.selected_allocation_round_sum_le` (`Consensus/Proofs/DirectSafety/Apriori/Ownership.lean`), `ledger_processSyncAggregate` (`Consensus/Proofs/Transition/BlockLedger.lean`) and `syncAggregate_floor` (`Consensus/Proofs/Transition/EffectiveFall.lean`) read its `.sublist`.
  Migration: replace `map_fst_zip_sublist xs ys` with `(map_fst_zip_prefix xs ys).sublist`.

- In Lean, leanXMSS and leanSPHINCS are stated through one strong-unforgeability game, `Cryptography/Proofs/SufCma.lean` ([#4707](https://github.com/ethereum/EthLib/pull/4707), [#4718](https://github.com/ethereum/EthLib/pull/4718)).
  A scheme (`SufCma.Scheme`) has a signer that keeps its key and may fail, and a rule of use on its requests.
  The game fixes the freshness check, and a model (`SufCma.Model`) answers the coins and the hash.
  `SufCma.StronglyUnforgeable scheme model maxSignings slack bits` charges the adversary's own hash calls; `SufCma.StronglyUnforgeableAllCalls scheme model bits` charges every hash call of the game.
  - leanXMSS: `Xmss.Unforgeability.unforgeable` states `StronglyUnforgeableAllCalls` at 127 bits; `forgeAdvantage_le_ownQueries` is now `stronglyUnforgeable`, and `forgeAdvantage_le_adversaryBudget` and `forgeAdvantage_le_lifetime` are `advantage_le_adversaryBudget` and `advantage_le_lifetime`.
  - leanSPHINCS: `Sphincs.Unforgeability.Bridge.unforgeable` states `StronglyUnforgeableAllCalls` at 127 bits, and `forgeAdvantage_le_capped` is now `advantage_le_capped`; the unused game of `Proofs/Sphincs/Unforgeability/Game.lean` is removed.
  - The bespoke adversaries, experiments, advantages and predicates (`gameCore`, `experiment`, `forgeAdvantage`, `HasHashQueryBound`, `HasClassicalSecurityBits`) of both public games are removed.

- In Lean, the strong unforgeability of leanXMSS for the adversary's own hash calls has the slack `530`, down from `2^19 + 1` ([#4712](https://github.com/ethereum/EthLib/pull/4712)).
  `Xmss.Unforgeability.stronglyUnforgeable` (`Cryptography/Proofs/Xmss/Unforgeability/AdversaryBudget.lean`) states `SufCma.StronglyUnforgeable scheme (SufCma.randomOracleModel HashSpec) (2 ^ LOG_LIFETIME) 530 127`.
  - `XmssSecurity.CappedChain.capped_forgeAdvantage_le_of_adversaryBound` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/CappedExactFirstLaneBound.lean`) bounds the model by `(2q + 1058) / 2^128`, down from `(2q + 2^20) / 2^128`.
  - `XmssSecurity.CappedChain.cappedExactFirstLane_probability_le_of_adversaryBound` (same file) bounds lane 1 by `(q + 384 + forgeryProbeCount) / 2^128`.
    It replaces `XmssSecurity.CappedChain.hasExactFirstLaneBound_of_adversaryBound`, which stated the weaker `q + 2^19`.

- In Lean, lane 2 of the leanXMSS security proof charges the final verification once, not twice ([#4710](https://github.com/ethereum/EthLib/pull/4710)).
  Its bound for the adversary's own hash calls drops from `q + 768` to `q + 384` over `2^128`.
  The verification's encoding queries and its structural queries are disjoint, as the adversary's are, so together they are at most the verifier's `384` calls.
  - `XmssSecurity.hasSecondLaneBound_of_adversaryBound` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/CappedJointExactLoss.lean`) states `HasSecondLaneBound (q + 384)`.
  - `XmssSecurity.cachedSelection_afterKeygen_le_adversaryDigest` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/CachedSelectionBound.lean`) keeps the verification's encoding queries as an expectation over the adversary's run, in place of `384`.
  - `XmssSecurity.structuralQueries_le_adversary` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/Proof/CappedJointExactLoss.lean`) does the same for the verification's structural queries.
  - `XmssSecurity.tsum_expectedVerifyQueries_add_le_of_disjoint` (`Cryptography/Proofs/Xmss/Security/XmssSecurity/CachedSelectionBound.lean`) is new: the verification's expected queries of two disjoint classes add to at most `384`.

- In Lean, secp256r1 encodes and decodes its points with the SEC 1 module of every prime-field curve, in both forms ([#4704](https://github.com/ethereum/EthLib/pull/4704)).
  - `Secp256r1.sec1` (`Cryptography/Secp256r1/Encoding.lean`) holds what SEC 1 reads from `Fp`, with the square root for `p = 3 mod 4`, and `Secp256r1.isSqrt_sqrt` proves its law.
  - `Point.encodeCompressed`, `Point.encodeUncompressed` and `Point.decode` are new: the decoder reads both forms and `00`, then validates the key by SEC 1 v2 §3.2.2.1, which rejects `O`.
    `Point.decode_eq_ok_iff` (`Cryptography/Proofs/Secp256r1/Encoding.lean`) says that it accepts exactly the encodings of the points other than `O`.
  - `Secp256r1.decodeUncompressed` becomes `Secp256r1.Point.decodeUncompressed` on a `ByteArray`, and accepts the same 65-byte keys as before.
    `Secp256r1.decodeUncompressed_eq_some_iff` becomes `Point.decodeUncompressed_eq_some_iff`, stated with `(affine x y).encodeUncompressed`, and `Libp2p.Tls.readP256_eq_ok_iff` takes the key as a `ByteArray`.
  - `Sec1.validatePublicKey_one_eq_ok` (`Cryptography/Proofs/Sec1.lean`) is new: with cofactor 1, validation keeps every point of the curve other than `O`.
  - `Secp256r1.encodeUncompressed` on two coordinates is removed for `(Point.affine x y).encodeUncompressed`, and `Fp.toBytes` is a `ByteArray`.
  - `Exports.readCoordinate` reads a `ByteArray` through `Sec1.fieldOfBytes?`, with the same values and errors on 32 bytes; it rejects any other length.
  - The P256VERIFY precompile is unchanged: EIP-7951 reads `qx` and `qy` without a prefix, by its own checks.
  - The modules `EthLib.Cryptography.ShortWeierstrass.Encoding` and `EthLib.Cryptography.Proofs.ShortWeierstrass.Encoding` are removed, with the 32-byte coordinate codec and its proofs: `ShortWeierstrass.coordinateToBytes`, `coordinateOfBytes?`, `encodeUncompressed`, `length_coordinateToBytes`, `ofBE_coordinateToBytes`, `coordinateOfBytes?_coordinateToBytes` and `coordinateToBytes_of_coordinateOfBytes?`.
    Use `Sec1.fieldToBytes` and `Sec1.fieldOfBytes?` with the parameters of the curve, and the lemmas `Sec1.size_fieldToBytes`, `Sec1.ofBE_fieldToBytes` and `Sec1.fieldOfBytes?_eq_some_iff`; they hold for any length `mlen`, not only 32 bytes.
- In Lean, 61 technical lemmas of the Montgomery arithmetic on 32-bit limbs move to the namespace `Montgomery.Internal`, and three lemmas on digits to `Montgomery.Limbs.Internal` ([#4685](https://github.com/ethereum/EthLib/issues/4685)).
  Only the Montgomery modules and their proofs use them, and those modules open the namespace.
  - From `Cryptography/Montgomery/Words.lean`: `mac_spec`, `sbb_spec`, `num_succ`, `fits_succ`, `num_congr`, `fits_congr`, `fits_of_lt`, `num_cons`, `fits_cons`, `num_cons_zero`, `fits_cons_zero`, `radix_succ`, `num_lt`, `num_snoc`, `loop_induct`, `macS_spec`, `shS_spec`, `redS_spec`, `subbS_spec`, `lt_of_fits`, `load_spec`, `num_mod` and `radix_mod`.
  - From `Cryptography/Montgomery/Product.lean`: `pos_of_pinv`, `step_spec`, `reduce_out`, `reduce_spec`, `mulWords_out`, `mulWords_spec`, `load_zero` and `load_pack`.
  - From `Cryptography/Montgomery.lean`: `numPairs_eq`, `size_powTableAux`, `topDigit_lt`, `lowDigit_lt` and `size_pushLimbs`.
  - From `Cryptography/Proofs/Montgomery/Core.lean`: `num_zero`, `fits_zero`, `fits_snoc`, `eq_of_num_eq`, `word_succ` and `ltWords_iff`.
    `Limbs.digit_toNat`, `Limbs.num_digit` and `Limbs.fits_digit` move to `Montgomery.Limbs.Internal`.
  - From `Cryptography/Proofs/Montgomery.lean`: `radix_mul_inv`, `radix_inv_mul`, `radix_cancel`, `limbs_cast`, `mulLimbs_cast`, `toZMod_sub'`, `powTableAux_spec`, `powTable_spec`, `toZMod_window`, `toZMod_powWord`, `toZMod_powDigits`, `toList_toBE_four`, `pushLimbs_toList`, `wordBE_toNat` and `num_limbBE`.
  The lemmas that callers use stay public, such as those of the element and its operations, `mulLimbs_spec`, `addLimbs_spec`, `subLimbs_spec`, `toBytesBE_size`, `toNat_eq_val`, `zero_spec` and the map to `ZMod p`.
  To reach a moved lemma, write `open EthLib.Cryptography.Montgomery.Internal`, or `Montgomery.Limbs.Internal` for the lemmas on digits.

- In Lean, secp256k1 encodes and decodes its points with the SEC 1 module of every prime-field curve ([#4699](https://github.com/ethereum/EthLib/pull/4699)).
  - `Secp256k1.sec1` (`Cryptography/Secp256k1/Encoding.lean`) holds what SEC 1 reads from `Fp`, and `Secp256k1.isSqrt_sqrt` proves the law of its square root.
  - `Point.encodeCompressed` and `Point.encodeUncompressed` are abbreviations of `Sec1.encode`, with the same bytes.
  - `Point.decompress` is `Sec1.decompress`, and `Point.decode` is `Sec1.decode` followed by `Sec1.validatePublicKey`, with each error mapped by `Secp256k1Error.ofSec1`.
  - A compressed key with an unknown prefix and an `x` of `p` or more now reports `coordinateTooLarge`.
    SEC 1 reads `x` (step 2.2) before the prefix (step 2.3), and the other inputs keep their errors.
  - `Secp256k1Error` gains `noRootOfParity` (code 16) and `notInSubgroup` (code 17), which no input reaches on secp256k1.
  - `Fp.toBytes` is a `ByteArray`, the SEC 1 field element; `Fp.length_toBytes` is removed for `Sec1.size_fieldToBytes`.
  - `Fp.ofBytes`, `Fp.ofBytes_toBytes`, `Fp.toBytes_of_ofBytes`, `encodeUncompressed_coords` and `Fp.eq_of_parity` are removed: use `Sec1.fieldOfBytes?` and the lemmas of `Cryptography/Proofs/Sec1.lean`.
  - `Point.decode_notOnCurve` states the rejection on the uncompressed encoding of the pair.
- In Lean, `ShortWeierstrass.Point.isOnCurve` (`Cryptography/ShortWeierstrass.lean`) compares `y * y` with `ShortWeierstrass.Point.rhs x`, the right side `x^3 + a x + b` of the equation, which SEC 1 decompression shares ([#4695](https://github.com/ethereum/EthLib/pull/4695)).
  A proof that unfolds the curve test also unfolds `rhs`.
- In Lean, one ring isomorphism `Montgomery.toZModEquiv` maps the Montgomery elements of every modulus to `ZMod p` (`Cryptography/Proofs/Montgomery/ZMod.lean`) ([#4685](https://github.com/ethereum/EthLib/issues/4685)).
  The elements are a commutative ring and a finite type by transport, with `Montgomery.card_eq`.
  `Montgomery.field` gives a field for a prime modulus, with the division in context.
  So `Bls.Fp` and `Bls.Fr` are commutative rings without `open scoped`, and only their fields stay scoped.
  `Bls.Fp.toZMod` and `Bls.Fr.toZMod` are now that isomorphism, and their scoped field instances are `Montgomery.field`.
  `Bls.Fp.ofZMod`, `Bls.Fr.ofZMod` and their lemmas `toZMod_ofZMod` and `ofZMod_toZMod` are removed: use `Montgomery.ofZMod`, `Montgomery.toZMod_ofZMod` and `Montgomery.ofZMod_toZMod`.
  The finite type instances of `Bls.Fp` and `Bls.Fr` are removed for the one of the Montgomery elements.
- The configuration readers of the consensus exports refuse a schedule that breaks the rules of its fork, with code 0.
  This holds for the blob schedule and the gas limit schedule.
  The Fulu and Gloas specifications say that no two entries of one schedule share an epoch.
  No entry may start before the fork that adds the schedule.
  The Fulu specification also says that the limit of each blob schedule entry is at most `MAX_BLOB_COMMITMENTS_PER_BLOCK`.
  The readers took such a configuration, and of two blob schedule entries at one epoch the first in the list set the limit.
  So a replacement that moves `FULU_FORK_EPOCH` of mainnet past epoch 412672, the first entry of its schedule, now fails unless it also replaces `BLOB_SCHEDULE`.
  Likewise, while `GLOAS_FORK_EPOCH` is in the far future, a `GAS_LIMIT_SCHEDULE` entry at an earlier epoch now fails for every export that reads a configuration.
  In Lean, `Config.blobScheduleValid` and `Config.gasLimitScheduleValid` in `EthLib.Consensus.ForkSchedule` are the checks.
  `blobScheduleValid_iff` and `gasLimitScheduleValid_iff` in `EthLib.Consensus.Proofs.ForkSchedule` state the rules that each accepts.
  `getBlobParameters_perm` states that a blob schedule with distinct epochs gives the same limits in any order.
  `getBlobParameters_le_of_blobScheduleValid` bounds the limit of a valid schedule by `MAX_BLOB_COMMITMENTS_PER_BLOCK`.
  `getBlobParameters_sharedEpoch` shows two entries at one epoch whose order sets the limit.
  `latestStarted_perm` gives the order-free result for any schedule with distinct first epochs, and `getScheduledGasLimit_perm` now follows from it.

- The gossip RPC decoder takes the payload cap of the network first.
  It rejects an encoded RPC longer than the largest gossip message of that cap, with the new code 106.
  A cap whose largest message overflows 64 bits rejects every RPC, with the new code 107.
  The [phase 0 networking text](https://github.com/ethereum/consensus-specs/blob/aa16bb4c156184e9548a997d53efaf2a228a6304/specs/phase0/p2p-interface.md#gossipsub-size-limits) says that clients must reject such a message, protobuf framing included.
  The largest message is `32 + n + n / 6 + 1024` bytes for the payload cap `n`, and at least 1 MiB, so 12234442 bytes on mainnet.
  The decoder took an RPC of any length, so a payload at its compressed bound could come with any number of topics and control messages.
  In Python, `gossip.rpc.decode` takes `max_payload_size` first.
  In Lean, `decodeRpc` takes the cap first, and so do `decodeRpc_no_partial`, `decodeRpc_signed` and `decodeRpc_signedRecords`.
  `decodeRpc_encode` asks that the encoding fit the largest message of the cap, in place of `2^64` bytes, and `decodeRpc_signedRecords` no longer asks for a size.
  `decodeRpc_tooLong` and `decodeRpc_arith` in `EthLib.Networking.Proofs.Gossip.Rpc` state the two rejections.

- In Lean, `phase0PeriodEpochs` (`Consensus/WeakSubjectivity.lean`), and so the Phase 0 to Deneb weak subjectivity period, takes the epochs for the churn of validators alone when balances are large, no longer the longer of those and the epochs for top-ups ([consensus-specs#5866](https://github.com/ethereum/consensus-specs/issues/5866)).
  The period is shorter only where the epochs for top-ups were the longer, for instance beyond about 4.39 million validators of 32 ether.
  `phase0PeriodEpochs_eq_ok` gives the new closed form, and `churn_le_of_phase0PeriodEpochs_eq_ok` and `accountable_safety_of_weakSubjectivityPeriod_of_lt_electra` lose their hypothesis on the top-ups.
- In Lean, a builder may have several bids forwarded for one slot and parent, up to a limit that its balance sets ([#3512](https://github.com/ethereum/EthLib/issues/3512)).
  - `Consensus.getBuilderBidLimit` (`Consensus/Gossip/Bid.lean`) is new: the balance that the builder does not owe, in whole ether.
  - `Seen.executionPayloadBidCount` counts the valid bids of a key, and a valid bid adds one (`executionPayloadBidCount_recordExecutionPayloadBid`).
  - `validateExecutionPayloadBid` drops the check of a first bid, and ignores a bid once the count of its key reaches the limit.
  - `validateExecutionPayloadBid_of_seen` and `validateExecutionPayloadBid_recordExecutionPayloadBid` are removed, and `validateExecutionPayloadBid_of_not_best` no longer takes a fresh key.
  - The chain theorems take the computed limit as a hypothesis.
    `lt_limit_of_validateExecutionPayloadBid_eq_accept` and `executionPayloadBidCount_le_limit_of_validateExecutionPayloadBid_eq_accept` bound the count by the limit.
  - The parity registry lists the eight bid cases of v1.7.0-beta.4 that rest on one bid per builder, and the gossip tests expect them to fail.
  Migration: pass the bid limit to the chain theorems, and use the count in place of the seen key.
- In Lean, the Miller loop of the BLS12-381 pairing squares with the complex method and multiplies by each line with a sparse product ([#2478](https://github.com/ethereum/EthLib/issues/2478)).
  - `Bls.Fp12.square` (`Cryptography/Bls/Fp12.lean`) unfolds to the complex squaring, not to `a * a`; `Fp12.square_eq` (`Cryptography/Proofs/Bls/Fp12.lean`) states that it is the square.
  - `Bls.Fp12.mulLine` (`Cryptography/Bls/Pairing.lean`), `Bls.Fp6.mulBy01` and `Bls.Fp6.mulBy1` (`Cryptography/Bls/Fp6.lean`) are new, with `mulLine_eq`, `Fp6.mulBy01_eq` and `Fp6.mulBy1_eq`, which state them as full products, and their map lemmas.
    `map_lineValue` (`Cryptography/Proofs/Bls/PairingMap.lean`) is removed, since no proof maps a line value any more.
  - `millerDouble` and `millerAdd` unfold to these; every pairing gives the same value, and every theorem keeps its statement.
- `MAX_PAYLOAD_SIZE` is a value of the consensus configuration, as the p2p interface lists it among its configuration values ([#4606](https://github.com/ethereum/EthLib/issues/4606)).
  - In Lean, `Consensus.Config.MAX_PAYLOAD_SIZE` is new, 10485760 in the mainnet and minimal configurations, and the configuration reader and the Beacon API spec map read it there.
  - `Networking.ReqResp.MAX_PAYLOAD_SIZE` is removed.
    `ReqResp.decodePayload`, `ReqResp.decodeResponseChunk`, `ReqResp.maxMessageSize`, `ReqResp.payloadBounds` and `Gossip.decodePayload` take the cap as their first argument.
    `requestBounds`, `responseBounds` and `topicBound` read it from the configuration they take.
  - The theorems on these definitions take the cap as an argument, with a hypothesis that it fits: below `2^63` for requests and responses, and at most `2^32 - 1`, the largest Snappy block, for gossip.
    `toNat_MAX_PAYLOAD_SIZE` is removed.
  - In Python, `reqresp.decode_payload`, `reqresp.decode_response_chunk` and `gossip.decode_payload` take `max_payload_size` first, and `reqresp.MAX_PAYLOAD_SIZE` is removed.
  Migration: pass the cap of the network, such as `consensus.config("mainnet")["MAX_PAYLOAD_SIZE"]` in Python or `config.MAX_PAYLOAD_SIZE` in Lean.
- In Lean, `Transactions.modifyState_ne_noAccount` and `Transactions.modifyState_ne_insufficientBalance` (`Execution/Proofs/Transactions/NoAccount.lean` and `Funded.lean`) are removed ([#4676](https://github.com/ethereum/EthLib/pull/4676)).
  `TransactionState.modifyState_eq_error` gives each of them in one line.
  New lemmas say which state error each step of a transaction can give: `TransactionState.error_getCode`, `error_creditEther`, `error_buyGas`, `error_settleGas`, `deleteAccounts_ne_error` and `prepareFirstFrame_ne_state`.
  Migration: write `fun h => hf _ (TransactionState.modifyState_eq_error.mp h)` in place of either lemma.
- In Lean, the Keccak sponge takes its permutation as a computation in a monad, `f : State → m State` for any monad `m` ([#2842](https://github.com/ethereum/EthLib/issues/2842)).
  - `Internal.absorbBlocks`, `Internal.stateBeforeLastPermutation`, `Internal.spongeAbsorb` and `Internal.keccak256Read` (`Cryptography/Hash/Keccak.lean`) take such a permutation and return a computation in `m`.
  - `keccak256With` and `keccak256LanesWith` are Keccak-256 of bytes and of lanes over such a permutation.
    `keccak256` and `keccak256Lanes` are their identity-monad instances at Keccak-f[1600].
    `keccak512` and `Hasher256` run the same sponge in the identity monad at Keccak-f[1600].
    All four compute the same bytes as before.
  - The proof-side `keccak256With` over a pure function is removed (`Cryptography/Proofs/Hash/Keccak/Indifferentiability.lean`).
    `Keccak256Indifferentiable`, `keccak256Indifferentiable_of_spongeExact` and `keccak256_realProb_le` state the same facts about `fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)`.
    `keccak256With_keccakF` moves to `Cryptography/Proofs/Hash/Keccak/Basic.lean`, and says that over Keccak-f[1600] in any lawful monad the hash is `pure (keccak256 msg)`.
  - The sponge lemmas over a pure `f` now take a permutation in a monad.
    `absorbBlocks_pad`, `absorbBlocks_congr_read`, `absorbBlocks_congr` and `stateBeforeLastPermutation_congr` hold in every monad.
    `spongeAbsorb_eq` and `spongeAbsorb_of_size_lt` hold in every lawful monad.
    `absorbBlocks_add`, `stateBeforeLastPermutation_eq_pad` and `stateBeforeLastPermutation_xorLane` hold in every lawful monad, and state their result as a bind or a map.
    The first block count of `absorbBlocks_add` is named `k`, as `m` names the monad.
  - `keccak256Read_eq` (`Cryptography/Proofs/Hash/Keccak/Lanes.lean`) becomes `keccak256Read_eq_keccak256With`: in every monad, the bytes of the lane reader's digest are `keccak256With f msg`.
  - `absorbBlocks_ofLanes`, `absorbAll_eq`, `sponge_eq_of_squeeze`, `oneCallHash_eq` and `keccak256_eq_squeeze256` name the identity-monad instance.
  - New in `Cryptography/Proofs/Hash/Keccak/Basic.lean`: `keccak256With_eq_squeeze256`, `absorbBlocks_pure`, `stateBeforeLastPermutation_pure`, `spongeAbsorb_pure`, `keccak256LanesWith_pure`, `keccak256With_pure` and `keccak256LanesWith_keccakF`.
    New in `Cryptography/Proofs/Hash/Keccak/Lanes.lean`: `keccak256LanesWith_lanesBytes`.
    New in `Cryptography/Proofs/Xmss/TweakableHash.lean`: `Xmss.hashId_eq_keccak256LanesWith`.
  Migration: pass `fun S => pure (f S)` where a pure `f` was passed, and read the result with `Id.run`.

- In Lean, the SSZ type check finds a repeated field name or union selector with the one-pass scan `Base.firstRepeated` ([#4518](https://github.com/ethereum/EthLib/issues/4518)).
  - `Ssz.firstDuplicate` (`Serialization/Ssz/Type/Valid.lean`) is removed, with `firstDuplicate_of_nodup` (`Serialization/Proofs/Ssz/Type/Legality.lean`) and `nodup_of_firstDuplicate` (`Serialization/Proofs/Ssz/Codec/JsonRoundTrip.lean`).
    `Desc.wellFormed` unfolds to the scan, and refuses the same declarations with the same errors.
  - The theorems below state `names.Nodup`, or `selectors.Nodup` for the union, where they stated `firstDuplicate names = none` or `firstDuplicate selectors = none`.
    They are `wellFormed_container_iff`, `wellFormed_progressiveContainer_iff` and `wellFormed_compatibleUnion_iff` (`Serialization/Proofs/Ssz/Type/Legality.lean`), `wellFormed_container_names` and `wellFormed_progressiveContainer_names` (`Serialization/Proofs/Ssz/Codec/Admits.lean`).
    The hypothesis `named` of `LawfulSszType.container`, `LawfulSszType.progressiveContainer` and `LawfulSszType.forkContainer` changes the same way.
  - `Base.isSome_firstRepeated` (`Base/Proofs/List.lean`) is new: the scan finds an element exactly when the list has a repeat, as a test.
  Migration: pass a proof of `names.Nodup` where a proof of `firstDuplicate names = none` was passed, for instance `by decide` on a list of literals.
- In Lean, `Cryptography.Kzg.KZGProof` is now a structure over its 48 bytes, as `KZGCommitment` is ([#4605](https://github.com/ethereum/EthLib/issues/4605)).
  `EthLib.Cryptography.Kzg.Types` defines it, so Lean rejects a commitment, a public key or other 48 bytes where a proof is expected.
  `bytesToKzgProof`, `computeKzgProof`, `computeBlobKzgProof`, `computeCellsAndKzgProofs` and `recoverCellsAndKzgProofs` return the structure.
  `computeVerifyKzgProofBatchChallenge`, `verifyKzgProofBatch`, `computeVerifyCellKzgProofBatchChallenge` and `verifyCellKzgProofBatchImpl` take arrays of the structure.
  The KZG operations that read untrusted bytes, such as `verifyBlobKzgProof` and `verifyCellKzgProofBatch`, still take `Bytes48`, and `parseProof` (`Cryptography/Exports/Kzg.lean`) returns those bytes.
  A theorem about a proof changes its statement only where the type forces it, with `.bytes` or `KZGProof.mk`.
  The SSZ, RLP, JSON and Python forms are those of the bytes, so no encoding and no C or Python signature changes.
  Migration: build a proof with `KZGProof.mk`, and read its bytes with `.bytes`.
- In Lean, `Engine.toOption_eq_some` (`Engine/Proofs/ExecutionEngine.lean`) moves to `Base.toOption_eq_some` (`Base/Proofs/Except.lean`), with the same statement ([#4671](https://github.com/ethereum/EthLib/pull/4671)).
  `Base.toOption_eq_some_iff` states both directions, and `Base.Uint64.toNat_toUInt64` (`Base/Proofs/Uint64.lean`) says that a number below `2^64` keeps its value as a 64-bit integer.
  Migration: open `EthLib.Base`, or write `Base.toOption_eq_some`.
- In Lean, the theorems that need the effective-balance caps of a preset in order take one hypothesis `caps : CapOrder preset` ([#2334](https://github.com/ethereum/EthLib/issues/2334)).
  - `CapOrder`, `CapOrder.mainnet` and `CapOrder.minimal` move from `Consensus/Proofs/Transition/BalanceDrift.lean` to `Consensus/Proofs/Transition/Totality/Bound.lean`, beside the positive divisors of a preset, with the same names.
  - Twenty-six public theorems that took the two orderings `activation` and `compounding` as separate hypotheses take `caps` in their place, among them `Run.effectiveBalance_capped`, `Run.validatorCap_mono`, `Run.slashed_withdrawableEpoch_mono_epoch`, `Run.scheduled_activation_reserve`, `minimum_cap` and `epochPrefix_slashedSpan`.
    They state the same facts.
  - `RunConditions` (`Consensus/Proofs/Transition/Totality/RunStep.lean`) holds one field `caps` in place of its fields `activation` and `compounding`.
  Migration: pass `⟨activation, compounding⟩`, or `CapOrder.mainnet` or `CapOrder.minimal`, where the two orderings were passed, and read `conditions.caps.activation` and `conditions.caps.compounding` in place of `conditions.activation` and `conditions.compounding`.
- In Lean, the onboarding of builders at the Gloas fork routes each pending deposit by its withdrawal credentials first ([#4151](https://github.com/ethereum/EthLib/issues/4151)).
  - `Consensus.onboardDeposit` (`Consensus/Transition/Upgrade.lean`) keeps a deposit without builder credentials in the queue, even for the key of a builder.
  - A builder deposit for the key of a builder tops it up, whatever its signature.
  - For a new key, a builder deposit with a valid signature makes a builder, even for the key of a validator.
    With an invalid signature it stays queued only for a validator or a pending validator of its key.
  - `onboardDeposit_cases` keeps its statement, and `onboardDeposit_of_not_builder_credential` states the first step.
  Migration: none for callers of the upgrade; a proof that unfolds the onboarding meets the new order of its steps.
- In Lean, the gossip check of an envelope rejects a payload that disagrees with its block, its bid or the state after it, or holds an empty transaction ([#3513](https://github.com/ethereum/EthLib/issues/3513)).
  - `Consensus.validateExecutionPayloadEnvelope` checks the parent beacon block root, the RANDAO mix and the gas limit, then the parent hash, the timestamp, the empty transactions and the withdrawals.
  - `validateExecutionPayloadEnvelope_eq`, `validateExecutionPayloadEnvelope_ignored` and `validateExecutionPayloadEnvelope_eq_accept` take the time of the slot and the two roots of the withdrawals as hypotheses.
    The accept theorem states the seven new conditions.
  - The parity registry lists the four envelope cases of v1.7.0-beta.4 that fill a payload with other withdrawals, and the gossip tests expect them to fail.
  Migration: pass the time of the slot and the two withdrawal roots to those three theorems.
- In Lean, the a priori drift proofs take the six stages of an epoch before the pending deposits as one hypothesis ([#3601](https://github.com/ethereum/EthLib/issues/3601)).
  - `EpochPrefix` (`Consensus/Proofs/Transition/EpochDecomposition.lean`) holds the state after each of the six stages and the equation of each stage.
    `EpochPrefix.trace`, `EpochPrefix.depositTrace` and `EpochPrefix.epochBeforePayments` give its trace, its trace with the pending deposits, and the state before the payments.
    `EpochPrefix.of_trace` names the states of a trace of the six stages.
  - `ReplayedPrefix` (`Consensus/Proofs/DirectSafety/IntervalFunding.lean`) adds the events of the replay of the rewards and the limit of the slashings, and `EpochPrefix.replayed` builds it.
  - `funding_epoch_site` returns a `ReplayedPrefix` with the two pending stages and the events, and `funding_epoch_site_limit`, which said the same with the limit, is removed.
  - `funding_epoch_prefix`, `reservedReplay_epochPrefixDeposits_facts`, `epochPrefix_slashedSpan`, `reservedReplay_epochNext` and `reservedReplay_epochNext_lowered` take the structure in place of the six to eight stage hypotheses, and their conclusions read its fields.
  - `epochDepositTrace` (`Consensus/Proofs/DirectSafety/Apriori/Reserved/Epoch.lean`) is removed for `EpochPrefix.depositTrace`.
  Migration: build the structure from the stage equations, or take it from `funding_epoch_site`.

- In Lean, the leanXMSS and leanSPHINCS proofs count their queries with one shared construction ([#3628](https://github.com/ethereum/EthLib/issues/3628)).
  - `HashSig.counted` and its lemmas `counted_pure`, `counted_query_bind`, `counted_query`, `simulate_withCost`, `counted_forget`, `counted_bind` and `counted_map` are new, in `Cryptography/Proofs/HashSig/Counted.lean`.
  - The two copies are removed: `XmssSecurity.QueryCounting` with its module `Xmss/Security/XmssSecurity/Proof/QueryCounting.lean`, and `SphincsSecurity.QueryCap` from `Sphincs/Security/SphincsSecurity/Base/Prelude.lean`.
    They were the same definition, and each had all but one of these lemmas.
  - Statements that named a removed copy now name the shared one, with the same meaning.
  - `Sphincs.Unforgeability.Bridge.fst_map_counted` is removed, since it restated `HashSig.counted_forget`.
  Migration: use the names of `EthLib.Cryptography.HashSig`, from `EthLib.Cryptography.Proofs.HashSig.Counted`.

- In Lean and Python, the blobs endpoint of the Beacon API gives one blob for each requested versioned hash, at the first place of its commitment, also when the block repeats that commitment ([#4644](https://github.com/ethereum/EthLib/issues/4644)).
  This follows ethereum/beacon-APIs#676; before, each place of a repeated commitment gave its blob.
  `BeaconApi.blockBlobs` (`Consensus/BeaconApi/Blocks.lean`) now matches on its last argument, so that argument has no name and `(hashes := h)` no longer elaborates.
  With hashes, it reads the new `requestedBlobs`, over the blobs of the block with their hashes, `blobHashes`.
  `requestedBlobs_hashes` and `requestedBlobs_nodup` (`Consensus/Proofs/BeaconApi/Blocks.lean`) state the hashes of the answer, and that no two of its blobs share one.
  `requestedBlobs_sublist` and `requestedBlobs_first` state that it keeps the order of the block, and that each blob is the first of its hash.
  `Base.eraseDupsBy_sublist`, `Base.map_eraseDupsBy`, `Base.eq_append_cons_of_filter` and `Base.eq_append_cons_of_mem_eraseDupsBy` (`Base/Proofs/List.lean`) are the general facts behind them.
  Migration: pass the hashes to `blockBlobs` by position.

- In Lean, the decoders of mplex, multistream-select and yamux read the body of a frame with `Encoding.ByteReader.bytes` ([#4657](https://github.com/ethereum/EthLib/pull/4657)).
  `Libp2p.Mplex.decode`, `Libp2p.Multistream.decode` and `Libp2p.Yamux.decode` return the same frame, rest and error for every input.
  Their theorems keep their statements, and a proof that unfolds one of them now meets the shared reader.
- In Lean, the RLPx handshake writes and reads the 2-byte size of a packet with `Base.ByteOrder.toBE` and `ofBE` ([#4653](https://github.com/ethereum/EthLib/pull/4653)).
  `Rlpx.sizeBytes` and `Rlpx.openPacket` (`Networking/Rlpx/Handshake.lean`) unfold to the codec of `Base`, and compute the same bytes and the same check for every input.
  `openPacket_sealPacket` keeps its statement, and a proof that unfolds `sizeBytes` or `openPacket` now meets the codec of `Base`.
- In Lean and Python, the upgrade to Heze no longer checks that the two deposit indices of the state are equal, so it never fails ([#3516](https://github.com/ethereum/EthLib/issues/3516)).
  Both indices stopped changing at Fulu, so the check protected no deposit, and a network that starts at Fulu or later never sets the start index, so it would halt at Heze.
  The error `TransitionError.depositIndicesDiffer` and its code 33 are removed; code 33 is not reused, and the codes after it keep their values.
  `upgradeToHeze_ok_iff` (`Consensus/Proofs/Transition/Upgrade.lean`) now says the upgrade gives the carried fields, and `upgradeToHeze_error_iff` is removed.
  The run hypotheses of the totality proofs (`UpgradeReady`, `UpgradeDraws`, `UpgradeDrawsEnd`) no longer ask for equal indices at Gloas.
  Migration: drop any handling of code 33 from the upgrade to Heze.

- In Lean, `Networking.Discv5.asciiBytes` (`Networking/Discv5/Identity.lean`) is removed ([#4650](https://github.com/ethereum/EthLib/pull/4650)).
  It was `String.toUTF8` under another name, and an ASCII label has the same bytes in both.
  The key agreement and the identity proof of discv5 now unfold to `String.toUTF8`, and compute the same bytes.
  Migration: write `s.toUTF8` in place of `asciiBytes s`.
- In Lean, seven lemmas about lists move from the trie proofs (`Execution/Proofs/Trie/Order.lean`) to `Base/Proofs/List.lean`, with the same statements ([#4648](https://github.com/ethereum/EthLib/pull/4648)).
  - `Trie.le_foldl_min_iff`, `Trie.foldl_min_perm`, `Trie.foldl_last`, `Trie.eq_of_perm_of_length_le_one`, `Trie.length_le_one_of_nodup`, `Trie.nodup_of_map` and `Trie.nodup_map_of_injective` are now in `Base`.
  - `Blocks.nodup_map_of_injective` (`Execution/Proofs/Blocks/AccessListBuilder.lean`) is removed, since it stated the same fact as `Base.nodup_map_of_injective`.
  Migration: open `EthLib.Base` and import `EthLib.Base.Proofs.List`.
- In Lean, whether every failure of a result meets a property is one predicate, `Base.ErrorsMeet` (`Base/Proofs/ErrorsMeet.lean`), for any error type ([#4630](https://github.com/ethereum/EthLib/pull/4630)).
  - `Blocks.ErrorsMeet` (`Execution/Proofs/Blocks/Failures.lean`) and its lemmas `ok`, `pure`, `error`, `throw`, `bind`, `map` and `mapError` move to `Base.ErrorsMeet`, with the same bodies.
    `ErrorsMeet.aborted`, `ErrorsMeet.onBlock` and `errorsMeet_firstFailure` stay in `Blocks`, and every theorem keeps its statement.
  - `Evm.Logic.NoAbort` (`Execution/Proofs/Evm/Logic/NoAbort.lean`) now unfolds to `Base.ErrorsMeet`, and holds of the same results.
  - `Evm.NoMiss` (`Execution/Proofs/Evm/Call/MissingCode.lean`) is new as a public definition, through `Base.ErrorsMeet`, and replaces a private copy of the transaction proofs.
  Migration: open `EthLib.Base` to name `ErrorsMeet`, and import `EthLib.Base.Proofs.ErrorsMeet`.

- In Lean, the VRF proofs share their cache lemmas with the SSZ proofs, and name a collision of any hash ([#4575](https://github.com/ethereum/EthLib/issues/4575)).
  - `Merkle.RandomOracle.climbPairs_of_replay` (`Cryptography/Proofs/Merkle/RandomOracle/Basic.lean`) is new: a climb that a partial table replays to the end meets a property on every pair it hashes.
    `Vrf.cached_of_climb` and the branch bound of SSZ now follow from it.
  - `Merkle.RandomOracle.collision_of_cached` (`Cryptography/Proofs/Merkle/RandomOracle/Collision.lean`) is new: two different cached inputs with one answer of a table are a collision of the cache.
    `Ssz.RandomOracle.collision_of_cached` keeps its statement and follows from it.
  - `Vrf.IsHashCollisionWith` (`Cryptography/Proofs/Vrf/Verify.lean`) is new, and `Vrf.IsHashCollision` is now that predicate with Keccak-256.
    `nodeInput_collision_of_valid`, `findHashCollisionWith_valid` and `secret_unique_of_climb_eq` state their collision with it, in place of a written-out conjunction with the same meaning.
  - `Vrf.HashSpec`, `Vrf.oracleHash` and `Vrf.natCard_digest` move to the new module `Cryptography/Proofs/Vrf/Oracle.lean`.
    The uniqueness proof imports it, in place of the whole unpredictability proof.
  - `Merkle.isTotalQueryBound_climb` (`Cryptography/Proofs/Merkle/QueryBound.lean`) is new: a climb makes at most one query per sibling in all.
    It replaces `Sphincs.Unforgeability.climb_isTotalQueryBound`, which is removed, and follows from the climb bound of a predicate.
    `Merkle.RandomOracle.climb_queryBound` keeps its statement and follows from it.
  - `Merkle.isQueryBoundP_climb_zero` (`Cryptography/Proofs/Merkle/QueryBound.lean`) replaces `climb_isQueryBoundP_zero` (`Cryptography/Proofs/QueryAvoidance.lean`), which is removed: a climb makes no query that `p` accepts when no node hash makes one.
  Migration: import `EthLib.Cryptography.Proofs.Vrf.Oracle` for the hash oracle, unfold `IsHashCollisionWith` where a proof reads the conjunction, and use the Merkle climb bound with the hash as a named argument.

- In Lean and Python, the column sidecars of a block with no blob are now none, in place of one sidecar with an empty column per column ([#4149](https://github.com/ethereum/EthLib/issues/4149)).
  The check of a sidecar rejects one with no blob, so the empty sidecars were never valid.
  This holds at Fulu and from Gloas, from a block or from one of its sidecars.
  `getDataColumnSidecars_spec` (`Consensus/Proofs/DataAvailability/Column.lean`) now counts no sidecar when there is no row.
  Migration: expect an empty list for a block with no blob.

- In Lean, a builder signs its bid at the fork version that the configuration gives to the epoch of the bid's slot ([#3514](https://github.com/ethereum/EthLib/issues/3514)).
  - `Consensus.executionPayloadBidSigningRoot` (`Consensus/HonestBuilder.lean`) is new, and `getExecutionPayloadBidSignature` signs it from a state of any fork.
  - `Consensus.builderSigningRoot` (`Consensus/Transition/Payload.lean`) loses its optional epoch and always takes the current epoch of the state.
  - `getDomain_currentEpoch` is removed, and `builderSigningRoot_bid` now takes the root of a bid signed on the chain of a scheduled state.
  - `verifyExecutionPayloadBidSignature_of_sign` and `RemoteSigningApi.getExecutionPayloadBidSignature_eq_of_requestSigningRoot` take a state of any fork and the version of the schedule, in place of the current epoch.
  Migration: give the signing state the same genesis validators root as the checking state.
  The checking state gives its current epoch, and fork info gives the bid's epoch, the version that the configuration gives the bid's epoch.
- In Lean, the exports read the code of an account through the state's own read, `State.getCode` ([#4604](https://github.com/ethereum/EthLib/issues/4604)).
  A state whose account names a code that the state lacks was exported with an empty code, and now gives the error of a missing code.
  `stateEntry` and `stateEntryItem` (`Execution/Exports/Transactions.lean`) and `accountsItem` (`Execution/Exports/Transition.lean`) return an `Except StateError`.
  A state read from the bindings stores each code under its hash, and blocks and transactions keep every code (`stateTransition_hasCodes`, `processTransaction_hasCodes`).
  So the error is not expected through the Python bindings, whose results do not change.
  Migration: bind the result of these three functions, or match on it.
- In Lean, three lemmas about byte arrays and vectors move to `Base/Proofs/Bytes.lean`, where every codec proof can use them ([#4638](https://github.com/ethereum/EthLib/pull/4638)).
  - `Rlp.byteArray_eq_of_toList` (`Serialization/Proofs/Rlp/Bytes.lean`) is now `Base.byteArray_eq_of_toList`, and its two byte arrays are implicit.
  - `Proofs.Gossip.Topic.vector_four` (`Networking/Proofs/Gossip/Topic.lean`) is now `Base.vector_four`, for a vector of any type.
  - `Proofs.ReqResp.Encoding.mk_toList` (`Networking/Proofs/ReqResp/Encoding.lean`) is now `Base.byteArray_mk_toArray_toList`.
  Migration: import `EthLib.Base.Proofs.Bytes` and use the new names; pass the proof of equal lists alone to `byteArray_eq_of_toList`.
- `engine_forkchoiceUpdated` accepts a request whose parameters omit the payload attributes, and reads it as one with `null` attributes, since the OpenRPC description makes them optional ([#4620](https://github.com/ethereum/EthLib/issues/4620)).
  `forkchoiceUpdatedParams_eq_ok_iff` (`Engine/Proofs/ForkchoiceUpdated.lean`) states the new case.
  A request with a wrong count of parameters now names the counts `1 or 2`, or from version 4 `1 to 3`, in its `-32602` message.

- In Lean, the query bounds of a Merkle node, a build and the siblings of a path are stated once, in `Cryptography/Proofs/Merkle/QueryBound.lean`, for leaves of any cost `c` ([#4575](https://github.com/ethereum/EthLib/issues/4575)).
  - `Merkle.isQueryBoundP_node`, `Merkle.isQueryBoundP_build` and `Merkle.isQueryBoundP_siblings` are new.
  - `Xmss.isQueryBoundP_merkleNode`, `Xmss.isQueryBoundP_merkleBuild` and `Xmss.isQueryBoundP_merkleSiblings` are removed, since the new theorems state them word for word.
  - `Vrf.isQueryBoundP_node` and `Vrf.isQueryBoundP_siblings` are removed: they follow from the new theorems at `c = 1`.
    The new bounds read `2^l * (c + 1)` in place of `2^(l + 1)`.
  Migration: use the theorems of the Merkle namespace, with `c := 1` and a rewrite by `pow_succ` for the old form of the VRF bounds.

- In Lean, the second proposer duties answer gives the dependent root at slot `start(epoch) - 1` up to the Fulu fork epoch ([#4603](https://github.com/ethereum/EthLib/issues/4603)).
  - `Consensus.BeaconApi.dutiesResponse` (`Consensus/BeaconApi/Duties.lean`) takes the root at `start(epoch - 1) - 1` only after `FULU_FORK_EPOCH`.
    The upgrade to Fulu draws the proposers of the fork epoch after the epoch before it, so the blocks of that epoch can still change them.
  - `dutiesResponse_proposerV2_of_le_fulu` and `dutiesResponse_proposerV2_of_fulu_lt` (`Consensus/Proofs/BeaconApi/Duties.lean`) are new: the root of each side of the fork epoch.
  - A caller that passes a state from Fulu with a configuration that does not schedule Fulu, such as the minimal one, now gets the root at `start(epoch) - 1` for the current epoch, and code 400 for the next one.
    It should set `FULU_FORK_EPOCH`.
- In Lean, a Gloas builder keeps the first preferences of a proposer for a slot, and may refuse preferences from a key that is not the proposer of the slot ([#3860](https://github.com/ethereum/EthLib/issues/3860)).
  This follows `ethereum/builder-specs` at `0911550`.
  - `BuilderApi.preferencesFailures` and `BuilderApi.PreferencesStore.submit` (`Consensus/BuilderApi/RequestAuth.lean`) take the key of the proposer that the builder knows for each slot, before the key of the path.
    `BuilderApi.lookaheadProposerKey` reads it from the lookahead of a Gloas state, and `fun _ => none` skips the check.
  - `BuilderApi.AuthFailure.notProposer` is a new failure, with status 400.
  - `PreferencesStore.submit` leaves the store as it was when it already keeps preferences for the key and slot.
    `PreferencesStore.submit_of_accepted` (`Consensus/Proofs/BuilderApi/RequestAuth.lean`) takes that as a hypothesis.
    `PreferencesStore.submit_of_kept` says that such a submission leaves the store as it was.
  - `notProposer_mem_iff` says when the new failure fires, `notProposer_mem_of_lookahead` applies it to the lookahead, and `PreferencesStore.submit_of_notProposer` says that the store is then unchanged.
  - `RelayApi.lookaheadSchedule` and `RelayApi.validatorPubkey?` move to `Consensus/Accessors.lean`, as `lookaheadSchedule` and `validatorPubkey?`, with the same bodies.
  - In Python, `builder_preferences_failures` takes the SSZ bytes of the builder's state as an optional `state`, and lists `not_proposer` among its failures.
  Migration: pass `fun _ => none` to keep the earlier checks, and drop the `RelayApi.` prefix of the two moved definitions.
- In Lean, the gossip check of a voluntary exit ignores an exit whose validator has a pending partial withdrawal, from Electra ([#4171](https://github.com/ethereum/EthLib/issues/4171)).
  - `Consensus.pendingBalanceToWithdraw` (`Consensus/Transition/Operations.lean`) is new: the balance a validator has queued to withdraw, 0 before Electra.
  - `Consensus.checkNoPendingWithdrawal` now unfolds to a check of that balance, and gives the same result at every fork.
  - `Consensus.validateVoluntaryExit` checks that balance after the activity checks and before the signature.
    `validateVoluntaryExit_eq`, `validateVoluntaryExit_ignored` and `validateVoluntaryExit_eq_accept` take the computed balance as a hypothesis, and state the new check.
  Migration: pass the pending balance of the validator to those three theorems.
- In Lean, the gossip group ID of partial columns starts with the version byte 1 from Gloas, and 0 before ([#4602](https://github.com/ethereum/EthLib/pull/4602)).
  - `PartialDataColumnGroupID.version` (`Consensus/DataAvailability/Column.lean`) is new, and `toGroupId` and `ofGroupId` unfold to it.
  - `ofGroupId_version` takes a first byte other than the version of the fork.
    `version_of_lt_glamsterdam` and `version_of_glamsterdam_le` give that version on each side of Gloas.
  Migration: write and read the group ID with the version of the fork.
- In Lean, `Ssz.wellFormed_vector_element` (`Serialization/Proofs/Ssz/Type/Legality.lean`) is removed ([#4621](https://github.com/ethereum/EthLib/pull/4621)).
  It stated the same fact as `Ssz.wellFormed_vector` (`Serialization/Proofs/Ssz/Codec/Admits.lean`), with the same hypothesis and conclusion.
  Migration: use `Ssz.wellFormed_vector`, from `EthLib.Serialization.Proofs.Ssz.Codec.Admits`.
- In Lean, the VRF specification defines its tree and its check once, with the hash as an argument in any monad ([#4575](https://github.com/ethereum/EthLib/issues/4575)).
  The Keccak-256 forms are their instances in the identity monad, so the proofs no longer restate them.
  - `Vrf.nodeWith` (`Cryptography/Vrf/Hash.lean`), `Vrf.leafWith`, `Vrf.rootWith` and `Vrf.openingWith` (`Cryptography/Vrf/KeyGen.lean`), and `Vrf.verifyWith` (`Cryptography/Vrf/Verify.lean`) move from the proofs into the specification.
    `treeHash`, `root`, `opening` and `verify` are now these forms with Keccak-256, so they unfold to them.
  - `Vrf.leaves` is removed: leaf `j` is `leafWith` with Keccak-256.
  - The theorems `Vrf.rootWith_hash`, `Vrf.openingWith_hash` and `Vrf.verifyWith_hash` are removed, since each restated a definition.
  Migration: use the forms with the hash as an argument, at `Id` with `fun x => pure (hash x)`, where the removed names were used.
- In Lean, the genesis rule takes the fact that its fork comes before Altair ([#3612](https://github.com/ethereum/EthLib/issues/3612)).
  - `initializeBeaconStateFromEth1` (`Consensus/Transition/Genesis.lean`) takes a last argument `before : fork < .altair`, and no longer throws `forkNotYetSpecified` at Altair and later forks.
    Its value at Phase 0 is the same.
  - `Genesis` (`Consensus/Proofs/Transition/Trace.lean`) holds that proof beside the block hash, the time and the deposits, and `Genesis.before` reads it.
  - `initializeBeaconStateFromEth1_ok` and `initializeBeaconStateFromEth1_frame` no longer return the proof, and `initializeBeaconStateFromEth1_invariant` states only the invariant.
    Each theorem about the genesis rule takes the proof as an implicit argument.
  - In Python, `initialize_genesis` at Altair or a later fork now raises an error of code 0, `no genesis at <fork>`, in place of the transition error of code 1.
    The epoch-step export answers a step that a fork removes the same way.
  Migration: pass the proof to the genesis rule, and read it from a `Genesis` hypothesis with `Genesis.before`.
- In Lean, SSZ holds its bytes as a `ByteArray` in place of an `Array UInt8` ([#4560](https://github.com/ethereum/EthLib/pull/4560)).
  A node of a Merkle tree, an encoding and a byte value of SSZ now have the type that SHA-256 and the bindings use.
  So no step copies them from one type to the other.
  - `Ssz.Bytes` (`Serialization/Ssz/Error.lean`) is `ByteArray`, and `Ssz.Value.bytes` holds a `ByteArray`.
    A parent node is the hash of its two children joined, with no conversion.
  - The typed container codec (`Serialization/Ssz/Typed/Container.lean`) reads and writes with the untyped `structSlots`, `bodyStarts` and `assemble`.
    Its copies over `ByteArray` are removed: `ByteSlot`, `ByteSlot.toSlot`, `readByteSlots`, `byteStructSlots`, `byteBodyStarts`, `byteBodies`, `byteHeadWidthFrom`, `byteBodyWidthFrom`, `byteHeadOfFrom`, `byteBodiesOfFrom` and `assembleBytes`.
    `pushUintBytes` is removed too, and a typed integer is written by `uintBytes`.
  - `offsetBodies` and `fillSlots` (`Serialization/Ssz/Codec/Deserialize.lean`) are new, and `structBodies` fills the slots from `offsetBodies`.
    `takeSlots` moves to the proof module `Serialization/Proofs/Ssz/Codec/StructBodies.lean`, and `structBodies_eq_takeSlots` states the previous body of `structBodies`.
  - The theorems `readByteSlots_eq`, `byteStructSlots_eq`, `byteBodyStarts_eq`, `assembleBytes_eq`, `structBodies_eq` and `SszType.data_pushUintBytes` are removed with the copies they tied to the untyped codec.
    `byteStructSlots_length` is now `structSlots_length`, and `byteBodies_length` is now `offsetBodies_length`.
  - A theorem about SSZ bytes changes its statement only where the type forces it, and says the same of the same bytes.
    A byte literal `#[b]` is written `⟨#[b]⟩`, and a 32-byte vector met as bytes is wrapped as `⟨v.toArray⟩`.
    A conversion `ByteArray.mk` or `.data` that is no longer needed is dropped.
  - The Python bindings and their results do not change.
  Migration: build SSZ bytes with `ByteArray.mk` or `.empty`, read their array with `.data`, and use the untyped codec in place of the removed copies.
- In Lean, the versioned hashes of a list of transactions are defined from those of one transaction ([#4565](https://github.com/ethereum/EthLib/issues/4565)).
  - `Execution.Transactions.Transaction.blobHashes` moves from `Execution/Transactions/Process.lean` to `Execution/Transactions/Types.lean`, beside the transaction type, with the same name and body.
  - `Engine.ExecutionPayload.blobVersionedHashes` (`Engine/Block.lean`) now unfolds to `List.flatMap` of `Transaction.blobHashes`, instead of its own match on the kind of each transaction.
    It gives the same list for every input, and every theorem keeps its statement.
  No caller needs to change.
- In Lean, the error of a wrong versioned hash in the point evaluation precompile carries `Cryptography.Kzg.VersionedHash` ([#4564](https://github.com/ethereum/EthLib/issues/4564)).
  - `Evm.Precompiles.PointEvaluation.PointEvaluationError.versionedHashMismatch` takes two versioned hashes in place of two `Bytes32`.
    Its message, its code and the Python error stay the same.
  - `Evm.Precompiles.PointEvaluation.pointEvaluation` wraps bytes 0 to 31 of the call data once, after the length and gas checks, and compares two versioned hashes.
    `pointEvaluation_eq_ok_iff` keeps its statement, and a proof that unfolds the call now compares two versioned hashes.
  Migration: build the error with `VersionedHash.mk`, and read its bytes with `.bytes`.
- In Lean, `engine_getBlobs` types its versioned hashes as `Cryptography.Kzg.VersionedHash` ([#4563](https://github.com/ethereum/EthLib/issues/4563)).
  - `Engine.BlobPool.lookup` takes a versioned hash.
    `Engine.getBlobsParams` returns versioned hashes, read with `Execution.Rpc.versionedHash`, and `Engine.getBlobsParamsJson` writes them with `Execution.Rpc.versionedHashJson`.
    `Engine.getBlobsV1` to `Engine.getBlobsV4` take a list of versioned hashes.
  - The 21 theorems of `Engine/Proofs/GetBlobs.lean` that take the hashes of a request take them as versioned hashes, with the same claims.
    In `getBlobsParams_eq_ok_iff`, each hash `h` is written as the hex string of `h.bytes`.
  - `Execution.Rpc.versionedHash_eq_ok_iff` and `Execution.Rpc.array_versionedHash_eq_ok_iff` (`Execution/Proofs/Rpc/Json.lean`) are new: a versioned hash, or a list of them, decodes exactly from its hex strings.
  - The C export keeps taking each pool entry's hash as 32 bytes, and its answers and error messages stay the same.
    `Engine.Exports.pooledOf` (`Engine/Exports/GetBlobs.lean`) returns that hash as a versioned hash.
  Migration: wrap 32 bytes with `VersionedHash.mk`, and read them back with `.bytes`.
- In Lean, one reader and one writer of a versioned hash serve the JSON forms of the RPC and the Engine APIs ([#4562](https://github.com/ethereum/EthLib/issues/4562)).
  - `Execution.Rpc.versionedHash` and `Execution.Rpc.versionedHashJson` (`Execution/Rpc/Json.lean`) are new.
    `versionedHash_versionedHashJson` and `array_versionedHash_listJson` (`Execution/Proofs/Rpc/Json.lean`) say that the reader reads back what the writer writes.
  - `Rpc.transactionOfJson`, `Rpc.transactionFields`, `Rpc.genericTransaction`, `Engine.newPayloadParams` and `Engine.newPayloadParamsJson` unfold to them.
    Each accepts and writes the same JSON as before, with the same error messages.
- In Lean, `StaticStep` (`Execution/Proofs/Evm/Instructions/Static.lean`) has a new last field `accesses` ([#4568](https://github.com/ethereum/EthLib/pull/4568)).
  It says that the step keeps every accessed address and storage key of the substate, as `Substate.AccessesLe`.
  An anonymous constructor of a step that keeps the substate adds `.refl _` at the end.

- In Lean, the chain view of the RPC export runs each block from Paris on the last 255 recent blocks ([#4553](https://github.com/ethereum/EthLib/pull/4553)).
  So building it costs time linear in its blocks.
  - `Rpc.Exports.nextRecord` (`Execution/Exports/Rpc.lean`) takes the recent blocks as an array, and `Rpc.Exports.recordsOf` is new: the loop of the view over its blocks.
    `recordsOf_eq` (`Execution/Proofs/Exports/Rpc.lean`) says that it gives the records of the old loop, which ran each block on all the records before it.
  - `runBody_drop_recent` and `stateTransition_drop_recent` (`Execution/Proofs/Blocks/History.lean`) are new.
    The body reads only the last 255 recent blocks of its chain, and from Paris so does the transition.
- In Lean, more duplicate checks use the one-pass scan `Base.firstRepeated` ([#4545](https://github.com/ethereum/EthLib/pull/4545)).
  It replaces the test of `List.Nodup` and the comparison of a list with its repeats removed.
  - They cover the key shares of a QUIC TLS ClientHello and the indices of an SSZ multiproof request.
    They also cover the stores of the Engine exports, and the slots, overrides and addresses of the RPC requests.
    Each gives the same answer on every input.
  - `Base.isNone_firstRepeated` (`Base/Proofs/List.lean`) is new: the scan finds nothing exactly when the list has no repeat, as a test.
    Unfolding `Ssz.rejectRelated` now gives the scan; `rejectRelated_eq` keeps its statement.
- In Lean, the configuration check of a TLS endpoint uses the one-pass scan `Base.firstRepeated` ([#4558](https://github.com/ethereum/EthLib/pull/4558)).
  - `Quic.Tls.Handshake.validateConfig` (`Networking/Quic/Tls/Handshake.lean`) unfolds to the scan instead of `List.Nodup`, on the groups, the initial shares and the groups of the ephemeral keys.
    It gives the same answer on every configuration.
- In Lean, a send of Transactions in an eth session checks its hashes with a search tree ([#4559](https://github.com/ethereum/EthLib/pull/4559)).
  - `Execution.Network.sendEth` (`Execution/Network/Session.lean`) unfolds to the scan `Base.firstRepeated` and lookups in a `Std.TreeSet` of the hashes sent and received, instead of `List.Nodup` and list membership.
    It gives the same verdict on every input, and the session keeps its lists.
- In Lean, two duplicate checks of the consensus APIs use the one-pass scan `Base.firstRepeated` ([#4518](https://github.com/ethereum/EthLib/issues/4518)).
  - `Consensus.BeaconApi.ptcDuties` (`Consensus/BeaconApi/Duties.lean`) unfolds to the scan on the requested indices, instead of `List.Nodup`.
  - `Consensus.KeymanagerApi.BuilderConfigSetting.refusal` (`Consensus/KeymanagerApi/BuilderConfig.lean`) scans each entry as the bytes of its URL, then its data, instead of `List.Nodup`.
  Each gives the same answer on every input, and every theorem keeps its statement.
- In Lean, the container lookup of the SSZ and JSON exports builds only the codec and the spelling of the container it names ([#4566](https://github.com/ethereum/EthLib/issues/4566)).
  - `Consensus.Exports.containerOf` (`Consensus/Exports/Ssz.lean`) matches on the name, the preset and the fork together, and each arm binds the preset and the fork it reads.
    The compiler no longer lifts every codec to the top of the function, so a call no longer builds them all.
    It gives the same container for every name, preset and fork, and its type is unchanged.
- In Lean, the batch check of cells finds and removes repeated commitments in one pass with a search tree ([#4571](https://github.com/ethereum/EthLib/pull/4571)).
  - `Base.firstRepeatIndex`, `Base.firstRepeatIndexFrom` and `Base.distinctPlaces` (`Base/List.lean`) are new: the place of the first element that equals an earlier one, and the distinct elements of a list with the place of each element among them.
    `firstRepeatIndex_eq_find?`, `firstRepeatIndex_eq_none_iff` and `distinctPlaces_eq_foldl` (`Base/Proofs/List.lean`) relate them to the searches they replace.
  - `Kzg.KZGCommitment` (`Cryptography/Kzg/Types.lean`) has an `Ord` instance that compares its bytes, with its laws in `Cryptography/Proofs/Kzg/Cells.lean`.
  - `Kzg.verifyCellKzgProofBatchImpl` unfolds to `Base.firstRepeatIndex`, and `Kzg.verifyCellKzgProofBatch` validates its commitments with a map, then unfolds to `Base.distinctPlaces`.
    Both give the same result and the same error on every input, and every theorem keeps its statement.
- In Lean, the chain theorem charges the rewards that blocks pay for attestations once in each epoch, not in each block ([#2601](https://github.com/ethereum/EthLib/issues/2601)).
  So `chainConditions_mainnet` and the mainnet corollaries of `ChainRun.lean` cover 64 epochs, up from 16.
  - `BlockStep` (`Totality/ChainHolds.lean`) has a new field `rewards`, the rise of the supply in each epoch from those rewards.
  - `RunStart.afterChain` is new: the start raised by some blocks and by the rewards of the epochs so far and the current one.
    `ChainConditions.run`, `ChainHolds.bounded` and the conclusion of `ChainHolds.run` read it in place of `RunStart.afterBlocks`, and `ChainConditions.at` takes the number of epochs.
    `RunStart.afterChain_zero`, `RunBounded.raiseSupply` and `RunBounded.afterChain_mono` are new.
  - `ChainHolds.rewarded` is a new field: times 448, the supply is within the bound of the past epochs plus the weight of the flags.
  - `BlockStep.Covers.supply` charges `syncRewardBound` in place of `blockRewardBound`, and the new field `Covers.rewards` asks `flagWeightBound ≤ 448 * rewards`.
  - `blockRewardBound` (`Totality/SupplyBlock.lean`) is removed.
    `flagWeightBound`, `syncRewardBound` and `Preset.largestPerIncrement` are new, and `blockRewardCap_le` bounds the cap by `flagWeightBound / 448 + syncRewardBound`.
    `blockPerIncrement_le`, `flagRewardWeight_le_flagWeightBound` and `syncRewardCap_le` are new.
  - `BlockStep.mainnet` charges 25,000 ETH a block and 71,000 ETH an epoch.
- In Lean, the JSON-RPC reader of hex bytes, `JsonRpc.bytesOf` (`Serialization/JsonRpc.lean`), reads the digits with `Base.hexBytes?`, with the same bytes and the same error messages ([#4488](https://github.com/ethereum/EthLib/issues/4488)).
  - Unfolding it now gives a check of the parity, a check that no character is an uppercase letter when uppercase is refused, and `Base.hexBytes?`, not a loop over indices; its public lemmas keep their statements.
  - `Base.hexBytesFrom?_eq_some_iff` (`Base/Proofs/Hex.lean`) is new: decoding succeeds exactly on pairs of hex digits, and appends the byte of each pair.
- In Lean, the DER reader reads each value at an offset of the input ([#4533](https://github.com/ethereum/EthLib/pull/4533)).
  So the components of a SEQUENCE cost time linear in its size.
  - `Der.readAt` (`Serialization/Der.lean`) is new: it reads the value that starts at an offset and gives the offset after it.
    `Der.read` is now `readAt` at offset 0, and cuts the bytes after the value with one copy.
    `read_eq` (`Serialization/Proofs/Der.lean`) states the old body on the input's list of octets; rewrite with it where a proof unfolded `read`.
  - `Der.children.goAt` is new: it reads the siblings from an offset.
    `Der.children.go` is now `goAt` at offset 0.
    `children_go_zero` and `children_go_succ` give its old equations.
    Every DER theorem keeps its statement.
- In Lean, the discv5 node state reads its lists of pairs with core `List.lookup` ([#4489](https://github.com/ethereum/EthLib/issues/4489)).
  - `Discv5.lookupKey` is removed; write `pairs.lookup key`, which gives the same value on every list, since the keys compare by their decidable equality.
  - `lookupKey_setKey_self`, `lookupKey_setKey_of_ne`, `lookupKey_eraseKey_self` and `lookupKey_challenges_receiveHandshake` (`Networking/Proofs/Discv5/Node.lean`) are `lookup_setKey_self`, `lookup_setKey_of_ne`, `lookup_eraseKey_self` and `lookup_challenges_receiveHandshake`, stated with `List.lookup`.
- In Lean, the duplicate scan and the trie setter keep their sets in search trees, not hash tables ([#4530](https://github.com/ethereum/EthLib/pull/4530)).
  So no definition of the specification reaches an opaque hash or the platform's word size.
  - `Base.firstRepeated` (`Base/List.lean`) takes `[Ord α]` instead of `[BEq α] [Hashable α]`, and gives the same value on every list.
    `firstRepeated_nil` takes `[Ord α]` instead of `[BEq α] [Hashable α]`.
    `firstRepeated_cons`, `firstRepeated_eq_none_iff` and `two_le_count_of_firstRepeated` (`Base/Proofs/List.lean`) take `[Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]` instead of `[Hashable α]`, and keep their conclusions.
  - `Trie.setPairStep` and `Trie.logEntries` (`Execution/Trie/Root.lean`) take a `Std.TreeMap` of the keys instead of a `Std.HashMap`.
    `Trie.setPairs` gives the same entries.
- In Lean, the shared byte reader builds the error of a truncated field only when a field is truncated ([#4526](https://github.com/ethereum/EthLib/pull/4526)).
  So the QUIC, TLS and protobuf readers cost their fields, not the input.
  - `Encoding.ByteReader.bytes`, `vector` and `uint` (`Networking/Encoding/ByteReader.lean`) take the error as a function of the count of bytes left.
    Pass the constructor without its last argument, such as `.truncated n` instead of `.truncated n input.length`.
    Their lemmas take that function.
    `bytes_error_iff` (`Networking/Proofs/Encoding/ByteReader.lean`) says that a read fails exactly when the input is shorter than the field.
    The error is then that of the bytes left.
  - The readers of `Quic.Tls.Wire`, `Quic.Wire` and `Protobuf.readFixed` give the same values and errors as before.
- In Lean, the trie has one setter, `Trie.setPairs` (`Execution/Trie/Root.lean`) ([#4525](https://github.com/ethereum/EthLib/pull/4525)).
  It sets a list of pairs in order, in one pass, with a table of the keys.
  `Trie.setPairStep` and `Trie.logEntries`, its step and its reading of the table, are now public.
  - `Trie.trieSet` is removed, with `trieGet_trieSet_self`, `trieGet_trieSet_of_ne`, `nodup_keys_trieSet` and `secured_trieSet`; build the trie as `⟨secured, setPairs pairs⟩`.
    `trieGet_setPairs` (`Execution/Proofs/Trie/Root.lean`) says that each key has the value of its last pair, or the empty value.
    `size_ne_zero_of_mem_setPairs` says that the trie holds no empty value.
  - `nodup_keys_foldl_trieSet`, `verifyProof_sound_foldl_trieSet` and `root_binding_foldl_trieSet` are `nodup_keys_setPairs`, `verifyProof_sound_setPairs` and `root_binding_setPairs`, stated on `⟨secured, setPairs pairs⟩` instead of the fold of `trieSet`.
    `secured_foldl_trieSet` is removed, since that trie holds its flag by definition.
  - `Trie.Exports.setPairs` and `Trie.Exports.setPairs_eq` are removed; the root export calls `Trie.setPairs`.
    `root_of_rootExport` and `rootExport_of_root` (`Execution/Proofs/Exports/Trie.lean`) are stated on `⟨secured != 0, setPairs pairs⟩`.
- In Lean, the shared chain of `k P + l Q` reads the bits of its scalars through two functions, `Jacobian.Coords.mulAddBits` (`Cryptography/Jacobian.lean`), and P-256 computes its sum on it ([#4487](https://github.com/ethereum/EthLib/issues/4487)).
  - `Jacobian.Coords.mulAddAux` is `mulAddBits` on `Nat.testBit`, with the same value on every input; unfolding it gives `mulAddBits`.
    `Jacobian.Coords.mulAddAux_succ` (`Cryptography/Proofs/Jacobian.lean`) states its old recursion; rewrite with it where a proof unfolded the old body.
  - `Secp256r1.Point.mulAdd.chain` and `Secp256r1.Point.mulAddAux_eq` are removed.
    `Word64.Raw.bit_eq_testBit` (`Cryptography/Proofs/Word64.lean`) says that the bits of four words are the bits of their value.
- In Lean, the SEC 1 encoding of coordinates is one codec in `Cryptography/ShortWeierstrass/Encoding.lean`: `ShortWeierstrass.coordinateToBytes`, `ShortWeierstrass.coordinateOfBytes?` and `ShortWeierstrass.encodeUncompressed` ([#4524](https://github.com/ethereum/EthLib/pull/4524)).
  - `Secp256k1.Fp.toBytes`, `Secp256r1.Fp.toBytes` and `Secp256r1.encodeUncompressed` are now abbreviations of them, so they unfold to the shared codec, with the same bytes.
  - `Secp256k1.Fp.ofBytes`, `Secp256r1.decodeUncompressed`, `Secp256r1.Exports.readCoordinate` and the affine case of `Secp256k1.Point.encodeUncompressed` call the shared codec, with the same values and errors.
    Unfolding them gives the shared functions; `Secp256k1.encodeUncompressed_coords` (`Cryptography/Proofs/Secp256k1/Encoding.lean`) restates the shared form with the curve's coordinate bytes.
  - `ShortWeierstrass.length_coordinateToBytes` gives the length of 32 bytes; use it where a proof unfolded `Secp256r1.Fp.toBytes` to get the length.
    `ShortWeierstrass.ofBE_coordinateToBytes`, `coordinateOfBytes?_coordinateToBytes` and `coordinateToBytes_of_coordinateOfBytes?` (`Cryptography/Proofs/ShortWeierstrass/Encoding.lean`) are the round trips, and every public statement is unchanged.
- In Lean, the duplicate checks of TLS extensions share one linear scan, `Base.firstRepeated` (`Base/List.lean`), the first element of a list that occurs again later ([#4517](https://github.com/ethereum/EthLib/pull/4517)).
  - `Libp2p.Tls.firstRepeated` is removed; use `Base.firstRepeated`, which gives the same value on every list.
    `Base.firstRepeated_nil` and `Base.firstRepeated_cons` state its old recursion, `Base.firstRepeated_eq_none_iff` relates it to `List.Nodup`, and `Base.two_le_count_of_firstRepeated` says what it finds occurs twice (`Base/Proofs/List.lean`).
  - `Quic.Tls.uniqueExtensions` and `Quic.Tls.repeatedKind` unfold to the scan, not to `eraseDups` and a recursion.
    `Quic.Tls.uniqueExtensions_eq_true_iff`, `Quic.Tls.repeatedKind_nil` and `Quic.Tls.repeatedKind_cons` (`Networking/Proofs/Quic/Tls/Messages.lean`) state their old meaning; rewrite with them where a proof unfolded the old bodies.
  - The certificate reader of `Libp2p.Tls` matches on the scan instead of checking `List.Nodup` on the OIDs; `Proofs.Libp2p.Tls.nodup_iff_nodup_bytes` (`Networking/Proofs/Libp2p/Tls.lean`) relates the two.
- In Lean, square and multiply is one function, `Base.powBits` (`Base/Pow.lean`), over any product with a one ([#4519](https://github.com/ethereum/EthLib/pull/4519)).
  - `Secp256k1.Fin.powBits` and `AltBn128.Fp12.powBits` are removed; `Base.powBits` computes the same values.
  - `Secp256k1.Fin.powBits_eq_pow` and `AltBn128.Fp12.powBits_eq_pow` are `Base.powBits_eq_pow`, for a `Monoid`; on `Fin m`, open `Fin.CommRing`, or use `Base.map_powBits` with a ring map, as `Fp.toZMod_pow` now does.
    `Secp256k1.Fin.powBits_mod` is `Base.powBits_mod`, without its `NeZero` hypothesis (`Base/Proofs/Pow.lean`).
    `Base.map_powBits` says that a map which keeps products and one sends square and multiply to the power, for an exponent below `2^fuel`.
  - `Secp256k1.Fp.pow` and `Secp256k1.Fn.pow` unfold to `Base.powBits 256`, so `Secp256k1.Fp.pow_eq_powBits` is removed, with the unused `toZMod_powBits` of `Secp256r1.Fp`, `Secp256r1.Fn` and `AltBn128.Fp`.
    `Fp.toZMod_pow` and `Fn.toZMod_pow` of secp256k1 keep their statements.
  - The instance `One Fp12` moves from the proofs to `Cryptography/AltBn128/Pairing.lean`.
- In Lean, ECDSA verification and the signing loop of SEC 1 v2 are written once, over `Ecdsa.Curve` (`Cryptography/Ecdsa/Curve.lean`), and secp256k1 and P-256 are its instances ([#4506](https://github.com/ethereum/EthLib/pull/4506)).
  - `Secp256k1.Ecdsa.verify` and `Secp256r1.verify` call `Ecdsa.Curve.verify` on the curve's `domain`, with the same values.
    Unfold `Ecdsa.Curve.verify` too where a proof unfolded the old body of `verify`.
  - `Secp256k1.Ecdsa.signWith` and `Secp256r1.Ecdsa.signWith` call `Ecdsa.Curve.signWith`, with the same values; they are no longer recursive, so their equation lemmas change.
    Unfold `Ecdsa.Curve.signWith` too where a proof unfolded the old loop; `signWith_spec` of both curves keeps its statement.
  - `Ecdsa.Curve.Laws` (`Cryptography/Proofs/Ecdsa/Curve.lean`) holds what the proofs need of a curve, and the theorems of ECDSA are proved once for it.
    `Secp256k1.Ecdsa.laws` and `Secp256r1.laws` prove it, and every public theorem of both curves keeps its statement.
  - `open Ecdsa` inside a namespace under `EthLib.Cryptography.Secp256k1` now gets the warning "Ambiguous namespace `Ecdsa`", since `EthLib.Cryptography.Ecdsa` exists too; write `open Secp256k1.Ecdsa`.
- In Lean, `Rpc.Tracer.record` (`Execution/Rpc/Trace.lean`) updates the slots it has seen only when the configuration prints the storage ([#4510](https://github.com/ethereum/EthLib/pull/4510)).
  - Unfolding it now gives a test of `disableStorage` before the seen slots are updated; the entries and the refunds of every trace are unchanged.
    `record_slots_of_disableStorage` and `record_logs_of_disableStorage` (`Execution/Proofs/Rpc/Trace.lean`) state what holds with the storage disabled, and `record_slots_of_stepError` keeps its statement.
- In Lean, the RLPx frame reader reads each frame at an offset of the input, so a stream costs time linear in its size ([#4502](https://github.com/ethereum/EthLib/pull/4502)).
  - `Rlpx.readFrameAt` (`Networking/Rlpx/Frame.lean`) is new: it reads the frame that starts at an offset and gives the offset after it.
    `Rlpx.readFrame` is now `readFrameAt` at offset 0, and cuts the bytes after the frame with one copy; unfolding it gives `readFrameAt`.
    `readFrame_eq` (`Networking/Proofs/Rlpx/Frame.lean`) states the old body on the input's list of bytes; rewrite with it where a proof unfolded `readFrame`.
    `readFrameAt_eq` relates the reader at an offset to `readFrame` on the bytes from there; `readFrame_eq_ok` and `readFrame_writeFrame` keep their statements.
  - `Rlpx.Exports.readFrames` (`Networking/Exports/Rlpx.lean`) takes the offset to start from as a fourth argument.
    `readFrames_zero` and `readFrames_succ`, in the new module `Networking/Proofs/Exports/Rlpx.lean`, give its old equations at offset 0, and `readFrames_extract` relates an offset to the bytes from it.
- In Lean, `ByteOrder.ofBE` (`Base/ByteOrder.lean`) reads seven bytes at a time, and gives the same number on every list ([#4492](https://github.com/ethereum/EthLib/pull/4492)).
  - Unfolding it now gives `ofBE.go`, not the fold of Horner's rule.
    `ByteOrder.ofBE_eq_foldl` states the old fold; rewrite with it where a proof unfolded `ofBE`.
  - `ofBE.horner`, `ofBE.go`, `ofBE.horner_eq` and `ofBE.go_eq_horner` are new.
    `foldl_ofBE` and `ofBE_lt` keep their statements.
- In Lean, `Run.lookaheadActive` in `EthLib.Consensus.Proofs.Transition.LookaheadActive` drops its premise that the run ends before Gloas.
  The upgrades to Gloas and to Heze copy the registry, the slot and the lookahead, so each entry stays active in its epoch.
  Migration: delete the `early` argument.
- In Lean, SHA-256 and RIPEMD-160 pad through one shared Merkle-Damgård padding in `EthLib/Cryptography/Hash/Padding.lean`, which takes each hash's length bytes ([#4447](https://github.com/ethereum/EthLib/pull/4447)).
  - `Sha256.paddingZeros` and `Ripemd160.paddingZeros` are `Padding.paddingZeros`, and `Sha256.LENGTH_SIZE_BYTES` is removed.
    `Sha256.pad` and `Ripemd160.pad` are now `Padding.pad lengthBytes` of their own length bytes, and compute the same bytes.
  - `pad_size`, `paddingZeros_lt`, `pad_size_mod` and `paddingZeros_minimal` of both hashes, and `pad_prefix`, `pad_delimiter`, `pad_zero` and `pad_length_suffix` of RIPEMD-160, are the lemmas of the same names in `Padding`.
    `pad_size`, `pad_size_mod` and `pad_length_suffix` take the fact that the length bytes are 8, such as `Sha256.lengthBytes_size`; unfold `Sha256.pad` or `Ripemd160.pad` before applying them.
    `Padding.size_pad` is new: the size of a padding for length bytes of any size.
  - `lengthBytes_size`, `lengthBytes_digit` and `pad_eq_spec` of each hash keep their statements.
- In Lean, the prefix and suffix readers of DNS discovery and the gossip topics are one generic pair in `EthLib/Base/List.lean` ([#4446](https://github.com/ethereum/EthLib/pull/4446)).
  - `DnsDisc.dropPrefix` and `Gossip.dropPrefix?` are `Base.dropPrefix?`, and `Gossip.dropSuffix?` is `Base.dropSuffix?`, for any element type with decidable equality.
  - `DnsDisc.dropPrefix_append` and the topic lemma `dropPrefix?_append` are `Base.dropPrefix?_append`, and `dropSuffix?_append` is `Base.dropSuffix?_append`.
  - `DnsDisc.eq_append_of_dropPrefix` and the topic lemma `eq_append_of_dropPrefix?` are `Base.eq_append_of_dropPrefix?`, which takes its three lists implicitly: write `eq_append_of_dropPrefix? h`.
    `eq_append_of_dropSuffix?` is `Base.eq_append_of_dropSuffix?`.
  - `Base.dropPrefix?_eq` is new: it gives the prefix reader as a test of the prefix then a drop, the form that `simp [dropPrefix?]` used to unfold in the topics.
  - `DnsDisc.dropPrefix_root_branch`, `dropPrefix_root_url`, `dropPrefix_branch_url`, `dropPrefix_root_enr`, `dropPrefix_branch_enr`, `dropPrefix_url_enr` and `Root.dropPrefix_toText` keep their names and now state `Base.dropPrefix?`.
- In Lean, the copies of the big-endian functions in RLP, DER, the Montgomery fields and the SPHINCS+ security model are removed, so they write and read through `EthLib.Base.ByteOrder` ([#4412](https://github.com/ethereum/EthLib/pull/4412)).
  - `ByteOrder.byteLength x` is new: the number of bytes of `x` with no leading zero byte, and none for zero.
    The minimal big-endian form of `x` is `ByteOrder.toBE (byteLength x) x`, and the new lemmas `ByteOrder.lt_byteLength`, `ByteOrder.pow_byteLength_sub_one_le`, `ByteOrder.byteLength_eq_of_bounds`, `ByteOrder.byteLength_ofBE` and `ByteOrder.ofBE_toBE_byteLength` state its bounds and round trip.
  - `Rlp.bigEndian` is now that form as a byte array, and `Rlp.bigEndianAux` is removed with its lemmas `Rlp.bigEndianAux_zero`, `Rlp.bigEndianAux_succ`, `Rlp.bigEndianAux_fuel` and `Rlp.ofBE_bigEndianAux`; `Rlp.bigEndian_data_toList` and `Rlp.size_bigEndian` are new.
    `Rlp.eq_zero_of_ofBE_eq_zero` is removed, and the statements about `Rlp.bigEndian` are unchanged.
  - `Der.ecdsaInteger` writes the minimal form of `n % 256 ^ 32`, the same bytes as before for every `n`.
  - `Montgomery.limbBytes` and `Montgomery.bytesBE` are removed, with `ofBE_limbBytes`, `limbBytes_length`, `bytesBE_length` and `ofBE_bytesBE`.
    `Montgomery.pushLimbs_toList` now takes `Fits k f 0` and states the bytes as `(ByteOrder.toBE (4 * k) (num k f 0)).toList`; `toBytesBE_eq` keeps its statement.
  - In the SPHINCS+ security model, `SphincsSecurity.beInt` is removed for `ByteOrder.ofBE`, and `SphincsSecurity.bytesBE n x` for `(ByteOrder.toBE n x.toNat).toList`.
    `beInt_append`, `beInt_eq_ofBE`, `bytesBE_length`, `bytesBE_length_4`, `bytesBE_length_12`, `bytesBE_length_counter` and `toBE_eq_bytesBE` are removed.
    `testBit_beInt` is `testBit_ofBE`, `bytesBE_injective` is `toList_toBE_injective`, `counter_bytesBE_inj` is `counter_toList_toBE_inj`, and `toList_toByte_bytesBE` is `toList_toByte_toBE`, each stated on `toBE` or `ofBE`.
  Migration: replace the names above.

- In Lean, the big-endian integers move to `EthLib.Base.ByteOrder`, beside the little-endian ones, and `EthLib.Base.BigEndian` and its proof module are removed ([#4382](https://github.com/ethereum/EthLib/pull/4382)).
  The functions take new names:
  - `Base.bytesToNat bytes` is `Base.ByteOrder.ofBE bytes`, with the same `List UInt8` argument; it reads the same number, now with the fold `256 * acc + b.toNat`.
  - `Base.natToBytes len n` is `(Base.ByteOrder.toBE len n).toList`: `toBE` returns a `Vector UInt8 len`.
  - `Base.natToBytes4 n` is removed: write `⟨(Base.ByteOrder.toBE 4 n).toArray⟩`.
  - `Rlp.ofBigEndian` is removed, since it was `Base.bytesToNat`: write `Base.ByteOrder.ofBE`.
  The lemmas take these names, in `EthLib.Base.ByteOrder` and `EthLib.Base.Proofs.ByteOrder`:
  - `foldl_bytesToNat` is `ByteOrder.foldl_ofBE`, now stated for the fold `256 * acc + b` as `256 ^ bytes.length * acc + ofBE bytes`.
  - `bytesToNat_lt` is `ByteOrder.ofBE_lt`, `bytesToNat_append` is `ByteOrder.ofBE_append`, and `bytesToNat_cons` is `ByteOrder.ofBE_cons`.
  - `bytesToNat_inj` is `ByteOrder.ofBE_inj`, and `compare_eq_compare_bytesToNat` is `ByteOrder.compare_eq_compare_ofBE`.
  - `bytesToNat_natToBytes` is `ByteOrder.ofBE_toBE`, and `bytesToNat_natToBytes_of_lt` is `ByteOrder.ofBE_toBE_of_lt`.
  - `natToBytes_bytesToNat` is `ByteOrder.toList_toBE_ofBE`.
  - `natToBytes_length` is `ByteOrder.length_toList_toBE`, `natToBytes_succ` is `ByteOrder.toList_toBE_succ`, and `natToBytes_add` is `ByteOrder.toList_toBE_add`.
  - `natToBytes_zero` is `ByteOrder.toList_toBE_zero`, and `natToBytes_zero_right` is `ByteOrder.toList_toBE_zero_right`.
  - `natToBytes_mod` is `ByteOrder.toBE_mod`, and `getElem_natToBytes` is `ByteOrder.getElem_toBE`; both now state the vector.
  - `natToBytes_inj` is `ByteOrder.toBE_inj`, which takes equal vectors.
  - `length_flatMap_natToBytes`, `map_range_bytesToNat_flatMap_natToBytes` and `flatMap_natToBytes_map_range_bytesToNat` are `ByteOrder.length_flatMap_toBE`, `ByteOrder.map_range_ofBE_flatMap_toBE` and `ByteOrder.flatMap_toBE_map_range_ofBE`.
  - `natToBytes.go` is `ByteOrder.toBE.go`, and `natToBytes.go_append` is `ByteOrder.toBE.go_append`, whose right side is now `toBE.go n x [] ++ written`.
  - `natToBytes4_size` is removed.
  - `Rlp.ofBigEndian_nil` and `Rlp.ofBigEndian_append_singleton` are `ByteOrder.ofBE_nil` and `ByteOrder.ofBE_append_singleton`.
  - `Rlp.ofBigEndian_bigEndianAux` and `Rlp.ofBigEndian_eq_zero` are `Rlp.ofBE_bigEndianAux` and `Rlp.eq_zero_of_ofBE_eq_zero`.
  The lemmas named after the old functions take the new names, `bytesToNat` becoming `ofBE` and `natToBytes` becoming `toBE`.
  They are `U256.natToBytes_toNat_fromBeBytes`, `Montgomery.bytesToNat_bytesBE`, `Montgomery.bytesToNat_limbBytes`, `Sphincs.msbField_eq_bytesToNat`, `beInt_eq_bytesToNat`, `natToBytes_eq_bytesBE`, `Bloom.bytesToNat_toBytes`, `bytesToFp_natToBytes`, `bytesToFieldElement_natToBytes`, `bytesToFq2_natToBytes`, `natToBytes_bytesToFieldElement`, `natToBytes_bytesToFq2`, `flatMap_natToBytes_inj`, `Discv5.eq_of_bytesToNat_eq`, `bytesToNat_encodePacketNumber`, `bytesToNat_encodePacketNumberList`, `bytesToNat_encodePacketNumberList_of_packetNumberWidth_none` and `eq_natToBytes_of_codePoint`.
  Each statement that wrote `natToBytes len n` now writes `(toBE len n).toList`, `(toBE len n).toArray` where it built an array, or `toBE len n` where it built a vector, and states the same bytes.
  Among the new lemmas, `ByteOrder.toBE_eq_reverse_toLE`, `ByteOrder.toList_toBE` and `ByteOrder.ofBE_toList_eq_ofLE_reverse` relate the two orders, `ByteOrder.toBE_ofBE` and `ByteOrder.toList_toBE_ofBE_of_length` give the round trip at a fixed width, and `ByteOrder.ofLE_eq_ofDigits` and `ByteOrder.ofBE_eq_ofDigits`, in `EthLib.Base.Proofs.ByteOrder.Digits`, state both readings through Mathlib's `Nat.ofDigits 256`.
  Migration: replace the names above; a caller that needs a list writes `.toList` after `toBE`.

- In Lean, the little-endian integers move to the new module `EthLib.Base.ByteOrder`, and their names say the byte order ([#4368](https://github.com/ethereum/EthLib/pull/4368)).
  `EthLib.Base.LittleEndian` and `EthLib.Base.Proofs.LittleEndian` become `EthLib.Base.ByteOrder` and `EthLib.Base.Proofs.ByteOrder`.
  `rotl32`, `uint32OfBytes` and `uint32Byte` move to `EthLib.Base.Word32`, with unchanged names and bodies.
  The functions keep their types and bodies under new names, and their arguments are now `n` and `x`:
  - `Base.uintToBytes` is `Base.ByteOrder.toLE`.
  - `Base.bytesToUint` is `Base.ByteOrder.ofLE`.
  `Base.bytesToUint64 v h` is removed: write `UInt64.ofNat (ByteOrder.ofLE v)`.
  The lemmas `bytesToUint64_uintToBytes` and `uintToBytes_bytesToUint64` are removed with it; `ByteOrder.ofLE_toLE`, `ByteOrder.toLE_ofLE` and `ByteOrder.toNat_ofNat_ofLE` give both round trips.
  The re-exports `Xmss.uintToBytes`, `Xmss.bytesToUint` and `Vrf.uintToBytes` are removed.
  The lemmas keep their statements under new names in `EthLib.Base.Proofs.ByteOrder`:
  - `uintToBytes_eq_div` is `ByteOrder.toLE_eq_div`, and `uintToBytes_toList_succ` is `ByteOrder.toList_toLE_succ`.
  - `uintToBytes_toArray_succ` is `ByteOrder.toArray_toLE_succ`, and `bytesToUint_ofFn_succ` is `ByteOrder.ofLE_ofFn_succ`.
  - `bytesToUint_uintToBytes` is `ByteOrder.ofLE_toLE`, and `uintToBytes_bytesToUint` is `ByteOrder.toLE_ofLE`.
  - `uintToBytes_inj` is `ByteOrder.toLE_inj`, and `bytesToUint_lt` is `ByteOrder.ofLE_lt`.
  - `bytesToUint_eq_foldr` is `ByteOrder.ofLE_eq_foldr`, and `bytesToUint_toVector` is `ByteOrder.ofLE_toVector`.
  - `foldr_uintToBytes` is `ByteOrder.foldr_toLE`, and `foldr_uintToBytes_of_lt` is `ByteOrder.foldr_toLE_of_lt`.
  `toNat_bytesToUint64` becomes `ByteOrder.toNat_ofNat_ofLE`, now stated as `(UInt64.ofNat (ofLE v)).toNat = ofLE v` for a vector `v` of `k ≤ 8` bytes.
  The lemmas named after the old functions take the new names, with unchanged statements:
  - `Hash.Keccak.Lanes2.bytes_eq_uintToBytes` is `Hash.Keccak.Lanes2.bytes_eq_toLE`.
  - `Hash.Keccak.Lanes2.bytesToUint_bytes` is `Hash.Keccak.Lanes2.ofLE_bytes`.
  - `HashSig.ofBV_eq_uintToBytes` is `HashSig.ofBV_eq_toLE`, and `HashSig.toList_uintToBytes` is `HashSig.toList_toLE`.
  - `HashSig.bytesToUint_ofBV` is `HashSig.ofLE_ofBV`, and `HashSig.ofBV_ofNat_bytesToUint` is `HashSig.ofBV_ofNat_ofLE`.
  - `Sphincs.digits_getElem_val_bytesToUint` is `Sphincs.digits_getElem_val_ofLE`.
  - `Sphincs.Unforgeability.Bridge.bytesToUint_ofDigest` is `Sphincs.Unforgeability.Bridge.ofLE_ofDigest`.
  - `Wots.bytesToUint_eq_sum_digits4` is `Wots.ofLE_eq_sum_digits4`.
  - `Networking.Proofs.Snappy.Frame.uintToBytes_three` is `Networking.Proofs.Snappy.Frame.toLE_three`.
  Scrypt's Integerify reads the last 64 bytes of its value through `ByteOrder.ofLE`, in place of a fold of its own, and `Hash.Scrypt.integerify_eq` keeps its statement.
  Migration: replace each old name with the new one.

- In Lean, `Base.byteAt` is renamed `Base.byteAtOrZero`, so that its zero past the end of the buffer is visible at each call ([#4347](https://github.com/ethereum/EthLib/pull/4347)).
  Every lemma about it follows: `byteAt_X` is now `byteAtOrZero_X`, and `eq_of_byteAt` and `Holds.of_byteAt` are now `eq_of_byteAtOrZero` and `Holds.of_byteAtOrZero`.
  The statements are unchanged.
  Migration: replace `byteAt` with `byteAtOrZero` in each name.

- In Lean, `Ssz.readUintBytes` and its lemma `readUintBytes_eq` are removed ([#4303](https://github.com/ethereum/EthLib/issues/4303)).
  The function had the body of `Ssz.readUint`, and the lemma proved the two equal.
  Migration: call `readUint data.data start width` in place of `readUintBytes data start width`.

- Four theorems take new names, with unchanged statements ([#4245](https://github.com/ethereum/EthLib/issues/4245)).
  `initiateValidatorExit_exists_ok` (`Totality/Registry.lean`) is now `initiateValidatorExit_total_of_lt_electra`.
  `slashValidator_ok_of_room` (`Totality/SlashValidator.lean`) is now `slashValidator_total_of_room`.
  `slashValidator_ok_of_block` (`Totality/ChainBlock.lean`) is now `slashValidator_total_of_block`.
  `DirectSafety.signedConflict_attesterSlashing_accepted_at` (`DirectSafety/Includable.lean`) is now `DirectSafety.processAttesterSlashing_single_slashed_or_accepted_at`.
  A caller replaces each old name with the new one.

- The signed-conflict slashing theorem of [#3431](https://github.com/ethereum/EthLib/issues/3431) now also covers a block in the epoch after the state of the run, including a block at the first slot of an epoch ([#4243](https://github.com/ethereum/EthLib/issues/4243)).
  Write `x` for the state of the run at which the block applies.
  `DirectSafety.processAttesterSlashing_single_slashed_or_accepted_at` (`DirectSafety/Includable.lean`) takes, for each block, a bound of one epoch in place of the hypothesis that the block is in the epoch of `x`.
  It also takes a premise for a block in the next epoch, under the guard that the block's epoch is after the epoch of `x`.
  That premise bundles the three requirements listed in the #3431 entry on the attester slashing at its turn.
  The block's epoch is at most the first epoch of the chain plus its number of epochs.
  `SignersAtEnds` holds for the slots up to the block.
  The chosen validator, if unslashed at `x`, has its withdrawable epoch recorded at `x` after the block's epoch.
  A caller with the old hypothesis `sameEpoch` can pass `sameEpoch.le.trans (Nat.le_succ _)` for the bound, and `fun crossing => absurd crossing (by omega)` for the guarded premise.

- In Lean, two lemmas are removed that restated another lemma with an added `fork < .glamsterdam` argument ([#4297](https://github.com/ethereum/EthLib/pull/4297)).
  `effectiveKept_block` restated `effectiveKept_processBlock`, which holds at every fork, and ignored the argument.
  `BlockLedger.validators_processBlockExecution` restated `processBlockExecution_validators`, which holds from Bellatrix, where the execution part of a block exists, at every later fork.
  Migration: call `effectiveKept_processBlock` and `processBlockExecution_validators` without the pre-Gloas argument.
  The implicit states of `processBlockExecution_validators` are named `state` and `after`, so a call that wrote `(s := s) (t := t)` writes `(state := s) (after := t)` or omits them.

- In Lean, the leanXMSS addresses take the name the specification gives them: `Xmss.CallSite` is now `Xmss.Address` ([#4278](https://github.com/ethereum/EthLib/pull/4278)).
  The old `Xmss.Address`, an abbreviation for the 16 bytes as `Lanes2`, is removed, and `Address.encode` now returns `Lanes2`.
  `CallSite.tau`, `.mu`, `.hi`, `.lo`, `.encode`, `.encode_injective`, `.toNat_encode_lo`, `.bytes_encode` and `.ne_msg_of_hi` become `Address.tau` and so on, with the same statements.
  Migration: replace `CallSite` with `Address`, and a type `Address` that meant the 16 bytes with `Lanes2`.

- In Lean, the leanXMSS tweakable hash, its input and the derivations from the seed take a call site instead of a 16-byte address ([#4277](https://github.com/ethereum/EthLib/pull/4277)); [#4267](https://github.com/ethereum/EthLib/pull/4267) added the call sites.
  `Xmss.CallSite` has one constructor for each address of the specification, and `CallSite.encode` gives its address, as two lanes.
  `CallSite.encode_injective` says that two distinct call sites never share an address.
  `Xmss.th`, `Xmss.thInput` and `Xmss.seedPrf` take a `CallSite`, `Xmss.SeedPrf` reads one, and `Xmss.Unforgeability.PrfInput` holds one; every hash input keeps its bytes.
  The definitions and lemmas that took an address now take a call site, and `thInput_inj` now concludes that the call sites are equal.
  `th_isQueryBoundP_otherLayer` in `EthLib.Cryptography.Proofs.Xmss.SignatureFailure` takes a call site whose `hi` carries the layer, in place of the four raw fields.
  The new `CallSite.ne_msg_of_hi` says that a call site whose `hi` carries one layer is not a message call site of the other layer.
  `encodeAddress`, `AddressType`, `AddressType.code`, `addrPrf`, `addrChain`, `addrLeaf`, `addrNode`, `addrParam`, `addrRnd` and `addrMsg` are removed.
  So are `encodeAddress_inj`, `encodeAddress_ne_of_type_ne`, `AddressType.code_injective`, `addrPrf_inj`, `addrChain_inj`, `addrLeaf_inj`, `addrNode_inj`, `addrRnd_inj`, `addrMsg_inj`, `encodeAddress_ne_addrMsg`, `addrPrf_ne_addrRnd`, `addrParam_ne_addrRnd` and `Unforgeability.toList_encodeAddress`.
  `toNat_encodeAddress_lo` and `bytes_encodeAddress` become `CallSite.toNat_encode_lo` and `CallSite.bytes_encode`.
  In `Xmss.Unforgeability`, `toList_addrChain`, `toList_addrLeaf`, `toList_addrMsg`, `toList_addrRnd`, `toList_addrNode`, `toList_addrPrf` and `toList_addrParam` become `toList_encode_chain`, `toList_encode_leaf`, `toList_encode_msg`, `toList_encode_rnd`, `toList_encode_node`, `toList_encode_prf` and `toList_encode_param`.
  Migration: write `.chain layer e mu` where a call read `addrChain layer e mu`, and `(CallSite.chain layer e mu).encode` where it needs the bytes.
  For `addrChain_inj` and the others, rewrite with `CallSite.encode_injective.eq_iff` and the constructor's `injEq`.

- From Glamsterdam, a system call starts with the accessed addresses of a transaction from the system address to its contract, with no access list ([#4071](https://github.com/ethereum/EthLib/issues/4071)).
  So the beneficiary, the precompiles, the system address and the contract start warm in that call; up to BPO5 it still starts with no access.
  In Lean, the new `Blocks.systemSubstate` gives that start, and `systemSubstate_of_lt_glamsterdam` and `systemSubstate_of_glamsterdam` in `EthLib.Execution.Proofs.Blocks.SystemCall` state it.
  `systemCall_of_glamsterdam` now runs the message from `systemSubstate env target` in place of `Substate.empty`; `systemCall_of_lt_glamsterdam` keeps its statement.
  `SystemCallBurns` in `EthLib.Execution.Proofs.Blocks.Burn` reads the same start in place of the empty substate.
  The new `Transactions.startAccessedAddressesOf` takes an access list, and `startAccessedAddresses` reads it with the access list of the transaction, with the same value.
  `mem_systemSubstate_accessedAddresses` lists the addresses that start accessed from Glamsterdam.
  Migration: rewrite with `systemSubstate_of_glamsterdam` where a proof read the empty substate from Glamsterdam, and with `systemSubstate_of_lt_glamsterdam` where it reads `SystemCallBurns` before Glamsterdam.

- The signed-conflict slashing theorem of [#3431](https://github.com/ethereum/EthLib/issues/3431) now covers a key whose validator has exited but is not yet withdrawable ([#4243](https://github.com/ethereum/EthLib/issues/4243)).
  `DirectSafety.processAttesterSlashing_single_slashed_or_accepted_at` (`DirectSafety/Includable.lean`) takes `lifetime` in place of `member : key ∈ activeKeys x.state`.
  `lifetime` gives a validator of `x` with the key that is activated and not yet withdrawable at the epoch of `x`.
  Unlike membership in `activeKeys`, `lifetime` still holds after the validator's exit epoch, until its withdrawable epoch.
  Unlike slashability, it does not require the validator to be unslashed.
  An already slashed active validator was covered before too, since activity ignores the slashed flag; an exited one was not.
  For a validator already slashed at the turn, the left disjunct holds, as before.
  A caller with `member` builds `lifetime` with `DirectSafety.mem_keysAt_epoch_of_within`, from the registry limit and the order of exits that `holds` gives.
  That lemma is in `EthLib.Consensus.Proofs.DirectSafety.ChurnBounds`, which the caller must import itself.
  The registry limit is `(RunBounded.size_le holds.bounded).trans (holds.run conditions within).load.1`, and the order of exits is `holds.invariant.exitsOrdered`.

- `dnsdisc.resolve` refuses a list whose root of links reaches a node record, even when the root of records also reaches it.
  EIP-1459 says that a record "may only appear in the `enr-root` subtree".
  It gave the list, and skipped the record under the root of links, since the walk took a hash met in either subtree as read.
  In Lean, `walk` and `walkCollision` track each hash with its subtree, in a `List (Subtree × Hash)` in place of a `List Hash`.
  A branch under both roots is now read in each subtree, so the hashes below it take from the budget in each.
  A list near its budget can now end with too many entries.
  `records_of_resolve` and `links_of_resolve` in `EthLib.Networking.Proofs.DnsDisc` state that each entry that a subtree of a resolved list reaches is a branch or a leaf of that subtree.

- The signed-conflict slashing theorem of [#3431](https://github.com/ethereum/EthLib/issues/3431) now also states that the slashing leaves the validator slashed ([#4244](https://github.com/ethereum/EthLib/issues/4244)).
  In `DirectSafety.processAttesterSlashing_single_slashed_or_accepted_at` (`DirectSafety/Includable.lean`), the right disjunct also gives the validator at the index in the state right after the slashing.
  That validator still has the key and is slashed.
  A caller that destructured the disjunct as `⟨after, ok⟩` now writes `⟨after, _, ok, _⟩`, where the first `_` is that validator.
  The old disjunction follows from the new one by `.imp id fun ⟨after, _, ok, _⟩ => ⟨after, ok⟩`.
  The left disjunct is unchanged: it covers a validator already slashed at the turn, and the theorem says nothing more about that case.

- In Lean, `getUnslashedAttestingIndices_exists_ok` in `EthLib.Consensus.Proofs.Transition.Totality.Justification` drops its premise that the registry stays within its limit, which its proof did not read.
  Committee membership alone puts each signer in the registry, by `getPendingAttestingIndices_lt`.
  Migration: delete the `within` argument ([#4253](https://github.com/ethereum/EthLib/pull/4253)).

- In Lean, `Execution.blocks_of_partiallySynchronous` is removed; its one reader, the confirmed-root step, now reads `Execution.blocks_of_partiallySynchronous_of_anchorSlot`.
  Migration: use `Execution.blocks_of_partiallySynchronous_of_anchorSlot` (added earlier in 0.4.0), passing `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` for `anchorSlot` and `start v honest` and `start u receiver` for the two starts.

- In Lean, the confirmed root of a run of fast-confirmation calls covers honest heads from Gloas too.
  `Execution.confirmedRoot_covers` takes `room`, `weights` and `supply`, gated on Gloas, instead of `preGloas`.
  They are the anchor's registry room, the head-weight bundle, and the head-weight ceiling of honest justified states.
  `CallsCtx` drops its field `preGloas`, and `StepCtx` carries `room`, `weights` and `supply`.
  `sourceOnParentChain_of_walk`, `Execution.honestTargetVotes_of_byzantineStakeAtMost` and `Store.viable_of_ancestor` drop their pre-Gloas binder.
  `Execution.receiverWindowExitsNear_of_sourceOnParentChain` takes `within`, the registry of the source within the limit, instead of `preGloas`.
  Migration: pass `room`, `weights` and `supply` each as `fun g => absurd g (Nat.not_le_of_lt preGloas)`, delete the other arguments, and pass `within := source.validators.bound preGloas`.

- In Lean, the quorum drift of a call is bounded from Gloas too.
  `quorumDrift_le_quorumReserve` takes `within` at the counting state instead of `early`.
  `Execution.quorumDriftWithin` takes `room`, the anchor's registry room from Gloas, instead of `early`.
  `setting_runs_of_call` drops `early`.
  Migration: pass `within := BeaconState.registryWithinLimit_of_lt early state` and `room := fun g => absurd g (Nat.not_le_of_lt early)`, and delete the argument of `setting_runs_of_call`.

- In Lean, `effectiveRise_le` and `effectiveFall_le` bound the effective-balance rise and fall from Gloas too.
  They take `within`, the registry of the counting state within the limit, instead of `early`.
  From Gloas the type of the registry does not give it.
  Migration: pass `within := y.state.validators.bound early`.

- In Lean, the sync-key lemmas hold through Gloas, still from Altair at both ends, and `depositCarry_processBlock` holds at every fork.
  Their conclusions are unchanged.
  `Run.currentSyncCommittee_eq_of_same_period`, `Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period`, `Run.currentSyncCommittee_eq_of_same_epoch` and `depositCarry_processBlock` drop their pre-Gloas binder.
  Migration: delete the argument.

- In Lean, the block and ledger lemmas behind the quorum reserve extend through Gloas, and their existing lower fork bounds remain.
  These drop their pre-Gloas binder (`DirectSafety.total_active_congr` drops two, `before` and `after`), with the same conclusion: `DirectSafety.total_active_congr`, `Run.effectiveKept_of_same_epoch`, `hysteresis_of_run_slot`, `balanceDrift_upgrades_upper`, `balanceDrift_upgrades_active`, `BlockLedger.ledger_processBlockExecution`, `BlockLedger.ledger_processProposerSlashing`, `BlockLedger.ledger_processAttesterSlashing`, `processOperations_floor`, `BlockCredits.block_balances`, `Run.withdrawableKept_of_same_epoch`, `Run.balanceCorrections_of_same_epoch`, `Run.effectiveBalance_capped`, `Run.pendingConsolidationsOrdered`, `Run.pendingConsolidation_invariant`, `ConsolidationQueueRise.appendStep_processBlock`, `ConsolidationQueueRise.riseStep_processBlock`, `SamePendingQueue.blockExecution`, `applyWithdrawals_departureQueues`, `attestation_departureQueues` and `slashValidator_departureQueues`.
  Migration: delete the arguments.

- In Lean, lemmas whose proofs read no upper fork bound drop it, with the same conclusion.
  `Run.effectiveAt_le_of_same_epoch` drops `early : y.fork < .pectra`; the other 23 drop a bound below Gloas.
  They are `ReservedReplay.fresh_not_initial`, `effectiveAt_le_withdrawalMax`, `step_same_epoch_effective`, `run_same_epoch_effective`, `Run.effectiveAt_le_of_same_epoch`, `Run.pendingConsolidations_apart`, `Run.pendingConsolidation_targets`, `Run.pendingConsolidation_sources`, `Run.retired_validator`, `run_slashed_exit_assigned`, `Run.newly_slashed_initial_exited_unwithdrawable`, `Run.newly_slashed_withdrawableEpoch`, `Run.slashed_withdrawableEpoch_mono_epoch`, `Run.slashed_withdrawable_eq`, `Run.compounding_of_exit_assigned`, `Run.validatorCap_mono`, `pass_kept`, `epochPrefix_slashedSpan`, `cap_le_cap_of_run`, `effective_le_cap_at`, `capCeil_path`, `slashed_waits`, `newly_slashed_unwithdrawable` and `effectiveAt_le_capMax`.
  Migration: delete the `early` argument.

- In Lean, `Run.induction_of_same_epoch` and `Run.induction_of_same_period` induct over runs through Gloas.
  `Run.induction_of_same_epoch` drops `early` and the pre-Gloas hypothesis of its block callback.
  `Run.induction_of_same_period` drops `early` and the pre-Gloas hypotheses of both callbacks.
  Migration: delete `early`; a callback that used the hypothesis keeps it through the motive `fun z pre => z.fork < .glamsterdam → motive z pre`, and the caller applies the result to `early`.

- In Lean, `Internal.CapStep.run` holds through Gloas, and keeps the invariant of the transition.
  It drops `early`; its `AssignedPartials` and `UnassignedEligibleBalance` conjuncts are proved before Gloas only, and now take it as a hypothesis.
  Migration: write `.2.1 early` for `.2.1` and `.2.2.2 early` for `.2.2.2`; `.1` and `.2.2.1` are unchanged.

- In Lean, the withdrawal step and the execution part of a block state their departure queues by the payload of the parent.
  From Gloas a block whose parent has no payload pays no withdrawals.
  `withdrawals_departureQueues` and `blockExecution_departureQueues` drop `early`.
  They conclude with a clause for a full parent or for a fork from Electra through before Gloas, and a clause for an empty parent.
  Migration: before Gloas, take the second half of the first clause; the second clause needs Gloas.

- In Lean, `getExpectedWithdrawals_partials` reads the partial withdrawals after the prior ones.
  From Gloas the queued builder withdrawals come first, so the read starts after them.
  It drops `early` and concludes with the prior withdrawals and the start index.
  Migration: before Gloas, the first clause gives no prior withdrawals and the state's next withdrawal index.

- The TLS 1.3 key schedule names its Main Secret as [RFC 9846 §7.1](https://www.rfc-editor.org/rfc/rfc9846#section-7.1) does, where it kept the Master Secret of RFC 8446 ([#4242](https://github.com/ethereum/EthLib/issues/4242)).
  In Python, the field `master` of `KeySchedule` is now `main`; the tuple keeps its order, so positional reads are unchanged.
  The key `master` of `TrafficSecrets`, in the negotiated part of a handshake state, is now `main`, so a state saved with the old key no longer reads back.
  In Lean, `masterSecret` is now `mainSecret`, the field `KeySchedule.master` is now `KeySchedule.main`, and the theorem `masterSecret_ok` is now `mainSecret_ok`.
  The statement of `keySchedule_eq_ok_iff` follows the new names.

- A completed TLS 1.3 client now silently ignores every 1-RTT NewSessionTicket, whatever its body, as [RFC 9846 §4.7.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.7.1) requires of a client without resumption ([#4241](https://github.com/ethereum/EthLib/issues/4241)).
  It parses only the message type and length, so it no longer checks the ticket's fields, its extension placement or the early_data value of RFC 9001 §4.6.1.
  `client_step` now returns the unchanged state for such a ticket, where it raised `TlsStepError` with decode_error (`0x132`), illegal_parameter (`0x12f`) or PROTOCOL_VIOLATION (`0x0a`).
  A post-handshake CertificateRequest or KeyUpdate still fails as before.
  In Lean, the new theorem `clientStep_ticket` states that a completed client keeps its state for any framed ticket at the 1-RTT level.

- A TLS 1.3 hello whose legacy_version is not `0x0303` now fails with protocol_version, as RFC 9846 §§4.2.2 to 4.2.4 ask, where it failed with illegal_parameter ([#4234](https://github.com/ethereum/EthLib/issues/4234)).
  `decode_message` and `transcript` raise `TlsHandshakeError` with the new local code 8, `legacyVersion`, where they raised code 4, `constant`.
  `client_step` and `server_step` raise `TlsStepError` with the QUIC code `0x146`, where they raised `0x12f`.
  In Lean, `Wire.Error` has the new constructor `legacyVersion`, which the step layer maps to `protocolVersion`.

- The TLS 1.3 codec takes two floors of [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846), which obsoletes RFC 8446 ([#4234](https://github.com/ethereum/EthLib/issues/4234)).
  A ClientHello extension block may have 7 bytes, a lone supported_versions extension, as RFC 9846 §4.2.2 and the verified [erratum 8423](https://www.rfc-editor.org/errata/eid8423) of RFC 8446 say, where the codec asked for 8.
  A CertificateRequest extension block may be empty, as RFC 9846 §4.4.2 says, where the codec asked for 2 bytes.
  `encode_message` and `decode_message` now accept both, where they raised `TlsHandshakeError` with the local code 2.
  The handshake steps still require signature_algorithms in a CertificateRequest, so an empty block now gives missing_extension in place of decode_error.

- A QUIC 0-RTT packet that carries a RETIRE_CONNECTION_ID frame now fails with PROTOCOL_VIOLATION, as the verified [erratum 7365](https://www.rfc-editor.org/errata/eid7365) of RFC 9000 asks ([#4222](https://github.com/ethereum/EthLib/issues/4222)).
  The erratum corrects Table 3 of §12.4 to allow the frame in 1-RTT packets only, as the end of §12.5 already said.
  `decode_frame` on a 0-RTT packet now raises `QuicError` with the local code 9 for frame type `0x19`, where it returned the frame.
  In Lean, `Frame.allowed` of a RETIRE_CONNECTION_ID frame is false for 0-RTT, so `Frame.decode` rejects it there.

- In Lean, the shared Jacobian scalar multiplication of short Weierstrass curves works over any field, and `G_2` of alt_bn128 uses it ([#4092](https://github.com/ethereum/EthLib/issues/4092)).
  `ShortWeierstrass.Point.mulBits` takes a point over any field `F`, with maps between `F` and its representation, where it took `Fin m`.
  The new `ShortWeierstrass.Point.toCoords` gives the Jacobian form of a point over any field, and `toJacobian` is that form over `Fin m`.
  `Jacobian.ofAffine` is gone: `toCoords` gives `(x, y, 1)`.
  `AltBn128.Point2.mulBits` is the shared multiplication over `Fp2`, with one inverse at the end where the affine rule took one at each step.
  The new theorems `Jacobian.Coords.double_spec`, `add_spec`, `toPoint_mulBits` and `toPoint_mulAdd` state the group law of the forms of a nonsingular curve, over any field in which `2` is not zero.
  `ShortWeierstrass.Point.toPoint_mulBits_field` and `isOnCurve_mulBits_field` state that the shared multiplication computes `k P`, on the curve, over any such field and in any representation.
  The chains also stay on the curve, by `Jacobian.Coords.onCurve_mulBits`, `onCurve_mulAddAux` and `onCurve_mulAdd`, and the joint chain computes `k P + l Q` by `toPoint_mulAddAux`.
  Bridges relate forms over `Fin m` to their values in `ZMod m` (`Jacobian.onCurve_iff`, `Jacobian.toPoint_eq` and the `Jacobian.map_*` lemmas), and points to forms over any field (`ShortWeierstrass.Point.toCoords_spec` and `ofCoords_spec`).
  `Jacobian.Coords.Embedding.id` states that the identity is a change of representation.
  The formulas over `Fin m`, `Jacobian.double_eq_formula` and `Jacobian.add_eq_formula`, are gone, with the numeral lemmas `Jacobian.toZ_two`, `toZ_three`, `toZ_four` and `toZ_eight` that only they used ([#4117](https://github.com/ethereum/EthLib/issues/4117)).
  The forms over any field keep their formulas, `Jacobian.Coords.double_eq_formula` and `add_eq_formula`.
  `AltBn128.fp2_two_ne_zero` states that `2` is not zero in `Fp2`, for the group law of the twist and for the lines of the pairing.
  The theorems about forms over `Fin m`, about the prime-field curves and about `G_2` keep their statements, and now follow from these.
  No value changes for points on the curve, the only points that ECPAIRING passes to the multiplication of `G_2`.

- In Lean, the points of `G_2` on the alt_bn128 twist are the shared short Weierstrass points over `Fp2` ([#4061](https://github.com/ethereum/EthLib/issues/4061)).
  `AltBn128.Point2` is now `ShortWeierstrass.Point Fp2`, through the new instance `AltBn128.instTwistParams` with `a = 0` and `b2`.
  Its sum, negation and curve test are those of the shared rule, so `AltBn128.Point2.add` and `AltBn128.Point2.isOnCurve` are gone.
  Dot notation still finds `p + q` and `p.isOnCurve`, and `-p` is new.
  `Point2.infinity` and `Point2.affine` keep their names, as abbreviations of the shared constructors.
  `Fp2` gets the numerals `2` and `3` of the rule, as `AltBn128.instOfNatTwo` and `AltBn128.instOfNatThree`.
  The generic extension gets `0` and `1` in its specification module instead of its proofs.
  No value changes, and the theorems about `G_2`, the pairing and ECPAIRING keep their statements.

- In Lean, the readers of byte fields move from Base to Networking, next to their only users, the QUIC and TLS wire formats and Protobuf ([#3841](https://github.com/ethereum/EthLib/issues/3841)).
  The modules `EthLib.Base.ByteReader` and `EthLib.Base.Proofs.ByteReader` are now `EthLib.Networking.Encoding.ByteReader` and `EthLib.Networking.Proofs.Encoding.ByteReader`, and the namespace `EthLib.Base.ByteReader` is now `EthLib.Networking.Encoding.ByteReader`.

- In Lean, base32 moves from Base to Networking, next to its only user, node discovery by DNS ([#3841](https://github.com/ethereum/EthLib/issues/3841)).
  The modules `EthLib.Base.Base32` and `EthLib.Base.Proofs.Base32` are now `EthLib.Networking.Encoding.Base32` and `EthLib.Networking.Proofs.Encoding.Base32`, and the namespace `EthLib.Base.Base32` is now `EthLib.Networking.Encoding.Base32`.
  The string forms `Base32.encode` and `Base32.decode`, which nothing used, are gone with their theorems `Base32.decode_encode` and `Base32.encode_of_decode`.
  `Base32.decodeList_encodeList` and `Base32.encodeList_of_decodeList` state the same bijection on lists of characters.

- In Lean, NFKD normalization moves from Base to Cryptography, next to the EIP-2335 keystore, its only user ([#3840](https://github.com/ethereum/EthLib/issues/3840)).
  The modules `EthLib.Base.Unicode` and `EthLib.Base.Unicode.Data` are now `EthLib.Cryptography.Unicode` and `EthLib.Cryptography.Unicode.Data`, and the namespace `EthLib.Base.Unicode` is now `EthLib.Cryptography.Unicode`.
  `EthLib.Base` no longer imports them.
  The Unicode License of the table is now `EthLib/Cryptography/Unicode/LICENSE`.

- In Lean, three list lemmas of Base give way to the Batteries lemmas they repeat ([#3839](https://github.com/ethereum/EthLib/issues/3839)).
  `Base.forall₂_of_mapM_ok` and `Base.mapM_ok_of_forall₂` are the two directions of `List.mapM_eq_ok_iff_forall₂`.
  `Base.forall₂_of_mapM_some` is the forward direction of `List.mapM_eq_some_iff_forall₂`.
  The module `EthLib.Base.Proofs.FoldlM` is gone: `Base.foldlM_exists_ok_of_distinct` is now in `EthLib.Base.Proofs.MapM`, unchanged.

- In Lean, the big-endian conversions of other layers are defined through `Base.bytesToNat` and `Base.natToBytes` ([#3838](https://github.com/ethereum/EthLib/issues/3838)).
  The reading side covers RLP scalars, AES counter blocks and the size in an RLPx frame header.
  The writing side covers AES counter blocks, `I2OSP` of hash to curve, that frame size, RPC storage keys and the counter of a discv5 nonce.
  No value changes.
  `Rlp.ofBigEndian_lt` and `Rlp.foldl_bigEndian_lt` are gone: `Base.bytesToNat_lt` gives the bound.
  `Execution.Rpc.getElem_natToBytes` moves to `Base.getElem_natToBytes`.
  `Rlp.ofBigEndian_nil` and `Rlp.ofBigEndian_append_singleton` state the reading of no bytes and of a byte appended at the end.

- In Lean, the four counts of the expected withdrawals are `UInt64`, as the source types them ([#3858](https://github.com/ethereum/EthLib/issues/3858)).
  The parts still count on natural numbers, and a count of `2^64` or more fails, as the increment of a `uint64` count that reaches it would; no reachable value changes.
  The updates of the queues and of the sweep of builders take the counts as `UInt64`, and the sweep of builders adds its count with no wrap.
  Theorems that use a count as a list length take its `toNat`, among them `getExpectedWithdrawals_bounds`, `getExpectedWithdrawals_parts`, `getExpectedWithdrawals_partials` and `applyExpectedWithdrawals_builderQueues`.
  `liftCount_ok_iff` states when a count converts.

- In Lean, the fewest epochs over which a node serves blocks returns an `Except ArithError Epoch`, and fails where its `uint64` arithmetic overflows or, from Gloas, divides by zero ([#3857](https://github.com/ethereum/EthLib/issues/3857)).
  Before Gloas the sum wrapped, and from Gloas the result was truncated to 64 bits and a zero denominator gave 0.
  From Gloas the product `3 * CHURN_LIMIT_QUOTIENT_GLOAS * CONSOLIDATION_CHURN_LIMIT_QUOTIENT` now fails at `2^64`, where it was computed on natural numbers.
  `computeMinEpochsForBlockRequests_toNat` states that a result is the count on natural numbers.
  The mainnet and minimal values are unchanged.

- In Lean, the gossipsub parameters take the slot duration and the slots per epoch as `UInt64`, and fail with an overflow when two epochs in milliseconds reach `2^64`, as the `uint64` arithmetic of the source does ([#3856](https://github.com/ethereum/EthLib/issues/3856)).
  They return an `Except ArithError`, and the mesh and message cache theorems take the success as a hypothesis.
  `gossipsubParameters_isOk_iff` states when they succeed, and `gossipsubParameters_seen_ttl` that the lifetime of a seen message ID is then two epochs in whole seconds.
  In Python, `gossip.router.parameters` raises `GossipError` with `two epochs in milliseconds are not below 2^64` there, where it returned a lifetime from the unbounded product.
  It also refuses a slot duration or a slots per epoch outside the 64-bit range.

- The block checks and the state transition of the execution layer give their block errors through the shared conversion ([#3605](https://github.com/ethereum/EthLib/issues/3605)).
  No error code changes, but some messages change in Python.
  `blocks.validate_size`, `blocks.validate_header` and `blocks.check_header` give `block invalid: ` and the short name of the block error, with any inner error still named in full, such as `block invalid: wrongDifficulty (expected := 131072) (actual := 0)`.
  They gave `block invalid: ` or `header invalid: `, then the full Lean name, such as `EthLib.Execution.Blocks.BlockError.wrongDifficulty`.
  `blocks.state_transition` and `rpc.serve`, which reads the blocks of a chain, give `block invalid: encoding (…)` for a block that does not decode, in place of `block rejected: …`.
  A transaction of the body that does not decode keeps its message, `transaction N does not decode: …`, which the block error instance now gives.
  In Lean, the messages and the instances of the transaction, inclusion, EVM abort and block errors move to the new module `Execution.Exports.Errors`, with their names unchanged.

- In Lean, `eth_sendRawTransaction` and `eth_simulateV1` fail with an internal error when the excess blob gas of the next or simulated block is `2^64` or more, where they truncated it to 64 bits ([#3850](https://github.com/ethereum/EthLib/issues/3850)).
  `childExcessBlobGas` computes the excess blob gas that a parent gives to a child at a number and a time, and the Engine's `builtExcessBlobGas` and `ChainView.nextExcessBlobGas` are instances of it.
  `ChainView.nextBlobSchedule` gives the schedule of the next block.
  `ChainView.nextEnvironment` takes a proof that the next excess blob gas is below `2^64`, and so does `baseFeeOf_nextEnvironment`.
  `checkBlock_simulateBlock` and `stateTransition_of_simulateBlock` no longer take a bound on the parent's excess plus blob gas.
  `simulateBlock_eq_error_of_excess` states the failure.

- `dnsdisc.parse_entry` and `dnsdisc.resolve` give code 8, a refused node record, for a record whose RLP encoding fails, in place of code 0 ([#3605](https://github.com/ethereum/EthLib/issues/3605)).
  The message stays `record has no RLP encoding`, and every export that encodes a record now gives it.
  The encoder fails only for a payload of `2^64` bytes or more, so no record of a test reaches this failure.

- In Lean, GASPRICE, NUMBER, DIFFICULTY, GASLIMIT, BASEFEE and BLOBBASEFEE abort the execution with the new error `EvmError.wordOverflow` when the number they push is `2^256` or more ([#3848](https://github.com/ethereum/EthLib/issues/3848)).
  They pushed the number modulo `2^256`, a value that no source gives; execution-specs fails there with an error that is not an exception of the EVM.
  The new step `readNumber` reads such a number; `EvmError.aborts` is true on the new error, and the trace text of the error is `value above a word`.
  `environmentStep_blobbasefee` takes the hypothesis that the blob base fee is below `2^256`, and `environmentStep_blobbasefee_of_le` states the abort above it.
  `BlockEnvironment.WordsFit` and `WordsFit` state that the numbers of an environment fit words.
  `step_aborts_state`, `processMessage_eq_error`, `processCreateMessage_eq_error`, `processMessageCall_eq_error`, `processTransaction_eq_error`, `applyBody_aborted`, `stateTransition_aborted` and `stateTransition_eq_error_invalid` take that bound as a new hypothesis.
  `errorsMeet_stateTransition` and `errorsMeet_stateTransition_of_plain` ask the body to meet the property only in the environments that the header gives, one for each list of recent hashes, where they asked it in every environment.
  `env_of_step_eq_child` states that a message a step sends has the environment of its frame.
  `push_of_readNumber` and `push_of_readNumberG` are the program-logic rules of an instruction that reads a number.
  `readNumber_pays`, `MeterRules.readNumber_keeps`, `readFrame_of_readNumber`, `readNumber_sameContext` and `memory_readNumber` carry the facts of an instruction that reads the frame over to it.
  Migration: pass a proof that the numbers of the block, and the gas price of the transaction, are below `2^256`.

- In Lean, `Blocks.Exports.oneLine` moves to `EthLib.Exports.oneLine`, beside the shared conversion of export errors ([#3605](https://github.com/ethereum/EthLib/issues/3605)).
  The exports that printed an error on one line by hand use it, and their messages stay the same.

- The optimistic sync, slashing protection, Keymanager API, Builder API, ENR, DNS discovery and execution JSON-RPC exports turn their errors into a code and a message through the shared conversion ([#3605](https://github.com/ethereum/EthLib/issues/3605)).
  No error code changes, but some messages change in Python.
  The optimistic sync exports give their fork choice error after `optimistic sync: `, in place of `optimistic sync failed with code N`.
  Slashing protection and the Keymanager API give their error on one line, in place of `slashing protection failed with code N` and `keymanager value rejected with code N`.
  That form is the full Lean name of the constructor and its arguments, such as `EthLib.Consensus.SlashingProtectionError.slashableBlock 100`, with roots as hex behind `0x`.
  The Builder API gives a failed step of the transition on one line, as the other consensus exports do.
  `dnsdisc.verify_root` gives `root does not have the fields e=, l=, seq= and sig=, in that order` for a text that is no root, in place of `text is not a root`.

- In Lean, the nonce of a set-code transaction is `UInt64`, and the other kinds keep a nonce of 256 bits ([#3846](https://github.com/ethereum/EthLib/issues/3846)).
  So a set-code transaction with a nonce of `2^64` or more fails at decoding, with `scalarTooLarge`, where the rule of EIP-2681 refused it with `nonceOverflow`.
  `Transaction.nonce` still returns a `U256`, and gives the 64-bit nonce unchanged.
  `typedFields` takes the nonce as a `Nat`.
  The JSON reader of transactions reads the nonce of type 4 as a 64-bit quantity.
  `GenericTransaction.toTransaction` refuses a type 4 nonce of `2^64` or more with `nonce: too large`, through the new `callUint64`.
  `exists_toTransaction_eq_ok_iff` gains the conjunct `tx.kind = 4 → nonce < 2 ^ 64`.
  Migration: read `tx.nonce.toNat` of a `SetCodeTransaction` where a natural number is needed.
  `eth_simulateV1` answers a set-code call with such a nonce with -32602 and `transaction: nonce: too large`, where it answered -32603.
  In Python, `transactions.check`, `tx_hash`, `recover_sender` and `intrinsic_gas` report `decoding: field 1: scalarTooLarge <nonce> 64` for such a transaction.

- The configuration reader of the exports refuses an activation, by block or by time, of `2^64` or more, as the reader of a client configuration file already refused such a time ([#3854](https://github.com/ethereum/EthLib/issues/3854)).
  `Base.ACTIVATION_BOUND` is that bound, `2^64`: the fork identifier of EIP-2124 and EIP-6122 hashes each fork block and time as a `uint64`.
  The file reader, the export reader and `eth_config` all read it, and the doc of the file reader's error now cites the fork identifier instead of a block's time.
  In Python, every export that reads the JSON form of a chain configuration fails with code 0 and `an activation is not below 2^64` on such an activation; `eth_config` no longer sees one.
  The schedule reader of the fork identifier exports refuses a fork value or a merge fork block of `2^64` or more, with code 0.

- In Lean, the attestation and sync committee rewards of the Beacon API fail with code 500 when a signed amount does not fit the `Int64` of the response types ([#3853](https://github.com/ethereum/EthLib/issues/3853)).
  The amounts stay unbounded integers, and the responses check them once, with `int64Fits` and the `fits` of each answer type, before they write the answer.
  `attestationRewardsResponse_ok` and `syncCommitteeRewardsResponse_ok` gain a conjunct: every amount of an answer fits.
  Migration: a proof that destructures the conclusion of either lemma takes one more component.

- In Lean, an Engine node keeps the number and the time of each known block unbounded, as its header holds them, and the build of a payload fails on an excess blob gas of `2^64` or more ([#3852](https://github.com/ethereum/EthLib/issues/3852)).
  `KnownPayload.number` and `KnownPayload.timestamp` are `Nat`, so a block with a time of `2^64` or more no longer wraps to a small time in the check that the attributes come after the head.
  `checkAttributes` compares the head's time with the `toNat` of the attributes' time, and `checkAttributes_eq_ok_iff`, `checkAttributes_eq_error_of_unsupportedFork`, `checkAttributes_eq_error_of_wrong_structure` and `checkAttributes_eq_error_of_not_after_head` state the checks on `Nat`.
  The statements on the JSON of the attributes of a forkchoice update, `forkchoiceUpdatedCall_payloadAttributesJson` and its forms for Glamsterdam and Hegotá, read the times the same way.
  `buildPayload` fails with the new block error `excessBlobGasOverflow`, of code 257, when `builtExcessBlobGas`, the excess that the parent gives, is `2^64` or more; `buildPayload_eq_error_of_excessBlobGas_overflow` states it.
  The refusals after that check, `buildPayload_eq_error_of_hash_eq_error`, `_of_runBody_eq_error`, `_of_checkBlock_eq_error` and `_of_outputChecks_eq_error`, take the hypothesis that the excess is below `2^64`.
  `buildPayload_of_buildPayloadOnChain` and the refusals of `buildPayloadOnChain` give the head with the parent's number and time unconverted.
  In Python, `engine.build_payload` builds on a parent whose number is `2^64` or more, where it refused it with code 0.
  A parent whose time is `2^64` or more now fails with `-38003`, since the time of the attributes is a 64-bit number and cannot come after it.
  `engine.forkchoice_updated` reads the numbers and times of its tree of known blocks unbounded.
  Migration: read a known block's number and time as natural numbers, and pass the bound on the excess to the refusal lemmas.

- In Lean, the SSWU map of BLS12-381 `G1` reads the square root of the base field as an option, and the wrapper `sqrtOrError` is removed ([#4009](https://github.com/ethereum/EthLib/pull/4009)).
  The map gives the same points and fails with the same error.
  `Fp.sqrtOrError_eq` and `map_sqrtOrError` are removed.
  Migration: use `BaseField.sqrt`, with `Fp.baseField_sqrt` and `BaseField.Hom.map_sqrt`.

- In Lean, BLS12-381 `G2 F` is an abbreviation of `G1 (Fp2 F)`, and the operations of `G1` ask for the field operations alone ([#4007](https://github.com/ethereum/EthLib/pull/4007)).
  `G2` runs the formulas of `G1`, with mixed addition, and gives the same points.
  `G2.zero`, `G2.neg`, `G2.add` and `G2.mul` are aliases of the operations of `G1`; `G2.double`, `G2.mulNat`, `G2.toAffine`, `G2.isInfinity` and `G2.projectiveEq` are removed, and a caller writes field notation such as `p.double`.
  The group law is proved once in `G1.Law`, and the theorems of `G1Group` and `G2Group` keep their statements; `G1.doubleSpec`, `G1.addSpec`, `G1.double_eq_doubleSpec` and `G1.add_eq_addSpec` are removed.
  `G1.map` takes a `FieldOps.Hom`, which `BaseField.Hom` extends, so a caller writes `G1.map f.toHom`; `G2.map f` is `G1.map (Fp2.hom f)`.
  `FieldOps.Embedding` moves to `Proofs/BaseField`, `Fp.embedding` to `FpZMod`, and the fuel ladder `mulNatAux` of `G1Order` to `CurveMap`, over any base field.

- In Lean, the target and the maximum of a blob schedule are `UInt64`, as EIP-7892 types them, and the update fraction stays `Nat` ([#3845](https://github.com/ethereum/EthLib/issues/3845)).
  `BlobSchedule` gains the bound `maxBlobGas_lt`: the blob gas of the maximum, `GAS_PER_BLOB * max`, is below `2^64`.
  `GAS_PER_BLOB` moves to `EthLib.Base`, and `Fees.BlobBaseFee` exports it under its old name.
  `BlobSchedule.ofNat?` builds a schedule from three natural numbers when they meet its bounds.
  `ofNat?_isSome_iff` states when it builds one, `target_toNat_of_ofNat?`, `max_toNat_of_ofNat?` and `baseFeeUpdateFraction_of_ofNat?` what it holds, and `ofNat?_toNat` the round trip.
  The reader of a configuration file, the configuration reader of the exports and the blob schedules of the header check build their schedules with it.
  So they refuse a target or a maximum of `2^64` or more, and a maximum of `2^47` or more, whose blob gas reaches `2^64`.
  The statements on the excess blob gas read the target and the maximum through `UInt64.toNat`: `calcExcessBlobGas_of_lt`, `calcExcessBlobGas_eq_sub`, `calcExcessBlobGas_of_lt_fusaka`, `calcExcessBlobGas_of_below`, `le_calcExcessBlobGas_of_below`, `calcExcessBlobGas_le`, `excessBlobGasGrowth`, `excessBlobGasGrowth_succ`, `excessBlobGas_le_of_checkHeader`, `excessBlobGasGrowth_of_eq` and `blobGasUsed_le_of_stateTransition`.
  In `excessBlobGas_le_of_stateTransition`, the hypothesis that the maximum never falls compares the two maximums as `UInt64`.
  `getObjVal_configObject_blobSchedule` writes the target and the maximum as the JSON numbers of their `toNat`.
  The C export `execution_blob_schedule` returns the same integers, now typed as 64-bit.
  Migration: read `s.target.toNat` and `s.max.toNat` where a natural number is needed, and build a schedule from numbers with `BlobSchedule.ofNat?`.
  In Python, `blocks.validate_header` and the configuration readers of `chain` refuse a blob schedule whose maximum is `2^47` or more.
  The message of the two readers that are not the file reader becomes `a blob schedule needs target ≤ max, 0 < max, 0 < update fraction and a blob gas of max below 2^64`.

- In Lean, the KZG trusted setup decodes its hex strings with the reader of Base, and its own copy is removed ([#3837](https://github.com/ethereum/EthLib/issues/3837)).
  `TrustedSetup.nibble?`, `TrustedSetup.hexToBytesAux` and `TrustedSetup.hexToBytes?` are removed, and the decoders of the setup give the same results.
  `SetupLagrange.coords_of_encodes`, `SetupTorsion.modulus_smul_eq_zero`, `TrustedSetup.hexListToBytes_mem` and `TrustedSetup.hexListToBytes_getElem` state `Base.hexBytes? s.toList` where they stated `TrustedSetup.hexToBytes? s`.
  In `SetupTorsion`, `nibble?_eq` becomes `hexValue?_eq` and `hexToBytesAux_eq` becomes `hexBytesFrom?_eq`, on the Base readers, and `byte_eq` states `16 * a + b` in place of `a <<< 4 ||| b`, for any two numbers, with no bound.
  Migration: write `Base.hexBytes? s.toList` for `TrustedSetup.hexToBytes? s`.

- In Lean, the SSZ JSON codec reads hex with the readers of Base, and its own copies are removed ([#3837](https://github.com/ethereum/EthLib/issues/3837)).
  `Ssz.hexDigit` and `Ssz.hexBytesFrom` are removed, and `Ssz.hexBytes` reads its digits with `Base.hexBytes?`, with the same results.
  The lemmas `Ssz.hexDigit_toUpper`, `Ssz.hexBytesFrom_map_toUpper`, `Ssz.hexBytesFrom_eq` and `Ssz.hexBytes_cons` are removed.
  Migration: use `Base.hexValue?_toUpper` and `Base.hexBytesFrom?_map_toUpper`; the two loop lemmas have no replacement, so unfold `Ssz.hexBytes` and reason on `Base.hexBytesFrom?`.

- In Lean, `Execution.honestTargetVotes_signed_of_checked` holds at every fork.
  It no longer takes `preGloas : fork < .glamsterdam`; it takes `registries`, gated from Gloas, in its place: every honest held block state up to `time` has its registry within the limit.
  Migration: before Gloas, pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)`; from `HonestRegistriesWithinLimit`, pass its first half.
  The new statement implies the old one.

- In Lean, `Execution.rootInFilteredTree_of_checked` holds at every fork.
  It no longer takes `preGloas : fork < .glamsterdam`; it takes `room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon` after `inHorizon`.
  Migration: before Gloas, drop `preGloas` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` for `room`.
  The new statement implies the old one.

- In Lean, `includedVotes_votingSource_ge` holds at every fork and no longer takes `preGloas : fork < .glamsterdam`.
  Migration: a caller drops that argument.
  The new statement implies the old one.

- In Lean, `Store.isAncestor_iff`, `Store.comparable_of_ancestors`, `Store.eq_of_isAncestor_antisymm`, `Store.isAncestor_of_getCheckpointBlock_above` and `Store.isAncestor_of_blockTree_ancestor` hold at every fork and no longer take `before : fork < .glamsterdam`.
  `signerHead_of_duty` and `justified_descends_of_duty` (`ForkChoice/FastConfirmation/DutyWindows.lean`) no longer take `preGloas : fork < .glamsterdam`.
  `Store.ForwardReachableWith.weight_add_weight_add_stake_le_withBoost` and `Store.ForwardReachableWith.weight_add_weight_le_withBoost` no longer take `before : fork < .glamsterdam`.
  Migration: a caller drops that argument.
  The new statements imply the old ones.

- In Lean, `Store.Reachable.realized_le_source` and `Store.getCheckpointBlock_of_shared_origin` hold at every fork and no longer take `before : fork < .glamsterdam`.
  Migration: a caller drops that argument.
  The new statements imply the old ones.

- In Lean, `Store.exists_leaf_above_mem_filterNodeTree` holds at every fork.
  It no longer takes `before : fork < .glamsterdam`; it takes `verified : ∀ gloas : .glamsterdam ≤ fork, store.FullParentsVerified gloas` in its place.
  Migration: before Gloas, pass `fun gloas => absurd gloas (Nat.not_le_of_lt before)`; for a reachable store, pass `fun gloas => reachable.fullParentsVerified absent gloas`.
  The new statement implies the old one.

- In Lean, `Execution.rootHeld_of_honest_vote`, `Execution.justified_comparable_of_checked` and `Execution.latest_eq_of_rank_eq` hold at every fork and no longer take `preGloas : fork < .glamsterdam`.
  From Gloas the rank of a latest vote is its slot.
  Migration: a caller drops that argument.
  The new statements imply the old ones.

- In Lean, `receiver_fullMaximum_of_head_window` holds at every fork.
  It no longer takes `early : fork < .glamsterdam`; it takes `registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit time` after `ceiling`.
  Migration: before Gloas, pass `fun gloas => absurd gloas (Nat.not_le_of_lt early)`.
  The new statement implies the old one.

- In Lean, `Store.getHead_exists_of_gloas` no longer takes `supply : effectiveBalanceSum state ≤ 2 * 10 ^ 17`.
  It takes `heads : store.HeadWeightAtMost (2 * 10 ^ 17) state` in its place, and derives the active-stake bound from it.
  `Execution.honestHeadsExist_or_evidence_of_gloas` takes `heads : CheckpointHeadWeightCeiling (2 * 10 ^ 17) last` in place of `supply : CheckpointRegistryStakeCeiling (2 * 10 ^ 17) last`.
  Migration: derive `heads` from the old bound with `Store.headWeightAtMost_of_effectiveBalanceSum_le`, pointwise for the ceiling.
  The new statements imply the old ones.

- In Lean, `CheckpointRegistryStakeCeiling` (`ForkChoice/FastConfirmation/HonestHeads.lean`, added earlier in 0.4.0) is removed: after the change of `Execution.honestHeadsExist_or_evidence_of_gloas` it had no reader.
  Migration: state `CheckpointHeadWeightCeiling` instead; a bound on each honest justified state's effective-balance sum implies it, by `Store.headWeightAtMost_of_effectiveBalanceSum_le`.

- In Lean, `Execution.callRolloverRead_or_evidence`, `Execution.honestHeadsCover_of_checked_call` and `Execution.rootViable_of_checked_call` hold at every fork and no longer take `preGloas : fork < .glamsterdam`.
  They take `room`, `weights` and `supply` gated from Gloas as their last arguments, and `Execution.callRolloverRead_or_evidence` also a gated `fit`.
  Their `supply` has the type `CheckpointHeadWeightCeiling (2 * 10 ^ 17) _`, the bound that the Gloas head endpoint now reads.
  Migration: drop `preGloas` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` for each gated argument.
  The new statements imply the old ones.

- In Lean, `Store.checkpointState_justified_of_getHead` holds at every fork.
  It no longer takes `before : fork < .glamsterdam`; it takes `justifiedEarly`, which from Gloas asks that the justified block be older than the previous slot.
  Migration: before Gloas, drop `before` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt before)`.
  The new statement implies the old one.

- In Lean, `Execution.rootViableAt_of_checked` and `Execution.honestHeadsCover_of_viableAt` hold at every fork.
  They no longer take `preGloas : fork < .glamsterdam`; they take `room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon` as their last argument.
  Migration: drop `preGloas` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` as `room`.
  The new statements imply the old ones.

- In Lean, `Execution.honest_vote_of_caller_margin` holds at every fork and no longer takes `preGloas : fork < .glamsterdam`.
  `Execution.source_surplus_or_historical_evidence_with` and `Execution.isAncestor_getHead_of_historical_anchor_with` hold at every fork; they no longer take `preGloas` and take `registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit time` as their last argument.
  Migration: drop `preGloas`; before Gloas, pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` as `registries`.
  The new statements imply the old ones.

- In Lean, `ancestor_head_of_window_margin` holds at every fork.
  It no longer takes `before : fork < .glamsterdam`; it takes `registries`, gated from Gloas, as its last argument: every honest justified state read up to `last` has its registry within the limit.
  From Gloas the head walk is cut at the parent's pending node and read with `Store.isAncestor_getHeadFrom_of_sibling_bound`.
  Migration: before Gloas, drop `before` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt before)`; from `HonestRegistriesWithinLimit`, pass its second half.
  The new statement implies the old one.

- In Lean, `Store.isAncestor_head_pending` moves from `EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic` to `EthLib.Consensus.Proofs.ForkChoice.Store`.
  Its name and statement are unchanged.
  Existing imports remain sufficient; for a direct import of the lemma, use `EthLib.Consensus.Proofs.ForkChoice.Store`.

- In Lean, `Store.getNodeChildren_held` moves from `EthLib.Consensus.Proofs.ForkChoice.HeadTotality` to `EthLib.Consensus.Proofs.ForkChoice.Ghost`.
  Its name and statement are unchanged.
  Existing imports remain sufficient; for a direct import of the lemma, use `EthLib.Consensus.Proofs.ForkChoice.Ghost`.

- In Lean, the IPv6 reader of the builder API reads hex digits with the reader of Base, and its own copy is removed ([#3837](https://github.com/ethereum/EthLib/issues/3837)).
  `BuilderApi.hexDigitValue?` is removed, and `BuilderApi.mem_hexGroup` now states that each character of a group has a value under `Base.hexValue?`, a byte.
  Migration: write `Base.hexValue?`, and read its value with `UInt8.toNat`.

- In Lean, the light client checks with the shared assertion of Base, and its own copy is removed ([#3837](https://github.com/ethereum/EthLib/issues/3837)).
  `LightClientError.require` and its lemma `LightClientError.require_ok` are removed.
  Migration: write `Base.ensure` and `Base.ensure_ok_iff`, the same definition and lemma for any error type.

- In Lean, the module `EthLib.Base.Length` is removed, and its declarations move to `EthLib.Networking.Snappy` with the same definitions ([#3836](https://github.com/ethereum/EthLib/issues/3836)).
  They are `hasAtLeast`, `hasAtLeast_iff`, `decideLeLength` and `decideLengthLt`.
  Migration: import `EthLib.Networking.Snappy.Block` and use the new namespace.

- In Lean, three unused pieces of Base are removed ([#3835](https://github.com/ethereum/EthLib/issues/3835)).
  The `LawfulBEq ByteArray` instance of `Base/Bytes.lean` goes, since Lean core gives one.
  The lemma `Base.byteArray_set_eq_set!` goes.
  The module `EthLib.Base.Proofs.Toolchain.OrdString` goes, with its lemma `Base.Toolchain.String.compare_eq`.
  Migration: unfold `ByteArray.set!` where the lemma was used, and use `Std.compare_eq_of_lt_iff` for the order on strings.

- The leanXMSS security proof plays the game whose signer keeps its key, and the proofs no longer write out the note's stateless signer.
  `Proofs/Xmss/Reference.lean` is removed, with `statelessSignWith`, `statelessSign`, `statelessKeyGenWith`, `signDerived`, `signLayer` and `publicKeyOf`.
  The stateless games `statelessGameCore`, `statelessExperiment`, `statelessForgeAdvantage`, `statelessReasonRun` and `statelessSigningFailure` are removed, and so is `forgeAdvantage_eq_statelessForgeAdvantage`.
  `Unforgeability.HasHashQueryBound` counts the calls of `experiment`, the game with the kept key, and `gameCore_eq_realGame` proves that this game is the real game of the proof.
  `unforgeable`, `forgeAdvantage_le_adversaryBudget`, `forgeAdvantage_le_lifetime`, `reasonForgeAdvantage_le`, `reasonForgeAdvantage_le_add`, `signingFailure_le` and `reasonForgeAdvantage_le_bounded` keep their text.
  `Unforgeability.requestQueries` is `2^33 + 205 * 2^16 + 407`, so `lifetimeQueries_eq` is `2^65 + 205 * 2^48 + 407 * 2^32 + 205 * 2^16 + 385`.
  `Xmss.SecretKey.Reachable.signWith_fst` takes `hs` and `hpp`, which name the scheme seed and the parameter, and writes the note's signature out.
  `Xmss.SecretKey.Reachable.sign_fst` is removed: `sign_eq` and `signWith_fst` state what `sign` computes.
  `Xmss.Internal.keyGenFrom` is key generation from the scheme seed, which `keyGenWith` calls after the seed hash.
  `Xmss.SecretKey.Reachable.signWith_eq_ok` replaces `statelessSign_eq_ok`, and `keyGenWith_fst` states the public key as the top tree's root and `P`.
  `Xmss.Internal.signRootWith`, `cacheTreeWith`, `fetchTreeWith` and `signWithTrials` take the derivations `prf`; `signWith` and `sign` pass those of the key's seed and compute the same bytes.
  The helpers of the stateless signer in `Correctness`, `Cost`, `QueryBound`, `MapMonad`, `SignatureFailure` and `Unforgeability` are removed, such as `verifyWith_statelessSignWith`, `prEvent_statelessSignWith_error_le` and `isQueryBoundP_signDerived`.
  `layerRoot_signLayer` becomes `layerRoot_of_otsSign`, and `Cost.isQueryBoundP_signRootWith`, `isQueryBoundP_cacheTreeWith` and `isQueryBoundP_fetchTreeWith` take a bound on the derivations.
  Migration: state a budget on the calls of `experiment`; read a signature's layers from `signWith_eq_ok`.

- In Lean, `Secp256r1.Montgomery` and `Secp256k1.Montgomery` are now abbreviations of `Word64.Montgomery Fp.modulus`, a four-word Montgomery element written once for any modulus ([#3827](https://github.com/ethereum/EthLib/issues/3827)).
  In each curve, the fields `raw` and `lt` and the `DecidableEq` instance are those of `Word64.Montgomery`, so `a.raw` and `a.lt` still read the same.
  Each curve's zero, one, `readRaw`, `montgomerySquare` and `rawOne` move to `Word64.Montgomery`; the one and `montgomerySquare` read the words that the curve's instance of `Word64.Montgomery.Constants` gives.
  Each curve's `ofFin`, `toFin` and `toMont` stay, now as abbreviations of the shared conversions, so `simp` and `unfold` reach the shared definitions through them.
  Every public theorem of both fields keeps its statement.
  A value whose type reads `Word64.Montgomery Fp.modulus` no longer reaches a curve's own functions, such as `square`, by dot notation.
  Migration: write `Word64.Montgomery.readRaw`, `Word64.Montgomery.montgomerySquare` and `Word64.Montgomery.rawOne`, and `Word64.Montgomery.mk` and `Word64.Montgomery.mk.injEq` for the constructor; call a curve's own functions by their full names.

- In Lean, the 64-bit word primitives and the integers of four and five words move from `Secp256k1.Montgomery` to the neutral `Word64` module, which the secp256r1 field shares.
  Each moves from `EthLib.Cryptography.Secp256k1.Montgomery.X` to `EthLib.Cryptography.Word64.X`, with its statement unchanged, for `X` in `wordRadix`, `mulHigh`, `yes`, `Pair`, `mac`, `plus`, `minus`, `plus_spec`, `minus_spec`, `Words64`, `Words64.val`, `lowValue`, `value`, `Raw`, `Raw.fromWords`, `Raw.words`, `Raw.val`, `Raw.val_eq`, `Raw.fromWords_val`, `rawOfNat`, `rawToNat` and `rawToNat_eq`.
  The proof helpers `join`, `wide` and `narrow` move the same way, from `Proofs/Secp256k1/Montgomery.lean` to `Proofs/Word64.lean`.
  Inside `Secp256k1.Montgomery`, an `export` keeps the short names `wordRadix`, `mulHigh`, `yes`, `Pair`, `mac`, `plus`, `minus`, `plus_spec`, `minus_spec`, `Words64`, `lowValue`, `value`, `Raw`, `rawOfNat`, `rawToNat` and `rawToNat_eq`.
  Migration: write the new full names, or `open EthLib.Cryptography.Word64` for the members of `Raw` and `Words64`.

- In Lean, the secp256r1 `Fp`, `Fn`, `Fp.modulus`, `Fn.modulus`, `Fp.inv`, `Fn.inv` and their `NeZero` instances move from `Secp256r1/Curve.lean` to `Secp256r1/Field.lean`, with unchanged full names.
  `Secp256r1.Curve` no longer publicly imports `Secp256k1.Field`.
  Migration: import `Secp256k1.Field` directly where it is needed.

- In Lean, `Store.isAncestor_getHead_of_duty_support` holds at every fork.
  It no longer takes `before : fork < .glamsterdam`; it takes `early : .glamsterdam ≤ fork → ∃ current, store.getCurrentSlot config = .ok current ∧ block.slot < current` after `known`.
  Migration: before Gloas, drop `before` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt before)` for `early`.
  The new statement implies the old one.

- In Lean, `rootFinal_or_justified_covers` holds at every fork and no longer takes `preGloas : fork < .glamsterdam`.
  Migration: a caller drops that argument.
  The new statement implies the old one.

- In Lean, `Execution.isAncestor_getHead_of_duty_epoch` and `Execution.isAncestor_getHead_of_duty_epoch_or_accountable` hold at every fork.
  They no longer take `preGloas : fork < .glamsterdam`; they take `room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon` after `inHorizon`.
  Migration: before Gloas, drop `preGloas` and pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` for `room`.
  The new statements imply the old ones.

- In Lean, `Store.voteCountsFor_eq_false_of_slot_eq_current` is removed.
  Migration: use `Store.VotesHaveOrigins.slot_lt_of_voteCountsFor` with `forward.votesHaveOrigins`, which gives `block.slot < current` for a counted vote.

- In Lean, `HeldRegistriesWithinLimit` moves from `EthLib.Consensus.Proofs.ForkChoice.HeadTotality` to `EthLib.Consensus.Proofs.ForkChoice.BlockRuns`.
  Its name and statement are unchanged.
  Existing imports remain sufficient; for a direct import of the definition, use `EthLib.Consensus.Proofs.ForkChoice.BlockRuns`.

- In Lean, `VoteAt.recorded_at_next_slot` holds at every fork.
  It no longer takes `preGloas : fork < .glamsterdam`; it takes `anchorSlot : .glamsterdam ≤ fork → anchorBlock.slot ≤ anchorState.slot` after `sync`, and concludes `(LatestMessage.ofAttestation attestation).rank ≤ message.rank`.
  Migration: before Gloas, pass `fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)` for `anchorSlot`, and read the rank as the target epoch through `LatestMessage.ofAttestation_rank_of_lt`.

- In Lean, `Execution.latest_rank_of_voteAt` holds at every fork, no longer takes `preGloas : fork < .glamsterdam`, and concludes `(LatestMessage.ofAttestation attestation).rank ≤ message.rank`.
  Migration: a caller drops that argument, and before Gloas reads the rank as the target epoch through `LatestMessage.ofAttestation_rank_of_lt`.

- In Lean, `Execution.mem_supportersOf_of_latest_signed`, `Execution.mem_supportersOf_of_duty_interval_core`, `Execution.mem_supportersOf_of_duty_epoch` and `Execution.mem_supportersOf_of_duty_epoch_or_accountable` hold at every fork and no longer take `preGloas : fork < .glamsterdam`.
  Migration: a caller drops that argument.
  The new statements imply the old ones.

- In Lean, `Store.isAncestor_trans_of_lt` is renamed `Store.isAncestor_trans` and holds at every fork.
  It no longer takes `before : fork < .glamsterdam`.
  Migration: a caller takes the new name and drops that argument.
  The new statement implies the old one.

- In Lean, `Store.getCheckpointBlock_of_isAncestor`, `Store.getCheckpointBlock_of_ancestor_epoch`, `Store.isAncestor_of_same_blocks` and `Store.isAncestor_of_parent` hold at every fork and no longer take `before : fork < .glamsterdam`.
  Migration: a caller drops that argument.
  The new statements imply the old ones.

- In Lean, `Store.getAncestor_of_isAncestor` moves from `EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement` to `EthLib.Consensus.Proofs.ForkChoice.Store`.
  Its name and statement are unchanged.
  Existing imports remain sufficient; for a direct import of the lemma, use `EthLib.Consensus.Proofs.ForkChoice.Store`.

- In Lean, the eth messages Transactions, BlockHeaders and PooledTransactions keep each transaction and header as `Rlp.Encoded`: its item, and the bytes it was read from ([#3766](https://github.com/ethereum/EthLib/issues/3766)).
  The wire hash, the hash of a header, the PooledTransactions check, the BlockHeaders check and the session read those bytes, so they never run the recursive RLP encoder on what a peer sent.
  `Message.ofItem` takes the bytes of the item as a last argument, and the new `Message.kept_of_decode` states that each kept slice is the encoding of its item.
  `wireHash`, `headerHash` and `Message.transactionHashes` no longer fail, so `PoolError.rlp` (code 301) and `EthSessionError.transaction` (code 705) are removed; the codes stay unused.
  Migration: build an `Rlp.Encoded` from an item and its encoding; `checkPooled_eq_ok_iff`, `receiveEth_receivedTxs` and `run_no_resend` state the hashes as `txs.map wireHash`.
  `ofItem_toItem` takes the bytes and asks that each kept slice encode its item; `ofItem_eq_ok_iff` asks that the bytes encode the item, and concludes that each kept slice encodes its own.
  `checkHeaders`, `followsIn`, `followAll` and `isStart` take `Rlp.Encoded` headers, and `followsIn_eq_ok_iff` and `headerParent_of_checkHeaders` state the parent hash as an equation instead of `∃ p`.
  `ofItem_blockRangeUpdate_eth68`, `ofItem_unequalLengths` and `messageCount_le_iff_unknownId` take the bytes too, and `answers_of_requestId`, `sublist_of_checkPooled` and `numbers_of_checkHeaders` take the new types.
  New: `Rlp.listEncodings`, `Rlp.splitItems`, `Rlp.Encoded.zip`, `Message.payloadEncodings`, `Message.kept`, `Message.Kept`, and the theorems `listEncodings_of_encode`, `Encoded.zip_eq_ok_iff`, `zip_listEncodings_eq_ok_iff` and `wireHash_networkForm`.

- In Lean, the check of a block body, the checks of block access lists in eth and snap, and the sizes of partial receipts read the bytes each item was read from ([#3826](https://github.com/ethereum/EthLib/issues/3826)).
  So none of them runs the recursive RLP encoder on what a peer sent.
  `checkBody`, `checkTransactions`, `checkOmmers`, `transactionValues` and `transactionBytes` take `Rlp.Encoded` items; `checkGasLimits` and `checkWithdrawals` still take items.
  `Message.blockAccessLists` and `SnapMessage.blockAccessLists` hold `Rlp.Encoded` access lists, and `accessListsAnswer` takes them.
  `SnapMessage.ofItem` takes the bytes of the item as a last argument, as `Message.ofItem` does.
  `Message.payloadEncodings` moves to `Rlp.payloadEncodings`, with the same definition.
  Migration: build an `Rlp.Encoded` from an item and its encoding.
  The body theorems that compare or complete bodies ask that each body keep its own encoding: `checkBody_binding`, `checkTransactions_binding`, `checkOmmers_binding`, `transactionValues_injective` and `transactionBytes_injective`.
  `checkBody_complete` states the check for every encoding of the body, `checkOmmers_hash` states the hash of the kept bytes, and `TransactionsBound` and `OmmersBound` take `Rlp.Encoded`.
  `accessListsAnswer_eq_true_iff`, `of_accessListsAnswer` and `accessListsResponse_eq_true_iff` state the hash of the kept bytes; `Message.kept_of_decode` and the new `SnapMessage.kept_of_decode` state that those bytes are the encoding.
  The other body theorems take `Rlp.Encoded` items: `checkOmmers_tooMany`, `checkOmmers_nil`, `checkOmmers_of_valid` (which drops its encoding hypothesis), `checkBody_eq_ok`, `checkBody_gasLimit_le`, `checkTransactions_eq_ok_iff`, `transactionBytes_bytes`, `transactionBytes_bodyItem` and `mapM_transactionBytes`.
  `checkBody_unexpectedWithdrawals`, `checkBody_missingWithdrawals`, `checkBody_tooManyOmmers` and `checkBody_tooManyOmmers_shapella` ask that the body bytes encode the body.
  `Message.kept` and `Message.Kept` now cover access lists, so `Message.ofItem_toItem` and `Message.ofItem_eq_ok_iff` speak of them too.
  The snap theorems `ofItem_toItem`, `ofItem_eq_ok_iff`, `ofItem_snap2_trieNodes`, `ofItem_snap1_accessLists` and `messageCount_le_iff_unknownId` take the bytes, as the eth ones do.
  New: `Rlp.Encoded.parts`, `SnapMessage.kept`, `SnapMessage.Kept`, `receiptSizes`, and the theorems `Encoded.parts_eq_ok_iff`, `Encoded.item_of_parts`, `Encoded.parts_of_encode`, `payloadEncodings_of_encode`, `transactionBytes_list` and `receiptSizes_eq_ok_iff`.

- In Lean, the SHA-256 sizes name their unit: `Sha256.BLOCK_SIZE` is now `Sha256.BLOCK_SIZE_BYTES`, and `Sha256.LENGTH_SIZE` is now `Sha256.LENGTH_SIZE_BYTES`.
  The new `Sha256.DIGEST_SIZE_BYTES` is the 32-byte digest size of FIPS 180-4 §1.
  `HASH_LEN` of HKDF, PBKDF2 and Concat KDF, and `OUTPUT_BYTES` of the SHA-256 precompile, are defined as that size.
  Their values are unchanged.
  The hash to `G2` reads that size for `b_in_bytes`.
  A proof that unfolds one of them to the literal 32 also unfolds `Sha256.DIGEST_SIZE_BYTES`.
  `HashToCurve.sha256BlockSize` and `HashToCurve.sha256OutputSize` are removed; a caller uses `Sha256.BLOCK_SIZE_BYTES` and `Sha256.DIGEST_SIZE_BYTES`.

- In Lean, `HashToCurve.fp2` is now `Bls.Fp2.ofNats`, and its lemma `map_fp2` is now `map_ofNats`.
  `G2.generator`, `G2.bTwist` and `HashToCurve.Bprime` are written with it, with the same values.
  A proof that unfolds one of them to its two coordinates also unfolds `Fp2.ofNats`.

- In Lean, the step of a call builds its calling frame with the new `Evm.callerFrame` and its message with the new `Evm.callMessage`.
  `genericCall` no longer empties the return data, since `callerFrame` does; the step computes what it computed before.
  `callStep_child_of_routes`, `callStep_child`, `callStep_call`, `callStep_staticcall` and `callStep_value` state one equation on these two values instead of 23 conjuncts.
  A caller reads one field with a lemma such as `gas_callMessage` or `memory_callerFrame`; each closes by `rfl`.

- In Lean, `vectorSlices_eq` and `listSlices_eq` are removed ([#3747](https://github.com/ethereum/EthLib/pull/3747)), because they restated the whole body of the SSZ slicers.
  A caller unfolds `vectorSlices` or `listSlices`; on the offset-table path it also rewrites with the new `zipWith_extract_eq`, which turns the final `zipWith` into a map over the zipped offsets and spans.

- In Lean, `Valid.transactionReceipt_blockReceipts` takes the block that the lookup returns, and no longer asks that it be canonical.
  The lookup reads only canonical blocks, so the hypotheses `i < v.canonical.length` and the block `v.canonical[i]` are gone; a caller passes the lookup's result as is.

- In Lean, the Snappy preamble reader takes the value of the shared varint reader, and keeps no loop of its own.
  `Snappy.readPreambleAux` and `Snappy.continuation` are removed, with the lemmas `readPreambleAux_encodeAux` and `readPreambleAux_take`.
  A caller reads the preamble with `Snappy.readPreamble`, and the constant `128` with `Encoding.Varint.continuation`.
  The statements of `readPreamble_encode`, `readPreamble_le` and `readPreamble_take` are unchanged.

- In Lean, the abbreviated helpers of the pin reserve bound in `EthLib.Consensus.Models.Network.PinDrift.Internal` take descriptive names ([#2770](https://github.com/ethereum/EthLib/pull/2770) added them).
  Migration for the definitions: `AC` → `countedActiveVoters`, `AR` → `pulledActiveVoters`, `Q` → `countedQuorum`, `U` → `costKeys`, `eC` → `countedBalance`, `eR` → `pulledBalance`, `cV1` → `voterFallCost`, `cV2` → `inactiveVoterCost`, `cN` → `stayingRiseCost`, `cP` → `previousOnlyCost`, `cJ` → `joinedCost`, `cK7` → `outsideQuorumCost`, `cS` → `departedCost`, `VN` → `countedInactiveVoters`, `K4` → `stayingKeys`, `K5` → `previousOnlyKeys`, `K6` → `joinedKeys`, `SC` → `newlySlashed`, `CS` → `createdSlashed`, `sc3a` → `activeNewlySlashed`, `scCharged` → `chargedNewlySlashed`, `scSlashedReward` → `newlySlashedWhistleReward`.
  Migration for the lemmas named after them: `K5_charged` → `previousOnlyKeys_charged`, `K5_exiting_of_not_charged` → `previousOnlyKeys_exiting_of_not_charged`, `K5_previous_only` → `previousOnlyKeys_previous_only`, `K5_unslashed` → `previousOnlyKeys_unslashed`, `K6_class` → `joinedKeys_class`, `cJ_le` → `joinedCost_le`, `cN_le` → `stayingRiseCost_le`, `cP_le` → `previousOnlyCost_le`, `card_K5_le` → `card_previousOnlyKeys_le`, `charge_epoch_le_of_K5` → `charge_epoch_le_of_previousOnlyKeys`, `classes_mem_Q` → `classes_mem_countedQuorum`, `cs_disjoint` → `createdSlashed_disjoint`, `sc3a_unwithdrawn` → `activeNewlySlashed_unwithdrawn`, `sc_3a_split` → `newlySlashed_active_split`, `sc_disjoint` → `newlySlashed_disjoint`, `sum_eq_U` → `sum_eq_costKeys`.
  Migration for the budget lemmas: `bud_branchR` → `budget_branchR`, `bud_capSlots` → `budget_capSlots`, `bud_consolidations` → `budget_consolidations`, `bud_consolidations_base` → `budget_consolidations_base`, `bud_credits` → `budget_credits`, `bud_csUnits` → `budget_csUnits`, `bud_deposits` → `budget_deposits`, `bud_exitedR` → `budget_exitedR`, `bud_exiting` → `budget_exiting`, `bud_exitingBands` → `budget_exitingBands`, `bud_exitingCredits` → `budget_exitingCredits`, `bud_exitingRise` → `budget_exitingRise`, `bud_fall` → `budget_fall`, `bud_joinRise` → `budget_joinRise`, `bud_joining` → `budget_joining`, `bud_late` → `budget_late`, `bud_pendingR` → `budget_pendingR`, `bud_queueRise` → `budget_queueRise`, `bud_queues` → `budget_queues`, `bud_rise` → `budget_rise`, `bud_sync` → `budget_sync`, `bud_syncLeak` → `budget_syncLeak`, `bud_units` → `budget_units`, `bud_whistle_of` → `budget_whistle_of`.
  No statement changes.

- In Lean, the point evaluation precompile reads `[tau]_2` and the blob size from the KZG module, and keeps no copy of either.
  `Evm.Precompiles.PointEvaluation.KZG_SETUP_G2_MONOMIAL_1`, the 96 bytes of `[tau]_2`, is removed.
  The precompile decodes `G2` point 1 of the embedded setup with the new `Kzg.TrustedSetup.g2MonomialOfHex`, and fails with `invalidTrustedSetup` as before.
  `Evm.Precompiles.PointEvaluation.FIELD_ELEMENTS_PER_BLOB` is removed, and `Kzg.Constants.FIELD_ELEMENTS_PER_BLOB` has the same value, 4096.
  `Evm.Precompiles.PointEvaluation.uncompress_KZG_SETUP_G2_MONOMIAL_1` is removed.
  The new `Kzg.TrustedSetup.g2MonomialOfHex_eq` states, for every position, that a point decoded alone is that point of the decoded setup, when the setup decodes.
  Migration: a proof that used the removed theorem uses `Kzg.TrustedSetup.g2MonomialOfHex_eq h 1 (by decide)`.

- In Lean, `DirectSafety.Apriori.Internal.ScoresBelow.step` no longer takes the hypothesis `inside : n ≤ m.state.validators.data.size`.
  Its proof does not read it.
  Migration: a caller drops that argument.
  The new statement implies the old one, so a caller that proved the hypothesis only for this call can drop its proof.

- In Lean, `pinReserve` has a new body: it bounds drifts that the reserve of #2713 missed or under-read ([#2770](https://github.com/ethereum/EthLib/pull/2770)).
  `JustifiedPinned`, `ReservedTargetVotes`, `CallCheckpointInputs` and `CallObligations` read it in a premise.
  Migration: a caller that proved `total + (margin + pinReserve config state anc fin) < 3 * stake` for the old reserve must prove it for the new one.
  `quorumReserve_le_pinReserve` keeps its statement.

- In Lean, the `withdrawal` field of `EthLib.Consensus.Internal.CapStep` is stronger.
  For a slashed validator with an assigned exit, it now says that `withdrawableEpoch` is equal after the step.
  It said that the epoch does not fall.
  Migration: constructors of `CapStep` must now prove `withdrawableEpoch` is unchanged after slashing.
  The new field implies the old one, so a reader of the old field reads the new one through `le_of_eq`.
  `CapStep.refl`, `CapStep.trans` and `CapStep.data` carry the new field, and the readers in this repository keep their statements (`Internal.CapStep.run` changes above).

- In Lean, the result of `Store.Reachable.finalizedState_of_blockState` is stronger.
  After the anchor epoch, it also says that the store reads the finalized block of the state from the state's own block.
  That read is `store.getCheckpointBlock root anc.finalizedCheckpoint.epoch = .ok anc.finalizedCheckpoint.root`.
  Migration: a caller that destructures the result as `⟨fin, finRead, finAnchor⟩` adds a component, as `⟨fin, finRead, finAnchor, -⟩`.
  The new statement implies the old one, so a reader of the old statement drops the last conjunct.
  The four callers in this repository, two in `CheckpointConsistency` and two in `RootViability`, do that.

- The snap AccountRange message reads and writes each account body as the slim account list nested in its entry, the encoding used on the network ([#3491](https://github.com/ethereum/EthLib/issues/3491)).
  `caps/snap.md` types the body `B`, and a byte string that holds the list is now no account body.
  In Lean, `RangeEntry` takes the type of its data: an account entry is `RangeEntry Item`, and a slot entry `RangeEntry ByteArray`.
  `fullAccount` takes the item of the body, and `fullAccount_slimAccount` replaces `fullAccount_encode_slimAccount`.
  `AccountRangeWitness` loses its `slim` and `encode_slim` fields, since the entry carries the slim form itself.
  In Python, `decode_message` reads the nested form, and still reads a message whose body is a byte string.
  `full_account` and `verify_account_range` still take the RLP encoding of each body, and refuse a byte string as before.

- In Lean, `DirectSafety.Apriori.creditBudget` counts each active key's balance only up to its cap (part of [#2707](https://github.com/ethereum/EthLib/issues/2707)).
  The new `initialCappedExcess` sums, over the keys active at the reference state, the balance capped at `withdrawalMaxEffectiveBalance` minus the effective balance.
  `creditBudget` reads it in place of `initialExcess`.
  `initialExcess` is unchanged.
  `creditBudget`, `gainBudget` and `drift` are each at most their former value, so `accountable_safety_apriori` keeps its statement and implies the former one.
  `Apriori.Internal.potential` moves from `Apriori/Ownership.lean` to `Apriori/Bound.lean`, where `initialCappedExcess` reads it; its name and value are unchanged.
  In `Apriori.Internal`, pot 0 of `initialPot` is `potential x i - effectiveAt x i` for a key active at `x`, and `OwnedInitial` bounds its tokens with `initialCappedExcess`.
  The `NewReference` clause of `ReserveCut` bounds `potential u i` in place of `max (effectiveAt u i) (actualBalanceAt u i)`.
  The former clause implies the new one; a caller that read the balance from it reads `potential` instead.

- In Lean, `processInactivityUpdates_frame` moves from `EthLib.Consensus.Proofs.Transition.EpochParticipation` to `EthLib.Consensus.Proofs.Transition.EpochUpdates`, next to the other frame facts of the epoch steps.
  Its name and statement are unchanged; a caller that imports only the former adds `import EthLib.Consensus.Proofs.Transition.EpochUpdates`.

- In Lean, the light client signature theorems assume soundness only on the one aggregate call of the update ([#3432](https://github.com/ethereum/EthLib/issues/3432)).
  `validateLightClientUpdate_signed` and `validateLightClientUpdate_signed_outside` take `SignatureChecks.AggregateSoundOn` on `updateSignatureCall` in place of `SignatureChecks.AggregateSound`.
  The new hypothesis is weaker, so the theorems are stronger; a caller with `sound : checks.AggregateSound signed` passes `sound.on _` (`SignatureChecks.AggregateSound.on`).

- In Lean, `payloadInputs_processOperations` holds at every fork and no longer takes `gloas : .glamsterdam ≤ fork`.
  Before Gloas the deposits and, from Electra, the requests of the execution layer keep the inputs of a payload too.
  A caller drops the first explicit argument.

- In Lean, signed direct safety catches collisions of signing roots ([#3430](https://github.com/ethereum/EthLib/issues/3430)).
  `SignedIn` takes the signed root, and `SignedConflict` asks that the two roots differ, so one signature never counts as two.
  `signedConflict_of_accountable`, `accountableKeys_subset_signedConflictKeys`, `accountable_safety_signed` and `accountable_safety_signed_third` add the alternative `SigningEvidence`: SHA-256 collides among the messages of the signing roots that the checks of the runs compute.
  `AttestationCheck.signedIn` and `HeaderCheck.signedIn` also give the domain and root of the check, and its place among the signings of the run.
  The signing-value lemmas `wellFormed_signingShape_iff`, `fits_signingValue_iff`, `commitmentSized_signingValue_iff` and `signingValue_inj` move to `Consensus/Proofs/Signing.lean`, where they are public, with `signingValues_of_computeSigningRoot_eq`, `signingMessages` and `computeSigningRoot_ne_or_collision`.
  `valueMessages` (`Serialization/Proofs/Ssz/Codec/ValueMessages.lean`) names the messages of the tree of a value, which the hash objects of direct safety read too.

- In Lean, a signature of signed direct safety names the version of a fork of the config ([#3430](https://github.com/ethereum/EthLib/issues/3430)).
  `SignedIn` takes the version of its domain, and `SignedConflict` asks for the version of a fork of the config, the same for both headers.
  `AttestationCheck.signedIn` and `HeaderCheck.signedIn` name the version that the state before the block reads.
  `Run.forkVersions_ofConfig` shows that every state of a run from a genesis of deposits holds versions of forks of the config.
  `chainStep_forkVersions` and `chainSteps_forkVersions` move from the Beacon API proofs to `Consensus/Proofs/Transition/ForkVersions.lean`, where they are public.
  `signedConflict_of_accountable`, `accountable_safety_signed` and their corollaries keep their hypotheses and conclude this stronger form.

- The light client checks of req/resp responses compare fork digests, not forks ([#2642](https://github.com/ethereum/EthLib/issues/2642)).
  From Fulu, a change of blob parameters changes the digest within one fork, and a fork no longer tells those epochs apart.
  In Python, `reqresp_is_valid_response` takes a new argument `genesis_validators_root`, which the light client protocols need.
  An item of `ResponseLightClientUpdate` or `ResponseLightClientBootstrap` now ends with the 4-byte digest of its chunk in place of the name of a fork.
  In Lean, the update and bootstrap checks take the root of the genesis validators, and their items carry a digest field in place of a fork field.
  `lightClientForkMatches` and `ResponseUpdate.forkMatches` become `lightClientDigestMatches` and `ResponseUpdate.digestMatches`.
  `ResponseUpdate.ofUpdate` and `ResponseBootstrap.ofBootstrap` take the digest.

- In Lean, requests by range share one range predicate, `InCountRange`, and the light client updates limit is `lightClientUpdatesLimit` ([#2642](https://github.com/ethereum/EthLib/issues/2642)).
  `slotInRange`, `slotInRange_iff`, `BeaconApi.InRange` and `BeaconApi.updatesLimit` are removed; a caller writes `decide (InCountRange start count value)`, `InCountRange` or `lightClientUpdatesLimit`.

- In Lean, eight more laws move from the step laws to the base laws, with the same conclusions and a weaker laws premise.
  Each takes `EpochBaseLaws R` in place of `EpochStepLaws R`, which provides it.
  `EpochStepLaws.processVoluntaryExit`, `EpochStepLaws.processBlsToExecutionChange`, `EpochStepLaws.applySyncReward`, `EpochStepLaws.processSyncAggregate`, `EpochStepLaws.processHistoricalRootsUpdate`, `EpochStepLaws.processParticipationRecordUpdates`, `EpochStepLaws.processSyncCommitteeUpdates` and `EpochStepLaws.processPtcWindow` are renamed `EpochBaseLaws.processVoluntaryExit`, `EpochBaseLaws.processBlsToExecutionChange`, `EpochBaseLaws.applySyncReward`, `EpochBaseLaws.processSyncAggregate`, `EpochBaseLaws.processHistoricalRootsUpdate`, `EpochBaseLaws.processParticipationRecordUpdates`, `EpochBaseLaws.processSyncCommitteeUpdates` and `EpochBaseLaws.processPtcWindow`.
  A call `laws.X` through dot notation is unchanged; a call by the full name takes the new name and `laws.toEpochBaseLaws`.
  `payloadInputs_processVoluntaryExit`, `payloadInputs_processBlsToExecutionChange` and `payloadInputs_processSyncAggregate` are removed; a caller writes `payloadInputsLaws.processVoluntaryExit`, `payloadInputsLaws.processBlsToExecutionChange` or `payloadInputsLaws.processSyncAggregate`.
  `randaoMixes_slot_processHistoricalRootsUpdate` is removed; a caller with `h` writes `⟨(payloadInputsLaws.processHistoricalRootsUpdate h).randaoMixes, (payloadInputsLaws.processHistoricalRootsUpdate h).slot⟩`.
  That replacement needs `import EthLib.Consensus.Proofs.Transition.PayloadInputs`, which `Committees` does not import.

- In Lean, an XMSS secret key holds the trees it signs with, and signing returns the updated key ([#3404](https://github.com/ethereum/EthLib/pull/3404)).
  `Xmss.SecretKey` keeps the scheme seed, the public parameter, the top tree and up to `Xmss.MAX_CACHED_BOTTOM_TREES = 8` bottom trees, each with the top signature of its root.
  `Xmss.keyGen seed` returns the public key first, then the secret key, and the secret key keeps the top tree that key generation builds.
  `Xmss.sign sk idx m` returns the signature with the updated key; in a kept bottom tree it makes one one-time signature and never rebuilds a tree.
  The stateless signer of the note moves to the proofs as `Xmss.statelessSignWith`, with `signDerived`, `signLayer` and `publicKeyOf`; nothing exports it.
  `Xmss.SecretKey.Reachable.sign_fst` proves that every key that key generation and any sequence of signatures reach signs as the stateless signer, byte for byte.
  `Xmss.verify_keyGen_sign`, `Xmss.verifyWith_keyGenWith_signWith` and `Xmss.sign_error` take `sk.Reachable` in place of the key pair of `keyGen`; `Xmss.signatureIndex_sign` reads `(sign sk idx m).1`.
  `Xmss.prEvent_signWith_error_le` and `..._empty` take `hkept`: a bottom tree of the index that the key keeps holds a top signature.
  `Xmss.Cost.isQueryBoundP_signWith` and `Xmss.Cost.signCalls_eq` bound signing by `8603369879` calls; `isQueryBoundP_signWith_of_mem` and `signKeptCalls_eq` give `4294967500` in a kept tree.
  The old statements hold for the stateless signer, under new names: `Xmss.signWith_run`, `sign_eq_ok`, `sign_error`, `prEvent_signWith_error_le` and `..._empty` become `statelessSignWith_run`, `statelessSign_eq_ok`, `statelessSign_error`, `prEvent_statelessSignWith_error_le` and `..._empty`.
  `Xmss.Cost.isQueryBoundP_signWith` of the old signer becomes `Xmss.Cost.isQueryBoundP_statelessSignWith`, and `Unforgeability.isQueryBoundP_keyGenWith` and `isQueryBoundP_signWith` become `isQueryBoundP_statelessKeyGenWith` and `isQueryBoundP_statelessSignWith`.
  `Xmss.Cost.isQueryBoundP_keyGenWith` keeps its name and its bound over the new key generation.
  `Xmss.bottomTree_lt` moves from `Proofs/Xmss/Correctness.lean` to `Proofs/Xmss/Sign.lean`.
  The unforgeability game's signer keeps its key across requests, and `Unforgeability.HasHashQueryBound` counts the calls of the same game with the stateless signer, `statelessExperiment`.
  `Unforgeability.unforgeable`, `forgeAdvantage_le_adversaryBudget`, `forgeAdvantage_le_lifetime`, `reasonForgeAdvantage_le`, `reasonForgeAdvantage_le_add`, `signingFailure_le` and `reasonForgeAdvantage_le_bounded` keep their text over the new game.
  Their old games are named `statelessGameCore`, `statelessExperiment`, `statelessForgeAdvantage`, `statelessReasonRun` and `statelessSigningFailure`, and `forgeAdvantage_eq_statelessForgeAdvantage` proves that both games win equally often.
  The Python API is unchanged: `xmss.key_gen`, `xmss.sign`, `xmss.verify` and `xmss.signature_index` take and return the same values.
  The extension keeps the secret keys of the last 2 seeds, so a signature in a kept bottom tree no longer rebuilds two trees.
  The export `eth_xmss_key_gen` also returns the secret key, and `eth_xmss_sign` takes the secret key and returns the updated key with the result.

- In Lean, `Execution.payloadVerified_of_partiallySynchronous` asks less of the receiver ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  Its premise `closed` now asks only that the receiver's store marks the block root of each envelope it accepts from its view as verified.
  It no longer asks that the envelope leaves the store unchanged.
  The old premise fails when a second valid envelope for a held root replaces the stored message, which the abstract execution engine allows.
  A caller with the old premise `old` passes `fun s a m h => old s a m h ▸ Store.onExecutionPayloadEnvelope_verified h`.

- In Lean, `SphincsSecurity.Security.flatMap_ofFn_injective` is removed.
  `EthLib.Base.flatMap_inj_of_length` states the same fact for any list, and `List.ofFn_injective` gives it for `List.ofFn`.
  The SPHINCS+ and XMSS proofs now use it.

- In Lean, 22 laws of the epoch steps move to the base laws, and three to the frame base laws.
  `EpochStepLaws.foldlM`, `EpochStepLaws.setValidator`, `EpochStepLaws.setValidator_of_sameBalance`, `EpochStepLaws.setValidatorAt_of_sameBalance`, `EpochStepLaws.applyDeltas`, `EpochStepLaws.applyAllDeltas`, `EpochStepLaws.processRewardsAndPenalties`, `EpochStepLaws.updateRegistryEntry`, `EpochStepLaws.activateValidator`, `EpochStepLaws.updateRegistryEntryElectra`, `EpochStepLaws.processRegistryUpdates`, `EpochStepLaws.applySlashingPenalty`, `EpochStepLaws.applySlashingPenaltyElectra`, `EpochStepLaws.processSlashings`, `EpochStepLaws.processEth1DataReset`, `EpochStepLaws.updateEffectiveBalance`, `EpochStepLaws.processEffectiveBalanceUpdates`, `EpochStepLaws.processSlashingsReset`, `EpochStepLaws.processInactivityUpdates`, `EpochStepLaws.passPendingConsolidations`, `EpochStepLaws.processPendingConsolidations` and `EpochStepLaws.processHistoricalSummariesUpdate` are renamed `EpochBaseLaws.foldlM`, `EpochBaseLaws.setValidator`, `EpochBaseLaws.setValidator_of_sameBalance`, `EpochBaseLaws.setValidatorAt_of_sameBalance`, `EpochBaseLaws.applyDeltas`, `EpochBaseLaws.applyAllDeltas`, `EpochBaseLaws.processRewardsAndPenalties`, `EpochBaseLaws.updateRegistryEntry`, `EpochBaseLaws.activateValidator`, `EpochBaseLaws.updateRegistryEntryElectra`, `EpochBaseLaws.processRegistryUpdates`, `EpochBaseLaws.applySlashingPenalty`, `EpochBaseLaws.applySlashingPenaltyElectra`, `EpochBaseLaws.processSlashings`, `EpochBaseLaws.processEth1DataReset`, `EpochBaseLaws.updateEffectiveBalance`, `EpochBaseLaws.processEffectiveBalanceUpdates`, `EpochBaseLaws.processSlashingsReset`, `EpochBaseLaws.processInactivityUpdates`, `EpochBaseLaws.passPendingConsolidations`, `EpochBaseLaws.processPendingConsolidations` and `EpochBaseLaws.processHistoricalSummariesUpdate`, and each takes `EpochBaseLaws`.
  `EpochFrameLaws.applyPendingDeposit`, `EpochFrameLaws.passPendingDeposits` and `EpochFrameLaws.processPendingDeposits` are renamed `EpochFrameBaseLaws.applyPendingDeposit`, `EpochFrameBaseLaws.passPendingDeposits` and `EpochFrameBaseLaws.processPendingDeposits`, and each takes `EpochFrameBaseLaws`.
  A call `laws.X` through dot notation is unchanged; a call by the full name takes the new name and `laws.toEpochBaseLaws` or `laws.toEpochFrameBaseLaws`.
  `EpochStepLaws.mk` now takes the base laws and its two own laws, not the former flat positional arguments.
  `EpochFrameLaws.mk` takes the step laws and the two laws of the frame.
  An instance written with named fields, as a `where` literal, is unchanged.
  One built with `⟨…⟩` or `.mk` and positional arguments switches to a `where` literal.

- In Lean, six lemmas about `PayloadInputs` are removed in favour of `payloadInputsLaws`.
  A caller of `payloadInputs_processInactivityUpdates`, `payloadInputs_processRegistryUpdates`, `payloadInputs_passPendingDeposits`, `payloadInputs_passPendingConsolidations`, `payloadInputs_processHistoricalSummariesUpdate` or `payloadInputs_applyPendingDeposit` calls `payloadInputsLaws.X`, where `X` is the name after `payloadInputs_`.

- In Lean, five lemmas in `Committees` that state that a step of an epoch keeps the RANDAO mixes and the slot are removed.
  A caller of `randaoMixes_slot_processRewardsAndPenalties`, `randaoMixes_slot_processSlashings`, `randaoMixes_slot_processEth1DataReset` or `randaoMixes_slot_processEffectiveBalanceUpdates` reads `(payloadInputsLaws.X h).randaoMixes` and `.slot`, where `X` is the name after `randaoMixes_slot_`.
  Those four replacements need `import EthLib.Consensus.Proofs.Transition.PayloadInputs`, which `Committees` does not import.
  A caller passing `(hegota := …)` to the reset of the deposit votes passes `(before := …)`.
  A caller of `randaoMixes_slot_processJustificationAndFinalization` reads `⟨by rw [processJustificationAndFinalization_eq h], processJustificationAndFinalization_slot h⟩`, whose lemmas `Committees` already imports.

- In Lean, `payloadInputs_processDeposit` holds at every fork before Heze and no longer takes `electra : .pectra ≤ fork`.
  A caller drops that argument.

- In Lean, `Bls.Fr.fromBytesBE` takes its 32 bytes as a `Vector UInt8 32` (part of [#2189](https://github.com/ethereum/EthLib/issues/2189)).
  It still rejects an integer of at least `r`, with `nonCanonicalFieldElement`.
  `Kzg.bytesToBlsField` and the point evaluation precompile pass their `Bytes32` directly.
  `Signatures.SecretKey.fromBytes` keeps its `ByteArray`, and reads 32 bytes of it with `exactBytes?`.
  `Bls.Fr.fromBytesBE_toBytesBE` decodes the vector `⟨a.toBytesBE.data, Fr.size_data_toBytesBE a⟩`, where the new `Bls.Fr.size_data_toBytesBE` states that `a.toBytesBE` has 32 bytes.
  `Bls.Fr.fromBytesBE_ok` takes the vector, and concludes only the value and its bound, since the length is in the type.
  `Signatures.SecretKey.fromBytes_eq_ok_iff` is replaced by `Signatures.SecretKey.fromBytes_packBytes_eq_ok_iff`, about the packed bytes of a vector.
  The new `Signatures.SecretKey.fromBytes_of_size_ne` states that the decoder rejects an input that is not 32 bytes long.

- In Lean, the module `EthLib.Cryptography.Proofs.IdLoops` is removed, with its seven lemmas in the namespace `Cryptography.IdLoops`.
  They are `id_pure`, `id_bind`, `forIn_list_yield`, `forIn_range_yield`, `forIn_range_yield_ite`, `forIn_range_yield_ite₂` and `foldl_range'_getElem!`.
  They turned `for` loops of `Id.run do` blocks into folds.
  No proof of EthLib uses them, since the last such loop, the tail scan of a compressed BLS point, became a fold ([#2045](https://github.com/ethereum/EthLib/pull/2045)).
  `Proofs/Bls/G1Msm.lean` and `Proofs/Bls/G2Compress.lean` no longer import the module.

- In Lean, `Execution.blockStates_eq` no longer takes `first : u ∈ J` and `second : w ∈ J` ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  Two stores that start at the anchor store agree on states wherever their blocks agree, honest or not.
  A caller drops those two arguments.

- In Lean, `VoteAt.accepted_at_next_slot` and `VoteAt.recorded_at_next_slot` no longer take the premise `epoch : attestation.data.target.epoch = computeEpochAtSlot preset slot` ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  The honest vote data already puts the target at the epoch of the duty slot.
  A caller drops that argument.

- In Lean, `pendingTailRun_processBlock` and `pendingTailRun_stateTransition` hold at every fork and no longer take `fork < .glamsterdam` ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  From Gloas the requests of the parent payload leave the entries past the boundary pending.
  A caller drops the explicit argument `early`.

- In Lean, `Store.onBlock_pulledUp` also states that the finalized checkpoint before the pull-up is the store's or that of the block's state ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  A caller that destructures its result adds one pattern after the one for the justified checkpoint.
  The callers in EthLib that do so are `Store.onBlock_unrealized_epoch_le` and two private callers in `Checkpoints.lean` and `CheckpointBlocks.lean`.

- In Lean, `Store.getCheckpointBlock_trans` and `Store.getCheckpointBlock_self` hold at every fork and no longer take `fork < .glamsterdam` ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  The root of an ancestor walk does not depend on the payload status of its start.
  So a read at an earlier epoch goes through the checkpoint of a later one.
  A caller drops the first explicit argument.

- In Lean, `Store.isAncestor_of_getCheckpointBlock` holds at every fork and no longer takes `fork < .glamsterdam` ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  From Gloas the walk reaches the checkpoint's block with some payload status.
  The ancestor test against a pending node accepts every status.
  A caller drops the first explicit argument.

- In Lean, `HonestHeadsExist` no longer takes the store's filtered tree: every up-to-date honest store in the interval has a head ([#3352](https://github.com/ethereum/EthLib/issues/3352)).
  `Execution.honestHeadsExist_or_evidence` derives the filtered tree from the held justified block and the epoch room that the tree needs.
  It no longer takes `positive`, which its `parameters.slots` gives.
  It takes `seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64` after `scoreFits`, which `Config.CommitteeWindowsFit.seeds` gives.
  `Execution.callRolloverRead_or_evidence` no longer takes `history`, which its `parameters.lookahead` gives, and it takes the same `seeds` in place of `fit`.
  A caller that applied `HonestHeadsExist` to `nodes` and `tree` drops both arguments.
  A caller of `Execution.honestHeadsExist_or_evidence` drops `positive` and passes `fit.seeds` after `scoreFits`.
  A caller of `Execution.callRolloverRead_or_evidence` drops `history` and passes `fit.seeds` in place of `fit`.

- In Lean, `DirectSafety.Apriori.whistleblowerAllowanceAt` can now be below the cap form, which charges each slashable key at `MAX_EFFECTIVE_BALANCE_ELECTRA` (part of [#2707](https://github.com/ethereum/EthLib/issues/2707)).
  From Electra, when `WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA` is at least 2, it is the smaller of `whistleblowerAllowance` and a new bound.
  The new bound is the new `slashableBase`, plus `windowIssuance`, the deposit carry and the exit flow of the window, over one less than that quotient.
  `slashableBase` sums the larger of the effective and the actual balance over the validators that are unslashed and not yet withdrawable at the reference state.
  `creditBudget`, `gainBudget` and `drift` read the allowance, so each is at most its former value.
  `accountable_safety_apriori` keeps its statement, with that smaller drift, so it implies the former statement.
  A caller that unfolded `whistleblowerAllowanceAt` to `whistleblowerAllowance` now gets the `if` form.
  The new `Apriori.Internal.otherCredit_le_allowanceAt_electra` bounds the other funding credits of a branch by the allowance.
  The new `DirectSafety.replayRewards_sources` (DirectSafety/IntervalFunding.lean) states that the rewards pass records only reward, penalty and inactivity events; `epochReplay_events` and the allowance proof read it.

- The post-quantum key registration of EIP-8450 is removed, because it is not planned for mainnet.
  Its containers, its gossip checks, its proof of possession and their proofs are gone from Lean.
  The exports `eth_pq_keys_ssz`, `eth_pq_keys_possession_signing_root` and `eth_pq_keys_is_valid_possession_proof` are gone, with the Python functions `pq_keys_ssz`, `pq_keys_possession_signing_root` and `pq_keys_is_valid_possession_proof`.
  The leanXMSS and VRF specifications are unchanged.

- In Lean, the exit and partial-withdrawal cases of `withdrawalRequest_cases` record the validator in `WithdrawalAccepted` ([#2334](https://github.com/ethereum/EthLib/issues/2334)).
  The index is the first with the key of the request.
  The validator there has execution credentials from the address of the request, and it may make a request.
  `isActiveValidator_of_canRequest` gives that a validator that may make a request is active.
  A caller that matched the cases as `⟨index, exited⟩` and `⟨index, v, owed, withdrawn⟩` writes `⟨index, v, accepted, exited⟩` and `⟨index, v, owed, accepted, withdrawn⟩`.

- In Lean, `queriesWith` and its lemmas move from `Sphincs.Unforgeability` to `HashSig`, so that XMSS can count its calls with them ([#3334](https://github.com/ethereum/EthLib/issues/3334)).
  A caller opens `EthLib.Cryptography.HashSig` or writes `HashSig.queriesWith`.

- In Lean, the switch case of `consolidationRequest_cases` records the switched validator in `SwitchAccepted` ([#2334](https://github.com/ethereum/EthLib/issues/2334)).
  The request names one key twice, the index is the first with that key, and the validator there passes `isValidSwitchToCompoundingRequest`.
  A caller that matched the case as `⟨index, switched⟩` writes `⟨index, validator, accepted, switched⟩`.

- EthLib builds with Lean v4.36.0, Mathlib `v4.36.0` and VCVio `v4.36.0`.
  A Lean package that depends on EthLib moves to the same toolchain and Mathlib.

- The JSON parser of Lean v4.36.0 rejects an object that names one member twice.
  A JSON-RPC request with such an object now answers with the parse error `-32700`, where it read the last member before.
  The same holds for a keystore read from JSON text.

- In Lean, `Execution.rootViable_of_checked_call` concludes `RootViable root (e.world n).time time` again, in place of `RootViableAt root T` at each time `T` of the interval ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  It and `Execution.honestHeadsCover_of_checked_call` no longer take `rollover : CallRolloverRead …`, which `Execution.callRolloverRead_or_evidence` derives from their other premises.
  A caller drops the argument; a caller that read `RootViableAt` at a time `T` applies `RootViable` to the store at `T`.

- In Lean, `HistoricalDirectSafetyEvidence` now records a conflict.
  It requires that the earlier finalized epoch is at most the later justified epoch.
  It also requires that the later justified root does not read the earlier finalized root at that epoch.
  Before, one held state paired with itself satisfied it whenever the stake inequality or hash evidence on its run held.
  With enough churn since the anchor, the inequality holds with no accountable key.
  Every result that offers the evidence as an alternative was then true without a conflict.
  `Execution.finalized_prefix_or_accountable`, `Execution.mem_supportersOf_of_duty_epoch_or_accountable` and `Execution.isAncestor_getHead_of_duty_epoch_or_accountable` conclude the two new facts.
  A caller that takes the evidence apart has two more components after the time bound; a caller that passes it on is unchanged.

- In Lean, `Store.held_of_isAncestor` now takes any ancestor node.
  A caller that names the implicit `root` passes the node `⟨root, .pending⟩` as `ancestor`.

- In Lean, `Execution.honestHeadsCover_of_byzantine_bound` moves from `HistoricalSigners.lean` to `HistoricalCoverage.lean`, with the same statement, so that the checked-call headlines can read `Execution.justifiedHonestlySigned`.
  A caller that imports `HistoricalSigners.lean` alone imports `HistoricalCoverage.lean` instead.

- In Lean, `headState_epoch_le` moves from the fast-confirmation proofs to `Store.ForwardReachable.headState_epoch_le` in `ForkChoice/BlockStates.lean`, with the same statement.
  A caller writes `forward.headState_epoch_le` for a forward-reachable store `forward`.

- In Lean, the compressed encoding of a point of `G2` has its 96 bytes in its type ([#2189](https://github.com/ethereum/EthLib/issues/2189)).
  `G2.compress` and `G2.infinityBytes` are a `Vector UInt8 96`, and `G2.uncompress` takes one.
  A caller that holds bytes of another length reads them with `exactBytes? 96` and rejects `none`, as decompression did.
  `G2_POINT_AT_INFINITY` is a `BLSSignature`, and the precompile constant `KZG_SETUP_G2_MONOMIAL_1` is a `Vector UInt8 96`.
  `G2.size_compress` and `G2.uncompress_size_ne` are removed, since the type states the length.
  `packBytes_pointToSignature` becomes `pointToSignature_eq`, which states that a signature is the compressed point.
  `TrustedSetup.decodeG2_eq_ok` is new, and relates the decoder of a setup point to decompression.
  `G2.compress_uncompress`, `isOnTwist_of_uncompress`, `uncompress_injective`, `uncompress_valid`, `valid_of_uncompress` and `Security.decodeSignature_of_uncompress` take the encoding as a vector.
  `G2.uncompress_uncompressed`, `uncompress_infinity_sign_set`, `uncompress_infinity_nonzero_tail`, `uncompress_noncanonical_c1` and `uncompress_noncanonical_c0` take a vector, read the flags in its first byte, and drop the premise on the length.
  `G2.compress_congr`, `compress_eq_infinityBytes_iff`, `compress_inf`, `compress_zero`, `uncompress_infinityBytes`, `uncompress_compress` and `uncompress_compress_of_z_one` keep their meaning, and now take or equate vectors.
  `coreVerify_iff` takes the signature as a vector.
  `coreVerify_of_represents`, `pointToSignature_bytes` and `Security.encode_signature` state the signature as the bytes of the compressed point, `packBytes (G2.compress S)`.
  `Security.verify_iff` and `verify_iff_isDh` decompress the signature itself, with no conversion to bytes.
  `TrustedSetup.ofBytes_g2Monomial` states its fact through `TrustedSetup.decodeG2`.
  In the security proofs, `G2Sub.encode` is the bytes of the compressed point.
  No C export or Python function changes.

- In Lean, `infinitySignature` is removed, since it named the same constant as `G2_POINT_AT_INFINITY`.
  A caller writes `G2_POINT_AT_INFINITY`.
  No C export or Python function changes.

- In Lean, the historical-anchor theorems read the slot count of an epoch from `fit` ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  `Execution.honestHeadsCover_of_historical_anchor`, `Execution.honestHeadsCover_of_signed_justification` and `Execution.honestHeadsCover_of_byzantine_bound` drop `positive : 0 < preset.SLOTS_PER_EPOCH.toNat`, which `fit.positive` gives; their conclusions are unchanged.
  A caller drops the argument.

- In Lean, `processDepositRequest_ok` also gives the state after the request.
  It is the state before, with only the pending deposits and the start index of the requests changed.
  A caller that took the balances as `.2.2` takes `.2.2.1`, and a pattern with three parts gets a fourth.
  Nothing breaks in Python.

- In Lean, `FlagsKeptOrZero` is stronger.
  A zero byte of flags appears only at a position at or past the size of the registry before the step.
  So a step keeps the flags of each existing validator, or zeroes the byte of a new one.
  `FlagsKeptOrZero.trans` takes a new premise: the registry of the first state is no larger than that of the second.
  A caller passes that fact, for example from `Frame.registryGrows`.
  A match on the zero case, `old | rfl`, becomes `old | ⟨rfl, -⟩`.
  Nothing breaks in Python.

- In Lean, the historical-anchor theorems no longer assume the receivers' reads ([#2060](https://github.com/ethereum/EthLib/issues/2060)).
  `Execution.honestHeadsCover_of_historical_anchor`, `Execution.honestHeadsCover_of_signed_justification` and `Execution.honestHeadsCover_of_byzantine_bound` take `fit : config.CommitteeWindowsFit preset` instead of `reads`; their conclusions are unchanged.
  `Config.CommitteeWindowsFit` bounds the registry limit, the committees of an epoch, the clock and the seed lookahead, and requires an epoch to have a slot.
  A caller on mainnet or minimal passes `Config.committeeWindowsFit_mainnet` or `Config.committeeWindowsFit_minimal`.
  `HonestHeadReads` is removed.
  The receiver's justified state comes from `Store.checkpointState_justified_of_getHead`, and its committee windows from `Store.getCommitteesBetweenSlots_exists`.
  `Store.getCommitteesBetweenSlots_ok_of_slots` reads a window from its slots, `getBeaconCommittee_exists` cuts one committee, and `beaconCommitteeOf_ok_of_lt` bounds its position; all three are new.

- In Lean, the historical-anchor theorems assume less about recent votes and receiver exits ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  Each new statement implies the old one.
  `Execution.honestHeadsCover_of_historical_anchor`, `Execution.honestHeadsCover_of_signed_justification` and `Execution.honestHeadsCover_of_byzantine_bound` take `newVoters : NewlyActiveVotersInHeadWindow` in place of the common vote history, `history`, and `exits : ReceiverWindowExitsNear` in place of the exit bound for every receiver.
  `Execution.isAncestor_getHead_of_historical_anchor` and `ancestor_head_of_window_margin` take `membership : VotersInHeadWindow` in place of `history`.
  Both window premises name the parent of the tested block and hold only from the call's time.
  `ancestor_head_of_window_margin` also drops `minLookahead`, `maxLookahead` and `ring`, which now only the derivation of the window membership reads.
  A caller with the common vote history passes the window membership that it implies, or the corner premise.
  A caller with the old exit bound passes its restriction to receivers within two epochs of the parent.
  `VoteCommitteeCommonHistory` and `ReceiverWindowExits` are removed: no statement reads them any more.

- In Lean, the historical-anchor theorems no longer assume finality across honest stores ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  `Execution.source_surplus_or_historical_evidence`, `Execution.isAncestor_getHead_of_historical_anchor`, `Execution.honestHeadsCover_of_historical_anchor`, `Execution.honestHeadsCover_of_signed_justification` and `Execution.honestHeadsCover_of_byzantine_bound` drop their `residual` argument; their conclusions are unchanged.
  `receiver_fullMaximum_of_head_window` takes the receiver's own finalized checkpoint on its own justified chain, `finalizedRead`, instead of `compatible`, `bounded`, `slots` and `epochOk`, and loses its implicit `horizon` and `epoch`.
  `SelectedCheckpoint`, `FinalizedCheckpointCompatibility`, `ResidualFinalizedCheckpointCompatibility` and `compatibility_of_residual` are removed: no proof read them any more.

- The EVM errors `invalidJumpDest`, `outOfBoundsRead`, `invalidParameter`, `addressCollision` and `precompile` carry the values that their failed check compared.
  Each halt keeps its behaviour, and each error fires on the same inputs as before.
  The message of an EVM error names each value, as `(name := value)`, with the address of a collision in hex and a precompile by its number.
  In Lean, `Evm.EvmError.invalidJumpDest destination`, `outOfBoundsRead offset size available`, `invalidParameter immediate`, `addressCollision address` and `precompile address` take arguments.
  `stackUnderflow`, `stackOverflow`, `outOfGas`, `writeInStaticContext`, `invalidContractPrefix` and `revert` stay bare.

- The eth body, session, snap range and era1 errors, and the argument errors of the EVM exports, carry the values that their failed check compared.
  Each code keeps its meaning, and each error fires on the same inputs as before.
  The messages give the new values: `transactions do not have the transactions root of the header` becomes `transactions have the root 0x…, not the transactions root 0x…`, and `the sender must be 20 bytes` becomes `the sender must be 20 bytes, not 19`.
  The era1 and snap range errors print each value named, `(name := value)`, with hashes in hex, on one line: `blockCount 3 2` becomes `blockCount (counted := 3) (held := 2)`.
  In Lean, these constructors take arguments:
  - `Network.BodyError.wrongTransactionsRoot`, `wrongWithdrawalsRoot` and `wrongOmmersHash`, each with the header's value `expected` and the body's value `actual`, and `untypedTransaction first`, the first byte, or `none` for an empty string;
  - `Network.EthSessionError.beforeStatus id`, the ID of the message;
  - `Network.SnapRangeError.slimAccount hash` and `tooManyRanges ranges accounts`;
  - `History.Era1Error.blockNumber i expected actual`, `parentHash i expected actual`, `totalDifficulty i expected actual` and `accumulator expected actual`;
  - `Evm.Exports.ArgumentError.senderLength size` and `saltLength size`, and `readWord` takes the error as a function of the size.
  `ArgumentError.code_injective` concludes that the two errors come from one constructor, since errors with one code now differ in their size.
  `receiveEth_beforeStatus` and the created-address lemmas of the EVM exports state the new values in their errors.

- The trie, range, Merkle proof, account proof and state input errors carry the values that their failed check compared.
  Each code keeps its meaning, and each error fires on the same inputs as before.
  Their messages name each value, as `(name := value)`, with hashes and byte strings in hex and words in decimal, on one line.
  In Lean, these constructors take arguments:
  - `Trie.HexPrefixError.invalidFirstNibble nibble` and `nonZeroPadding nibble`;
  - `Trie.ProofError.missingNode hash`, the hash of the node the path needs, an `Option` that is `none` only when a walk runs out of its budget, which no walk does, `hashMismatch expected actual`, the reference and the hash of the node, `invalidReference size` and `unusedNodes count`;
  - `Trie.RangeError.unsorted index`, `beforeStart index` and `emptyValue index`, each the first entry, counted from 0, that breaks the rule;
  - `State.StateInputError.repeatedAddress address`, and `State.AccountProofError.slotMismatch index expected actual`, the word that the proof shows and the word of the answer.
  `Trie.TrieError.emptyValue` stays bare: the root does not depend on the order of the entries, and naming a key would make the error depend on it.
  `compactToNibbleList_invalidFirstNibble`, `compactToNibbleList_nonZeroPadding`, `verifySlot_eq_slotMismatch` and `verifyRange_eq` state the values in their errors.
  `ErrorArg` shows a `BitVec`, such as a `U256`, in decimal.

- The state accessor, shuffle and deposit tree errors carry the values that their check compared, and their codes keep their meaning.
  - `AccessorError.balanceOverflow` holds the total that reached 2^64, and `AccessorError.ssz` the error of the root.
  - `AccessorError.invalidPubkeys` holds the number of keys and the position of the first key that is not valid, if any.
  - `AccessorError.wrongSource` holds the epoch and root of the source, then those of the justified checkpoint.
  - `ShuffleError.noCommittee` holds the index of the committee, and `ShuffleError.overflow` the number of indices and that index.
  - `DepositTreeError.treeFull` holds the number of deposits, `missingFinalized` the level that finds no root, and `extraFinalized` the number of roots left over.
  - `DepositTreeError.rootMismatch` holds the deposit root, then the root that the finalized roots compute.
  The message of a deposit tree error is on one line, with roots in hex, as in `EthLib.Consensus.DepositTreeError.rootMismatch 0x00… 0xd7…`.
  `getPendingBalanceToWithdraw_eq_error_iff` names the total in the error, and `map_getRoot_pushLeaves` names the cap of the tree.

- The errors of the execution payload, the Gloas bid, envelope, parent requests and payload attestations carry the values that their check compared.
  `TransitionError.wrongPayloadParentHash`, `wrongPayloadRandao`, `wrongPayloadGasLimit`, `wrongPayloadBlockHash` and `wrongPayloadRequestsRoot` hold the value of the payload, then the value it must equal.
  `bidWrongParentHash`, `bidWrongParentRoot` and `bidWrongRandao` hold the value of the bid, then the value of the state; `bidRepeatsParentHash` holds the repeated hash, and `selfBuildBidPaid` the value of the bid.
  `envelopeWrongBlockRoot`, `envelopeWrongParentRoot` and `envelopeWrongBuilder` hold the value of the envelope, then the expected one; `invalidEnvelopeSignature` holds the builder and the block root.
  `invalidBidSignature` holds the builder and the slot, and `invalidExecutionPayload` the block hash of the payload.
  `tooManyBlobCommitments` holds the number of commitments and the limit.
  `payloadAttestationNotForParent` holds the block root of the attestation and the parent root; `invalidPayloadAttestation` holds the slot and the number of attesters.
  `parentRequestsNotEmpty` holds the number of requests, which the new `ExecutionRequests.count` gives, and `wrongParentRequestsRoot` the two roots.
  The codes do not change.
  `processParentExecutionPayload_of_empty_requests`, `processExecutionPayload_eq_error_of_prepareExecutionPayload` and `processBlockExecution_eq_error_of_prepareExecutionPayload` state these values.

- The Engine API errors carry the values that their failed check compared.
  Codes are unchanged, and the JSON-RPC error objects keep the messages and the `null` data that the Engine API fixes.
  The bindings messages, which print the error in Lean form, now end with these values; hashes and payload IDs print in hex.
  - `EngineError.unsupportedFork fork` carries the fork the method was asked to serve: that of the payload, of the attributes' block or of the stored build, or the node's fork for blobs; `none` when no fork is active.
  - `EngineError.invalidForkchoiceState safe finalized` carries the safe and finalized hashes of the forkchoice state.
  - `EngineError.tooLargeRequest count limit` carries the number of items asked for and the node's maximum.
  - `EngineError.unknownPayload id` carries the payload ID.
  - `PayloadError.wrongVersionedHashes expected actual` carries the expected hashes and those of the blob transactions.
  - `PayloadError.invalidTerminalBlock parent` carries the hash of the parent.
  - `GetPayloadError.wrongFork stored active` carries the stored fork and the configured one, and `blockValue value` the block value.
  - `Jwt.JwtError.secretLength size` carries the size of the secret, `compact count` the number of parts of the token, and `algorithm name` the algorithm the header names, or `none`.
  - The theorems on these errors state them with their fields: `forkchoiceUpdated_zero_after_transition`, `forkchoiceUpdated_eq_error_iff`, `checkAttributes_eq_error_of_unsupportedFork`, `checkRequestSize_eq_error_iff`, `bodiesByHash_eq_error_iff`, `bodiesByRange_eq_error_iff`, `getBlobsV1_of_fusaka`, `getPayload_eq_error_of_store_eq_none`, `getPayload_eq_error_of_activeFork_ne`, `getPayload_eq_error_of_acceptsGetPayloadFork_eq_false`, `getPayload_eq_error_of_blockValue_ge`, `newPayloadOnChain_of_not_terminal` and `issuedAt_eq_error_of_algorithm_ne`.

- The precompile errors carry the values that their failed check compared, and their message names each value on one line.
  Each code keeps its meaning, and each error fires on the same inputs as before.
  The message of a failed call no longer wraps: `PrecompileError.sha256\n  (Sha256Error.outOfGas 72 71)` becomes `PrecompileError.sha256 (Sha256Error.outOfGas (cost := 72) (gas := 71))`, with each name in full.
  A bare error inside another now prints in parentheses, as Lean's own printer does.
  In Lean, these constructors take arguments:
  - `AltBn128Error.invalidFieldElement value`, the coordinate at or above `p`, and `notOnCurve point` and `notInSubgroup point`, the bytes of the point read from the call data, with zeros past its end;
  - `Bls12381Error.invalidPadding padding`, the 16 bytes in front of the field element, `invalidFieldElement value`, and `notOnCurve point` and `notInSubgroup point`, the unpadded bytes of the point;
  - `PointEvaluationError.versionedHashMismatch expected actual`, the hash of the commitment and the hash of the call, `invalidCommitment commitment`, `invalidFieldElement value`, the value of `z` or `y`, and `invalidProof proof`.
  `PointEvaluationError.invalidTrustedSetup`, `proofRejected` and `Bls12381Error.notASquare` stay bare: the first is a constant, the second a verdict of the pairing check, and the third excluded by RFC 9380.
  `bytesToG1_invalidFieldElement` names the rejected coordinate in its error.

- The AES-GCM, ChaCha20-Poly1305 and ERC-2334 path errors carry the lengths and values that their failed check compared.
  Codes are unchanged; each message now ends with these values, and a failed tag comparison still carries nothing.
  - `Aes.Gcm.Error.tagLength declared actual` carries the declared tag length and the length of the tag, in bytes.
  - `Aes.Gcm.Error.shortTag`, `ivLength`, `textLength` and `aadLength` carry the length that failed, in bytes.
  - `ChaCha20Poly1305Error.counterExhausted counter length` carries the first block counter and the text length in bytes; the AEAD starts at the counter 1.
  - `ChaCha20Poly1305Error.aadTooLong length` carries the length of the additional data, in bytes.
  - `KeyPath.KeyPathError.invalidRoot root` carries the text before the first `/`, and `tooShort count` the number of segments after `m`.
  - `Gcm.checkLengths_shortTag`, `Gcm.encrypt_shortTag`, `Gcm.decrypt_shortTag` and `ChaCha20Poly1305.crypt_eq_error_of_counter_exhausted` state the error with its fields.
  - `Aes.Gcm.Error.code_injective` now concludes that two errors with one code share a constructor, `e₁.ctorIdx = e₂.ctorIdx`, as the KZG and secp256k1 forms do.

- The DER and e2store errors carry the values that their failed check compared.
  Codes are unchanged, and each error fires on the same inputs as before.
  - `Der.Error.truncated needed available` carries a lower bound on the bytes a value needs, exact once its length is read, and the bytes of the input.
  - `Der.Error.tag expected actual` carries the tag read, and the tag the reader expects, or `none` when no single tag is expected.
  - `Der.Error.length first` carries the first length octet, and `trailing count` the bytes left after the value.
  - `Der.Error.value` keeps no field: the content belongs to the caller, and the reader tracks no position in it.
  - `E2store.E2storeError.truncatedHeader offset available` and `truncatedData offset length available` carry the position of the record, the announced length of its data, and the size of the input.
  - `reservedNotZero first second` carries the two reserved bytes, `dataTooLong length` the length of the data, `noVersion type` the type of the first record, `versionData index` the position of the first Version record with data, and `indexSize size` the size of the index data.
  - `Der.validate_eq_error_tag` concludes `.tag none value.tag`.

- The errors of attestations, deposits, exits, withdrawals, BLS changes, the sync aggregate and the historical lists carry the values that their check compared.
  `TransitionError.wrongAttestationSource` holds the epoch and root of the source, then those of the justified checkpoint.
  `invalidAttestation` holds the slot of the attestation and the number of validators its indexed form names.
  `invalidDepositProof` holds the deposit index, the root of the deposit data and the deposit root.
  `invalidExitSignature` and `invalidBlsChangeSignature` hold the validator index and the signing root.
  `wrongWithdrawals` holds the first position at which the withdrawals differ, then the length of the payload's list and of the expected one.
  `invalidSyncAggregate` holds the slot of the signed block root, the number of signers and the signing root.
  `invalidSyncCommitteeKey` holds the key that fails to decode or fails key validation, and `unknownSyncCommitteeMember` the key that no validator holds.
  `tooManyPendingAttestations` holds the count and the limit; `registryFull`, `historicalRootsFull` and `historicalSummariesFull` hold the limit.
  The codes do not change.
  `appendHistoricalRoot_eq_error_iff`, `processHistoricalRootsUpdate_eq_error_iff` and `processHistoricalSummariesUpdate_eq_error_iff` state the limit in the error.

- `DirectSafety.same_epoch_histories` is removed, because nothing reads it.
  `DirectSafety.view_same_epoch` replaces it: pass the two quorum calls as `.inl` quorums of the realized views.
  `DirectSafety.accountable_justified_unique_terminal` covers its one use, in `accountable_justified_unique`.

- The transaction, inclusion and network-form errors carry the values that their failed check compared.
  Each code keeps its meaning, and each error fires on the same inputs as before.
  The messages of transaction and inclusion errors name each value, as `(name := value)`, with hashes and addresses in hex.
  For example, `nonceTooLow 3 1` becomes `nonceTooLow (expected := 3) (nonce := 1)`, and `insufficientGas 21000 0` becomes `insufficientGas (needed := 21000) (gas := 0)`.
  In Lean, these constructors take arguments:
  - `Transactions.TransactionError.nonceOverflow nonce`, the nonce of the transaction, or of the sender when a simulation skips the nonce check;
  - `Transactions.TransactionError.priorityFeeGreaterThanMaxFee priorityFee maxFee`;
  - `Transactions.TransactionError.invalidBlobVersionedHash index hash`, the first versioned hash with the wrong version;
  - `Transactions.InclusionError.senderNotEoa sender`;
  - `Transactions.NetworkError.versionedHashMismatch index expected actual`, the first commitment whose hash `expected` is not the versioned hash `actual`.
  `emptyTransaction`, `noBlobData` and `emptyAuthorizationList` stay bare, since each fires on an empty input.
  `invalidSignature` stays bare: it fires on a bad `v`, a bad y parity, `r` or `s` out of range, or a signature that recovers no key, and the transaction holds each of these values.
  `NetworkError.proofRejected` stays bare: the batch check of the proofs gives only a verdict.
  `checkSender_of_skipNonce` states the nonce `2^64 - 1` in its error.

- The TLS codec, TLS handshake, TLS crypto and libp2p TLS certificate errors carry the values their failed check compared.
  Each error fires on the same inputs as before, and codes are unchanged; each message now shows these values.
  - `Quic.Tls.Wire.Error.truncated` carries the bytes needed and available, `trailing` the count of bytes left, `duplicateExtension` the repeated extension type, and `messageType` the handshake type.
  - `Quic.Tls.Handshake.Error.missingExtension` and `unsupportedExtension` carry the extension type.
  - `Quic.Tls.Crypto.Error.group` carries the NamedGroup, and `signatureScheme` the SignatureScheme.
  - `Libp2p.Tls.TlsCertError.validity` carries the time and the validity bounds, `chain` the certificate count, and `duplicateExtension` and `criticalExtension` the OID bytes.
  - `Libp2p.Tls.authenticate_single`, `authenticate_empty`, `authenticateCertificate_validity`, `authenticate_validity` and `signedKey_critical`, and `Quic.Tls.encodeExtensions_duplicate`, state the fields of the error.
  - The new `Quic.Tls.repeatedKind`, `Libp2p.Tls.firstRepeated` and `Libp2p.Tls.criticalOid` compute these fields, and `repeatedKind_spec`, `firstRepeated_some` and `criticalOid_spec` show that each names a real repeated type, repeated OID or critical OID when its check fails.

- The QUIC integer, wire and packet protection errors carry the values their failed check compared.
  Each error fires on the same inputs as before, and codes are unchanged; each message now shows these values.
  - `Quic.Varint.VarintError.truncated` and `Quic.Wire.Error.truncated` carry the bytes needed and available.
  - `Quic.Wire.Error.connectionIdLength` carries the length and the maximum, `fixedBit` and `reservedBits` the first byte, and `version` the version.
  - `Quic.Wire.Error.packetNumber` carries the truncated number, its width in bytes and the expected number, and `protocolViolation` the frame type.
  - `Quic.Protection.Error.sample` carries the packet number offset and the packet size, `tagLength` the tag size, and `connectionId` the length of the original destination connection ID.
  - `Quic.Varint.decodeList_nil`, `decodeList_truncated`, `decode_empty`, `decode_truncated`, `decodeList_error_iff`, `decode_error_iff` and `Quic.Protection.sample_eq_error_of_short` state the fields of the error.

- The ENR, discv4 and discv5 errors carry the values their failed check compared.
  Each error fires on the same inputs as before, and codes are unchanged; each message now shows these values.
  - `Enr.EnrError.tooFewItems` carries the item count, and `unknownScheme` the value of the `id` pair.
  - The ENR messages of `repeatedKey`, `unsortedKeys` and `unknownScheme` show the keys and the scheme in hex.
  - `Discv4.Discv4Error.hashMismatch` carries the stored hash and the Keccak-256 hash of the bytes after it.
  - `Discv5.PacketError.protocolId` carries the first eight unmasked header bytes, `headerTruncated` the header bytes needed and available, `authdata` the flag and the authdata size, and `whoareyouMessage` the message size.
  - `Discv5.MessageError.fields` also carries the field count, and `invalid` the message type.
  - `Discv4.decode_hashMismatch` states both hashes of the error it returns.

- In Lean, the errors of era files, protocol bounds, light client update chunks, validator duties and proposer steps carry the values that their check compared, and their codes keep their meaning.
  - `EraError.noState` and `noStateIndex` take the type of the record that the check read, or `none` when the group ends; `stateIndex` takes the number of entries, the position the first one points at and the position of the state.
  - `EraError.genesisBlocks` takes the number of block records and whether an index of blocks is present, `noBlockIndex` the era, and `blockIndexRange` the first slot and the entries of the index, then those the era expects.
  - `BoundsError.notAtFork` and `topicNotAtFork` take the protocol or topic name and the fork, and `noRequest` the protocol; their messages do not change.
  - `ChunkError.truncated` takes the offset of the chunk, the length it needs and the length left, and `digestMismatch` also takes the expected digest.
  - `ValidatorDutyError.noMessages` takes the slot and the block root of the message to aggregate, and `pendingPayloadStatus` the slot of the vote and of the head block.
  - `ProposerError.noCommittee` takes the data of the aggregate.

  `attestationDataIndex_of_glamsterdam_of_ne` states the fields of `pendingPayloadStatus`.
  New `ToString` instances of `ValidatorDutyError`, `ProposerError` and `BoundsError` write each error with its values.
  The Python `ValidatorDutyError` and `ProposerError` carry that text in place of "validator duty failed with code N" and "proposer step failed with code N", such as "epoch 2 is after 1, the last epoch whose committees are known".

- The block, ommer and proof-of-work errors carry the values that their failed check compared.
  Each code keeps its meaning, and each error fires on the same inputs as before.
  The message of each error names each value, as `(name := value)`, and writes each hash, address and byte string in hex.
  It stays on one line, so `header invalid: EthLib.Execution.Blocks.BlockError.gasUsedAboveLimit` becomes `header invalid: EthLib.Execution.Blocks.BlockError.gasUsedAboveLimit (gasUsed := 30000001) (gasLimit := 30000000)`.
  The values that the errors already carried get names too: `wrongBaseFee 7 8` becomes `wrongBaseFee (expected := 7) (actual := 8)`.
  In Lean, these constructors of `Blocks.BlockError` take arguments:
  - `gasUsedAboveLimit gasUsed gasLimit`, `invalidGasLimit gasLimit parentGasLimit` and `timestampNotAfterParent timestamp parentTimestamp`;
  - `wrongNumber expected actual`, `extraDataTooLong size`, `nonzeroDifficulty difficulty`, `nonzeroNonce nonce` and `wrongOmmersHash ommersHash`;
  - `wrongParentHash expected actual`, whose expected hash is `none` only for a parent at a later fork than the header whose header has no RLP form;
  - `parentBeforeLondon parentFork`, `wrongFork active fork`, `ommersAfterParis count` and `wrongDaoExtraData extraData`;
  - `wrongTransactionsRoot`, `wrongStateRoot`, `wrongReceiptRoot`, `wrongBloom` and `wrongRequestsHash`, each with the header's value `expected` and the body's value `actual`;
  - `wrongWithdrawalsRoot` and `wrongBlockAccessListHash`, whose body value is an `Option`.
  `genesisNumber` and `noParent` stay bare: the number of the first is always 0, and the second fires on an empty recent chain.
  These constructors of `Blocks.OmmerError` take arguments:
  - `wrongOmmersHash expected actual`, `numberOutOfRange number blockNumber`, `parentMissing number` and `tooManyOmmers count`;
  - `duplicateOmmer hash`, `ommerInChain hash`, `ommerAlreadyIncluded hash`, `wrongAge hash age`, `parentNotRecent hash parentHash` and `siblingOfBlock hash`, each with the hash of the ommer;
  - `wrongDaoExtraData extraData`.
  `Blocks.PowError.wrongMixDigest expected actual` holds the mix digest of Ethash and that of the header, and `Blocks.PowError.resultAboveTarget result target` holds the result and the target.
  `buildPayload_eq_error_of_activeFork_ne` names the active fork and the fork of the build in its error.
  `Blocks.constructorFormat` moves to `EthLib.Execution.constructorFormat`, and `Transactions.Exports.oneLine` to `Blocks.Exports.oneLine`.

- In Lean, the errors of the fork choice, of weak subjectivity and of custody carry the values that their check compared, and their codes keep their meaning.
  - `ForkChoiceError.anchorStateMismatch` takes the state root of the anchor block and the root of the anchor state.
  - `futureBlock`, `attestationNotYetDue`, `ptcVoteNotCurrent`, `futureInclusionList` and `inclusionListTooOld` also take the current slot.
  - `blockNotAfterFinalized` also takes the first slot of the finalized epoch, and `targetEpochNotRecent` the current epoch.
  - `targetEpochMismatch` also takes the epoch of the slot, `targetNotCheckpointBlock` the root of the checkpoint block, and `terminalBlockHashNotActive` the activation epoch.
  - `futureVote` also takes the slots of the attestation and of the block, `notPreviousSlot` and `dependentBlockTooLate` the two slots they compared.
  - `invalidIndexedAttestation` takes the attestation data, and `notSlashable` the data of both attestations.
  - `invalidPayloadAttestation` and `invalidInclusionListSignature` take the validator index and the slot.
  - `invalidInclusionListSize` also takes the limit, and `emptyInclusionListTransaction` the position of the first empty transaction.
  - `WeakSubjectivityError.blockRootMismatch` takes the checkpoint root and the root that the state holds.
  - `CustodyError.outOfFuel` takes the number of groups found and the number asked for.

  `getForkchoiceStore_mismatch` and `validateTargetEpochAgainstCurrentTime_eq` state the fields of the error.
  New `ToString` instances of `ForkChoiceError` and `WeakSubjectivityError` write each error with its values.
  The Python `ForkChoiceError` and `WeakSubjectivityError` carry that text in place of the Lean `Repr` of the error, such as "fork choice: block slot 9 is after the current slot 8".

- The SSZ decoding errors carry the values that their failed check compared.
  Codes and rejection reasons are unchanged; the message `EthLib.Serialization.Ssz.Err.<name>` now ends with these values, in constructor order.
  - `Ssz.Err.offsetUnordered offset next` carries an offset and the smaller offset after it.
  - `Ssz.Err.offsetPastScope offset scope` carries the offset and the bytes of the budget.
  - `Ssz.Err.offsetUnaligned offset` and `offsetBelowTable offset` carry the first offset.
  - `Ssz.Err.truncated needed available` carries the end of the first field of the fixed part that overruns the budget, and the bytes of the budget.
  - `Ssz.Err.paddingBits byte` carries the last byte, whose bits above the last declared one are set.

- In Lean, the errors of the Builder API carry the values that their check compared, and their codes and rule names keep their meaning.
  - `ValidateBidError`: `inactiveBuilder` takes the builder index; `wrongSlot`, `wrongFeeRecipient`, `wrongParentRoot` and `wrongPrevRandao` take the expected value, then the value of the bid.
    `wrongParentHash` takes the parent hash of the bid, then the two hashes it may equal; `incompatibleGasLimit` takes the parent's gas limit, the bid's and the target; `cannotCoverBid` takes the builder index and the value.
  - `BidError`: `wrongParentHash` and `wrongFeeRecipient` take the expected value, then the header's; `badSignature` takes the builder key.
  - `RegistrationError`: `unknownValidator` and `badSignature` take the validator key, and `notEligible` the key and the current epoch.
    `clockOverflow` takes the clock and the lookahead, `tooFarInFuture` the timestamp, the clock and the lookahead, and `olderThanPrevious` the timestamp and the kept one.
  - `UnblindError.headerMismatch` takes the block hash of the blinded header, then that of the payload.

  `validateBid_zero_value` now states that no `cannotCoverBid` error, whatever its fields, comes from a bid of value zero.
  `processRegistration_exited` and `BlindedBeaconBlockBody.unblind_eq_headerMismatch_iff` state the fields of the error.

- The Noise, libp2p identity, multistream, gossip topic and subnet, and req/resp errors carry the values their failed check compared.
  Codes are unchanged; each message now shows these values.
  - `NoiseError.wrongPhase` carries the role and the number of messages handled, `truncated` the bytes needed and available, `messageTooLong` the size, and `frameLength` the declared and actual lengths.
  - `Libp2p.IdentityError.peerId` carries the first two bytes of the peer ID, or fewer when it is shorter.
  - `Multistream.MultistreamError.missingNewline` carries the last counted byte.
  - `Gossip.TopicError.forkDigest` carries the nine characters after `/eth2/`, or fewer where the string ends, and `name` the name.
  - `Gossip.SubnetError.epochOverflow` carries the epoch and the node offset, and `subnetOverflow` the two operands of the sum or product.
  - `ReqResp.ReqRespError.contextTruncated` carries the context bytes needed and available.
  - The req/resp messages of a varint or a framing error now end with the inner error.

- The secp256k1, secp256r1 and KZG errors carry the public values that their failed check compared.
  Codes are unchanged; each message now ends with these values.
  - `Secp256k1Error.coordinateTooLarge value` and `Secp256r1Error.coordinateTooLarge value` carry the coordinate, written as 32 bytes of hex in the message.
  - `Secp256k1Error.scalarOutOfRange value` carries the signature integer, `r` or `s`, written the same way; `r` is checked first.
  - `KzgError.commitmentIndexOutOfBounds index count` carries the first index past the list and the number of commitments.
  - `KzgError.cellIndexOutOfBounds index` carries the first cell index of 128 or more.
  - `KzgError.indicesNotAscending previous next` carries the first pair of neighbours whose second index is not larger.
  - `KzgError.notEnoughCells count` and `tooManyCells count` carry the number of cells given.
  - `KzgError.duplicateCommitments index` carries the position of the first commitment that repeats an earlier one.
  - The KZG theorems on these failures take the found index, as `find? … = some index`, in place of `any … = true`, and conclude the error with its fields.
  - `Base.hexNat width value` writes a number in hex behind `0x`, padded to `width` digits and never cut, for these messages.
  - `Base.any_eq_true_of_find?_eq_some` turns the found value back into the `any` that the definitions test.
  - Secret values stay out of the errors: `zeroPrivateKey`, `privateKeyTooLarge`, `unrecoverableNonce` and `noNonce` keep no fields.

- The Snappy, varint and protobuf errors carry the values their failed check compared.
  Codes are unchanged; each message now ends with these values, in constructor order.
  - `SnappyError.literalPastEnd` and `copyPastEnd` carry the bytes needed and the bytes left.
  - `SnappyError.copyOffsetZero` carries the output position of the copy.
  - `SnappyError.copyOffsetTooLarge` also carries the bytes written so far, after the offset.
  - `Snappy.FrameError.missingStreamIdentifier` carries the type of the first chunk, or `none` for an empty stream.
  - `Snappy.FrameError.headerTruncated` carries the bytes left, and `chunkPastEnd` the declared length and the bytes left.
  - `Snappy.FrameError.badStreamIdentifier` and `checksumTruncated` carry the length of the chunk data.
  - `Varint.VarintError.trailingBytes` carries the count of extra bytes, `overflow` the value, and `nonMinimal` the encoding length.
  - `Uvarint.UvarintError.tooLarge` carries the value.
  - `Protobuf.ProtobufError.truncated` carries the bytes needed and the bytes left.
  - A nested error now starts on a new line of the message when the longer message no longer fits one line.

- In Lean, `Base.ArithError.underflow` carries its operands, `underflow minuend subtrahend`, so a failed subtraction names the two values it compared.
  `Base.Uint64.subChecked a b` fails with `.underflow a b`.
  `overflow` and `divisionByZero` keep no fields.

- In Lean, `Base.Base64.Base64Error` names where the decoder stopped, counting the characters of the text from 0.
  `invalidChar position c` adds the position of the character, `invalidLength length` carries the length of the text, and `nonZeroPadBits position c` carries the last character and its position.
  `Base64.readSextet` takes the position of its character, and `Base64.decodeList` the position of its first character, as a new first argument; `Base64.decode` starts at 0.
  The ENR text decoder starts after the four characters of `enr:`, so its positions count the whole text.
  The lemmas `readSextet_encodeSextet`, `decodeList_encodeList`, `encodeSextet_of_readSextet` and `encodeList_decodeList` hold at every starting position, an implicit argument.

- In Lean, the errors of the light client carry the values that their check compared.
  Nineteen constructors of `LightClientError` gain fields, and their codes keep their meaning.
  - `invalidHeader` takes the slot of the header, and `unexpectedFinalizedHeader` the slot of the finalized header.
  - `untrustedHeader` takes the trusted root and the root of the header.
  - `invalidCurrentSyncCommitteeBranch`, `invalidFinalityBranch` and `invalidNextSyncCommitteeBranch` take the generalized index and the state root.
  - `tooFewParticipants` takes the count of signers and the minimum.
  - `slotsOutOfOrder` takes the current, signature, attested and finalized slots.
  - `unknownSignaturePeriod` takes the signature period, the store period and whether the store knows the next committee.
  - `irrelevantUpdate` takes the attested slot and the finalized slot of the store.
  - `unexpectedNextSyncCommittee` takes the aggregate key of the committee, and `conflictingNextSyncCommittee` the aggregate keys of the store's committee and the update's.
  - `invalidSignature` takes the signing root.
  - `finalizedPeriodMismatch` takes the finalized period and the store period.
  - `slotOverflow` takes the finalized slot and the timeout.
  - `beforeAltair` takes the epoch of the state and the Altair epoch, and `stateNotAtBlock` the slot of the state and of its latest block header.
  - `stateNotOfBlock` takes the block root of the state and the root it must equal, and `finalizedNotOfState` the finalized root of the state and the root of the given block.

  The new `ToString` instance of `LightClientError` writes each error with its values, such as "expected trusted block root 0x…, got header root 0x…".
  The Python `LightClientError` carries that message after "light client: ", in place of the Lean name of the constructor.

- The errors of the block header, the RANDAO reveal, the vote on the deposit contract, the slashings, the block signature and the state root carry the values that their check compared.
  `TransitionError.wrongParent` and `wrongStateRoot` hold the root of the block, then the root that the state gives.
  `invalidRandaoReveal` holds the proposer and the epoch, and `tooManyEth1Votes` the number of votes and the limit.
  `headerSlotsDiffer` and `headerProposersDiffer` hold the value of each header, and `sameHeaders` the slot and the proposer.
  `invalidHeaderSignature` holds the proposer and the signing root, and `invalidBlockSignature` the proposer and the slot.
  `notSlashableData` holds the source and target epochs of both attestations, `invalidIndexedAttestation` the position of the attestation, 1 or 2, and `noneSlashed` the number of validators in both.
  The message of a transition error is on one line and writes each root in hex behind `0x`, as in `EthLib.Consensus.TransitionError.wrongParent 0x00… 0x6a…`.
  A fork choice error that wraps a transition error writes it on one line too.
  The codes do not change.
  `processRandao_ne_invalidRandaoReveal` states that the step fails with an invalid reveal for no proposer and no epoch.

- In Lean, every node of a Merkle tree has a `Merkle.Position`, its level and its index, and the tree passes positions instead of a level and an index.
  The node hash has type `Position → α → α → m α`; it had type `Nat → Nat → α → α → m α`, with the level first.
  `Merkle.node hash leaves ⟨level, j⟩`, `Merkle.siblings hash leaves p n`, `Merkle.ordered p` and `Merkle.climb hash p current siblings` take a position; `Merkle.root` and `Merkle.path` keep their arguments.
  `Merkle.node hash leaves level j` becomes `Merkle.node hash leaves ⟨level, j⟩`, and the recursion on the level is `Merkle.node.go`.
  A position names its `parent`, `sibling`, `left` and `right` children and its `ancestor` `k` levels up, and `EthLib.Cryptography.Proofs.Merkle.Position` proves how they relate.
  `Merkle.div_two_div_pow` moves to that module, under the same name.
  The searches `Merkle.findCollision`, `Merkle.findSecondPreimage` and `Merkle.climbPairs` take the starting position instead of a level and an index.
  `Merkle.Collision` and `Merkle.SecondPreimage` hold one `position` field, the position of the node they attack, instead of a level and an index.
  `Merkle.findCollision_valid` concludes `c.position = p.ancestor (k + 1)` in place of the level and index equations.
  `Merkle.SecondPreimage.Valid` also requires the position to be above the leaves, where the node has children.
  `Merkle.findSecondPreimage_valid` states that this node is a strict ancestor of the starting position, with `Position.IsAncestor`.
  In the random oracle model, `Merkle.RandomOracle.NodeInput R` is `Position × R × R`, so the domain of the node oracle changes.
  `Merkle.RandomOracle.nodeHash` and `Merkle.RandomOracle.queryNode` take a position.
  The agreement hypotheses of `Merkle.node_congr`, `path_congr` and `climb_congr`, and of the XMSS and SPHINCS+ lemmas built on them, quantify over positions.
  The query lemmas of `EthLib.Cryptography.Proofs.QueryAvoidance` take a position and a node hash of a position.
  The node hashes of XMSS, SPHINCS+, FORS and the VRF take a position and compute the same bytes.
  The XMSS, SPHINCS+ and FORS nodes and the SSZ climb still take a level or height and an index, and build the position.
  Lemmas about climbs from a leaf state its positions as `(⟨0, j⟩ : Position).ancestor n` and its `sibling`, `left` and `right`, in place of `⟨n, j / 2 ^ n⟩`.
  `Position.ancestor_mk_zero` and the `_mk` lemmas of the position module convert between the two forms.
  `XmssSecurity.Concrete.CacheReplay.div_pow_succ` is removed; `Merkle.div_pow_div_two` states the same fact.
  To migrate a node hash, read `p.level` and `p.index` where it read the level and the index.

- In Lean, ten general lemmas that [#2647](https://github.com/ethereum/EthLib/pull/2647) made public move into the namespaces of the objects they describe ([#2648](https://github.com/ethereum/EthLib/issues/2648)).
  Statements are unchanged; use the new names.
  - `active_of_mem_voters` becomes `Store.active_of_mem_voters`.
  - `slot_mem_range_of_voteOrigin` becomes `Store.slot_mem_range_of_voteOrigin`.
  - `exists_voteOrigin_of_mem_supporters` and `previousBlockSlot_le_previousCurrentSlot` become `Store.ForwardReachableWith.exists_voteOrigin_of_mem_supporters` and `Store.ForwardReachableWith.previousBlockSlot_le_previousCurrentSlot`.
  - `data_eq_of_signed_of_target_epoch`, `latest_slot_floor_of_signed_rank`, `mem_supportersOf_of_latest_signed`, `latest_eq_of_rank_eq`, `notSlashed_checkpointState` and `previousSlot_le_of_time_le` get the prefix `Execution.`.

- In Lean, `Store.isAncestor_of_same_blocks` no longer takes the hypothesis that the receiver holds the ancestor ([#2648](https://github.com/ethereum/EthLib/issues/2648)).
  Remove the `targetKnown` argument, which came after `sourceKnown`.
  The walk from the tip in the receiver reaches the ancestor, so the conclusion is unchanged.

- In Lean, the theorems of the `Toolchain` proof modules move to sub-namespaces, and the theorems that repeat them are removed ([#2627](https://github.com/ethereum/EthLib/issues/2627)).
  `Base.Toolchain.mkObj_eq`, `isNull_eq`, the `isNull` theorem of each constructor, and `getArr?_eq`, `getStr?_eq`, `getNat?_eq`, `getBool?_eq` and `getObjVal?_eq` move to `Base.Toolchain.Json`.
  `Base.Toolchain.compare_eq` becomes `Base.Toolchain.String.compare_eq`, and `filterM_eq`, `filterAuxM_nil` and `filterAuxM_cons` move to `Base.Toolchain.List`.
  `EthLib.Base.Proofs.Toolchain.Repr` is removed; import `EthLib.Base.Proofs.Nat` and use `Base.digitChar_eq` in place of `Base.Toolchain.digitChar_eq`.
  `Serialization.JsonRpc.isNull_str` and `isNull_arr` are removed; use `Base.Toolchain.Json.isNull_str` and `isNull_arr`.
  `Tls13.size_toUTF8` is removed; use `String.toUTF8_eq_toByteArray` and `String.size_toByteArray`.
  Statements are unchanged.
  The `isNull` theorems on `Json.null`, `bool`, `str`, `arr`, `obj` and `mkObj` are now `@[simp]` rules, so `simp` can close goals that it left open before.
  Each entry of `scripts/check_layers_baseline.txt` now starts with the label of the rule that it allows.

- In Lean, the Python conversion laws and properties move from `EthLib.Base.Exports.Proofs.PyValue` to `EthLib.Base.Proofs.Exports.PyValue` ([#2630](https://github.com/ethereum/EthLib/issues/2630)).
  Update imports for `pyExport_items` and the hexadecimal conversion theorems; their statements are unchanged.
  `EthLib.Base.Exports.PyValue` imports the law instances at compile time, and `pyExport` keeps the same law constraints.
  The Python extension links only runtime dependencies and preserves C exports and runtime initializers as public native symbols.
  The linker hides EthLib's compile-time and legacy initializers and discards their unused sections.
  C callers that initialize the extension through an `initialize_EthLib_*` symbol must use the corresponding `runtime_initialize_EthLib_*` symbol or import the Python module.

- In Lean, the honest-duty supporter and head theorems use `VotesInSlots` for one complete epoch, including their accountable companions.
  For `Execution.mem_supportersOf_of_duty_epoch` and its accountable companion, pass the scoped votes after the epoch and slot binders, before `beginOk`.
  For `Execution.isAncestor_getHead_of_duty_epoch` and its accountable companion, include the scoped votes inside the `margin` existential, after the time bounds and before the stake inequality.
  For `Execution.exists_voteAt_of_duty_interval`, bind `begin`, `last` and `slot` before the scoped votes, and supply `beginTime` and `endTime` after `fits`.
  `VotesInSlots` couples `VoteAt` and `VoteCommittees` on the same witness; the latter requires the committee check only after successful target-cache reads.
  Conclusions and the existing unbounded `Votes` definition are unchanged.

- In Lean, the compressed encoding of a point of `G1` has its 48 bytes in its type ([#2189](https://github.com/ethereum/EthLib/issues/2189)).
  `G1.compress` and `G1.infinityBytes` are a `Vector UInt8 48`, and `G1.uncompress`, `G1.keyValidatePoint` and `G1.keyValidate` take one.
  A caller that holds bytes of another length reads them with `exactBytes? 48`, and rejects `none` as decompression did.
  `exactBytes?` moves from the BLS exports to `EthLib.Base`.
  `exactBytes?_packBytes`, `packBytes_of_exactBytes?`, `packBytes_mk_data`, `packBytes_set` and `getElem_eq_get!_packBytes` are new in `EthLib.Base`.
  `G1.size_compress` and `keyValidatePoint_size_ne` are removed, since the type states the length.
  `G1.uncompress_ok_cases` no longer states the size.
  It and `uncompress_eq_zero_or` take a vector and read the flags in its first byte.
  `uncompress_ok_cases_bytes` and `uncompress_eq_zero_or_bytes` are new, and state their facts on the bytes of the input.
  `G1.compress_uncompress`, `uncompress_injective`, `uncompress_valid`, `keyValidatePoint_eq_ok_iff`, `exists_keyValidatePoint_of_isOk`, `exists_mul_generator_of_keyValidatePoint` and `Security.exists_decodeKey_of_uncompress` take the encoding as a vector.
  `G1.compress_congr` and `Kzg.compress_eq_of_toPoint_eq` keep their meaning, and now equate vectors.
  `TrustedSetup.decodeG1` and `TrustedSetup.decodeG2` decode one point of a setup, and `TrustedSetup.decodeG1_eq_ok` relates the first to decompression.
  `TrustedSetup.ofBytes_g1Monomial_mem`, `SetupLagrange.coords_of_encodes`, `SetupLagrange.ofBytes_getElem` and `SetupTorsion.modulus_smul_eq_zero` state their facts through `decodeG1`.
  `Kzg.uncompress_G1_POINT_AT_INFINITY` and `validateKzgG1Point_eq_ok_iff` pass the 48 bytes to decompression with no conversion to bytes.
  `Signatures.keyMessagePair` is the pair of one key and one message in the core aggregate verification.
  `coreVerify_iff` takes the key as a vector, and `packBytes_pointToPubkey` and `packBytes_skToPk` become `pointToPubkey_eq` and `skToPk_eq`.
  `coreVerify_of_represents`, `pointToPubkey_bytes`, `pkBytes_eq`, `skToPk_bytes` and `Security.G1Sub.encode_eq_compress` state the key as the bytes of the compressed point, `packBytes (G1.compress P)`.
  `Security.G1Sub.encode_def` is new, and states the encoding in the same form.
  `Signatures.addPubkeyPoint_invalidPubkey` validates the key with no conversion to bytes, and `fastAggregateVerify_rogue` states the keys with `skToPk`.
  `EpochDraws.keys`, `EpochDrawsEnd.keys`, `SyncDrawable.keys`, `UpgradeDraws` and `UpgradeDrawsEnd` validate each key as a vector.
  So do the hypotheses of `getNextSyncCommittee_ok`, `processEpoch_total_of_altair_of_lt_electra`, `processEpoch_total_of_electra` and `runHypotheses_of_quiet_altair`, and the conclusion of `witnessKey_valid`.
  No C export or Python function changes.

- In Lean, `EthLib.Execution.Exports.Proofs.Evm` and `EthLib.Execution.Exports.Proofs.Trie` move to `EthLib.Execution.Proofs.Exports.Evm` and `EthLib.Execution.Proofs.Exports.Trie` ([#2630](https://github.com/ethereum/EthLib/issues/2630)).
  Declaration names and statements are unchanged; update the imports.
  Consumers that received these theorems through an `Exports` root must import the relevant proof module or `EthLib.Execution.Proofs`.

- In Lean, `Evm.Call.TransferLog` becomes `Evm.TransferLog`, and the XMSS security modules `XmssSecurity.Scan.*` move to `XmssSecurity.Proof.Scan.*` ([#2629](https://github.com/ethereum/EthLib/pull/2629)).
  The import checker now finds a cycle between directories through imports at any depth, and these moves break the two such cycles that remained.
  Declaration names, namespaces and statements are unchanged; update the imports.

- In Lean, specification modules keep only the theorems that their definitions and instances need, plus persistent `@[simp]` rules ([#2628](https://github.com/ethereum/EthLib/pull/2628)).
  55 theorems move to the matching `Proofs` modules.
  In Base, two move from `Base.BigEndian` to `Base.Proofs.BigEndian`, five from `Base.Except` to `Base.Proofs.Except`, and one from `Base.Hex` to `Base.Proofs.Hex`.
  In Cryptography, twelve move from `Cryptography.Montgomery` to `Cryptography.Proofs.Montgomery.Core`, and one each from `Hash.Scrypt` and `Sphincs.Tree` to `Proofs.Hash.Scrypt` and `Proofs.Sphincs.Tree`.
  The XMSS and SPHINCS+ constants follow: ten move from `Xmss.Constants` to `Proofs.Xmss.Constants`, and twenty-one from `Sphincs.Constants` to `Proofs.Sphincs.Constants`.
  In Execution, one moves from `Evm.Step` to `Proofs.Evm.Step`, and in Serialization, one from `Ssz.Typed.Rooted` to `Proofs.Ssz.Typed.Rooted`.
  The SSZ export proofs `EthLib.Serialization.Exports.Proofs.Ssz` become `EthLib.Serialization.Proofs.Exports.Ssz`, and `EthLib.Serialization.Exports` no longer imports them.
  Declaration names and statements are unchanged; add the `Proofs` imports.

- Fork-choice replay returns a nonempty list of handler outcomes for each input step ([#2622](https://github.com/ethereum/EthLib/pull/2622)).
  An admitted block's first outcome reports admission; the rest report its attestations and attester slashings, in order.
  Carried operations run only for an admitted block, so a rejected block gives one outcome, its error.
  Each successful handler commits independently, and a failed carried operation does not stop later calls.
  An invalid payload verdict applies its removal after the step, even a rejected one, and after the carried operations of an admitted block.
  Other inputs have one outcome.
  This changes `fork_choice`, `forkChoice`, `replayForkChoice` and `replayForkChoiceConfirming`.
  Every export that takes fork-choice steps replays blocks this way.
  Callers must inspect each nested outcome, not treat the input as one atomic operation.
  The public `runForkChoiceStep` block branch now performs bare admission only; its type is unchanged.
  `Store.onBlockWithVotes` and its nine wrapper-only lemmas are removed; call the spec handlers separately.

- In Lean, `Models.Network.Handles.block` calls `Store.onBlock` without processing carried operations ([#2622](https://github.com/ethereum/EthLib/pull/2622)).
  The `blockAttestation` and `blockAttesterSlashing` constructors process them separately.
  Each requires the enclosing signed block in the view and its root among the blocks of the receiving store, so carried operations run only for an admitted block.
  Update case analyses of `Handles` to cover both constructors and their two new premises.
  This changes `forkChoice` executions and `UpToDate`, and transitively `Prompt` and `VoteAt`, even where their signatures are unchanged.
  `BlocksAdmitted` requires only bare `onBlock` success, with its other conditions unchanged.

- In Lean, modules move so that no two directories of a layer import each other ([#2617](https://github.com/ethereum/EthLib/pull/2617)).
  In Execution, `Evm.Call.Delegation`, `Evm.Machine.Errors`, `Blocks.Log` and `Fees.BlobGas` become `Evm.Delegation`, `Evm.Errors`, `Evm.Log` and `Transactions.BlobGas`.
  In Serialization, `Ssz.Codec.Error` becomes `Ssz.Error`, and the proof modules `Proofs.Ssz.Type.Bounds`, `DefaultLaws` and `FitsLaws` move to `Proofs.Ssz.Codec`.
  In Consensus, the proof module `Models.Network.ForkChoice` becomes `Proofs.ForkChoiceNetworkModel`.
  In Cryptography, the XMSS `Unforgeability` modules move to `Security.XmssSecurity`, with `Statement` renamed `ConcreteStatement`, and the SPHINCS+ security modules regroup under `Forgery`, `GraphView`, `HiddenOracle`, `PreparedRun`, `RefinedForgery`, `ScanSigner` and `SmallBudget`.
  Declaration names, namespaces and statements are unchanged; update the imports.

- The QUIC and TLS codecs use packed byte arrays for byte strings, as [Shared types](ARCHITECTURE.md#shared-types) requires ([#2616](https://github.com/ethereum/EthLib/pull/2616)).
  In Lean, packet-header fields, frame payloads, TLS byte fields and transcripts use `ByteArray` in place of `List UInt8`.
  `Varint`, `Packet`, `Frame` and TLS `encode` and `decode` use `ByteArray` at their byte boundaries.
  Use `.size` for a byte length and `.data.toList` only when calling the internal list readers.
  In Python, these fields use `bytes` in place of `list[int]`; convert an existing byte list with `bytes(value)` and write an empty byte string as `b""`.
  Collections of messages, extensions, key shares and ALPN protocol names remain lists.
  Encoded wire bytes and rejection codes are unchanged.

- In Lean, the proof modules `FastConfirmationCommittees`, `FastConfirmationConfirmedRoot`, `FastConfirmationIndicators`, `FastConfirmationSets` and `FastConfirmationSupporters` move under `EthLib.Consensus.Proofs.ForkChoice.FastConfirmation` as `Committees`, `ConfirmedRoot`, `Indicators`, `Sets` and `Supporters` ([#2566](https://github.com/ethereum/EthLib/pull/2566)).
  The declarations of the former `FastConfirmation` module move to `FastConfirmation.Basic`, and importing `FastConfirmation` still provides them and all five leaves.
  Declaration namespaces and statements are unchanged.

- `ssz.get_generalized_index` names a field of a container only by its name ([#2480](https://github.com/ethereum/EthLib/issues/2480)).
  A position given for a field is refused with the error for an unknown field.
  In addition, a path takes `__active_fields__` and `__selector__`, the mixed-in nodes of a progressive container and of a union.

- In Python, `consensus.api_post` and `consensus.api_gossip_event` return the data of each event as its JSON text, instead of the parsed value ([#2515](https://github.com/ethereum/EthLib/pull/2515)).
  This is the `data` field of the Beacon API event stream, and the form that the fork choice events already return.
  A caller that needs the value applies `json.loads` to that text.

- In Lean, the SSZ exports read a Python value directly, without writing it as JSON first ([#2475](https://github.com/ethereum/EthLib/issues/2475)).
  In Lean, `valueOfJson` becomes `valueOf`, `jsonOfValue` and `jsonOfValues` become `pyOfValue` and `pyOfValues`, and `descOf`, `tagged`, `optionalNat`, `pair` and `readValue` take a `PyValue`.
  Bytes given as `bytes` are taken as they are, instead of being written as hex and read back.
  Nothing breaks in Python: every input gives the same result or the same error as before.

- In Lean, the shuffle, custody, keystore and discv5 callers of SHA-256 keep the digest as a `Vector UInt8 32` ([#2189](https://github.com/ethereum/EthLib/issues/2189)).
  `Shuffle.bucketBits` and `Keystore.passwordChecksum` return one, and `Shuffle.bitAt` and `DataAvailability.firstUInt64` take one.
  A caller that needs the bytes applies `packBytes`, and `Sha256.packBytes_hash32` gives back the byte-array digest.
  The keystore checksum theorems compare the checksum with `store.checksum` directly, and `checksumVector` is removed: use `passwordChecksum`.
  Nothing breaks in Python.

- The execution RPC answers `eth_simulateV1` with its simulated blocks ([#2108](https://github.com/ethereum/EthLib/issues/2108)).
  The results of the calls are not yet in the blocks.
  In Lean, `fillHeader`, `outputChecks_fillHeader` and `runBody_fillHeader` move from `EthLib.Engine` to `EthLib.Execution.Blocks`, and `SimulateChoices` gains `gasCap`.
  Nothing breaks in Python.

- In Lean, the block environment gains the field `blobGasPrice` ([#2108](https://github.com/ethereum/EthLib/issues/2108)).
  A simulation sets the base fee per blob gas with it, and its default `none` keeps the price of the excess blob gas.
  Supply that field in positional constructors, or use structure notation with its default.
  The checks and the run of a transaction, and the simulation overrides of a body, take optional lifted rules.
  A simulation can skip the nonce check and lift the gas caps of EIP-8037 with them.
  The sender check gains a flag for the nonce check.
  Nothing breaks in Python.

- In Lean, the transaction environment gains the field `precompiles` ([#2108](https://github.com/ethereum/EthLib/issues/2108)).
  It gives the address of the precompile that a call to each address runs.
  Its default `some` keeps each precompile at its own address, so a real block is unchanged.
  Supply that field in positional constructors, or use structure notation with its default.
  The checks of a transaction, its run and the body of a block take optional simulation overrides.
  A simulation can give the sender in place of the signature, and that sender may have code.
  The sender check gains a flag for that case.
  Nothing breaks in Python.

- The execution RPC checks the requests of `eth_simulateV1` before their blocks run ([#2107](https://github.com/ethereum/EthLib/issues/2107)).
  In Lean, `call_unknown` requires the method name to differ from `eth_simulateV1`.
  Nothing breaks in Python: `rpc.apply_overrides` gives the state root after the account overrides of one block.

- The execution RPC serves `eth_getBlockAccessList` and `debug_getRawBlockAccessList` ([#2106](https://github.com/ethereum/EthLib/issues/2106)).
  In Lean, `BlockRecord` gains the optional field `accessList` for the retained list.
  Supply that field in positional constructors, or use structure notation with its `none` default.
  `Follows` requires each retained list to equal the execution builder's list.
  `call_unknown` requires the method name to differ from both access-list method names.
  Nothing breaks in Python: `rpc.serve` takes the new optional argument `pruned_access_lists` for block numbers whose lists are unavailable.
  `rpc.encode_block_access_list` encodes a JSON list as its EIP-7928 RLP bytes.

- In Lean, `Frame` gains the field `slashed`, after `pubkeysDistinct` ([#1451](https://github.com/ethereum/EthLib/issues/1451)).
  A validator slashed before a step, at a registry position, is slashed after it at the same position.
  A proof that builds a `Frame` with an anonymous constructor adds that field.
  `frame_setValidatorAt_of_whole`, `frame_setValidator_of_whole` and `frame_setValidator` take a new premise `old.slashed = true → validator.slashed = true` after the proof of the key.
  A caller passes `id` when the new validator copies the flag of the old one, and `fun _ => rfl` when it is slashed.
  `initiateValidatorExit_balances_eq_and_pendingConsolidations_eq` moves to `Consensus/Proofs/Transition/PendingConsolidations.lean`, which `BalanceDrift.lean` imports publicly.

- In Lean, the results on slashed flags state them at each position of the registry, through `slashedFlagAt state position`, the read `(state.validators.data[position]?).map (·.slashed)` ([#2187](https://github.com/ethereum/EthLib/issues/2187)).
  From Gloas the registry has no limit in its type, so a position may lie beyond every `ValidatorIndex`.
  A proof whose goal spells out the read unfolds the name first, as in `simp only [slashedFlagAt] at h`.
  `slashedFlag_initiateValidatorExit` is renamed `slashedFlagAt_initiateValidatorExit`, and it takes a `position : Nat` in place of an index.
  The second conjunct of `slashValidator_slashedFlag` holds at each position other than `slashedIndex.toNat`.
  A caller that read either at an index `i` reads it at `i.toNat`.
  The new `slashedFlag_eq_of_slashed` turns equal flags there into equal values of `slashedFlag` at `i`.
  `slashIfSlashable_ok` and `foldlM_slashIfSlashable` gain a last conjunct: no slashed flag changes at a position other than that of their index, or that none of their indices names.
  A pattern that takes them apart needs a fourth component.
  `UpgradeFrame` gains the field `slashed`, since each upgrade keeps every slashed flag.
  `ElectraKept` gains the same conjunct, so a pattern that takes it apart needs a fourth component too.
  `UpgradeFrame.trans_blockFrame` takes the new premise `slashed`: the steps after the upgrade keep every slashed flag.
  A block frame alone may slash, so it cannot give the field.
  Compose the block frames of the steps first, and pass their slashed flags once.
  `slashedFlagAt_processProposerSlashing` and `slashedFlagAt_processAttesterSlashing` state that a slashing changes flags only at the positions that it names.
  `slashedFlagAt_foldlM` states the same for a fold of such steps.
  `slashed_setValidatorAt` is renamed `slashedFlagAt_setValidatorAt`.
  `foldlM_ok_invariant_of_mem` moves to `Base/Proofs/MapM.lean`, in the namespace `EthLib.Base`.

- `engine_forkchoiceUpdated` checks that the most recent block of proof of work on the chain of the head is terminal, as step 3 of the method and step 2 of payload validation of Paris require.
  A head whose chain fails the check is `INVALID`, with the zero hash, and the head does not change.
  Once the known finalized block is a payload of the tree, a zero safe or finalized hash gives `-38002`.
  The latest valid hash of an invalid head is zero when its latest valid block is of proof of work.
  In Lean, `KnownPayload` has the new field `powTotalDifficulty`, `none` for a payload, so its anonymous constructor takes a fifth value.
  `forkchoiceUpdated` takes a `TransitionConfiguration` first, and `forkchoiceUpdatedCall` takes one after the chain configuration.
  `forkchoiceUpdated_valid`, `forkchoiceUpdated_of_belowFinalized`, `forkchoiceUpdated_valid_none_iff`, `forkchoiceUpdated_of_invalid`, `forkchoiceUpdated_of_onChain` and `forkchoiceUpdated_eq_error_iff` state the terminal block check.
  `forkchoiceUpdated_valid`, `forkchoiceUpdated_of_onChain` and `forkchoiceUpdated_eq_error_iff` also state the rule on zero hashes, and `forkchoiceUpdated_of_invalid` answers `latestValidHash` in place of `latestValid`.
  In Python, a block of the tree of `engine.forkchoice_updated` may carry `totalDifficulty` and `parentTotalDifficulty`.
  The function takes the required keyword-only argument `terminal_total_difficulty`, as `engine.new_payload_on_chain` does.
  A tree with no block of proof of work passes the check whatever that value, which must be below `2^256`.
  The native `engine_forkchoice_updated` takes that value after the finalized block.
- `engine_newPayload` on a chain checks that a parent of proof of work is a terminal block, as step 2 of payload validation of Paris requires.
  A parent that fails the check makes the payload `INVALID`, with the zero hash and the new reason code 407.
  In Lean, `PayloadError` has the new constructor `invalidTerminalBlock`, with that code.
  `newPayloadOnChain` takes two new arguments before the chain: a `TransitionConfiguration`, and the total difficulty of the last block of the chain.
  Its theorems take both values, and `newPayloadOnChain_of_stateTransition_ok`, `newPayloadOnChain_of_stateTransition_error` and `newPayloadOnChain_of_buildPayload` take the hypothesis that the parent passes the check.
  In Python, `engine.new_payload_on_chain` takes the required keyword-only arguments `terminal_total_difficulty` and `total_difficulty`, and the native `engine_new_payload_on_chain` takes them after the recent blocks.
  A last block from Paris on passes the check, so then any total difficulty, and any terminal total difficulty below `2^256`, do.
- In Lean, the bound on the extra data of an Engine payload is the named constant `Execution.Blocks.MAX_EXTRA_DATA_BYTES`, in place of the literal `32`.
  The statements of `anyPayload_executionPayloadJson`, `payloadV4_executionPayloadV4Json`, `payloadOfBlock_extraData` and `newPayloadParams_json` change only by that name, and so do `payloadOfBlock` and `anyPayload`.
  The constant is `32`, so a proof that used `omega` on the bound first unfolds it, as in `simp only [MAX_EXTRA_DATA_BYTES]; omega`.
- In Lean, `EpochFrameLaws` now extends `EpochStepLaws`, which holds every law except those for a new validator and for the queue of pending deposits.
  The theorems that need neither law moved from the `EpochFrameLaws` namespace to the `EpochStepLaws` namespace, with the same statements, and they now take the smaller structure.
  Dot notation on a value of either structure still finds them; a full name such as `EpochFrameLaws.processSyncAggregate` becomes `EpochStepLaws.processSyncAggregate`.
- In Lean, `processEpoch_split_of_lt_altair` moved from the `EpochFrameLaws` namespace to the `EpochStepLaws` namespace, with the same statement, and it now takes the smaller structure.
  Dot notation on an `EpochFrameLaws` value still finds it.
  A call by the full name `EpochFrameLaws.processEpoch_split_of_lt_altair laws` becomes `EpochStepLaws.processEpoch_split_of_lt_altair laws.toEpochStepLaws`.
- In Lean, the JSON readers and writers of the base types moved from `EthLib.Engine.Json` to `EthLib.Serialization.JsonRpc`, with their theorems.
  They are `hexValue`, `hexDigits`, `bytesOf`, `bytes`, `fixed`, `address`, `quantity`, `bytesMax`, `uint64`, `paramsArray`, `array`, `fields`, `hasExactly`, `field`, `dataJson`, `quantityJson`, `listJson` and `optionJson`.
  Their namespace is now `EthLib.Serialization.JsonRpc`.
  The readers among them return `Read`, an alias of `Except String`, in place of `Except EngineError`, and reject an input with a reason.
  An Engine decoding lifts that reason to `EngineError.invalidParams`, through `Engine.Json.lift` and its `MonadLift` instance, so every Engine decoder returns what it returned before.
  `withdrawal` and `withdrawalJson`, with their theorems, moved to `EthLib.Execution.Rpc`.
  The Python bindings are unchanged.

- In Lean, `DirectSafety.EnoughStake run high` requires the stake floor only at epoch calls whose current epoch is at most `high + 1`.
  The floor reaches one epoch past the finalized epoch of `b` in `accountable_safety`, and one epoch past `j.epoch` in the other three direct safety endpoints.
  Move `j` (and `k` for `accountable_justified_unique`) before the stake premises.
  An existing unbounded floor proof adapts as `fun call _ => oldEnough call`.
  Pass a target-epoch bound as the new `within` argument of `quorum_count`.
  Remove the `starts` argument from `accountable_safety` and `accountable_safety_justified`, but keep it for `accountable_justified_unique`.
  `conflict` and `ordered` imply the removed bound on the slot of `x`, so the theorems cover the same runs as before.
  The drift horizon in the conclusion of `accountable_safety` is the finalized epoch of `b`, not the larger of the two finalized epochs; `ordered` makes them equal.

- In Lean, the direct safety endpoints bound the unslashed active stake at `x`, `unslashedKeys x.state`, in place of `activeKeys x.state` ([#2187](https://github.com/ethereum/EthLib/issues/2187)).
  `Accountable` takes the shared prefix and the two tails, `shared left right`, in place of the two full runs, and `accountableKeys` takes them in place of the two full runs and the reference state.
  Slashing evidence counts only in the tails; double votes still count over the full runs, and proposer slashings in the tails still count.
  `accountableKeys` keeps only the unslashed keys active at `x`.
  `recentKeys` keeps only unslashed keys, `referenceLoss` sums over `unslashedKeys x`, and `referenceGain` subtracts the support of `unslashedKeys x`.
  So `boundaryStake`, and through it `stateDrift` and `derivedDrift`, count only unslashed recent stake.
  `Run.slashed_evidence` holds for a run from any state, with no `genesis` argument, and concludes `SlashedAt x.state v.pubkey ∨ run.SlashingEvidence v.pubkey`.
  `SlashedAt` names the predicate that `referenceLoss` stated inline before.
  `verifiedConflict_of_accountable` takes `shared left right` and concludes `VerifiedConflict (shared.append left) (shared.append right) key`.
  Pass `shared left right` where a caller passed `shared.append left`, `shared.append right` and `x`.
  `DirectSafety.accountable_safety_justified_terminal` and `Store.Reachable.finalized_ancestor_or_accountable` change the same way: their stake alternative bounds the unslashed active stake, at `x` or at the anchor state, by `accountableKeys` of the shared prefix and the two tails.
  The new Lean declarations are `DirectSafety.SlashedAt`, `DirectSafety.unslashedKeys`, `DirectSafety.EpochCall.pubkeysDistinct` and `Run.pubkeysDistinct`.
  `Run.pubkeysDistinct` gives distinct keys at the end of a run from genesis; `EpochCall.pubkeysDistinct`, `view_quorum_count` and `view_voters_recent` read it.

- In Lean, `DirectSafety.HashEvidence objects` is stated through the searches `findMessageCollision` and the new `findZeroRoot`, in place of a bounded existential ([#2187](https://github.com/ethereum/EthLib/issues/2187)).
  No C export or Python function changes, and every theorem that mentions `HashEvidence` keeps its statement.
  `hashEvidence_iff` proves that the new body is equivalent to the old one, for every list of objects and with no hypothesis.
  `findZeroRoot_valid` and `findZeroRoot_eq_none_iff` say what the new search returns and when it fails.
  The two bodies are not definitionally equal.
  A proof that unfolds `HashEvidence` to take it apart first rewrites with `hashEvidence_iff`, or applies `hashEvidence_iff.mp`.
  A proof that builds the evidence as an `Or` of the old form applies `hashEvidence_iff.mpr`.

- In Lean, `DirectSafety.slashingLimits` counts only the indices that are slashable at the operation.
  It still reads every index with `getValidator`, so its errors are unchanged.
  It then keeps the validators for which `isSlashableValidator` holds at the current epoch, the test of `slashIfSlashable`.
  An attester slashing pays nothing for an index that is already slashed, so its limits no longer count one.
  So every value derived from it can only decrease.
  These are the `creditLimit` and `debitLimit` of the `.slashings` events, and through `fundingCredit (.slashings)` the values `activeStakeWindow`, `consolidationRate` and the right side of `departure_charges_le_funded_window`.
  `residualCredit` and `sourceDrift` read the same limits, so they can only decrease too.
  A call on one proposer that is not slashable now gives zero limits.
  The replay of a successful proposer slashing is unchanged, since `processProposerSlashing` requires the proposer to be slashable.
  Every theorem statement is unchanged.

- In Lean, the four rules by which one justification step finalizes a checkpoint have one definition, `FinalizationStepRule state after checkpoint` ([#2187](https://github.com/ethereum/EthLib/issues/2187)).
  The bits come from the state after the step, the epoch and the justified checkpoints from the state before it.
  `weighJustificationAndFinalization_finalized` states its second disjunct as `FinalizationStepRule state after after.finalizedCheckpoint`, with the same unfolded body.
  `DirectSafety.FinalizationRule call checkpoint` is `FinalizationStepRule call.cached call.weighed checkpoint`, with the same unfolded body.
  A proof that took either apart by name first unfolds `FinalizationStepRule`.
  No C export or Python function changes.

- `verify_kzg_proof` checks its inputs in the order of EIP-4844: the commitment, `z`, `y`, then the proof.
  When more than one input is invalid, the first in that order gives the error.
  Before, it checked the proof second, so an input with an invalid `z` and an invalid proof raised the error of the proof.
  It now raises the error of `z`.
  The verdicts are unchanged, and so are the errors of an input with at most one invalid argument.

- In Lean, `verifyBlobKzgProof_binding` states its hypotheses as EIP-4844 converts the commitment and the proof.
  It takes the raw bytes, the values that `bytesToKzgCommitment` and `bytesToKzgProof` return, and the points that `uncompressG1` decodes from them.
  A caller that holds `validateKzgG1Point b = .ok C` gets the two new hypotheses from `bytesToKzgCommitment_of_validateKzgG1Point` and `uncompressG1_of_validateKzgG1Point`.
  The same holds for the proof, with `bytesToKzgProof_of_validateKzgG1Point`.
  The C exports and the Python functions are unchanged.

- Along a chain from genesis, the public keys of the validators stay a prefix and stay distinct ([#1421](https://github.com/ethereum/EthLib/issues/1421)).
  No C export or Python function changes.
  In Lean, `Frame` and `UpgradeFrame` gain the fields `pubkeysPrefix` and `pubkeysDistinct`.
  They bring back the key-keeping fact that [#1950](https://github.com/ethereum/EthLib/pull/1950) removed for [#1908](https://github.com/ethereum/EthLib/issues/1908), where it was named `KeysKept`.
  `validatorKeys` lists the keys of the registry and `PubkeysDistinct` says that they have no repeat.
  `validatorKeys_prefix_and_distinct_of_chainSteps` states, for a run of steps, that the keys of its first state are a prefix of the keys of its last state.
  It also states that distinct keys stay distinct.
  `validatorKeys_prefix_and_distinct_of_genesis_chainSteps` states both along a chain from genesis.
  `frame_addValidatorToRegistry` takes a proof that the key is not in the registry, and `EpochFrameLaws.addValidatorToRegistry` takes it too.
  `frame_setValidatorAt_of_whole`, `frame_setValidator_of_whole`, `EpochFrameLaws.setValidator` and the `setValidatorAt` field of `EpochFrameLaws` take the old validator and a proof that the state holds it at that position.
  They also take a proof that the new validator keeps the key of the old one.
  `frame_setValidator`, `EpochFrameLaws.setValidator_of_sameBalance` and `EpochFrameLaws.setValidatorAt_of_sameBalance` take the proof of the key.
  `applyPendingDeposit_cases` decomposes a pending deposit.
  `addValidatorToRegistry_slot` states that adding a validator keeps the slot.

- In Lean, the gossip message ID has its length in its type.
  `Gossip.messageId` returns `Vector UInt8 20` in place of a `ByteArray`.
  A caller that needs a `ByteArray` takes `Base.packBytes (messageId fork topic data)`.
  `messageId_size` is removed, since the type states the length.
  `messageId_of_ok` and `messageId_of_error` state the ID as `(Sha256.hash32 input).take 20`.
  The new `packBytes_messageId_of_ok` and `packBytes_messageId_of_error` state their former equations, through `Base.packBytes`.
  The C export `eth_gossip_message_id` and the Python `gossip.message_id` are unchanged.

- Slashing-protection imports use EIP-3076's minimal strategy ([#1963](https://github.com/ethereum/EthLib/issues/1963)).
  Import compacts both the held record and the file: each key keeps its greatest block slot and its greatest source and target epochs, taken independently, without signing roots.
  So a repeat of any message held before the import is refused, and so is a block at or before the slot limit, or a vote with a source before the source limit or a target at or before the target limit.
  The keys of the record come out in byte order.
  The JSON format and the C and Python signatures are unchanged.

- A checkpoint of a fork-choice store comes from the anchor, a held state or its pull-up ([#1423](https://github.com/ethereum/EthLib/issues/1423)).
  No C export or Python function changes.
  In Lean, `Store.Reachable.justified_origins` and `Store.Reachable.finalized_origins` state this for a reachable store.
  In the new module `Consensus.Proofs.ForkChoice.CheckpointAncestry`, `Store.Reachable.finalized_ancestor_or_accountable` gives three cases for the finalized checkpoint of the store.
  It is at or before the anchor epoch, or it is on the chain of the justified checkpoint at the first slot of its epoch.
  Otherwise two runs from the anchor to held states of the store bound the accountable stake, or show hash evidence.
  It asks that every block was imported with the setting of the signature checks of the run from genesis, as `Store.BlockStatesFromParents`, which `Store.ForwardReachableWith.blockStatesFromParents` gives.
  The drift of its bound counts from the anchor, so the bound loosens as the justified epoch moves away from the anchor epoch.
  `DirectSafety.TerminalView` reads the checkpoints of the last state of a run, or of one justification step on it, as fork choice runs it.
  `DirectSafety.accountable_safety_justified_terminal` states direct accountable safety for two such views, and like the theorems it extends it asks no bound on the fork of either run.
  `DirectSafety.accountable_safety_justified` is its case without a step, and its statement is unchanged.
  The other new Lean declarations are `TerminalView.state`, `TerminalView.enough`, `TerminalQuorum`, `TerminalQuorum.source`, `TerminalQuorum.voters`, `TerminalQuorum.currentEpoch_le`, `ViewQuorum`, `ViewQuorum.source`, `ViewQuorum.target`, `ViewQuorum.voters`, `ViewQuorum.state`, `ViewQuorum.eq_inl_of_realized`, `view_field_crossing`, `view_finalized_quorums`, `view_quorum_attestations`, `view_quorum_count`, `view_quorum_target_binding`, `view_conflicting_fields_quorums`, `view_voters_recent`, `checkpoint_binding_prefixes` and `hashObjects_append_subset`, all in `DirectSafety`, and `Store.ancestorRoots_of_parent`, `Store.updateCheckpoints_unrealizedJustifications` and `Store.updateUnrealizedCheckpoints_unrealizedJustifications`.
  The new `Store.SameCheckpoints` says that two stores have the same justified, finalized, unrealized justified and unrealized finalized checkpoints.
  `Store.SameCheckpoints.refl`, `.justified`, `.finalized`, `.unrealizedJustified` and `.unrealizedFinalized` read it; a caller that names these projections does not depend on the order of the four checkpoints.
  `Store.storeTargetCheckpointState_frame`, `Store.onAttestation_frame`, `Store.onAttesterSlashing_frame`, `Store.recordBlockTimeliness_frame` and `Store.updateProposerBoostRoot_frame` end with two new conjuncts.
  They state `Store.SameCheckpoints` of the store and the result, and that the unrealized justifications are unchanged.
  `Store.onTickPerSlot_frame` ends with a new conjunct: a store `moved`, the store itself or `updateCheckpoints` with its unrealized checkpoints, has `Store.SameCheckpoints` with the result, and the unrealized justifications are unchanged.
  `Store.computePulledUpTip_frame` ends with a new conjunct: the held state of the tip and the result of its justification and finalization.
  The conjunct also gives a store `moved` with `Store.SameCheckpoints` of the result, built from that result, and the unrealized justifications with that result's current justified checkpoint added for the tip.
  A pattern that destructures the four checkpoints destructures them in one nested pattern.
  A caller that destructures one of these seven results adds one pattern, and only if its last pattern named the old last conjunct.
  A pattern that ends in `-` needs no change.
  A projection of the old last conjunct gains `.1`.
  So `.2.2` of `Store.onAttestation_frame` and `Store.onAttesterSlashing_frame` becomes `.2.2.1`, and `.2.2.2.2` of `Store.onTickPerSlot_frame` becomes `.2.2.2.2.1`.
  The `.2.2.2` of the other four frames becomes `.2.2.2.1`.
  The new `Store.catchUp_preserves` states that catch-up keeps each property of the store that every tick within a slot keeps.
  It composes preservation over the individual tick steps.
  `Store.catchUp_frame`, `Store.catchUp_ordered` and the catch-up step of `Store.onTick_checkpointStates_latestMessages` now read it, with unchanged statements.
  The new `Store.onTick_ok` splits a tick into the slot of its time, the catch-up to that slot and one tick within it.
  `Store.onTick_frame`, `Store.getCurrentSlot_onTick`, `Store.onTick_ordered`, `Store.onTick_checkpointStates_latestMessages` and `Store.exists_getCurrentSlot_onTick_ge` now read it, with unchanged statements.
  The new `Store.Reachable.linked_of_unknown` gives the links of a reachable store whose anchor parent is unknown, and `Store.Reachable.parentsBelow` keeps its statement.

- The theorem that a block leaves its header as the latest block header holds at every fork ([#2061](https://github.com/ethereum/EthLib/issues/2061)).
  In Lean, `latestBlockHeader_processBlock` drops its `gloas` argument, and its conclusion is unchanged.
  Callers remove that argument.

- The cumulative churn bounds also hold for idle queues ([#1451](https://github.com/ethereum/EthLib/issues/1451)).
  In Lean, `churnQueue_foldlM_le` drops its `first` argument, and `computeExitEpochAndUpdateChurn_foldlM_le` and `computeConsolidationEpochAndUpdateChurn_foldlM_le` drop their `open_` argument.
  Callers remove that argument.
  The exact `_spend` equalities keep it.
- A req/resp payload now fails when bytes follow the chunk that completes its declared length.
  A reader must reject any bytes that remain after it has read the declared number of SSZ bytes.
  The decoder read the whole Snappy stream.
  So it accepted chunks after the one that completes the length, if they add no bytes: padding, reserved skippable chunks, a second stream identifier or an empty data chunk.
  With a declared length of 0, the reader now reads the stream identifier alone, so any chunk after it fails too.
  `reqresp.decode_payload` and `reqresp.decode_response_chunk` raise `ReqRespError` with the message "N bytes follow the last chunk of the payload", and the C exports return the new error code 10.
  In Lean, `decodePayload` reads the stream with the new `Snappy.readFrames`, which stops at the chunk that completes the declared length and returns the bytes after it.
  `Snappy.readChunks` is its chunk loop, and the new module `Networking.Proofs.Snappy.Read` proves their properties.
  `ReqRespError` gains the constructor `trailingBytes`.
  The last conjunct of `decodePayload_ok` and `decodePayload_eq_ok_iff` is now `Snappy.readFrames … = .ok (d.data.toList, [])` in place of `Snappy.decodeFrames … = .ok d`.
  `decodeFramesList_of_readFrames` gives the list form of the old conjunct, and the new `decodePayload_append_ne_ok` proves that bytes appended to a payload that decodes make it fail.
- The leanXMSS signing lemmas over a map of monads now derive, from the monad laws, that the map keeps `map` ([#1385](https://github.com/ethereum/EthLib/issues/1385#issuecomment-6722640861)).
  `findCodeword_map_monad`, `otsSign_map_monad`, `signLayer_map_monad` and `signDerived_map_monad` require `LawfulMonad` instances for both monads instead of an explicit `map_map` argument.
  Drop that argument at each call.
  `Sphincs.Unforgeability.map_monad_map` moves to `HashSig.map_monad_map`, so leanXMSS and leanSPHINCS share one proof that such a map keeps `map`.
- From Gloas, the discount for empty slots of the fast confirmation rule also counts the votes for the pending node of the parent ([#1368](https://github.com/ethereum/EthLib/issues/1368), [#1458](https://github.com/ethereum/EthLib/issues/1458)).
  A parent has three nodes from Gloas: a pending one, and a full and an empty one for the two answers on its payload.
  The discount counted only the votes for the full or the empty node that the block builds on.
  It counts the votes for that node and for the pending node, and the votes for the other of the two stay out.
  A vote cast in the slot of the block it names supports the pending node of that block.
  A member of the committees of the empty slots can hold such a vote for the parent, and the discount missed it.
  Before Gloas the parent has only its pending node, and the discount keeps its value.
  No signature of a C export or Python function changes.
  From Gloas the threshold can be lower, so a `fast_confirmation` step of `fork_choice` can confirm a block sooner.
  In Lean, `Store.getNodeSupportBetweenSlots` takes a list of nodes in place of a node, and counts a vote for any of them.
  `getNodeSupportBetweenSlots_le` takes that list too.
- The block supply bound and the Glamsterdam equality now follow from the exact block supply equation ([#1902](https://github.com/ethereum/EthLib/issues/1902)).
  No C export or Python function changes.
  In Lean, `supply_systemCall`, `supply_systemCall_join`, `supply_startSystemCalls`, `supply_blockRequests` and `applyTransactions_supply` are gone from `EthLib.Execution.Proofs.Blocks.Supply`.
  The new `SystemCallBurns.total_eq_zero_of_glamsterdam`, `StartSystemCallsBurns.total_eq_zero_of_glamsterdam`, `TransactionsBurns.total_eq_zero_of_glamsterdam`, `RequestsBurns.total_eq_zero_of_glamsterdam`, `BlockRequestsBurns.total_eq_zero_of_glamsterdam` and `BodyBurns.total_eq_zero_of_glamsterdam` in `EthLib.Execution.Proofs.Blocks.Burn` prove that the certified losses are 0 from Glamsterdam.
  `withdrawnWei`, `rewardWei`, `createdWei`, `burnedWei` and the supply lemmas of the DAO transfer, the withdrawals and the rewards move to `EthLib.Execution.Proofs.Blocks.Burn`, with the same names.
  `EthLib.Execution.Proofs.Blocks.Burn` no longer imports `EthLib.Execution.Proofs.Blocks.Supply`, so import the latter for `headerBurnedWei`, the `applyBody_supply` theorems and the `stateTransition_supply` bounds.
- From Gloas, the rewards and penalties and the inactivity updates of an epoch now fail where a registry position of 2^64 or more would become a validator index ([#1883](https://github.com/ethereum/EthLib/issues/1883)).
  The specification builds a `ValidatorIndex` for each position when it applies the deltas, and for each eligible validator when it lists the eligible indices.
  EthLib took such a position modulo 2^64, so it credited the balance, or updated the inactivity score, of another validator.
  Before Gloas the registry stays within its limit, which is below 2^64, so nothing changes there.
  No C export or Python function changes.
  In Lean, `applyDeltas_eq_ok_iff` now reads the balance at the position itself, not at the position modulo 2^64, and adds the condition that the position is below 2^64.
  `applyAllDeltas_balances`, `foldlM_applyAllDeltas_balances` and `processRewardsAndPenalties_balances_of_altair` no longer take a bound on the size of the registry.
- The FFG chain theorems now derive that the block of each justified checkpoint is in the chain of the block of its recent epoch from the order of the roots at consecutive slots, instead of assuming it ([#1420](https://github.com/ethereum/EthLib/issues/1420)).
  No C export or Python function changes.
  In Lean, the field `chain` of `SlackStepBounds` becomes `links`, which asks the map from roots to blocks to keep in order the roots of consecutive slots (`rootLinks`).
  `SlackChainInvariant` gains the field `roots`, a `RootsAbove` fact that the new `FfgRoots.lean` keeps along each chain step.
  The new `ChainRoot` orders the roots by the links of the states that genesis reaches, and `slackJustifiedCheckpoints_chainRoot_of_chainSteps` uses it, so it asks no order hypothesis.
  The new `recentJustified` names the justified checkpoint of a recent epoch, and `RootsAbove.le_of_getBlockRoot` gives the order that justification reads; `RootsAbove.of_chainStep`, `RootsAbove.of_initializeBeaconStateFromEth1` and `toChainRoot` are new too.
  New shared lemmas: `getBlockRootAtSlot_ok_iff`, `getBlockRootAtSlot_exists`, `getBlockRootAtSlot_between` and `getBlockRootAtSlot_congr` (`Accessors.lean`), `advanceSlot_previousJustified`, `processBlock_blockRoots`, `processUpgrades_slot` and `processUpgrades_blockRoots`.
- From Gloas, the pending deposits of an epoch now fail at every deposit they read to a key whose first validator sits at a registry position of 2^64 or more ([#1883](https://github.com/ethereum/EthLib/issues/1883)).
  The specification builds a `ValidatorIndex` from that position before it tests the validator, so it fails there.
  EthLib failed only when it credited such a deposit, and missed the deposit to a validator that exits and is not withdrawn, and the deposit beyond the churn.
  Before Gloas the registry stays within its limit, which is below 2^64, so nothing changes there.
  No C export or Python function changes.
  In Lean, `depositTargetStatus` now returns an `Except AccessorError (Bool × Bool)`.
  The fields `stops`, `used`, `appliedFilter` and `movedFilter` of `PassPendingDepositsFacts`, and `processPendingDeposits_postponed`, test that result.
  The new field `statusOk`, and a new conclusion of `processPendingDeposits_postponed`, say that the status of each deposit read succeeds.
  The new `addValidatorToRegistry_size_lt` says that a new validator joins a registry of fewer than 2^64 validators.
- The FFG theorems on the beacon chain now take their votes from the attestations that blocks apply, instead of from any data that some signature verifies on ([#1888](https://github.com/ethereum/EthLib/issues/1888)).
  Under the BLS checks a verifying signature exists for every data that a registered key can sign, so the old votes did not say who voted.
  No C export or Python function changes.
  In Lean, `SignedVote`, `TargetFlagsSigned` and `PendingSigned` are gone, with their lemmas, `voteFrame_processOperations` and the two `of_stateTransition` lemmas of the flags and the pending attestations.
  The new `attestationVotes` and `blockVotes` name the votes that an attestation and a block cast, and `TargetFlagsVoted` and the new `PendingVoted` take a set of such votes.
  `VoteFrame` drops its configuration, its signature checks and its field `signed`, and `voteFrame_processAttestation` and `voteFrame_processBlock` give the votes of the step by name; the latter takes the preset bound `apart`.
  The slot and upgrade lemmas of the flags and the pending attestations no longer take a bound on the registry.
  The link and slack theorems of `FfgJustification.lean` and `FfgSlack.lean` take the vote set and a hypothesis that the votes of the model hold it, with no slot condition.
  `SlackChainInvariant` drops its configuration, its signature checks and its field `known`, takes the vote set, and uses its votes in the model; `SlackStepHypotheses` replaces `contains` by `applied`, on the new `blockStepVotes`.
  `runVotes` drops its argument `block` and now holds the beacon votes that the block steps of a run cast, so a caller wraps it in `ffgVotes block`.
  `ForkVersionsKnown` is gone with its lemmas, and `initializeBeaconStateFromEth1_target` becomes `JustifiedEarly.of_initializeBeaconStateFromEth1`, which gives only the equal justified checkpoints.
  `TargetFlagAt.of_flagsKeptOrZero` moves to `Upgrade.lean`.
- The theorem that an attestation keeps the registry and the RANDAO mixes now holds at every fork ([#1888](https://github.com/ethereum/EthLib/issues/1888)).
  No C export or Python function changes.
  In Lean, `processAttestation_registry` drops its argument `before : fork < .altair`, so a caller removes it.
- From Gloas, builder deposits, exits and onboarding, ejections, slashing penalties, attestation committee counts and active-validator reads now fail where a position of 2^64 or more would become a 64-bit index ([#1883](https://github.com/ethereum/EthLib/issues/1883)).
  Such a position used to wrap modulo 2^64, so the step read or wrote another validator or builder.
  The registry updates, the slashing penalties, the effective-balance updates and the genesis activations read and write each validator at its plain position, as the specification indexes the registry with a Python integer.
  No C export or Python function changes.
  In Lean, `addBuilderToRegistry` now returns an `Except TransitionError`; bind its result, and pass a successful return to `builderBalanceSum_addBuilderToRegistry`.
  The new `getValidatorAt`, `getBalanceAt` and `BeaconState.setValidatorAt` read and write at a plain position, and `getValidator_eq_getValidatorAt`, `getBalance_eq_getBalanceAt` and `setValidator_eq_setValidatorAt` relate them to the index forms.
  `EpochFrameLaws` replaces its `setValidator` field by a `setValidatorAt` field, and the theorem `EpochFrameLaws.setValidator` gives the index form; `EpochFrameLaws.setValidatorAt_of_sameBalance`, `frame_setValidatorAt_of_whole`, `activeStep_setValidatorAt` and `sameSizes_setValidatorAt` are new.
  `KeysKept`, `Frame.keysKept` and `UpgradeFrame.keysKept` are gone, as no theorem read them ([#1908](https://github.com/ethereum/EthLib/issues/1908)); `advanceSlot_keys` becomes `advanceSlot_kept`, without the key conjunct.
  The setter laws of `EpochFrameLaws` and the frame lemmas of validator writes no longer take a key equality, and the `_of_whole` forms no longer take the old validator.
  `activeKept_processEpoch`, `activeKept_processBlock`, `activeKept_advanceSlot`, `ChainStep.activeKept`, `activeKept_of_chainSteps`, `processBlock_attestationSplit`, `voteFrame_processBlock`, `committeesKept_processBlock`, `committeesKept_advanceSlot`, `RunKept.committeesKept`, `slackJustifiedCheckpoints_chainRoot_of_chainSteps`, `slackFinalized_chainRoot_of_chainSteps` and `processEffectiveBalanceUpdates_effectiveBalance` drop their registry-size argument.
  `SlackStepBounds` drops its field `small`, and the field `RunKept.active` no longer takes a registry bound.
  `getTotalActiveBalance` reads the checked active indices.
  The new `getActiveValidatorIndicesChecked` converts each active position with `ofNatChecked`, as the specification builds each index, and the new `getCommitteeCountPerSlotChecked` also converts their count.
  `getActiveValidatorIndicesChecked_eq_ok_iff` replaces `getActiveValidatorIndices_eq_mapM_ofNatChecked`, and `getTotalActiveBalance_ne_indexOutOfRange` drops its registry bound.
  New lemmas on the checked read: `getActiveValidatorIndicesChecked_ok`, `_of_size_le`, `_of_within`, `_of_attesterShuffle`, `_error` and `_eq_error`, `lt_of_getActiveValidatorIndicesChecked_ok`, `sorted_of_getActiveValidatorIndicesChecked_ok`, `mem_iff_of_getActiveValidatorIndicesChecked_ok` and `ActiveKept.getActiveValidatorIndicesChecked_eq`.
  New lemmas on the checked count: `getCommitteeCountPerSlotChecked_of_within` and `getCommitteeCountPerSlotChecked_ok`; in `Base`, `ofNatChecked_toNat`, `mapM_ofNatChecked_eq_ok_iff` and `mapM_ofNatChecked_error`.
  `getValidatorAt_eq_ok_iff`, `getBalanceAt_eq_ok_iff` and `committeePositions_ne_nil` are new.
  The new `committeeCountOf` gives the committee count for a number of active validators, so the checked count converts the length of the checked list without a second pass over the registry.
  `CommitteesKept.of_seed` also takes the equality of the checked active indices of the two states.
  `proposerCandidates` takes the checked active indices instead of the epoch, and `proposerCandidates_spec` places each candidate among them.
  `getEligibleValidatorIndices_sorted`, `getEligibleValidatorIndices_ok` and `processInactivityUpdates_scores` drop their registry bound: the new `getEligibleValidatorIndices_fits` bounds each eligible position of a successful computation, and the new `validatorPositions_sorted_of_fits` sorts positions under such a bound.
  The new `depositTargetStatus_ne_indexOutOfRange` states that the status of a deposit target never fails on an index, through the new `getElem?_toNat_eq_of_ofNatChecked`.
  `exists_mem_getBeaconCommittee` takes a successful checked active-index read, and `attestationCommitteesSize_of_attesterShuffle` takes a successful checked committee-count read.
  `attestationCommitteesSize_cons` includes that count check on its right side.
- From Gloas, a deposit, a withdrawal or consolidation request, or a sync aggregate now fails where a registry position of 2^64 or more would become a validator index ([#1883](https://github.com/ethereum/EthLib/issues/1883)).
  Such a position used to wrap modulo 2^64, so a deposit at 2^64 validators overwrote validator 0.
  The step now fails with the accessor error `arith overflow`, as the specification fails to build a `ValidatorIndex` there.
  Before Gloas the registry holds at most 2^40 validators, so nothing changes there.
  No C export or Python function changes.
  In Lean, the new `Base.Uint64.ofNatChecked` converts a natural number to a `UInt64`, and fails with an overflow at 2^64 or more.
  `getIndexForNewValidator` now returns an `Except AccessorError ValidatorIndex`, and `queueConsolidation` takes the index of the source in place of its position.
  `addValidatorToRegistry_validators_eq_push`, `addValidatorToRegistry_push`, `activeStep_addValidatorToRegistry` and the deposit theorems of `Proofs.Transition.Operations` and `Proofs.Transition.EpochPending` no longer take a bound on the size of the registry.
  The fields `used`, `appliedFilter` and `movedFilter` of `PassPendingDepositsFacts` no longer take a bound either.
  `frame_queueConsolidation`, `sameSizes_queueConsolidation` and `payloadInputs_queueConsolidation` take the index of the source in place of its position.
- The exact change of the supply of ether across a transaction is now proved at every fork, with the burns of SELFDESTRUCT and the deleted balances as terms fixed by the run ([#1793](https://github.com/ethereum/EthLib/issues/1793)).
  No C export or Python function changes.
  In Lean, the rules of a relation of frames split in two: `OrdinaryStepRules` holds the rules of every write but SELFDESTRUCT, and `StepRules` extends it with the rule of SELFDESTRUCT.
  The lemmas `sameContext`, `refl` and `lift`, and those of SSTORE, TSTORE, the calls, the creations and the instructions that send a message, move from the `StepRules` namespace to `OrdinaryStepRules`.
  So a qualified name changes, while the dot notation on a `StepRules` value still works.
  `OrdinaryStepRules.instruction` takes a proof that the opcode is not SELFDESTRUCT, and `StepRules.instruction` is gone; `StepRules.step` covers every instruction.
  The new `OrdinaryStepRules.step` concludes that a step either runs SELFDESTRUCT, as the new `RunsSelfdestruct` says, or keeps the relation.
  `runTransaction_eq_ok` now concludes `TransactionRun`, a definition that unfolds to the same seven equations, and `TransactionRun.unique` proves that its values are fixed by the transaction and its output.
  The new `processMessage_frame_byKind` runs the induction over messages for any fact about the frame of a call, and `processMessage_rel_byKind` keeps its statement and now follows from it.
- The fork choice now rejects an attestation whose committees are not those of its slot, a step of the safety proof of the fast confirmation rule ([#1458](https://github.com/ethereum/EthLib/issues/1458)).
  It runs the committee check of block processing in the state of the target, with one aggregation bit for each member of the committees.
  Before Electra the index must be below the count of committees of the slot.
  From Electra each index of the committee bits must be below that count, each of those committees must have a bit set, and the index of the attestation must be 0 before Gloas.
  Before, a committee index past that count named a committee of a later slot of the same epoch, or none, so a validator could vote for a slot before its own.
  Gossip validation and block processing already rejected such an attestation.
  The rejection is the fork choice error `transition`, which carries the error of the check, such as `committeeIndexOutOfRange`; a failed shuffle is now reported there too.
  No signature of a C export or Python function changes, but an `attestation` step of `fork_choice` now rejects these attestations, and so does a `block` step that carries one.
- The safety threshold of the fast confirmation rule now fails when the discount for empty slots exceeds the weight of the committees since the parent ([#1832](https://github.com/ethereum/EthLib/issues/1832)).
  It fails with the new fork choice error `supportDiscountAboveMaximum`, of code 53, where it used to return half of what was left, or 0.
  A block at or before the current slot never reaches that error, and a proof shows it.
- The theorems on the four system contracts of EIP-4788, EIP-2935, EIP-7002 and EIP-7251 now hold from Glamsterdam too, with the state gas meter of EIP-8037 ([#1861](https://github.com/ethereum/EthLib/pull/1861)).
  No C export or Python function changes.
  In Lean, each `systemCall_set` and `systemCall_dequeue`, with its `spec_set` or `spec_dequeue`, no longer requires a fork before Glamsterdam.
  The one-counter gas premises of `spec_set` and `spec_dequeue` are multiplied by `storageGasScale fork`, which is 1 before Glamsterdam and 5 from it.
  `RequestQueue.sstore_writes` and `RequestQueue.sstore_then` change the same way, and their continuation must hold with up to 22,100 gas times that factor less.
  The SSTORE rules `sstoreStep_eq`, `sstoreG`, `sstore` and `sstore_of_account` of the EVM logic now hold from Berlin at every fork.
  They charge `sstoreTotalCost`, the price and the state gas of the write, where they charged `sstoreCost`.
  Before Glamsterdam, `sstoreTotalCost_of_lt` turns that charge back into the price.
  `SystemContract.systemCall_of_spec` and `SystemContract.systemCall_of_writesStorage` no longer require a fork before Glamsterdam, and take a proof that the code passes `SupportedCode` from Glamsterdam.
- Each fork upgrade now gives one upgrade frame, and the invariant across the upgrade follows from it ([#1841](https://github.com/ethereum/EthLib/pull/1841) and [#1851](https://github.com/ethereum/EthLib/pull/1851)).
  `UpgradeFrame` now also keeps the finalized checkpoint, and it carries the balance count and the exit order of the validators.
  So a caller that builds one supplies the three new fields, and `UpgradeFrame.of_carried` takes the finalized checkpoint and the number of balances as new premises.
  `UpgradeFrame`, its constructors, `UpgradeFrame.invariant` and the frame of each upgrade are in `EthLib.Consensus.Proofs.Transition.Upgrade`, and `upgradeFrame_upgradeNext` is in `EthLib.Consensus.Proofs.Transition.ForkBoundary`.
  `upgradeFrame_carryFields` no longer takes a proof that the fork is at least Altair.
  `Invariant.of_carried` is gone; `UpgradeFrame.invariant` replaces it.
  No statement of an invariant theorem changes, and no C export or Python function changes.
- The fast confirmation rule now weighs the committees of a range of slots exactly, in place of an average per slot ([#1828](https://github.com/ethereum/EthLib/issues/1828)).
  Each active member of the committees counts once, by its effective balance in the source of balances, and a range with a whole epoch still weighs the total active balance.
  The average did not bound a given committee, so the rule could confirm a block that an attack then reorgs.
  The rule can now confirm fewer blocks, or more, than before, and some pinned fast confirmation vectors expect the old answers.
  `estimateCommitteeWeightBetweenSlots`, `adjustCommitteeWeightEstimateToEnsureSafety` and `COMMITTEE_WEIGHT_ESTIMATION_ADJUSTMENT_FACTOR` are gone; the new `Store.computeCommitteeWeightBetweenSlots` replaces them, and takes the head and the source of balances.
  `Store.computeCommitteeWeightAndMembers` also returns the members it reads, and `Store.getEquivocationScoreOf` weighs the equivocators of a given set.
  No C export or Python function changes.
- A contract creation now fails at an address with non-empty storage, at every fork, as [EIP-7610](https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7610.md#specification) asks ([#1823](https://github.com/ethereum/EthLib/issues/1823)).
  Before, such a creation wiped the storage and ran the init code.
  It now fails exactly like a creation at an address with code or a nonce, as [EIP-684](https://eips.ethereum.org/EIPS/eip-684#specification) asks: a creation transaction ends with `addressCollision`, and CREATE or CREATE2 takes the gas of the message and pushes 0.
  So a block with such a creation can now have another gas used, another state root, or be rejected.
  From Glamsterdam, CREATE or CREATE2 that collides gets back the state gas of the new account that it paid, as [EIP-8037](https://eips.ethereum.org/EIPS/eip-8037#gas-accounting-for-new-accounts) asks of a collision.
  Only a target with storage but no nonce, code or balance paid any.
  `accountDeployable` also requires empty storage, through the new `accountHasStorage`.
  The rules `createKind_stored`, `create_stored` and `create2_stored` take a new hypothesis: no fact of a slot gives the new address a word other than zero.
  The new theorems `accountHasStorage_eq_true_iff`, `accountDeployable_eq_true_iff` and `accountDeployable_congr` state the rule.
- The Engine API now models `engine_getPayloadV1` to `engine_getPayloadV6` ([#1848](https://github.com/ethereum/EthLib/pull/1848)).
  `EngineError` has a new constructor, `unknownPayload`, with code 38001, so an exhaustive match on it needs a new case.
  A store of completed builds holds the result of the payload build, its blobs bundle, the override flag and, from Glamsterdam, the block access list.
  The returned payload must give back the stored block hash, with the stored requests and access list.
  From version 3 the commitments of the bundle must hash to the blob hashes of the block, in order, and its proofs must verify.
  The C export `eth_engine_get_payload` takes the configuration, the store and the request.
  Each entry of the store holds the payload ID, the fork and the four results of `eth_engine_build_payload`.
  Then come the network forms of the blob transactions, the flag and the access list.
  In Python, `engine.get_payload` takes the configuration, the store, the method and its parameters.
  The payload ID has one type, `PayloadId`, which the forkchoice update also returns.
  The network check of a blob transaction now runs `validateBlobs` on its lists, so `countsMatch` is `blobCountsMatch` on its fields.
- The forkchoice update now checks the timestamp of payload attributes, on an applied valid head ([#1479](https://github.com/ethereum/EthLib/issues/1479)).
  A known payload holds the number and the timestamp of its block, so `KnownPayload` has two new fields, `number` and `timestamp`.
  `forkchoiceUpdatedCall` takes the chain configuration first, and returns the attributes at the fork of their timestamp.
  Attributes of a fork that the version does not take now give code 38005, `unsupportedFork`.
  Version 1 takes Paris, version 2 Paris and Shapella, version 3 Dencun to BPO5, and version 4 Glamsterdam.
  Version 2 with the structure of version 1 from Shapella, or of version 2 before it, gives code 38003.
  So do attributes whose timestamp is not above that of the head.
  The C export `eth_engine_forkchoice_updated` takes the configuration first, and each payload of the tree needs `number` and `timestamp`.
  In Python, `engine.forkchoice_updated` takes the configuration first.
- The forkchoice update now models `engine_forkchoiceUpdatedV4`, and it checks the structure of the payload attributes on an applied valid head ([#1478](https://github.com/ethereum/EthLib/issues/1478)).
  Attributes that fit no structure of the version now give code 38003, `invalidPayloadAttributes`, where any object gave code 0 before.
  Attributes that fit still give code 0, since no payload build is specified.
  A wrong number of parameters now has the reason `params: got N, expected 2`, or `2 or 3` for version 4, in place of `params: not 2 values`.
  `forkchoiceUpdatedParams` takes the version first and returns the attributes as JSON, or `none`, in place of a flag.
  `EngineError` has a new constructor, `invalidPayloadAttributes`, with code 38003.
- `MIN_REQUEST_LIMIT`, the fewest versioned hashes that `engine_getBlobs` must take in one request, is now `MIN_BLOBS_REQUEST_LIMIT`.
  Its value stays 128, and no C export or Python function changes.
- The optimistic store now holds its head as a fork choice node, a root and the status of its payload, in place of the root of the head block ([#1475](https://github.com/ethereum/EthLib/issues/1475)).
  From Gloas, the optimism of the head reads the payload that the status names, so it can fail as a payload chain does, and it returns an `Except`.
  The C export `eth_consensus_is_optimistic_node` takes the code of that status after the head root: 0 empty, 1 full and 2 pending.
  In Python, `consensus.is_optimistic_node` takes it as the keyword `head_payload_status`, 2 by default, so a call before Gloas gets the same answer as before.
  The latest verified ancestor now takes a fork choice node; before Gloas it reads only the root.
  The C export `eth_consensus_latest_verified_ancestor` takes the code of the status after the root, and `consensus.latest_verified_ancestor` takes it as the keyword `payload_status`, 2 by default.
  The latest verified ancestor and the optimistic node now run at Gloas.
  The theorem `latestVerifiedAncestor_of_glamsterdam` now states the Gloas answer, no longer a failure.
  The optimistic node then fails when the head is not optimistic, since its second case is not yet specified.
- `compute_min_epochs_for_block_requests` now takes the fork, and from Gloas it applies a formula derived from the [weak subjectivity period of EIP-8061](https://eips.ethereum.org/EIPS/eip-8061#weak-subjectivity-period).
  Before, every fork got the Phase 0 value: 33024 epochs on mainnet, where Gloas asks for 14299.
  `Config.computeMinEpochsForBlockRequests` takes the fork as a new argument.
  The C export `eth_consensus_compute_min_epochs_for_block_requests` reads the configuration and the fork as a pair, as `eth_consensus_gossip_topics` does.
  In Python, `consensus.compute_min_epochs_for_block_requests` takes the fork first, then the configuration, `mainnet` by default.
- `NoiseError` now gives its own code to each failure of the local identity secret, of signing and of the saved remote message, in the libp2p Noise handshake ([#1657](https://github.com/ethereum/EthLib/issues/1657)).
  Before, a failure of the secret or of signing had code 9, the code of an invalid remote identity.
  An identity secret that is 0, or at least the secp256k1 group order, now gives code 11, `identitySecret`.
  A failure of ECDSA signing with that secret gives code 12, `signing`.
  Completion of a state whose saved remote message is missing, or does not match the state, gives code 13, `savedRemote`.
  Before, such a state gave the error of the failed step: code 1, 3, 4, 6, 7, 8 or 9.
  Code 9 now means only a remote identity that fails to authenticate.
- The libp2p Noise handshake gives the identity secret, the chaining key and the handshake hash their own types, apart from the type of the X25519 keys ([#1657](https://github.com/ethereum/EthLib/issues/1657)).
  The secp256k1 identity secret of `writeLibp2p` and `makePayload` is a scalar `Secp256k1.Fn`, in place of 32 bytes.
  `Libp2p.publicKey` and `Libp2p.sign` take that scalar too, and the exports read it from 32 big-endian bytes whose value must be below the group order.
  The chaining key and the handshake hash of `SymmetricState` have the types `ChainingKey` and `HandshakeHash`, and `hkdf2` takes a `ChainingKey`.
  The C exports and the Python functions keep their signatures: they take the secret and return the chaining key and the hash as 32 bytes.
  `writeLibp2p` now rejects a zero identity secret before every other check, on every message, message 1 included.
  The C export `eth_noise_libp2p_write`, and `noise_libp2p_write` in Python, give code 11 for a secret of 0 or at least the group order.
  Before, a write at step 0 ignored the secret: message 1 succeeded, and a responder writing out of turn got code 1, `wrongPhase`, or code 10, `firstMessageExtensions`.
- The libp2p Noise state now stores the authenticated remote, in place of the encrypted remote message and the state before it ([#1657](https://github.com/ethereum/EthLib/issues/1657)).
  Completion returns that remote with the transport ciphers, and reads no message.
  It returns `Remote × CipherState × CipherState`.
  `Libp2pState.remoteMessage` is now `Libp2pState.remote`, a `Remote` with the static key, the identity point, the signature and the extensions.
  `AuthenticatedRemote`, `RemoteInfo` and `remoteInfo` are removed, and `authenticatePayload` returns a `Remote`.
  `writeLibp2p` no longer runs completion after message 3.
  The Python state of `noise_libp2p_*` holds the remote as `(static_key, public_key, signature, extensions)`, or `None`, in place of the saved message and its state.
  Completion checks that the stored remote has the remote static key of the handshake, and no longer verifies its signature.
  Code 13, `savedRemote`, now means that at completion the state holds no remote, or one whose static key is not the remote static key of the handshake.
  `readLibp2p_authenticates` now concludes that the new state stores the authenticated `Remote`.
  The theorems `complete_authenticates` and `complete_peerId` are replaced by `complete_ok` and the `Produced` theorems, and `authenticatePayload_decode` by `authenticatePayload_ok`.
  The C exports and Python functions that take a libp2p state, to write, read or complete, also give code 13 when the stored public key does not decode.
- `ethlib.networking.noise` now exports short typed wrappers in place of the raw `noise_*` names of the extension ([#1657](https://github.com/ethereum/EthLib/issues/1657)).
  `noise_initialize` is now `initialize`, `noise_cipher_encrypt` is `cipher_encrypt`, `noise_libp2p_complete` is `libp2p_complete`, and so on; `libp2p_write` takes `extensions=None` by default.
  The package also exports the type aliases of its states, `CipherState`, `HandshakeState`, `Remote`, `Libp2pState`, `Identity` and `Completion`, which `lake exe gen-bindings` writes from Lean, and `NoiseError`.
  The extension methods keep their names and signatures.
- A chain configuration now holds the address of its deposit contract, and the deposit requests of a block come from that address ([#1486](https://github.com/ethereum/EthLib/issues/1486)).
  Before, every chain read deposits from the mainnet address, so a chain with another deposit contract, such as Sepolia, got no deposit request.
  The configuration that the exports read as JSON, or as a Python `dict`, must give `depositContractAddress`: `0x` and forty hex digits, or 20 bytes in Python.
  A configuration without it is rejected with `config: no depositContractAddress`.
  `depositRequests`, the C export `eth_block_deposit_requests` and `blocks.deposit_requests` in Python take the address first.
- The output of the VRF tree at index `i` now hashes the index before the secret: `keccak256(PQ_VRF_OUTPUT | LE32(i) | s)` ([#1652](https://github.com/ethereum/EthLib/pull/1652)).
  Every output changes, for every root, index and seed.
  Roots and openings are unchanged, so an existing opening still verifies, but returns a different output.
  `verify`, `verifyBytes` and `evaluate` keep their arguments, and `outputHash` takes the index.
  Before, one secret placed at every leaf gave every index the same output, which the holder could choose.
  A new `mixOutput`, the C export `eth_vrf_mix` and `vrf.mix` in Python hash an output with randomness.
  A selection must compare that mixed value, with randomness revealed after the root is registered.
- `engine_forkchoiceUpdated` now applies step 2 of its specification ([#1018](https://github.com/ethereum/EthLib/pull/1018)).
  The execution layer may know a finalized block from an earlier update.
  A valid head below that block is answered `VALID`, and the forkchoice state is not checked.
  The Lean function and the C export `eth_engine_forkchoice_updated` take that block as a new argument, between the tree and the request.
  The C export reads it as JSON text: a block hash, or `null` for none.
  In Python, `engine.forkchoice_updated` takes it as the keyword `finalized`, `None` by default, so a call without it gets the same answer as before.
- `engine_forkchoiceUpdated` with payload attributes now answers a syncing head, an invalid head and a head below the known finalized block, since no payload build begins there ([#1018](https://github.com/ethereum/EthLib/pull/1018)).
  A request that would select a new head with payload attributes is still refused with code 0, because the build is not specified.
- The shuffle errors of `ConsensusError` now have the codes 201 to 204, in place of 1 to 4 ([#1087](https://github.com/ethereum/EthLib/pull/1087)).
  The custody errors already had the codes 1 to 3 in the same class, so a code did not name one error.
  A caller that tests `code == 1` for an index at or past the count now tests `code == 201`.
  The new code 204 is a count above 2^40.
- `compute_shuffled_index` and `compute_shuffled_permutation` now fail for a count above 2^40, as the consensus specification does ([#1072](https://github.com/ethereum/EthLib/pull/1072) and [#1087](https://github.com/ethereum/EthLib/pull/1087)).
  Before, the index wrapped a bucket number that does not fit in 4 bytes and returned a value.
- The C export `eth_engine_forkchoice_updated` now rejects a tree of known payloads that names one block hash twice, with code 0 ([#1102](https://github.com/ethereum/EthLib/pull/1102)).
  Before, it answered from the first entry of that hash and ignored the second.
- The Ethash exports, the CRC-32 and CRC-32C exports and the precompile price now take and return typed values ([#1516](https://github.com/ethereum/EthLib/pull/1516)).
  A number crosses as a Python `int`, and the proof-of-work function returns its mix digest and its result as a pair.
  The C exports take the tuple of their arguments as one value, as `eth_consensus_fork_choice` does.
  In Python, an argument that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError` before.
  Examples are a `str` given for bytes and a `bool` given for an `int`.
  A negative number raises `ValueError`, where it raised `OverflowError`.
  An address of 2^64 or more has no precompile, so its price raises `PrecompileError`, where it raised `OverflowError`.
- The EVM word and memory exports, the CREATE address, the fee exports and the block difficulty now take and return typed values ([#1524](https://github.com/ethereum/EthLib/pull/1524)).
  `eth_evm_word_op` takes the opcode and a list of at most three operands, each an `int` below 2^256.
  `eth_evm_extend_memory` replaces `eth_evm_extend_memory_cost` and `eth_evm_extend_memory_expand_by`, and returns the price and the growth as a pair.
  Each range is a pair of two words.
  The base fee and the fake exponential now return a result that can fail, as every typed export does.
  The error codes 101 and 102 of `EvmError` are gone, since no export reads the lengths of operands or ranges now.
  In Python, an argument that Lean cannot read raises the error class of the method with code 0.
  Examples are an operand, a range word or an opcode out of range, more than three operands, a `bool` given for an `int` and `bytes` given for a fork name.
  Before, these raised `OverflowError`, `ValueError`, `TypeError` or `AttributeError`.
  A negative number raises `ValueError`, where it raised `OverflowError`.
- The transaction check, the check against a block, the settlement and the run now take and return typed values ([#1529](https://github.com/ethereum/EthLib/pull/1529)).
  The C exports `eth_tx_check`, `eth_tx_check_in_block`, `eth_tx_settle` and `eth_tx_run` take the tuple of their arguments as one value.
  They return tuples where they returned fixed-width bytes or an RLP list.
  In Python, `Run.accounts` holds each nonce, balance and storage value as an `int`, where they were the bytes of RLP scalars.
  Each account and each storage slot is a tuple, where it was a list.
  An argument that Lean cannot read raises `TransactionError` with code 0, where some raised `TypeError` or `OverflowError`.
  Examples are a chain ID of 2^64 or more, a `bool` given for an `int` and `bytes` given for a fork name.
  A negative number raises `ValueError`, where it raised `OverflowError`.
- The header checks, the genesis block, the typed RLP decoder and the hex-prefix encoding now take typed values ([#1542](https://github.com/ethereum/EthLib/pull/1542)).
  The C exports `eth_block_validate_header`, `eth_block_check_header`, `eth_genesis_block`, `eth_rlp_decode_as` and `eth_trie_hex_prefix` take the tuple of their arguments as one value.
  The header checks take the blob schedules as pairs of four integers, and return `None`.
  `eth_genesis_block` takes the fields of the header as one tuple, and `eth_trie_hex_prefix` takes a list of nibbles.
  `eth_rlp_decode_as` returns the value itself, such as an `int`, a `bool` or `None` for a contract creation.
  A new export, `eth_pow_chain_forks`, writes the RLP form of the forks of a chain, which `chain_forks` returns.
  In Python, an argument that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError`.
  Examples are `bytes` given for a fork name or for the kind of `rlp.decode_as`, and an `int` given for the `is_leaf` flag.
  A nibble of 16 or more raises `TrieError` with code 0, where one of 256 or more raised `OverflowError`.
  A negative number raises `ValueError`, where some raised `OverflowError`.
- Every typed export reads a pair, such as a memory range or a blob schedule, from a Python list as from a tuple ([#1542](https://github.com/ethereum/EthLib/pull/1542)).
- The networking exports that returned JSON text, packed records or joined bytes now return typed values ([#1547](https://github.com/ethereum/EthLib/pull/1547)).
  These are the discv5 key derivation, packet, message, WHOAREYOU and handshake exports, the fork identifier, the consensus entries and `eth` entry of a record, the RLPx answer and the req/resp response chunk.
  Their C exports take the tuple of their arguments as one value, and return a typed value where they returned bytes.
  Two new exports, `eth_fork_id_schedule` and `eth_fork_id_encode`, write the RLP schedule and fork identifier that `forkid.schedule` and `forkid.encode` return.
  `forkid.encode` now requires a 4-byte hash and a next fork below 2^64, as the fork identifier types them.
  The discv5 `dict` results keep their keys and values, in the order of the packet rather than sorted.
  In Python, an argument of the right Python type that Lean rejects raises the error class of the method with code 0, where some raised `TypeError`, `OverflowError` or `AttributeError`.
  Examples are a block number of 2^64, `bytes` given for a fork name, and `str` given for bytes.
  A negative number raises `ValueError`, where it raised `OverflowError`, and a value that cannot cross, such as a `bytearray`, still raises `TypeError`.
  `rlpx.SECRETS_SIZE` is now read from Lean.
- The consensus presets, configurations and parameters, and the active fork of a configured chain, now take and return typed values ([#1548](https://github.com/ethereum/EthLib/pull/1548)).
  The C exports `eth_consensus_preset`, `eth_consensus_config`, `eth_consensus_parameters` and `eth_active_fork` take the tuple of their arguments as one value.
  The first three return a `dict`, where they returned JSON text.
  An integer in that `dict` is an `int`, where it was a string of decimal digits.
  `eth_active_fork` takes the chain configuration as a `dict` with the keys of its JSON form, and returns the name of the fork or `None`.
  In Python, an argument that crosses to Lean but that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError`.
  An example is `bytes` given for a name.
  A timestamp or a block number of 2^64 or more given to `chain.active_fork` raises `ChainError` with code 0, where it raised `OverflowError`.
  A `bool` given there raises `ChainError` with code 0, where it read as 0 or 1.
  A negative number raises `ValueError`, where it raised `OverflowError`.
- A replacement of a 64-bit value of a consensus configuration may now be an `int`, where it had to be a string ([#1548](https://github.com/ethereum/EthLib/pull/1548)).
- The Engine API exports, the block state transition and the check of an `eth_getProof` answer now take typed values in place of JSON text ([#1549](https://github.com/ethereum/EthLib/pull/1549)).
  The C exports `eth_engine_new_payload`, `eth_engine_forkchoice_updated`, `eth_engine_prepare_execution_payload`, `eth_engine_new_payload_on_chain`, `eth_state_transition` and `eth_trie_verify_account_proof` take the tuple of their arguments as one value.
  A configuration, a request or an answer crosses as the Python value of its JSON, and the first three return the value of the JSON of their answer.
  `eth_engine_new_payload_on_chain` returns the status with the header and the accounts in RLP, or `None` twice, where it returned an RLP list.
  `eth_trie_verify_account_proof` returns `None` for an absent account, or one bool for each slot, and Lean reads the patterns of the fields of the answer, where Python read them.
  In Python, `bytes` inside one of these values now crosses as `0x` hex text, where `json.dumps` refused it.
  A `float`, a negative `int` or a `dict` key that is not a `str` raises `TypeError` or `ValueError`, where `json.dumps` wrote it.
  An argument of the right Python type that Lean rejects raises the error class of the method with code 0, where some raised `TypeError`.
  Examples are `str` given for the state, and `1` given for `check_seal`.
  A field of an `eth_getProof` answer that is missing or out of its pattern raises `TrieError` with code 0, where it raised `KeyError` or `ValueError`.
- On a free-threaded build of CPython, such as 3.14t, importing the extension now leaves the GIL disabled ([#1372](https://github.com/ethereum/EthLib/issues/1372)).
  Threads may call the exports at the same time, and a list that another thread changes during a call is read as a snapshot.
- The consensus gossip and req/resp lists, the subscribed subnets and the SSZ root exports now take and return typed values ([#1551](https://github.com/ethereum/EthLib/pull/1551)).
  The C exports `eth_consensus_gossip_topics`, `eth_consensus_reqresp_protocol_ids`, `eth_consensus_reqresp_parse_protocol_id`, `eth_consensus_reqresp_request_bounds`, `eth_consensus_reqresp_response_bounds` and `eth_consensus_compute_subscribed_subnets` take the tuple of their arguments as one value.
  So do `eth_consensus_ssz_static`, `eth_consensus_reqresp_message` and `eth_consensus_merkle_proof`.
  A list comes back as a list, the subscribed subnets as a list of `int`, and a pair as a tuple, where each came back as JSON text.
  The two SSZ exports return the root and the bytes as a pair, where they returned the two joined.
  `eth_consensus_merkle_proof` returns the node and the list of its siblings, and `eth_consensus_compute_subscribed_subnets` takes the node ID as an `int`.
  In Python, a node ID of 2^256 or more, or an epoch or a generalized index of 2^64 or more, raises the error class of the method with code 0, where it raised `OverflowError`.
  A `bool` given for one of them raises the same error, where it read as 0 or 1.
  A negative number raises `ValueError`, where it raised `OverflowError`.
  An argument that crosses to Lean but that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError`.
- The custody exports, the shuffle, the matrix, the shape check of a data column sidecar and the sidecars of a block now take and return typed values ([#1552](https://github.com/ethereum/EthLib/pull/1552)).
  The C exports `eth_consensus_get_custody_groups`, `eth_consensus_compute_columns_for_custody_group`, `eth_consensus_compute_shuffled_permutation`, `eth_consensus_compute_shuffled_index` and `eth_consensus_get_validators_custody_requirement` take the tuple of their arguments as one value.
  So do `eth_consensus_verify_data_column_sidecar`, `eth_consensus_compute_matrix`, `eth_consensus_recover_matrix` and the two exports of the sidecars of a block.
  A list of groups, columns or positions comes back as a list of `int`, where it came back as JSON text.
  A node ID crosses as an `int`, a validator index as an `int`, and a configuration replacement as a `dict`.
  The blobs and the matrix entries cross as a list of bytes, where they crossed joined in one byte string.
  The sidecars come back as a list of bytes, where they came back as the SSZ encoding of a list.
  A row of cells crosses as a pair of lists, and a row with another count than 128 cells and 128 proofs raises `SszError` with code 0.
  In Python, a node ID of 2^256 or more, or a count, group or index of 2^64 or more, raises the error class of the method with code 0.
  A `bool` or a `str` given for one of these numbers raises the same error.
  Before, these cases raised `OverflowError` or `TypeError`, or read a `bool` as 0 or 1, and for a validator index they raised `struct.error`.
  A negative number raises `ValueError`.
  A seed, a blob, a matrix entry, or a cell or proof of a row, of the wrong length, raises the error class of the method with code 0 and the message `expected N bytes, got M`.
  A `bytearray` or a `memoryview` given for bytes raises `TypeError`, where some were read as bytes.
- The consensus transition exports now take typed values ([#1556](https://github.com/ethereum/EthLib/pull/1556)).
  These are the block operations, the epoch steps, the slots and the state transitions of one block or of several blocks.
  They are also the upgrades, the rewards and penalties, the genesis exports and the weak subjectivity exports.
  Their C exports take the tuple of their arguments as one value, in the order they had.
  A configuration replacement crosses as a `dict`, where it crossed as JSON text, and any other value raises the error class of the method with code 0.
  In a replacement, a negative `int` or a `float` raises `ValueError` or `TypeError` from the converter, and `bytes` crosses as `0x` hex.
  The names of the kinds of deltas and of the forks of the blocks cross as `str`.
  The deposits of the genesis cross as a list of bytes, one deposit each, where they crossed joined in one byte string.
  A hash of the Eth1 block of another length than 32 bytes raises `TransitionError` with code 0 and the message `expected 32 bytes, got N`, where the message began with `input rejected`.
  Every argument is read before the names, so an argument that Lean cannot read is reported before an unknown preset.
  In Python, a slot count or an Eth1 timestamp of 2^64 or more, or a negative one, raises an error, where it was read modulo 2^64 without one.
  The times of weak subjectivity of 2^64 or more raise the error class of the method with code 0, where they raised `OverflowError`.
  A negative number raises `ValueError`.
  An argument that crosses to Lean but that Lean cannot read raises the error class of the method with code 0, where it raised `TypeError`.
  Examples are `bytes` given for a name and `str` given for a state.
  A `bool` given for a slot count, and `1` or `None` given for `verify`, now raise the same error, where they were read as 0 or 1 or by truthiness.
  The limits of the converter, 2^29 bytes and 2^22 values in one call, now apply to the states and the blocks.
- The honest validator exports that take a state, and the optimistic sync exports of the ancestor and the payload verdicts, now take and return typed values ([#1558](https://github.com/ethereum/EthLib/pull/1558)).
  These are the committee, proposer, sync committee and PTC assignments, the sync committee subnets and the upcoming proposal slots.
  They are also the signature of a duty, the construction of an attestation and of a single attestation, the Eth1 vote, the pending deposit count and the new state root.
  The others are the latest verified ancestor and the two payload verdicts.
  Their C exports take the tuple of their arguments as one value, in the order they had, and a configuration replacement as a `dict`, as the transition exports do.
  The committee assignment comes back as a tuple of the committee, its index and its slot, or `None`, where it came back as JSON text.
  The PTC assignment comes back as an `int` or `None`, and the sync committee subnets and the upcoming proposal slots as a list of `int`, where they came back as JSON text.
  The Eth1 chain crosses as a list of pairs of a timestamp and the SSZ bytes of the Eth1 data, where each block crossed as 80 packed bytes.
  Eth1 data of another length than 72 bytes raises `ProposerError` with code 0, after the fork and the state are read, where it raised `ValueError`.
  The optimistic roots cross and come back as a list of 32-byte roots, where they crossed joined in one byte string.
  A root of another length than 32 bytes raises the error class of the method with code 0 and the message `expected 32 bytes, got N`.
  Before, the message was `a root is 32 bytes, not N` or `a list of roots is 32 bytes each, not N`, and it came after the checks of the name and the fork.
  In Python, an epoch, an index or a timestamp of 2^64 or more raises the error class of the method with code 0, where it raised `OverflowError`, or `struct.error` for an Eth1 timestamp.
  A negative number raises `ValueError`, where it raised `OverflowError` or `struct.error`.
  An argument that crosses to Lean but that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError`.
  An example is `bytes` given for a name or a duty.
  A `bool` given for an index, and `1` or `None` given for `verify`, now raise the same error, where they were read as 0 or 1 or by truthiness.
  A `bytearray` or a `memoryview` given for an optimistic root or for the Eth1 data of a block raises `TypeError`, where it was read as bytes.
- The light client exports that take a configuration now take and return typed values ([#1559](https://github.com/ethereum/EthLib/pull/1559)).
  These are the sync, the light client header of a block, the checks of the proofs of an update, the ranking of two updates, the bootstrap, the update and the fork digest.
  Their C exports take the tuple of their arguments as one value, in the order they had, and a configuration replacement as a `dict`, as the transition exports do.
  The steps of a sync cross as tuples, `("update", fork, slot, data)`, `("force", slot)` and `("upgrade", fork)`, where they crossed packed in one byte string.
  The sync returns, for each step, the pair of the finalized and the optimistic header, each a tuple of a slot and two roots, where it returned 144 bytes for each step.
  The light client header of a block comes back as the pair of the root and the bytes, where the two came back joined.
  An unknown finalized block of an update is `None`, where it was empty bytes; in Python, empty bytes still stand for it.
  A root of another length than 32 bytes raises the error class of the method with code 0 and the message `expected 32 bytes, got N`, where it said `a root has 32 bytes`.
  In Python, a step of an unknown kind raises `LightClientError` with code 0, where it raised `ValueError`.
  A slot of a step of 2^64 or more raises `LightClientError` with code 0, and a negative one `ValueError`, where it raised `OverflowError`.
  An epoch of the fork digest of 2^64 or more raises `SszError` with code 0, and a negative one `ValueError`, where both were read modulo 2^64.
  A `bool` given for a slot or an epoch raises the error class of the method with code 0, where it was read as 0 or 1.
  A `bytearray` or a `memoryview` given for the data of an update raises `TypeError`, where it was read as bytes.
  Every argument is read before the names, so a root of the wrong length is reported before an unknown preset or a fork before Altair.
  The limits of the converter, 2^29 bytes and 2^22 values in one call, now apply to the states, the blocks and the steps.
  An argument that crosses to Lean but that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError`.
- The gossip validation export now takes and returns typed values ([#1561](https://github.com/ethereum/EthLib/pull/1561)).
  Its C export takes the tuple of its arguments as one value, in the order it had, and a configuration replacement as a `dict`, as the transition exports do.
  The blocks after the anchor cross as tuples of a kind, a payload status or `None`, the SSZ bytes and an optional envelope, where they crossed packed in one byte string.
  An envelope of `None` means no envelope, as empty bytes still do.
  A payload status of 255 is now a status, where it meant none; only `None` means none.
  The messages cross as tuples of a time, a subnet, the SSZ bytes and an optional topic, where they crossed packed in one byte string.
  A topic of a message may now be longer than 255 bytes in UTF-8, where it raised `ValueError`.
  The finalized checkpoint crosses as a pair of an epoch and a root, or `None`, where it crossed as 40 bytes, and the topic as a `str`.
  Each outcome comes back as a pair of `valid`, `ignore` or `reject` and its reason or `None`, where it came back packed in one byte string.
  In Python, a block or a message of another length than three or four items raises `ForkChoiceError` with code 0.
  Before, a shorter one raised `ValueError`, and a longer one was read without its extra items.
  A time, a subnet or an epoch of 2^64 or more raises `ForkChoiceError` with code 0, and a negative one `ValueError`, where it raised `OverflowError`.
  A kind or a payload status of 256 or more raises `ForkChoiceError` with code 0, where it raised `ValueError`.
  A `bool` given for one of these numbers, and `1` or `None` given for `verify`, raise the same error, where they were read as 0 or 1 or by truthiness.
  A `bytearray` or a `memoryview` given for the bytes of a block, an envelope or a message raises `TypeError`, where it was read as bytes.
  An argument that crosses to Lean but that Lean cannot read raises the error class of the method with code 0, where some raised `TypeError` or `AttributeError`.
  A root of the finalized checkpoint of another length than 32 bytes raises `ForkChoiceError` with code 0 and the message `expected 32 bytes, got N`, where the message was `the finalized checkpoint is not 40 bytes`.
  Every argument is read before the names, and the limits of the converter, 2^29 bytes and 2^22 values in one call, now apply.
- The generic SSZ exports now take and return typed values ([#1563](https://github.com/ethereum/EthLib/pull/1563)).
  The C exports `eth_ssz_serialize`, `eth_ssz_deserialize` and `eth_ssz_hash_tree_root` take the tuple of their arguments as one value.
  A type and a value cross as the Python values of their tagged form, such as `{"uint": 2}` and `{"uint": 258}`, where they crossed as JSON text.
  `eth_ssz_deserialize` returns the value as a `dict`, where it returned JSON text.
  In Python, `bytes` inside a type or a value now crosses as `0x` hex, where `json.dumps` refused it.
  A `float` or a `dict` key that is not a `str` raises `TypeError`, and a negative `int` raises `ValueError`, where each raised `SszError` with code 0.
  Data that is not `bytes` raises `SszError` with code 0, where it raised `TypeError`.
  The converter reads an argument nested at most 64 levels below it, where 256 SSZ levels were read.
  So a value of more than 31 `seq` or `union` levels raises `ValueError`, and so does a type of more than 32 `vector` or `list` levels or more than 21 `container` levels.
  A value that `deserialize` returns past these bounds, or past the converter budget, cannot be given back to `serialize`.
- The active fork of mainnet and of Hoodi, the seal hash, the proof-of-work check, the gossip message ID and the recent blocks of a chain now cross as typed values ([#1571](https://github.com/ethereum/EthLib/pull/1571)).
  The C exports `eth_mainnet_active_fork`, `eth_hoodi_active_fork`, `eth_pow_seal_hash`, `eth_pow_check` and `eth_gossip_message_id` take the tuple of their arguments as one value.
  A fork crosses as its name, a `str`, where it crossed as UTF-8 bytes, and the active fork comes back as a `str` or `None`, where it came back as bytes.
  `eth_state_transition` and `eth_engine_new_payload_on_chain` take the recent blocks as a list of tuples, where they took one RLP list.
  Each tuple is the fork name, the header in RLP form and the list of the RLP forms of its ommers.
  In Python, `mainnet_active_fork` and `hoodi_active_fork` raise `ChainError` with code 0 for a block number or a timestamp of 2^64 or more.
  They raise `ValueError` for a negative one, where both raised `OverflowError`.
  A `bool` given there raises `ChainError` with code 0, where it was read as 0 or 1.
  A recent block whose header or ommer does not decode raises `BlockError` from `state_transition` and `EngineError` from `new_payload_on_chain`, with code 0, where it raised `RlpError`.
  A fork name given as `bytes` to `seal_hash`, `check_proof_of_work` or `message_id` raises the error class of the method with code 0.
- A Python value of a list or a `dict` with many items no longer overflows the stack when an export reads it as JSON or writes JSON as a Python value ([#1563](https://github.com/ethereum/EthLib/pull/1563)).
  Every export that reads a typed value as JSON, or returns JSON as a typed value, reads and writes the items in a loop.
- The converter of typed values now passes up to 2^22 values in one call, where it passed 1,000,000, so that the longest `ssz_generic` vectors of consensus-spec-tests cross ([#1563](https://github.com/ethereum/EthLib/pull/1563)).
- A chain configuration that the exports read as JSON is now rejected, with code 0, when a fork by block number comes after a fork by timestamp ([#1110](https://github.com/ethereum/EthLib/pull/1110)).
  EIP-6122 requires the forks by timestamp to be scheduled at or after the forks by block.
- leanSPHINCS now hashes with the layout of FIPS 205 ([#1555](https://github.com/ethereum/EthLib/pull/1555)).
  For the same seed and message, `key_gen` and `sign` now return a different key and signature.
  `verify` checks the new layout, so keys and signatures made with 0.3.0 must be made again.
  The sizes are unchanged: a 32-byte seed, a 32-byte public key and a 7740-byte signature.
  The public key is now `PK.seed` then the root, 16 bytes each, in place of the root then the public parameter.
  The Python constant `sphincs.PUBLIC_PARAM_LEN` and the C export `eth_sphincs_const_public_param_len` are removed.
- The gossip topics of Heze are now those of Gloas followed by `inclusion_list` ([#1469](https://github.com/ethereum/EthLib/issues/1469)).
  `consensus.gossip_topics` and `consensus.gossip_topic_bound` now answer at `hegota`, where they raised `ConsensusError`.
  The error of code 304 is gone, since every fork now has a list of topics, and no other error takes that code.
  In Lean, `Config.gossipTopics` returns a `List GossipTopic`, where it returned an `Option`.
- The gossip bounds of four topics are now held to the size limits that the networking specification sets on their messages ([#1610](https://github.com/ethereum/EthLib/issues/1610)).
  `consensus.gossip_topic_bound` answers the limit for `beacon_aggregate_and_proof`, `attester_slashing` and `execution_payload_bid` from `glamsterdam`, and for `inclusion_list` at `hegota`, where it answered the payload cap of 10485760 bytes.
  On mainnet the limits are 16829, 2097616, 196932 and 41112 bytes, and that of a bid is 196934 bytes at `hegota`.
  In Lean, `topicBound_eq` now takes a topic without a size limit, and `decodePayload_message` a message within the size limit of its topic.
- Data column sidecars on gossip and in responses, and inclusion lists in responses, are now held to the size limits of the networking specification ([#1618](https://github.com/ethereum/EthLib/issues/1618)).
  From `glamsterdam`, `consensus.gossip_topic_bound` answers 44072 bytes on mainnet and 18920 on minimal for `data_column_sidecar_{subnet_id}`, where it answered the payload cap of 10485760 bytes.
  `consensus.reqresp_response_bounds` answers (56, 44072) on mainnet and (56, 18920) on minimal for `data_column_sidecars_by_range` and `data_column_sidecars_by_root`, and (152, 41112) for `inclusion_lists_by_indices` at `hegota`.
  Their largest length was the payload cap of 10485760 bytes.
  The limit of a sidecar is its size with a cell and a proof for each blob of the largest blob limit.
  In Lean, `GossipTopic.sizeLimit` now takes the configuration, and the gossip `sizeLimit_ne_none_iff` names the data column sidecar topics.
  From `glamsterdam`, `decodePayload_message` at a sidecar topic now needs a message within the size limit of the topic.
  `responseBounds_eq` now takes a protocol without a size limit, and `decodeResponseChunk_response` a value within the size limit of its protocol.
- The rules that a transaction must pass alone now reject a transaction whose type the fork does not have, with `unsupportedType` and the type ([#1779](https://github.com/ethereum/EthLib/issues/1779)).
  Before, only decoding rejected it, so a block built in Lean could run a type-4 transaction before Pectra, or a type-3 transaction before Dencun.
  `validateTransaction` checks the type first, and the inclusion check and `checkTransaction` call it, so they reject such a transaction too.
  The exports decode each transaction at its fork first, so their answers do not change.
  In Lean, `validateTransaction_eq_ok_iff` ends with the new conjunct `tx.fork ≤ fork`, and `checkInclusion_fork_le` derives it from a passing inclusion check.
  `processTransaction_nonce_lt` no longer takes the hypothesis `tx.fork ≤ fork`.
- `processBlock_split_of` is removed.
  Its reader `processBlock_split` now reads `processBlock_operationsInput` and `OperationsInput.step_of`, and `processBlock_attestationSplit` reads `processBlock_folds`.
  In Lean, a caller that needs a step across the parts of a block before its operations takes the `OperationsInput` that `processBlock_operationsInput` gives.
  It applies `OperationsInput.step_of` to it with the same step arguments.
  The block then continues with `processOperations`, as before.
  No C export or Python function changes.
- A validator write in the epoch laws must keep the slashed flag ([#1421](https://github.com/ethereum/EthLib/issues/1421)).
  No C export or Python function changes.
  In Lean, the `setValidatorAt` field of `EpochFrameLaws` takes a proof of `validator.slashed = old.slashed`, after the proof of the key.
  `EpochFrameLaws.setValidator`, `EpochFrameLaws.setValidator_of_sameBalance` and `EpochFrameLaws.setValidatorAt_of_sameBalance` take the same proof, after the proof of the key.
  A caller passes `rfl` when the write leaves the flag alone, and an instance of the laws takes one more argument.
- The place where a block checks an indexed attestation now also covers the two attestations of an attester slashing ([#1421](https://github.com/ethereum/EthLib/issues/1421)).
  No C export or Python function changes.
  In Lean, `AttestationSite` gains the constructor `slashing`, and a proof that eliminates an `AttestationSite` handles that case too.
  `blockVotes_verified` and `blockStepVotes_verified` keep their statements, so the site that they give may now be either case.
  `AttestationSite.frame` gives the frame from the input of the operations to the state of the check, in both cases.
- The decompositions of a block and of its operations now name the steps after the attestations ([#1421](https://github.com/ethereum/EthLib/issues/1421)).
  No C export or Python function changes.
  In Lean, `processBlock_operationsInput` ends with a new conjunct for the step after the operations.
  From Altair the sync aggregate takes the state after the operations to the state after the block, and before Altair the two are equal.
  A caller that destructures its result adds one pattern at the end.
  The new `processOperations_folds_of` gives the three folds of the operations and a step of any relation across the operations after them.
  `processOperations_folds` is its case for `BlockFrame`, with the same statement.
- An SSZ type path that selects a compatible union option which the union does not declare fails with `badDeclaration` ([#2190](https://github.com/ethereum/EthLib/issues/2190)).
  Before, `Desc.resolveStep` returned the default type, a Boolean, when a union had fewer options than selectors.
  A well-formed union has one option per selector, so its paths resolve as before.
  No C export or Python function changes.
  In Lean, `resolveStep_compatibleUnion` takes the selected child and a proof of `options[slot]? = some child`, and concludes with that child.
  `union_options_share_one_tree` quantifies over that child in the same way.
  `resolveStep_compatibleUnion_of_wellFormed` gives the child for a well-formed union.
- In Lean, the hash of a message to elements of `Fp2` has its count in its type ([#2210](https://github.com/ethereum/EthLib/pull/2210)).
  `hashToFieldFp2` returns `Vector (Fp2 F) count`, where it returned an `Array`, so a caller that needs an array takes `.toArray`.
  The elements, the errors and the points of the hash to `G2` are the same.
  `map_hashToFieldFp2` maps with `Vector.map`, and `hashToFieldFp2_eq_spec` states the same equation over the vector.
  `hashToG2` no longer takes an `Inhabited` instance.
  `map_hashToG2` no longer takes the two instances, or the hypothesis that the map sends the default to the default.
  No C export or Python function changes.
- In Lean, the RLP decoder reads only bytes inside its input ([#2211](https://github.com/ethereum/EthLib/pull/2211)).
  `readPrefix`, `decodeItem`, `decodeItems` and `decodeItemsFrom` take a proof of `stop ≤ input.size`, which `omega` supplies by default.
  `readBigEndian` takes a proof of `pos + k ≤ input.size`.
  The proof helper `readItem` takes the same bound as `decodeItem`, also supplied by `omega` by default.
  `readPrefix_short`, `decodeItemsFrom_eq` and `decodeItems_eq` take the same bound, and `decodeItem_of_readItem` takes it as an implicit argument.
  `decode` keeps its type, the inputs it accepts, its values and its errors.
  No C export or Python function changes.
- In Lean, the reader of an `eth_getProof` answer moves into the specification ([#2099](https://github.com/ethereum/EthLib/issues/2099)).
  `accountProofOfJson`, `storageProofOfJson` and `proofNodes` move from `EthLib.Engine.Exports` to `EthLib.Execution.Rpc`, in `Execution/Rpc/Proof.lean`.
  They keep their types and their errors.
  No C export or Python function changes.
- The chain view serves `eth_getProof`, with the answer that `AccountProof.ofState` builds from the state after the block.

- `eth_config` reports the current, next and last scheduled configurations from Dencun through Glamsterdam.
  As EIP-7910 says, the report leaves out a future fork after Glamsterdam, and `next` and `last` are null when no supported fork remains.
  A fork at a block after genesis is never a next or last configuration.
  In Lean, `ChainView` adds `genesis` and `mergeForkBlock` for the fork checksum.
  Supply both fields in positional constructors, or use structure notation with their `none` defaults.
  `call_unknown` also requires that the method name differ from `eth_config`.
  The configuration given to `rpc_serve` takes the optional keys `mergeForkBlock`, `genesisHash` and `genesisTime`.
  It rejects a malformed value of these keys, one of the genesis pair without the other, and a genesis pair that disagrees with block zero.
  The C and Python function signatures stay the same.

- In Lean, `Base.Fork.le_hegota` is removed: use `Base.Fork.le_last`.
  `Base.Fork.last` is the last fork, and `Base.Fork.le_last` states that every fork is at or before it.
  The lookup of a fork by its name reads it, and so do the proofs that the consensus fork upgrades and their balance replay stop.
  So a fork added at the end changes none of them; only `Base.Fork.last` must move to it.

- In Lean, `Cryptography.Kzg.KZGCommitment` and `Cryptography.Kzg.VersionedHash` are now structures over their bytes.
  The new module `EthLib.Cryptography.Kzg.Types` defines them, and `Consensus.VersionedHash` is the KZG type.
  So Lean rejects a KZG proof, a public key or a Merkle root where one of them is expected.
  `Cryptography.Kzg.kzgCommitmentToVersionedHash` now takes a commitment and returns a versioned hash.
  The KZG operations that read untrusted bytes, such as `Cryptography.Kzg.verifyBlobKzgProof`, still take `Bytes48`.
  The SSZ, RLP and JSON forms are those of the bytes, so no encoding changes.
  The C and Python function signatures stay the same.
  Migration: build a value with `KZGCommitment.mk` or `VersionedHash.mk`, and read its bytes with `.bytes`.

- In Lean, the execution layer now types its versioned hashes as `Cryptography.Kzg.VersionedHash` ([#4551](https://github.com/ethereum/EthLib/issues/4551)).
  A blob transaction and the environment that BLOBHASH reads hold them.
  So do the blob check of the network form, the `engine_newPayload` check and the RPC transaction objects.
  So the Engine layer passes the hashes of a beacon block to the execution layer without converting them.
  `Execution.Transactions.versionedHash` is removed: use `Cryptography.Kzg.kzgCommitmentToVersionedHash`, which returns the same 32 bytes as a versioned hash.
  The errors `TransactionError.invalidBlobVersionedHash`, `NetworkError.versionedHashMismatch` and `Engine.PayloadError.wrongVersionedHashes` carry versioned hashes, and their messages stay the same.
  The point evaluation precompile still reads its versioned hash as raw call data.
  The RLP and JSON forms are those of the bytes, so no encoding changes.
  The C and Python function signatures stay the same.
  Migration: wrap 32 bytes with `VersionedHash.mk`, and read them back with `.bytes`.

- A response chunk of a request and response protocol now decodes at the bounds of its own fork.
  Its context bytes name that fork, so the caller passes no bounds.
  The new `reqresp_decode_chunk` of `ethlib.consensus` takes the fork of the exchange, the protocol ID, the genesis validators root and the chunk.
  It also takes the configuration with its replacements, and returns the name of the fork of the chunk with the chunk.
  A successful chunk of a protocol that sends a fork digest has the fork of the first epoch with that digest.
  The other chunks have the fork of the exchange.
  Blocks by range and by root send a digest from version 2.
  Blocks by head and the four light client protocols send one in every version.
  So do the blob and data column sidecar protocols, the payload envelope protocols and inclusion lists by indices.
  A digest that no epoch of the chain has raises `ConsensusError` with the new code 305.
  A digest of a fork before the first type of the protocol raises it with code 301.
  The Phase 0 digest on a light client protocol is such a digest.
  A digest that only the far future epoch has raises it with the new code 306, whatever the fork of the exchange, since no slot has that epoch.
  On a chain that leaves its last fork unscheduled, the digest of that fork is such a digest.
  A digest of a scheduled fork after the fork of the exchange names that fork, since the type of a chunk depends on the epoch of its digest alone.
  Near a fork boundary, a peer can serve a block of a fork that the requester has not reached.
  A chunk that does not decode raises it with the code of `ReqRespError`.
  In Lean, `Consensus.decodeChunkAtFork` in the new module `EthLib.Consensus.ReqResp.Chunk` decodes, and fails with `Consensus.ResponseChunkError`.
  `Consensus.BoundsError` has the new constructors `unknownDigest` and `unscheduledDigest`, so a match over it needs those cases.
  `EthLib.Consensus.Proofs.ReqResp.Chunk` states that a decoded chunk is one that `decodeResponseChunk` accepts at the bounds of the fork returned (`decodeChunkAtFork_eq_ok`).
  Take a chain where `digestsIdentify` holds.
  A successful chunk with the digest of an epoch has the fork of that epoch (`decodeChunkAtFork_fork_of_digest`).
  A value that a server serializes at that fork decodes and reads back, when the epoch is not the far future one (`decodeChunkAtFork_response`).
  A successful chunk whose digest only the far future epoch has is rejected (`decodeChunkAtFork_unscheduled`).
  The search for the epoch of a digest finds one at or before every epoch with that digest (`forkOfDigest_le`).
  The fork of a decoded chunk is at or after `ReqRespProtocol.firstChunkFork`, the first fork at which the payload of the protocol has a type.
  `responseDesc_isSome` states that each protocol version of a fork has a response type at the fork of every chunk.

- In Lean, `Cryptography.Bls.BLSPubkey` is now a structure over its 48 bytes, as `KZGCommitment` and `KZGProof` are.
  So Lean rejects plain 48 bytes where a public key is expected.
  It also rejects a public key where the KZG operations read untrusted 48 bytes.
  `EthLib.Cryptography.Bls.Types` defines it and imports no curve arithmetic, so `Consensus.Types` does not import the pairing.
  Keys compare as their bytes, and the order has the laws that a search tree needs.
  `pointToPubkey`, `skToPk` and `ethAggregatePubkeys` return the structure, and the scheme operations take it.
  Key validation and the core verifications still take bytes, as the BLS signature draft writes them.
  A theorem about a key changes its statement only where the type forces it, with `.bytes` or `BLSPubkey.mk`.
  `Consensus.map_toValue_blsPubkey` (`Consensus/Proofs/Types.lean`) states that the SSZ values of keys are the values of their bytes.
  The SSZ, JSON and Python forms are those of the bytes, so no encoding changes.
  The C and Python function signatures stay the same.
  Migration: build a key with `BLSPubkey.mk`, and read its bytes with `.bytes`.

- In Lean, the kernel checks of the embedded trusted setup are gone, with `Proofs/Kzg/SetupTorsion/`, `Proofs/Kzg/SetupLagrange/`, `Proofs/Bls/G1TorsionCheck.lean`, `Proofs/Bls/G1NatCheck.lean` and the executable `gen-setup-tables`.
  `TrustedSetup.ofHex_torsion`, `TrustedSetup.ofHex_lagrangeTorsion`, `TrustedSetup.ofHex_lagrangeOfMonomial`, `TrustedSetup.ofHex_wellFormed`, `computeCellsAndKzgProofs_blob_spec_ofHex` and `recoverCellsAndKzgProofs_spec_ofHex` no longer exist.
  A caller that needs them states the subgroup membership of the embedded setup, or `TrustedSetup.LagrangeOfMonomial` of it, as a hypothesis, as the theorems on any setup do.
  `lake exe known-answers` checks both on compiled code, and CI runs it.

## 0.3.0

Released on 2026-11-06.

0.2.0 had Python bindings for BLS and KZG only.
In 0.3.0, the package `ethlib` has a subpackage for each layer of EthLib:

- `ethlib.cryptography`: `aes`, `bls`, `crc32`, `crc32c`, `ethash`, `hmac`, `kdf`, `keccak`, `kzg`, `secp256k1`, `secp256r1`, `sha256`, `sphincs`, `vrf` and `xmss`
- `ethlib.serialization`: `rlp` and `ssz`
- `ethlib.networking`: `devp2p`, `discv4`, `discv5`, `enr`, `forkid`, `gossip`, `reqresp`, `rlpx`, `snappy` and `varint`
- `ethlib.execution`: `blocks`, `evm`, `fees`, `network`, `pow`, `transactions` and `trie`, with `ethlib.precompiles`, `ethlib.state` and `ethlib.chain`
- `ethlib.consensus` and `ethlib.engine`, for the consensus layer and the Engine API

The sections below list the changes that a caller of 0.2.0, or of master before this release, may need to act on.

### Typed errors in the Python bindings

A failed call into the Python bindings now raises an exception that carries the code and the message of the Lean error ([#310](https://github.com/ethereum/EthLib/pull/310)).
Before, most failures raised a bare `RuntimeError` or `ValueError` with the name of the operation, and the Lean message went to standard error.

The new module `ethlib.errors` defines one exception class for each primitive, such as `KzgError` or `BlsError`.
Each class derives from `EthLibError`, which has two attributes:

- `code`, an integer that names the kind of failure;
- `message`, the text of the Lean error.

Each class also derives from the class that the same failure raised before: `RuntimeError`, `ValueError` or both.
So a caller that catches `RuntimeError` or `ValueError` still catches it.
A caller that parsed the text of an old message must now read `message`.
A message no longer starts with the name of the operation.

The Lean type of each error defines its codes, one for each constructor, from 1.
When one Python class carries several Lean error types, the second type takes its codes from 101, the third from 201, and so on.
A theorem for each error type shows that two errors with one code come from one constructor.

Code 0 means a failure that has no Lean error code.
Examples are an unknown fork name and an input that the export reads before the specification runs.
No Lean error type uses code 0.
Some checks on the type or the length of an argument run in C first, and raise `TypeError` or `ValueError` with no code.

The C signatures of the fallible exports change too.
Each one returns the code and the message of its error, in place of a Lean `IO` error.

### Precompiles

The module `ethlib.precompiles` reaches every precompile by its address, at a fork named by the caller.
`run(fork, address, data, gas)` returns the output, and `price(fork, address, data)` returns the gas that the call charges ([#459](https://github.com/ethereum/EthLib/pull/459)).
A failed call raises `PrecompileError`, whose code names the precompile.

Before the release, master also had the modules `ethlib.precompiles.ecrecover`, `modexp`, `sha256` and `ripemd160`, with the classes `EcrecoverError`, `ModexpError` and `Sha256PrecompileError`.
They are removed, and 0.3.0 does not have them.
A caller of `modexp.modexp(data, gas)` now calls `run(fork, 0x05, data, gas)`, and a caller of `modexp.gas_cost(data)` calls `price(fork, 0x05, data)`.

### Other changes that break callers

- The KZG operations take the trusted setup as an argument and no longer run in `IO` ([#235](https://github.com/ethereum/EthLib/pull/235)), and their byte inputs are typed ([#346](https://github.com/ethereum/EthLib/pull/346)).
- leanXMSS replaced XMSS, with two layers of height 16 ([#134](https://github.com/ethereum/EthLib/pull/134)), and hashes with Keccak-256 in place of BLAKE2s ([#138](https://github.com/ethereum/EthLib/pull/138)).
- The C exports moved into a Lean library of their own, so Lean code that imported them changes its imports ([#119](https://github.com/ethereum/EthLib/pull/119)).
- An integer argument out of its range raises `OverflowError`, as Python's own conversions to a C integer do ([#718](https://github.com/ethereum/EthLib/pull/718)).
  Before, an integer outside [0, 2^64), an EVM opcode above 255 and the range checks of the Python wrappers raised `ValueError`.
  A caller that caught `ValueError` for such an argument now catches `OverflowError`.
- `consensus.verify_data_column_sidecar` takes the signed block before the configuration, in the order of its native export ([#729](https://github.com/ethereum/EthLib/pull/729)).
