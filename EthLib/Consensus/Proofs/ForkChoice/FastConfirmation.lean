module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.AnchorApriori
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Committees
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedRoot
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedWalk
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Contexts
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutyWindows
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.FinalizedSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalAnchor
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestUnslashed
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.IncludedVotes
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Indicators
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginEquivocation
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginFall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginRise
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginSlashedRise
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootHeld
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Sets
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCountStaleHead
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetScore
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmationSafety

/-!
# Proofs: the fast confirmation rule

This entry gathers the proofs about the fast confirmation rule, without adding any.

They cover the arithmetic of the rule, how it chooses the confirmed block and the tests it passes.

Other proofs tie the stake tests of the rule to the supporters and the committees it reads.

One module turns an assumed honest vote count into concrete voters when the one-third test passes.

Another derives that count from a bound on the Byzantine stake.

The bound is on the committees of the epoch so far and on the slots to come.

Another shows that honest votes over a whole epoch keep the block on the head chain.

It requires votes only in that epoch, with the committee check on each selected vote.

For the head result, the epoch and its vote condition are witnesses of the same stake margin.

Its alternative conclusion is a hash collision between blocks of two honest stores.

It assumes the stake margin, the ancestry at earlier slots and a compatible finalized checkpoint.

It also assumes that delayed blocks pass the handler and that stores process messages on time.

Historical anchor transport derives later head ancestry from a guarded margin, or returns evidence.

It retains committee agreement, historical coverage, drift and finality conditions as hypotheses.

When the two-thirds test on the current target passes, honest voters sign that target.

Those voters hold two thirds of the active balance, given an honest count and coverage of the heads.

Another module gives the coverage of a walk of roots from that of its start and a step per member.

The last confirmed root of one honest validator's consecutive calls is on up-to-date honest heads.

That holds from the slot after the last call to a horizon, unless stores collide or evidence holds.

Before Gloas, so is the root of each call, from its following slot through the limit.
-/
