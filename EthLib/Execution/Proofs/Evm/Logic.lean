module

-- This import gives the frames that a frame reaches.
public import EthLib.Execution.Proofs.Evm.Logic.Reach
-- This import gives triples over those frames.
public import EthLib.Execution.Proofs.Evm.Logic.Triple
-- This import gives the weakest precondition of every opcode, and the theorem that states it.
public import EthLib.Execution.Proofs.Evm.Logic.Wp
public import EthLib.Execution.Proofs.Evm.Logic.Symbolic
-- This import gives rules for loops.
public import EthLib.Execution.Proofs.Evm.Logic.Loop
public import EthLib.Execution.Proofs.Evm.Logic.Subroutine
-- A triple over frames that send messages takes an assumption on the frames that end the messages.
--
-- Its run may also abort, when the runner of messages fails.
public import EthLib.Execution.Proofs.Evm.Logic.Message
-- Every frame of a run has the jump destinations of its code.
public import EthLib.Execution.Proofs.Evm.Logic.Code
-- Another form of triple lets the runner fail with any error.
--
-- It names the messages on which a run may stop because the runner fails.
public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
-- A rule for calls in that form also follows an EIP-7702 delegation to the code of the delegate.
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.Logic.Call
public import EthLib.Execution.Proofs.Evm.Logic.CallSteps
public import EthLib.Execution.Proofs.Evm.Logic.Keeps
public import EthLib.Execution.Proofs.Evm.Logic.Log
public import EthLib.Execution.Proofs.Evm.Logic.Static
public import EthLib.Execution.Proofs.Evm.Logic.Create
public import EthLib.Execution.Proofs.Evm.Logic.Deposit
public import EthLib.Execution.Proofs.Evm.Logic.MeterCreate
public import EthLib.Execution.Proofs.Evm.Logic.Callee
-- This import gives rules for opcodes.
public import EthLib.Execution.Proofs.Evm.Logic.Rules
public import EthLib.Execution.Proofs.Evm.Logic.Environment
public import EthLib.Execution.Proofs.Evm.Logic.Accounts
public import EthLib.Execution.Proofs.Evm.Logic.Copy
public import EthLib.Execution.Proofs.Evm.Logic.Region
public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Slots
public import EthLib.Execution.Proofs.Evm.Logic.Effect
-- A message to a precompile runs it, and two rules for CALL read what it returns.
public import EthLib.Execution.Proofs.Evm.Logic.Precompile
public import EthLib.Execution.Proofs.Evm.Logic.NewAccount
public import EthLib.Execution.Proofs.Evm.Logic.Branch
public import EthLib.Execution.Proofs.Evm.Logic.Stack
public import EthLib.Execution.Proofs.Evm.Logic.StackN
-- A code can be stored as one number.
public import EthLib.Execution.Proofs.Evm.Logic.NatCode
-- A template lemma proves one shape of block at any offset of any code that holds its bytes.
public import EthLib.Execution.Proofs.Evm.Logic.Template
public import EthLib.Execution.Proofs.Evm.Logic.Relocated
-- A tactic steps through the opcodes of a code.
public import EthLib.Execution.Proofs.Evm.Logic.Steps
public import EthLib.Execution.Proofs.Evm.Logic.GasMono
public import EthLib.Execution.Proofs.Evm.Logic.RunMono
public import EthLib.Execution.Proofs.Evm.Logic.NoAbort
public import EthLib.Execution.Proofs.Evm.Logic.Fault
-- The tables of the opcodes give the halts on a short stack and on a bad immediate byte.
public import EthLib.Execution.Proofs.Evm.Logic.FaultTables
-- From Glamsterdam, SSTORE under the state gas meter halts out of gas exactly by three checks.
public import EthLib.Execution.Proofs.Evm.Logic.SstoreGas
-- By steps monotone in gas, a run with less gas follows the run with more gas, or it fails.
public import EthLib.Execution.Proofs.Evm.Logic.LessGas
-- On a code of opcodes monotone in gas, a specification over the steps is one over those steps.
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode
-- Upper bounds on the gas of a run add along code and loops, and take the larger branch.
public import EthLib.Execution.Proofs.Evm.Logic.Cost
public import EthLib.Execution.Proofs.Evm.Logic.CostFrames
-- A specification to frames with no error gives a run that succeeds.
public import EthLib.Execution.Proofs.Evm.Logic.RunsOk
public import EthLib.Execution.Proofs.Evm.Logic.Marks
-- A triple over one counter, with messages, carries to the state gas meter of EIP-8037.
public import EthLib.Execution.Proofs.Evm.Logic.MeterRun
-- A cost over one counter bounds the execution gas and the reservoir under that meter.
public import EthLib.Execution.Proofs.Evm.Logic.MeterCost
-- STATICCALL to no code fails closed under that meter.
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter
-- A gas-monotone counter specification of a frame carries to any lawful meter.
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame
-- Under any meter, GAS and a call with no value of its own step as their cases say.
public import EthLib.Execution.Proofs.Evm.Logic.CallStepMeter
-- Under the state gas meter, a clean run with less gas or reservoir ends beside a richer halt.
public import EthLib.Execution.Proofs.Evm.Logic.LessStateGas
-- On opcodes that charge only execution gas, a run under that meter is exact.
public import EthLib.Execution.Proofs.Evm.Logic.MeterExact
-- Under that meter, the state gas used less that of the fresh slots is kept by steps and calls.
--
-- A static message uses none, so a covered run keeps the ledger of its start.
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger

/-!
# `EthLib.Execution.Proofs.Evm.Logic`

A program logic over EVM bytecode.

Over steps monotone in gas, a specification to a halt fixes the end of every run that succeeds.
-/
