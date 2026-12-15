module

public import EthLib.Base.Address
public import EthLib.Base.Fork
public import EthLib.Base.ChainConfig.Activation
public import EthLib.Base.ChainConfig.BlobSchedule

/-!
# `Base.ChainConfig.Basic`

The configuration of an execution chain, and the fork and blob schedule active at a block.
-/

@[expose] public section

namespace EthLib.Base

/-- The configuration of an execution chain. -/
structure ChainConfig where
  /-- The 64-bit chain ID that a transaction signs, from EIP-155. -/
  chainId : UInt64
  /-- The deposit contract, whose logs give a block's deposit requests from Pectra on (EIP-6110). -/
  depositContractAddress : Address
  /-- Each fork with its activation, in timeline order.

  Consensus-only forks activate by epoch, so they are absent. -/
  activations : List (Fork × Activation)
  /-- The chain's own blob schedules of [EIP-7892][eip-7892], in order, each with its activation.

  Each carries its fork, if any, as [EIP-7840][eip-7840] keys it, so forks at one time stay apart.

  [eip-7840]: https://eips.ethereum.org/EIPS/eip-7840#specification
  [eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration -/
  blobSchedules : List (Option Fork × Activation × BlobSchedule) := []
  /-- The accounts whose nonce [EIP-8253][eip-8253] sets to 1 at the provisional fork.

  The list holds exactly the accounts with nonce 0, no code and some storage before that block.

  A chain with no such account has an empty list.

  [EIP-8081][eip-8081] considers EIP-8253 for Hegotá, and EthLib places it at the provisional fork.

  [eip-8253]: https://github.com/ethereum/EIPs/blob/0cc66cb8a489925c5a56ff2df112cbcd1293c148/EIPS/eip-8253.md#account-list
  [eip-8081]: https://github.com/ethereum/EIPs/blob/0cc66cb8a489925c5a56ff2df112cbcd1293c148/EIPS/eip-8081.md#considered-for-inclusion -/
  zeroNonceStorageAccounts : List Address := []
  deriving DecidableEq, Repr

namespace ChainConfig

/-- The forks and blob schedules are listed in timeline order, as [EIP-6122][eip-6122] orders them.

[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#additional-rules
-/
def Ordered (config : ChainConfig) : Prop :=
  -- Each fork activates no earlier than the forks before it.
  --
  -- So Petersburg never activates before Constantinople, a case that EIP-1716 sets apart.
  config.activations.Pairwise (fun x y => x.1 < y.1 ∧ x.2 ≤ y.2) ∧
    -- Each blob schedule activates no earlier than the previous ones.
    config.blobSchedules.Pairwise fun x y => x.2.1 ≤ y.2.1

instance (config : ChainConfig) : Decidable config.Ordered :=
  inferInstanceAs (Decidable (List.Pairwise _ _ ∧ List.Pairwise _ _))

/-- Whether no fork by timestamp precedes a fork by block, as [EIP-6122][eip-6122] requires.

[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#additional-rules -/
def blockForksPrecedeTimeForks (activations : List (Fork × Activation)) : Bool :=
  -- Check each fork by block, and let each fork by timestamp pass.
  activations.all fun (g, b) => !(b matches .block _) ||
    -- Every fork earlier than it in the timeline must be by block too.
    activations.all fun (f, a) => a matches .block _ || !decide (f < g)

/-- The latest fork whose activation the block has reached, or none.

Of two forks at one block the later wins, as [EIP-1716][eip-1716] requires for Petersburg.

[eip-1716]: https://eips.ethereum.org/EIPS/eip-1716 -/
def activeFork (config : ChainConfig) (number timestamp : Nat) : Option Fork :=
  -- Fold from the end, keeping the latest reached fork.
  config.activations.foldr (init := none) fun (fork, activation) later =>
    if activation.reached number timestamp then
      match later with
      -- A later reached fork wins, as Petersburg wins over Constantinople.
      | some other => if fork ≤ other then some other else some fork
      | none => some fork
    else later

/-- The last blob schedule in the list whose activation the block has reached, if any.

Without one, the block's fork uses the schedule of its EIPs. -/
def blobScheduleAt (config : ChainConfig) (number timestamp : Nat) : Option BlobSchedule :=
  -- Search from the end, so of two schedules at one block the later one holds.
  (config.blobSchedules.reverse.find? fun entry => entry.2.1.reached number timestamp).map
    (·.2.2)

end ChainConfig

end EthLib.Base
