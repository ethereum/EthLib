module

public import EthLib.Base.ChainConfig.Networks
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Time

/-!
# Proofs: the two halves of mainnet, Sepolia and Hoodi agree

A network has an execution configuration, with fork times, and a consensus one, with fork epochs.

On each network, each fork that activates by time starts with the first epoch of that fork.

The exception is a fork of epoch 0 on Hoodi, which both halves hold active from genesis.

So on each network the two halves switch each fork by time at once, BPO1 and BPO2 included.
-/

@[expose] public section

namespace EthLib.Consensus.Config

open Base

/-- The first epoch of a fork in a configuration, if it names one, BPO forks included.

A consensus fork starts at its own epoch.

BPO1 to BPO5 start at the blob schedule epochs between the first epochs of Fulu and Gloas, in order.
-/
def scheduledEpoch (config : Config) (fork : Fork) : Option Epoch :=
  -- An entry at the first epoch of Fulu or Gloas sets the blob parameters of that fork.
  --
  -- So only an entry strictly between them is a BPO fork, and each epoch counts once.
  let epochs := ((config.BLOB_SCHEDULE.map (·.EPOCH)).filter fun epoch =>
    config.FULU_FORK_EPOCH < epoch && epoch < config.GLOAS_FORK_EPOCH).eraseDups
  -- The epoch of the schedule with `k` smaller epochs in the schedule.
  let nth (k : Nat) := epochs.find? fun epoch => (epochs.filter (· < epoch)).length = k
  match fork with
  | .bpo1 => nth 0
  | .bpo2 => nth 1
  | .bpo3 => nth 2
  | .bpo4 => nth 3
  | .bpo5 => nth 4
  -- Each consensus fork starts at its own epoch.
  | fork => config.activationEpoch fork

/-- The time, in seconds, at which an epoch starts, given the time of genesis. -/
def epochStartTime (preset : Preset) (config : Config) (genesisTime : UInt64) (epoch : Epoch) :
    Except ArithError UInt64 := do
  computeTimeAtSlot config genesisTime (← computeStartSlotAtEpoch preset epoch)

/-- The fork times of an execution configuration agree with the epochs of a consensus one.

Each fork by time starts with its first epoch.

A fork at epoch 0 is active from genesis, so its time can be earlier.

Each fork from Shapella on with a finite epoch in the consensus configuration has a time.

A fork later than every fork of the execution configuration needs none: its time is not set yet. -/
def ForkTimesAgree (chain : ChainConfig) (preset : Preset) (config : Config)
    (genesisTime : UInt64) : Prop :=
  (∀ fork time, (fork, Activation.time time) ∈ chain.activations →
    ∃ epoch, config.scheduledEpoch fork = some epoch ∧
      ((epochStartTime preset config genesisTime epoch).map UInt64.toNat = .ok time ∨
        (epoch = 0 ∧ time ≤ genesisTime.toNat))) ∧
  ∀ fork epoch, Fork.shapella ≤ fork →
    (∃ last activation, (last, activation) ∈ chain.activations ∧ fork ≤ last) →
    config.scheduledEpoch fork = some epoch →
    epoch ≠ FAR_FUTURE_EPOCH → ∃ time, (fork, Activation.time time) ∈ chain.activations

/-- On mainnet, each fork time starts the first epoch of its fork.

Each fork from Shapella on at a finite epoch has a time, up to BPO2.

Gloas starts at epoch 505600, but the mainnet row of EIP-7773 gives Glamsterdam no time yet.

The genesis time of mainnet is 1606824023, as its [description][mainnet] gives.

[mainnet]: https://github.com/eth-clients/mainnet/blob/8cad4805e9cb5aa5e8e74d30e3f5029a7f133372/README.md
-/
theorem forkTimesAgree_mainnet :
    ForkTimesAgree ChainConfig.mainnet .mainnet mainnet 1606824023 := by
  refine ⟨?_, ?_⟩
  · intro fork time mem
    simp only [ChainConfig.mainnet, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false,
      List.mem_nil_iff, or_false, false_or, Activation.time.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨_, rfl, Or.inl rfl⟩
  · intro fork epoch later covered named scheduled
    -- Every fork of the execution configuration is at most BPO2, so the fork is too.
    obtain ⟨last, activation, mem, below⟩ := covered
    have bounded : ∀ entry ∈ ChainConfig.mainnet.activations, entry.1 ≤ .bpo2 := by decide
    have top : fork ≤ .bpo2 := Nat.le_trans below (bounded _ mem)
    cases fork <;> (try exact absurd later (by decide)) <;> (try exact absurd top (by decide)) <;>
      simp (config := { decide := true }) [scheduledEpoch, activationEpoch, mainnet,
        List.eraseDups_cons] at named <;>
      subst named <;>
      simp_all [ChainConfig.mainnet]

/-- On Sepolia, each fork time starts the first epoch of its fork.

Each fork from Shapella on at a finite epoch has a time.

The genesis time of Sepolia is 1655733600, as its [description][sepolia] gives.

[sepolia]: https://github.com/eth-clients/sepolia/blob/7b1b9d9549787b6bbf538f943304c4cf84f7e39e/README.md
-/
theorem forkTimesAgree_sepolia :
    ForkTimesAgree ChainConfig.sepolia .mainnet sepolia 1655733600 := by
  refine ⟨?_, ?_⟩
  · intro fork time mem
    simp only [ChainConfig.sepolia, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false,
      List.mem_nil_iff, or_false, false_or, Activation.time.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, Or.inl rfl⟩
  · intro fork epoch later covered named scheduled
    cases fork <;> (try exact absurd later (by decide)) <;>
      simp (config := { decide := true }) [scheduledEpoch, activationEpoch, sepolia, mainnet,
        List.eraseDups_cons] at named <;>
      subst named <;>
      simp_all [ChainConfig.sepolia]

/-- On Hoodi, each fork time starts the first epoch of its fork.

Each fork from Shapella on at a finite epoch has a time.

Shapella and Dencun are active from genesis on both halves.

The genesis time of Hoodi is 1742213400, as its [description][hoodi] gives.

[hoodi]: https://github.com/eth-clients/hoodi/blob/615af5e5c734f1515f1ee1b9f935220bb2601b50/README.md
-/
theorem forkTimesAgree_hoodi : ForkTimesAgree ChainConfig.hoodi .mainnet hoodi 1742213400 := by
  refine ⟨?_, ?_⟩
  · intro fork time mem
    simp only [ChainConfig.hoodi, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false,
      List.mem_nil_iff, or_false, false_or, Activation.time.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> first
        | exact ⟨_, rfl, Or.inl rfl⟩
        | exact ⟨_, rfl, Or.inr ⟨rfl, by decide⟩⟩
  · intro fork epoch later covered named scheduled
    cases fork <;> (try exact absurd later (by decide)) <;>
      simp (config := { decide := true }) [scheduledEpoch, activationEpoch, hoodi, mainnet,
        List.eraseDups_cons] at named <;>
      subst named <;>
      simp_all [ChainConfig.hoodi]

end EthLib.Consensus.Config
