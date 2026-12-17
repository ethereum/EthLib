module

public import EthLib.Base.ChainConfig.Networks
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Time

/-!
# Proofs: the two halves of Sepolia and Hoodi agree

A network has an execution configuration, with fork times, and a consensus one, with fork epochs.

On Sepolia and Hoodi, each fork time is the start of the first epoch of that fork.

So the two halves of each network switch forks at the same moment, BPO1 and BPO2 included.
-/

@[expose] public section

namespace EthLib.Consensus.Config

open Base

/-- The first epoch of a fork in a configuration, if it names one.

BPO1 to BPO5 start at the entries of the blob schedule, in the order of the list. -/
def forkEpoch (config : Config) : Fork → Option Epoch
  | .bpo1 => config.BLOB_SCHEDULE[0]?.map (·.EPOCH)
  | .bpo2 => config.BLOB_SCHEDULE[1]?.map (·.EPOCH)
  | .bpo3 => config.BLOB_SCHEDULE[2]?.map (·.EPOCH)
  | .bpo4 => config.BLOB_SCHEDULE[3]?.map (·.EPOCH)
  | .bpo5 => config.BLOB_SCHEDULE[4]?.map (·.EPOCH)
  | fork => config.activationEpoch fork

/-- The time at the start of an epoch, in seconds, from the time of genesis. -/
def epochStartTime (preset : Preset) (config : Config) (genesisTime : UInt64) (epoch : Epoch) :
    Except ArithError UInt64 := do
  computeTimeAtSlot config genesisTime (← computeStartSlotAtEpoch preset epoch)

/-- The fork times of an execution configuration agree with the epochs of a consensus one.

Each fork by time starts with its first epoch.

A fork at epoch 0 is active from genesis, so its time can be earlier.

Each fork from Shapella on that the consensus configuration schedules has a time. -/
def ForkTimesAgree (chain : ChainConfig) (preset : Preset) (config : Config)
    (genesisTime : UInt64) : Prop :=
  (∀ fork time, (fork, Activation.time time) ∈ chain.activations →
    ∃ epoch, config.forkEpoch fork = some epoch ∧
      ((epochStartTime preset config genesisTime epoch).map UInt64.toNat = .ok time ∨
        (epoch = 0 ∧ time ≤ genesisTime.toNat))) ∧
  ∀ fork epoch, Fork.shapella ≤ fork → config.forkEpoch fork = some epoch →
    epoch ≠ FAR_FUTURE_EPOCH → ∃ time, (fork, Activation.time time) ∈ chain.activations

/-- On Sepolia, each fork time starts the first epoch of its fork.

The genesis state of Sepolia has its earliest genesis time plus its genesis delay as its time. -/
theorem forkTimesAgree_sepolia :
    ForkTimesAgree ChainConfig.sepolia .mainnet sepolia
      (sepolia.MIN_GENESIS_TIME + sepolia.GENESIS_DELAY) := by
  refine ⟨?_, ?_⟩
  · intro fork time mem
    simp only [ChainConfig.sepolia, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false,
      List.mem_nil_iff, or_false, false_or, Activation.time.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, Or.inl rfl⟩
  · intro fork epoch later named scheduled
    cases fork <;> (try exact absurd later (by decide)) <;>
      simp [forkEpoch, activationEpoch, sepolia, mainnet] at named <;> subst named <;>
      simp_all [ChainConfig.sepolia]

/-- On Hoodi, each fork time starts the first epoch of its fork.

Shapella and Dencun are active from genesis on both halves.

The genesis state of Hoodi has its earliest genesis time plus its genesis delay as its time. -/
theorem forkTimesAgree_hoodi :
    ForkTimesAgree ChainConfig.hoodi .mainnet hoodi
      (hoodi.MIN_GENESIS_TIME + hoodi.GENESIS_DELAY) := by
  refine ⟨?_, ?_⟩
  · intro fork time mem
    simp only [ChainConfig.hoodi, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false,
      List.mem_nil_iff, or_false, false_or, Activation.time.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> first
        | exact ⟨_, rfl, Or.inl rfl⟩
        | exact ⟨_, rfl, Or.inr ⟨rfl, by decide⟩⟩
  · intro fork epoch later named scheduled
    cases fork <;> (try exact absurd later (by decide)) <;>
      simp [forkEpoch, activationEpoch, hoodi, mainnet] at named <;> subst named <;>
      simp_all [ChainConfig.hoodi]

end EthLib.Consensus.Config
