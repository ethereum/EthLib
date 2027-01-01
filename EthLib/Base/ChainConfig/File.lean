module

public import EthLib.Base.ChainConfig.Basic
public import Lean.Data.Json

/-!
# `Base.ChainConfig.File`

The fork times and blob schedules of a chain, as the configuration file of a client gives them.

[EIP-7840][eip-7840] adds an object of blob schedules, with one entry per fork name.

[EIP-7892][eip-7892] gives the time of each fork in a key made of its name and `Time`.

[eip-7840]: https://eips.ethereum.org/EIPS/eip-7840#specification
[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration
-/

@[expose] public section

namespace EthLib.Base.ChainConfig.File

open Lean (Json ToJson toJson)

/-- The name that a configuration file gives Heze, `bogota`, so its time key is `bogotaTime`.

The [heze-devnet-0][devnet] network activates the execution side of Heze at `bogotaTime`.

No EIP names it, and the name is still in discussion ([genesis-generator#374][gen]).

So this definition alone holds it, for the time key and the blob schedule key alike.

[devnet]: https://notes.ethereum.org/@ethpandaops/heze-devnet-0
[gen]: https://github.com/ethpandaops/ethereum-genesis-generator/issues/374 -/
def HEZE_CONFIG_NAME : String := "bogota"

/-- Each fork that activates by time, with the name that a configuration file gives it. -/
def forkNames : List (Fork × String) := [
  -- EIP-6953: Shanghai, the execution side of Shapella.
  -- https://eips.ethereum.org/EIPS/eip-6953#post-merge-upgrades
  (.shapella, "shanghai"),
  -- EIP-7569: Cancun, the execution side of Dencun.
  -- https://eips.ethereum.org/EIPS/eip-7569
  (.dencun, "cancun"),
  -- EIP-7600: Prague, the execution side of Pectra.
  -- https://eips.ethereum.org/EIPS/eip-7600
  (.pectra, "prague"),
  -- EIP-7607: Osaka, the execution side of Fusaka.
  -- https://eips.ethereum.org/EIPS/eip-7607
  (.fusaka, "osaka"),
  -- EIP-7892: the BPO forks, named `bpo1`, `bpo2` and so on.
  -- https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration
  (.bpo1, "bpo1"), (.bpo2, "bpo2"), (.bpo3, "bpo3"), (.bpo4, "bpo4"), (.bpo5, "bpo5"),
  -- Hoodi genesis file: Amsterdam, since no EIP names the execution side of Glamsterdam.
  -- https://github.com/eth-clients/hoodi/blob/766d69ecc412b969d036535df8ef88e30e175113/metadata/genesis.json#L23
  (.glamsterdam, "amsterdam"),
  -- The heze-devnet-0 network: Bogota, a name that is not settled yet.
  -- https://notes.ethereum.org/@ethpandaops/heze-devnet-0
  (.heze, HEZE_CONFIG_NAME)
]

/-- Why a configuration file cannot be read. -/
inductive Error where
  /-- The file is not a JSON object. -/
  | configNotObject
  /-- The blob schedules are present, not null, and not a JSON object. -/
  | blobScheduleNotObject
  /-- The time of a fork is not a natural number below `2^64`.

  The fork identifier holds each fork time as a `uint64`. -/
  | forkTimeInvalid (fork : Fork)
  /-- The entry of a fork is not an object with three natural numbers. -/
  | blobEntryMalformed (fork : Fork)
  /-- The entry of a fork breaks a bound of a blob schedule, and the reason names the first one.

  The blob gas of the maximum stays below `2^64`, so a target or a maximum of `2^64` is refused. -/
  | blobEntryOutOfBounds (fork : Fork) (reason : BlobScheduleError)
  /-- A fork has an entry, but the file gives it no time. -/
  | blobEntryWithoutTime (fork : Fork)
  /-- The forks of the result do not activate in the order of the timeline. -/
  | forksNotOrdered
  deriving DecidableEq, Repr

/-- The code of an error at the C boundary, one for each constructor. -/
def Error.code : Error → UInt32
  | .configNotObject => 1
  | .blobScheduleNotObject => 2
  | .forkTimeInvalid _ => 3
  | .blobEntryMalformed _ => 4
  | .blobEntryOutOfBounds _ _ => 5
  | .blobEntryWithoutTime _ => 6
  | .forksNotOrdered => 7

/-- The time that the file gives a fork, if it gives one.

A JSON number reads as a natural number when it has no fraction part.

So `1e3` reads as 1000, and `1000.0` is refused. -/
def readForkTime (j : Json) (fork : Fork) (name : String) : Except Error (Option Nat) :=
  -- The key of a fork's time is its name followed by `Time`, such as `cancunTime`.
  match j.getObjVal? (name ++ "Time") with
  | .error _ => pure none
  | .ok v => match v.getNat? with
    -- The fork identifier hashes a fork time in 64 bits, so a larger time is refused.
    | .ok t => if t < ACTIVATION_BOUND then pure (some t) else throw (.forkTimeInvalid fork)
    | .error _ => throw (.forkTimeInvalid fork)

/-- The blob schedule of one entry: its target, maximum and update fraction. -/
def readBlobSchedule (fork : Fork) (v : Json) : Except Error BlobSchedule :=
  match v.getObjValAs? Nat "target", v.getObjValAs? Nat "max",
      v.getObjValAs? Nat "baseFeeUpdateFraction" with
  | .ok target, .ok max, .ok fraction =>
    -- The numbers must meet the bounds of a blob schedule, which keep the first two in 64 bits.
    match BlobSchedule.ofNat target max fraction with
    | .ok blobSchedule => pure blobSchedule
    | .error reason => throw (.blobEntryOutOfBounds fork reason)
  | _, _, _ => throw (.blobEntryMalformed fork)

/-- The activation by time that a configuration gives a fork, if it gives one. -/
def forkTimeOf (config : ChainConfig) (fork : Fork) : Option Nat :=
  config.activations.findSome? fun (other, activation) =>
    match activation with
    | .time time => if other = fork then some time else none
    | .block _ => none

/-- The blob schedule that a configuration keeps for a fork, if it keeps one. -/
def blobScheduleOf (config : ChainConfig) (fork : Fork) : Option BlobSchedule :=
  config.blobSchedules.findSome? fun entry =>
    if entry.fork = some fork then some entry.blobSchedule else none

/-- The time and the blob schedule that a configuration file gives one fork. -/
structure ForkEntry where
  /-- The activation time of the fork, if the file or the base gives one. -/
  time : Option Nat
  /-- The blob schedule of the fork, if the file gives one. -/
  blobSchedule : Option BlobSchedule
  deriving DecidableEq, Repr

/-- The time and the blob schedule of one fork, from the file and the base. -/
def readFork (base : ChainConfig) (j blobScheduleObject : Json) (fork : Fork) (name : String) :
    Except Error ForkEntry := do
  -- The time of the file, else the time of the base.
  --
  -- The file may leave out a time that the base gives.
  --
  -- EIP-7892 requires a time only for a fork after Prague.
  let time := (← readForkTime j fork name) <|> forkTimeOf base fork
  -- The entry of the fork, from Dencun on.
  --
  -- Blob schedules start at Dencun, as in the object of EIP-7840, so an earlier entry is ignored.
  let blobSchedule ← if .dencun ≤ fork then
      match blobScheduleObject.getObjVal? name with
      | .error _ => pure none
      | .ok v => some <$> readBlobSchedule fork v
    else pure none
  -- An entry needs a time for its fork: without one, it would have no activation.
  if time.isNone ∧ blobSchedule.isSome then throw (.blobEntryWithoutTime fork)
  return { time, blobSchedule }

/-- A base chain configuration, updated with the fork times and blob schedules of a file. -/
def read (base : ChainConfig) (j : Json) : Except Error ChainConfig := do
  -- The file is a JSON object, the one that a genesis file nests under `config`.
  unless j matches .obj _ do throw .configNotObject
  -- An absent blob schedule object reads as null, which holds no entry.
  let blobScheduleObject := j.getObjValD "blobSchedule"
  unless (blobScheduleObject matches .obj _) || (blobScheduleObject matches .null) do
    throw .blobScheduleNotObject
  -- The time and the entry of each named fork, in the order of the timeline.
  --
  -- A name in the file that no fork has is ignored.
  --
  -- A fork that the file does not time keeps the time of the base.
  let forks ← forkNames.mapM fun (fork, name) => do
    return (fork, ← readFork base j blobScheduleObject fork name)
  -- The chain ID and the deposit contract stay those of the base.
  let config : ChainConfig := { base with
    -- The forks by block number of the base, then the named forks by time.
    --
    -- Last come the forks by time of the base that have no name in a file.
    activations := base.activations.filter (fun (_, activation) => activation matches .block _) ++
      forks.filterMap (fun (fork, entry) => entry.time.map fun time => (fork, .time time)) ++
      base.activations.filter fun (fork, activation) =>
        activation matches .time _ ∧ fork ∉ forkNames.map Prod.fst
    -- Each entry of the file, activated at the time of its fork.
    --
    -- The blob schedules come from the file, and replace those of the base.
    --
    -- A fork without an entry keeps the blob schedule before it.
    --
    -- For example, Fusaka keeps the blob schedule of Pectra on Hoodi.
    --
    -- EIP-7892 asks a fork that changes the blob schedule for an entry:
    -- https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration
    --
    -- A file without one gives that fork the blob schedule before it.
    blobSchedules := forks.filterMap fun (fork, entry) =>
      match entry.time, entry.blobSchedule with
      | some time, some blobSchedule =>
        some { fork := some fork, activation := .time time, blobSchedule }
      | _, _ => none }
  -- The forks of the result must activate in the order of the timeline.
  unless decide config.Ordered do throw .forksNotOrdered
  return config

/-- The entry of a blob schedule: its target, maximum and update fraction, as JSON numbers. -/
def blobScheduleJson (s : BlobSchedule) : Json :=
  Json.mkObj [("target", toJson s.target.toNat), ("max", toJson s.max.toNat),
    ("baseFeeUpdateFraction", toJson s.baseFeeUpdateFraction)]

/-- The configuration file of a chain configuration: its fork times and blob schedules. -/
def write (config : ChainConfig) : Json :=
  Json.mkObj <|
    -- One entry for each named fork that keeps a blob schedule: the first one kept with that fork.
    --
    -- An entry has no time of its own: it activates with its fork, by time.
    --
    -- A blob schedule without a fork, or of a fork with no name, is left out.
    --
    -- So is a later blob schedule of the same fork.
    --
    -- The reader ignores an entry before Dencun, so a blob schedule of Shanghai does not read back.
    ("blobSchedule", Json.mkObj (forkNames.filterMap fun (fork, name) =>
      (blobScheduleOf config fork).map fun blobSchedule =>
        (name, blobScheduleJson blobSchedule))) ::
    -- One time key for each named fork that activates by time.
    --
    -- The time of a fork with no name in a file is left out.
    forkNames.filterMap fun (fork, name) =>
      (forkTimeOf config fork).map fun time => (name ++ "Time", toJson time)

/-- A configuration that a configuration file holds whole, so that the writer loses nothing. -/
def Writable (config : ChainConfig) : Prop :=
  -- Its forks and blob schedules are in the order of the timeline.
  config.Ordered ∧
  -- Each fork that activates by time has a name in a file, and a time below `2^64`.
  (∀ fork time, (fork, Activation.time time) ∈ config.activations →
    fork ∈ forkNames.map Prod.fst ∧ time < ACTIVATION_BOUND) ∧
  -- Each blob schedule belongs to a fork, in the order of the forks.
  config.blobSchedules.Pairwise (fun earlier later =>
    ∀ fork fork', earlier.fork = some fork → later.fork = some fork' → fork < fork') ∧
  -- Each belongs to a fork from Dencun on, and activates with it, by time.
  (∀ entry ∈ config.blobSchedules,
    ∃ fork time, entry.fork = some fork ∧ .dencun ≤ fork ∧ entry.activation = .time time ∧
      (fork, Activation.time time) ∈ config.activations)

end EthLib.Base.ChainConfig.File
