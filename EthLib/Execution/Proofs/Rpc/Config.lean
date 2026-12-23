module

public import EthLib.Execution.Rpc.Config
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonLaws

/-!
# Proofs: the configuration report

The precompile names cover exactly the addresses that transaction execution warms.

Each system contract of a fork is stated with the fork that it starts at.

A reported configuration uses the checksum and blob schedule of its activation.

The BPO forks keep Osaka's precompiles and system contracts.

The current configuration is the last the head reached, and the next and last come after it.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Networking.Devp2p (ForkSchedule activationValue)
open EthLib.Execution.Fees.BlobBaseFee (chainBlobSchedule)
open EthLib.Serialization.JsonRpc (dataJson)

/-- The named precompiles have exactly the addresses that transaction processing uses. -/
theorem configPrecompiles_addresses (fork : Fork) :
    (configPrecompiles fork).map Prod.snd = Transactions.precompileAddresses fork := by
  simp [configPrecompiles, Transactions.precompileAddresses, Function.comp_def]

/-- The precompiles of the table have pairwise different names. -/
theorem precompileName_pairwise :
    Evm.Precompiles.ADDRESSES.Pairwise (fun a b => precompileName a ≠ precompileName b) := by
  decide

/-- No active precompile name can overwrite another name in the JSON object. -/
theorem configPrecompiles_distinct (fork : Fork) :
    (configPrecompiles fork).Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold configPrecompiles
  rw [List.pairwise_map]
  exact precompileName_pairwise.filter _

/-- The system contracts and the chain's deposit contract have distinct names. -/
theorem configSystemContracts_distinct (config : ChainConfig) (fork : Fork) :
    (configSystemContracts config fork).Pairwise (fun a b => a.1 ≠ b.1) := by
  have names : (Blocks.SYSTEM_CONTRACTS.map (·.name) ++ ["DEPOSIT_CONTRACT_ADDRESS"]).Nodup :=
    by decide
  have sub : List.Sublist ((configSystemContracts config fork).map Prod.fst)
      (Blocks.SYSTEM_CONTRACTS.map (·.name) ++ ["DEPOSIT_CONTRACT_ADDRESS"]) := by
    rw [configSystemContracts, List.map_append]
    apply List.Sublist.append
    · rw [List.map_map]
      exact List.filter_sublist.map Blocks.SystemContract.name
    · split <;> simp
  simpa only [List.Nodup, List.pairwise_map] using sub.nodup names

/-- For an active fork from Dencun through Hegotá, the configuration exists under two conditions.

The chain ID must be nonzero and each fork block or time already reached must be below `2^64`. -/
theorem configObject_exists {s : ForkSchedule} {number time : Nat} {fork : Fork}
    (active : s.config.activeFork number (max s.genesisTime time) = some fork)
    (since : .dencun ≤ fork) (supported : fork ≤ .hegota)
    (nonzero : s.config.chainId ≠ 0)
    (bounded : (s.passed number (max s.genesisTime time)).all
      (fun a => activationValue a < 2 ^ 64) = true) :
    ∃ c, configObject s number time = .ok c ∧ c.fork = fork := by
  simp [configObject, active, since, supported, nonzero, bounded, pure, Except.pure]

/-- A successful report fixes each of its fields from the schedule, the number and the time. -/
theorem configObject_eq_ok {s : ForkSchedule} {number time : Nat} {c : ConfigObject}
    -- The configuration at the block number and the activation time is `c`.
    (made : configObject s number time = .ok c) :
    -- Its fork is the one active at that time, or at genesis if the time is earlier.
    s.config.activeFork number (max s.genesisTime time) = some c.fork ∧
      -- Its activation time is the given time.
      c.activationTime = time ∧
      -- Its chain ID is that of the chain.
      c.chainId = s.config.chainId ∧
      -- Its checksum is the hash of the fork ID at that activation.
      c.forkId = (s.forkId number (max s.genesisTime time)).hash ∧
      -- Its blob schedule is that of the chain for its fork at that activation.
      c.blobSchedule =
        chainBlobSchedule s.config c.fork number (max s.genesisTime time) c.sinceDencun ∧
      -- Its precompiles are those named for its fork.
      c.precompiles = configPrecompiles c.fork ∧
      -- Its system contracts are those of the chain for its fork.
      c.systemContracts = configSystemContracts s.config c.fork := by
  cases active : s.config.activeFork number (max s.genesisTime time) with
  | none =>
    simp [configObject, active, throw, throwThe, MonadExceptOf.throw] at made
  | some fork =>
    by_cases since : .dencun ≤ fork
    · by_cases supported : fork ≤ .hegota
      · by_cases nonzero : s.config.chainId ≠ 0
        · by_cases bounded : (s.passed number (max s.genesisTime time)).all
              (fun a => activationValue a < 2 ^ 64) = true
          · simp [configObject, active, since, supported, nonzero, bounded,
              pure, Except.pure] at made
            cases made
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [configObject, active, since, supported, nonzero, bounded, bind, Except.bind,
              throw, throwThe, MonadExceptOf.throw] at made
        · simp [configObject, active, since, supported, nonzero, bind, Except.bind,
            throw, throwThe, MonadExceptOf.throw] at made
      · simp [configObject, active, since, supported, bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw] at made
    · simp [configObject, active, since, throw, throwThe, MonadExceptOf.throw] at made

/-- The report's fork ID is the `FORK_HASH` that the node announces at the activation. -/
theorem configObject_forkId {s : ForkSchedule} {number time : Nat} {c : ConfigObject}
    (made : configObject s number time = .ok c) :
    c.forkId = (s.forkId number (max s.genesisTime time)).hash :=
  (configObject_eq_ok made).2.2.2.1

/-- A reported precompile list contains every active address and no other address. -/
theorem configObject_precompiles {s : ForkSchedule} {number time : Nat} {c : ConfigObject}
    (made : configObject s number time = .ok c) :
    c.precompiles.map Prod.snd = Transactions.precompileAddresses c.fork := by
  rw [(configObject_eq_ok made).2.2.2.2.2.1]
  exact configPrecompiles_addresses c.fork

/-- The reported blob schedule is the chain's blob schedule at this configuration's activation. -/
theorem configObject_blobSchedule {s : ForkSchedule} {number time : Nat} {c : ConfigObject}
    (made : configObject s number time = .ok c) :
    c.blobSchedule =
      chainBlobSchedule s.config c.fork number (max s.genesisTime time) c.sinceDencun :=
  (configObject_eq_ok made).2.2.2.2.1

/-- The JSON fork ID is the four-byte `FORK_HASH` that the node announces at the activation. -/
theorem getObjVal_configObject_forkId {s : ForkSchedule} {number time : Nat} {c : ConfigObject}
    (made : configObject s number time = .ok c) :
    c.toJson.getObjVal? "forkId" =
      .ok (dataJson (s.forkId number (max s.genesisTime time)).hash.toList) := by
  have field : c.toJson.getObjVal? "forkId" = .ok (dataJson c.forkId.toList) := by
    unfold ConfigObject.toJson
    exact EthLib.Base.Json.getObjVal?_mkObj (by simp) (by simp)
  rw [field, configObject_forkId made]

/-- The JSON blob schedule has the three numbers of the object's blob schedule. -/
theorem getObjVal_configObject_blobSchedule (c : ConfigObject) :
    c.toJson.getObjVal? "blobSchedule" = .ok (Lean.Json.mkObj [
      ("baseFeeUpdateFraction", Lean.toJson c.blobSchedule.baseFeeUpdateFraction),
      ("max", Lean.toJson c.blobSchedule.max.toNat),
      ("target", Lean.toJson c.blobSchedule.target.toNat)]) := by
  unfold ConfigObject.toJson
  exact EthLib.Base.Json.getObjVal?_mkObj (by simp) (by simp)

private theorem getObjVal_configAddressesJson {entries : List (String × Address)}
    {name : String} {address : Address}
    (distinct : entries.Pairwise (fun a b => a.1 ≠ b.1)) (member : (name, address) ∈ entries) :
    (configAddressesJson entries).getObjVal? name = .ok (dataJson address.toList) := by
  unfold configAddressesJson
  apply EthLib.Base.Json.getObjVal?_mkObj
  · simpa only [List.pairwise_map] using distinct
  · exact List.mem_map.mpr ⟨(name, address), member, rfl⟩

/-- Every named active precompile is present with its address in the JSON report. -/
theorem getObjVal_configObject_precompile {s : ForkSchedule} {number time : Nat} {c : ConfigObject}
    (made : configObject s number time = .ok c) {name : String} {address : Address}
    (member : (name, address) ∈ c.precompiles) :
    (c.toJson.getObjVal? "precompiles").bind (·.getObjVal? name) =
      .ok (dataJson address.toList) := by
  have field : c.toJson.getObjVal? "precompiles" = .ok (configAddressesJson c.precompiles) := by
    unfold ConfigObject.toJson
    exact EthLib.Base.Json.getObjVal?_mkObj (by simp) (by simp)
  rw [field]
  have distinct := configPrecompiles_distinct c.fork
  rw [← (configObject_eq_ok made).2.2.2.2.2.1] at distinct
  exact getObjVal_configAddressesJson distinct member

/-- Every named system contract is present with its address in the JSON report. -/
theorem getObjVal_configObject_systemContract {s : ForkSchedule} {number time : Nat}
    {c : ConfigObject} (made : configObject s number time = .ok c)
    {name : String} {address : Address}
    (member : (name, address) ∈ c.systemContracts) :
    (c.toJson.getObjVal? "systemContracts").bind (·.getObjVal? name) =
      .ok (dataJson address.toList) := by
  have field : c.toJson.getObjVal? "systemContracts" =
      .ok (configAddressesJson c.systemContracts) := by
    unfold ConfigObject.toJson
    exact EthLib.Base.Json.getObjVal?_mkObj (by simp) (by simp)
  rw [field]
  have distinct := configSystemContracts_distinct s.config c.fork
  rw [← (configObject_eq_ok made).2.2.2.2.2.2] at distinct
  exact getObjVal_configAddressesJson distinct member

/-- Every named BPO fork keeps Osaka's precompile addresses and names. -/
theorem configPrecompiles_bpo {fork : Fork} (lower : .bpo1 ≤ fork) (upper : fork ≤ .bpo5) :
    configPrecompiles fork = configPrecompiles .fusaka := by
  cases fork <;> first | rfl | contradiction

/-- Every named BPO fork keeps Osaka's system contracts. -/
theorem configSystemContracts_bpo (config : ChainConfig) {fork : Fork}
    (lower : .bpo1 ≤ fork) (upper : fork ≤ .bpo5) :
    configSystemContracts config fork = configSystemContracts config .fusaka := by
  cases fork <;> first | rfl | contradiction

/-- The addresses of the system contracts of a fork.

The beacon roots contract counts from Cancun, and the history storage contract from Prague.

From Prague each request contract of the fork counts, and so does the deposit contract.

The request contracts are the list that request reading walks. -/
theorem mem_configSystemContracts_iff (config : ChainConfig) (fork : Fork) (address : Address) :
    address ∈ (configSystemContracts config fork).map Prod.snd ↔
      .dencun ≤ fork ∧ address = Blocks.BEACON_ROOTS_ADDRESS ∨
        .pectra ≤ fork ∧ (address = Blocks.HISTORY_STORAGE_ADDRESS ∨
          address = config.depositContractAddress ∨
          address ∈ (Blocks.requestContracts fork).map (·.address)) := by
  -- The system contracts of each fork, and its request contracts, as plain lists.
  have hconfig : (configSystemContracts config fork).map Prod.snd =
      (if .dencun ≤ fork then [Blocks.BEACON_ROOTS_ADDRESS] else []) ++
        (if .pectra ≤ fork then [Blocks.HISTORY_STORAGE_ADDRESS,
          Blocks.WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS,
          Blocks.CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS] else []) ++
        (if .glamsterdam ≤ fork then [Blocks.BUILDER_DEPOSIT_CONTRACT_ADDRESS,
          Blocks.BUILDER_EXIT_CONTRACT_ADDRESS] else []) ++
        (if .hegota ≤ fork then [Blocks.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS,
          Blocks.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS] else []) ++
        (if .pectra ≤ fork then [config.depositContractAddress] else []) := by
    cases fork <;> rfl
  have hrequests : (Blocks.requestContracts fork).map (·.address) =
      (if .pectra ≤ fork then [Blocks.WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS,
          Blocks.CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS] else []) ++
        (if .glamsterdam ≤ fork then [Blocks.BUILDER_DEPOSIT_CONTRACT_ADDRESS,
          Blocks.BUILDER_EXIT_CONTRACT_ADDRESS] else []) ++
        (if .hegota ≤ fork then [Blocks.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS,
          Blocks.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS] else []) := by
    cases fork <;> rfl
  rw [hconfig, hrequests]
  cases fork <;> simp +decide [or_comm, or_left_comm]

/-- A view without the genesis hash and timestamp answers with an internal error. -/
theorem ChainView.configReport_no_genesis (v : ChainView) (absent : v.genesis = none) :
    v.configReport = .error
      (internalError.toRpcError (some "eth_config: genesis context unavailable")) := by
  simp [ChainView.configReport, ChainView.forkIdSchedule?, absent, throw, throwThe,
    MonadExceptOf.throw]

/-- The report reads only the genesis context, fork rules, Merge block, and head number and time. -/
theorem ChainView.configReport_congr {one other : ChainView}
    -- Both views have the same genesis hash and timestamp, or both have none.
    (sameGenesis : one.genesis = other.genesis)
    -- Both views have the same fork rules.
    (sameConfig : one.config = other.config)
    -- Both views have the same block for the Merge in the fork ID.
    (sameMerge : one.mergeForkBlock = other.mergeForkBlock)
    -- Both views have heads at the same block number.
    (sameNumber : one.head.block.header.number = other.head.block.header.number)
    -- Both views have heads at the same timestamp.
    (sameTime : one.head.block.header.timestamp = other.head.block.header.timestamp) :
    -- Both views give the same report, or fail with the same error.
    one.configReport = other.configReport := by
  unfold ChainView.configReport ChainView.forkIdSchedule?
  rw [sameGenesis, sameConfig, sameMerge, sameNumber, sameTime]

/-- A successful report comes from the view's fork schedule, with the configurations it selects. -/
theorem ChainView.configReport_eq_ok {v : ChainView} {r : ConfigReport}
    -- The view gives the report `r`.
    (made : v.configReport = .ok r) :
    -- The view has a fork schedule `s`.
    ∃ s, v.forkIdSchedule? = some s ∧
      -- Each blob schedule of the chain starts at genesis or at the time of a fork.
      configBlobsAtForks s = true ∧
      -- The head has passed its fork blocks.
      s.forkBlocks.all (· ≤ v.head.block.header.number) = true ∧
      -- The current configuration is at the last fork time the head has reached.
      configObject s v.head.block.header.number
        (configCurrentTime s v.head.block.header.timestamp.toNat) = .ok r.current ∧
      -- Its fork has a known time.
      configTimeKnown s.config r.current.fork = true ∧
      -- The next and last ones are both absent when no supported fork time follows the head.
      ((configFutureTimes s v.head.block.header.number v.head.block.header.timestamp.toNat = [] ∧
          r.next = none ∧ r.last = none) ∨
        -- Otherwise, they are at the first and last supported fork times after the head.
        ∃ first rest c c',
          -- The supported fork times after the head start at `first`.
          configFutureTimes s v.head.block.header.number v.head.block.header.timestamp.toNat =
            first :: rest ∧
          -- The configuration at `first` is `c`.
          configObject s v.head.block.header.number first = .ok c ∧
          -- The configuration at the last of these times is `c'`.
          configObject s v.head.block.header.number ((first :: rest).getLast (by simp)) =
            .ok c' ∧
          -- The next configuration of the report is `c`, and the last one is `c'`.
          r.next = some c ∧ r.last = some c') := by
  unfold ChainView.configReport at made
  rcases hs : v.forkIdSchedule? with _ | s
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at made
  · rw [hs] at made
    by_cases hb : configBlobsAtForks s = true
    · by_cases hp : s.forkBlocks.all (· ≤ v.head.block.header.number) = true
      case neg =>
        simp [hb, hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at made
      refine ⟨s, rfl, hb, hp, ?_⟩
      simp only [hb, hp, ite_true] at made
      cases hc : configObject s v.head.block.header.number
          (configCurrentTime s v.head.block.header.timestamp.toNat) with
      | error e => simp [hc, bind, Except.bind] at made
      | ok cur =>
        simp only [hc, bind, Except.bind] at made
        by_cases hk : configTimeKnown s.config cur.fork = true
        case neg =>
          simp [hk, throw, throwThe, MonadExceptOf.throw] at made
        simp only [hk, ite_true] at made
        split at made
        · next heq =>
          simp only [pure, Except.pure, Except.ok.injEq] at made
          subst made
          exact ⟨rfl, hk, .inl ⟨heq, rfl, rfl⟩⟩
        · next first rest heq =>
          cases hn : configObject s v.head.block.header.number first with
          | error e => simp [hn] at made
          | ok c =>
            cases hl : configObject s v.head.block.header.number
                ((first :: rest).getLast (by simp)) with
            | error e => simp [hn, hl] at made
            | ok c' =>
              simp only [hn, hl, pure, Except.pure, Except.ok.injEq] at made
              subst made
              exact ⟨rfl, hk, .inr ⟨first, rest, c, c', heq, hn, hl, rfl, rfl⟩⟩
    · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at made

/-- A future fork time of the report is exactly a supported fork time after the head. -/
theorem mem_configFutureTimes {s : ForkSchedule} {number timestamp time : Nat} :
    time ∈ configFutureTimes s number timestamp ↔
      time ∈ s.forkTimes ∧ timestamp < time ∧ configSupported s number time = true := by
  simp [configFutureTimes]

/-- The next and last configurations are both present or both absent. -/
theorem ChainView.configReport_next_eq_none_iff {v : ChainView} {r : ConfigReport}
    (made : v.configReport = .ok r) : r.next = none ↔ r.last = none := by
  obtain ⟨s, -, -, -, -, -, h | ⟨_, _, c, c', -, -, -, hn, hl⟩⟩ :=
    ChainView.configReport_eq_ok made
  · simp [h.2.1, h.2.2]
  · simp [hn, hl]

/-- The activation time of the current configuration is at most the head's timestamp. -/
theorem configCurrentTime_le (s : ForkSchedule) (timestamp : Nat) :
    configCurrentTime s timestamp ≤ timestamp := by
  unfold configCurrentTime
  have mem := List.getLast_mem (l := 0 :: s.forkTimes.filter (· ≤ timestamp)) (by simp)
  rcases List.mem_cons.1 mem with h | h
  · rw [h]
    exact Nat.zero_le _
  · simpa using (List.mem_filter.1 h).2

/-- The current configuration activates no later than the head. -/
theorem ChainView.configReport_current_le {v : ChainView} {r : ConfigReport}
    (made : v.configReport = .ok r) :
    r.current.activationTime ≤ v.head.block.header.timestamp.toNat := by
  obtain ⟨s, -, -, -, hc, -, -⟩ := ChainView.configReport_eq_ok made
  rw [(configObject_eq_ok hc).2.1]
  exact configCurrentTime_le s _

/-- The next configuration activates after the head. -/
theorem ChainView.configReport_next_after {v : ChainView} {r : ConfigReport} {c : ConfigObject}
    (made : v.configReport = .ok r) (next : r.next = some c) :
    v.head.block.header.timestamp.toNat < c.activationTime := by
  obtain ⟨s, -, -, -, -, -, h | ⟨first, rest, c₁, c₂, hf, hn, -, hnext, -⟩⟩ :=
    ChainView.configReport_eq_ok made
  · rw [h.2.1] at next
    cases next
  · rw [hnext, Option.some.injEq] at next
    subst next
    rw [(configObject_eq_ok hn).2.1]
    have mem : first ∈ configFutureTimes s v.head.block.header.number
        v.head.block.header.timestamp.toNat := by
      rw [hf]
      exact List.mem_cons_self
    exact (mem_configFutureTimes.1 mem).2.1

/-- The last configuration activates after the head. -/
theorem ChainView.configReport_last_after {v : ChainView} {r : ConfigReport} {c : ConfigObject}
    (made : v.configReport = .ok r) (last : r.last = some c) :
    v.head.block.header.timestamp.toNat < c.activationTime := by
  obtain ⟨s, -, -, -, -, -, h | ⟨first, rest, c₁, c₂, hf, -, hl, -, hlast⟩⟩ :=
    ChainView.configReport_eq_ok made
  · rw [h.2.2] at last
    cases last
  · rw [hlast, Option.some.injEq] at last
    subst last
    rw [(configObject_eq_ok hl).2.1]
    have mem : (first :: rest).getLast (by simp) ∈
        configFutureTimes s v.head.block.header.number v.head.block.header.timestamp.toNat := by
      rw [hf]
      exact List.getLast_mem _
    exact (mem_configFutureTimes.1 mem).2.1

end EthLib.Execution.Rpc
