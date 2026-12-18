module

public import EthLib.Consensus.Proofs.DirectSafety.DepositProofOfPossession
public import EthLib.Consensus.Proofs.DirectSafety.SignedForgery
public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositBytes

/-!
# Proofs: a forged aggregate call of two runs reduces to co-CDH

A forger against `n` honest keys picks a Phase 0 deposit genesis, two runs from it, and one call.

It wins when the call names an honest key that never signed, and the aggregate and deposits verify.

Each key's deposit comes from the genesis or blocks, verified on the tagged deposit-pair oracle.

That oracle hashes tagged messages and deposit pairs, not Ethereum's deposit signing root.

The game's honest signer signs deposit pairs only for its own key.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open OracleComp ENNReal Base
open EthLib.Cryptography.Bls EthLib.Cryptography.Bls.Security

open scoped Classical

variable {preset : Preset} {n : ℕ}

/-- The extra data of a deposit pair: the genesis fork version, withdrawal credentials and amount.
-/
abbrev DepositPayload := Version × Bytes32 × Gwei

/-- The output of an aggregate forger: a genesis from deposits, two runs from one split, and a call.
-/
structure TwoRunsAggregateForgery (preset : Preset) extends TwoRuns preset where
  /-- The Eth1 block hash of the genesis. -/
  eth1BlockHash : Hash32
  /-- The Eth1 timestamp of the genesis. -/
  eth1Timestamp : UInt64
  /-- The deposits that built the genesis. -/
  deposits : Array Deposit
  /-- The genesis state is in Phase 0. -/
  phase0 : genesis.fork = .phase0
  /-- The genesis state was built from `deposits`. -/
  initialized :
    initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
      .ok genesis.state
  /-- The claimed aggregate call: keys, signing root bytes and aggregate signature. -/
  call : Array BLSPubkey × ByteArray × BLSSignature

/-- An aggregate forger against `n` honest keys, with the tagged message and deposit oracle. -/
structure TwoRunsAggregateAdversary (preset : Preset) (n : ℕ) where
  /-- The forger's run. -/
  main : (Fin n → ByteArray) →
    OracleComp (Deposit.MultiByteSpec n DepositPayload) (TwoRunsAggregateForgery preset)

/-- A deposit of the genesis or either run that registers `key` with an accepted deposit signature.
-/
def TwoRunsAggregateForgery.HasDeposit (f : TwoRunsAggregateForgery preset) (key : BLSPubkey)
    (data : DepositData) : Prop :=
  ((∃ d ∈ f.deposits, d.data = data) ∨
    (f.shared.append f.left).Deposit data ∨
    (f.shared.append f.right).Deposit data) ∧
  data.pubkey = key ∧
  isValidDepositSignature f.config f.checks data.pubkey data.withdrawalCredentials data.amount
    data.signature = .ok true

/-- A key with an accepted deposit in the genesis or in either run has one in the runs. -/
theorem TwoRunsAggregateForgery.exists_hasDeposit_of_left_or_right
    (f : TwoRunsAggregateForgery preset) {key : BLSPubkey}
    -- Assume an accepted deposit of the key, in the genesis or in the left or the right run.
    (deposited : (∃ data : DepositData,
        ((∃ d ∈ f.deposits, d.data = data) ∨ (f.shared.append f.left).Deposit data) ∧
        data.pubkey = key ∧ isValidDepositSignature f.config f.checks data.pubkey
          data.withdrawalCredentials data.amount data.signature = .ok true) ∨
      (∃ data : DepositData,
        ((∃ d ∈ f.deposits, d.data = data) ∨ (f.shared.append f.right).Deposit data) ∧
        data.pubkey = key ∧ isValidDepositSignature f.config f.checks data.pubkey
          data.withdrawalCredentials data.amount data.signature = .ok true)) :
    -- Some data of the key is an accepted deposit in the genesis or in either run.
    ∃ data, f.HasDeposit key data := by
  rcases deposited with ⟨data, hin, hpk, hval⟩ | ⟨data, hin, hpk, hval⟩
  · exact ⟨data, hin.imp_right Or.inl, hpk, hval⟩
  · exact ⟨data, hin.imp_right Or.inr, hpk, hval⟩

/-- Every key in an aggregate call of either run from genesis has an accepted deposit in the runs.
-/
theorem TwoRunsAggregateForgery.exists_hasDeposit (f : TwoRunsAggregateForgery preset)
    (hcall : f.call ∈ aggregateCalls (f.shared.append f.left) ∪
      aggregateCalls (f.shared.append f.right))
    {key : BLSPubkey} (hkey : key ∈ f.call.1) :
    ∃ data, f.HasDeposit key data :=
  f.exists_hasDeposit_of_left_or_right (hcall.imp
    (aggregateCalls_deposited f.initialized · hkey) (aggregateCalls_deposited f.initialized · hkey))

/-- The deposit triple `(key, payload, signature)` of `key`, read off the genesis or runs. -/
noncomputable def TwoRunsAggregateForgery.depositOf (f : TwoRunsAggregateForgery preset)
    (key : BLSPubkey) : ByteArray × DepositPayload × ByteArray :=
  if h : ∃ data, f.HasDeposit key data then
    -- Among several accepted deposits, a fixed choice counts; this only narrows the win.
    let data := Classical.choose h
    (bytesOfVector key.bytes,
      (f.config.GENESIS_FORK_VERSION, data.withdrawalCredentials, data.amount),
      bytesOfVector data.signature)
  else
    -- Without an accepted deposit, the triple has zero credentials and amount, and no signature.
    (bytesOfVector key.bytes,
      (f.config.GENESIS_FORK_VERSION, Vector.replicate 32 0, 0),
      .empty)

/-- The first component of a deposit triple is always the bytes of the key. -/
theorem TwoRunsAggregateForgery.depositOf_fst (f : TwoRunsAggregateForgery preset)
    (key : BLSPubkey) :
    (f.depositOf key).1 = bytesOfVector key.bytes := by
  unfold depositOf
  split <;> rfl

/-- Read a two-run aggregate forgery as a byte deposit-signature aggregate forgery. -/
noncomputable def TwoRunsAggregateForgery.toDepositAggregate
    (f : TwoRunsAggregateForgery preset) :
    List (ByteArray × DepositPayload × ByteArray) × ByteArray × ByteArray :=
  (f.call.1.toList.map f.depositOf, f.call.2.1, bytesOfVector f.call.2.2)

/-- The aggregate calls of two runs: the accepted aggregate checks in either run. -/
def TwoRuns.aggregateCalls (r : TwoRuns preset) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  DirectSafety.aggregateCalls (r.shared.append r.left) ∪
    DirectSafety.aggregateCalls (r.shared.append r.right)

/-- Whether a forgery wins against `pks` with the oracle hashes `h` and `hs`, among calls `S`.

The call is in `S` of the two runs and names an honest key that never signed its message.

Every extracted deposit signature passes byte verification on its hash, and the aggregate verifies.
-/
def TwoRunsAggregateForgery.WinsOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (f : TwoRunsAggregateForgery preset) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray)) (h : G2Sub) (hs : List G2Sub) : Prop :=
  f.call ∈ S f.toTwoRuns ∧
  (∃ key ∈ f.call.1,
    (∃ j, pks j = bytesOfVector key.bytes) ∧
    (∀ j, pks j = bytesOfVector key.bytes → (j, f.call.2.1) ∉ signed)) ∧
  hs.length = f.call.1.size ∧
  ((f.call.1.toList.map f.depositOf).zip hs).all (fun (k, h') => byteVerify k.1 k.2.2 h') = true ∧
  byteFastAggregateVerify (f.call.1.map (bytesOfVector ·.bytes)) (bytesOfVector f.call.2.2) h = true

/-- Whether a two-run aggregate forgery wins against `pks`, given the oracle hashes `h` and `hs`.

The call belongs to one of the two runs and names an honest key that never signed its message.

Every extracted deposit signature passes byte verification on its hash, and the aggregate verifies.
-/
def TwoRunsAggregateForgery.Wins (f : TwoRunsAggregateForgery preset) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray)) (h : G2Sub) (hs : List G2Sub) : Prop :=
  f.WinsOn TwoRuns.aggregateCalls pks signed h hs

/-- A forgery that wins among calls `S` wins among any calls `T` that hold them. -/
theorem TwoRunsAggregateForgery.WinsOn.mono
    {S T : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature)}
    (sub : ∀ r, S r ⊆ T r) {f : TwoRunsAggregateForgery preset} {pks : Fin n → ByteArray}
    {signed : List (Fin n × ByteArray)} {h : G2Sub} {hs : List G2Sub}
    (wins : f.WinsOn S pks signed h hs) : f.WinsOn T pks signed h hs :=
  ⟨sub _ wins.1, wins.2⟩

/-- The game for secret scalars `a` and calls `S`, running through the multi-key deposit byte game.
-/
noncomputable def twoRunsAggregateExperimentAtOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateAdversary preset n) (a : Fin n → Scalar) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  (fun z =>
    (decide (z.1.1.WinsOn S (fun j => G1Sub.encode (a j • g1)) z.2.msg.signed z.1.2.1 z.1.2.2),
      z.2)) <$>
    Deposit.multiRunAt adversary.main TwoRunsAggregateForgery.toDepositAggregate a

/-- The game for secret scalars `a`, running through the multi-key deposit byte game. -/
noncomputable def twoRunsAggregateExperimentAt (adversary : TwoRunsAggregateAdversary preset n)
    (a : Fin n → Scalar) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  twoRunsAggregateExperimentAtOn TwoRuns.aggregateCalls adversary a

/-- The game for calls `S` draws all `n` secret scalars uniformly, zero included. -/
noncomputable def twoRunsAggregateExperimentOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateAdversary preset n) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsAggregateExperimentAtOn S adversary a

/-- The game draws all `n` secret scalars uniformly, zero included. -/
noncomputable def twoRunsAggregateExperiment (adversary : TwoRunsAggregateAdversary preset n) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  twoRunsAggregateExperimentOn TwoRuns.aggregateCalls adversary

/-- The probability that the forger produces a winning call among calls `S` of two runs. -/
noncomputable def twoRunsAggregateForgeAdvantageOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateAdversary preset n) : ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateExperimentOn S adversary}[z.1 = true]

/-- The probability that the forger produces a winning aggregate call of two runs. -/
noncomputable def twoRunsAggregateForgeAdvantage
    (adversary : TwoRunsAggregateAdversary preset n) : ℝ≥0∞ :=
  twoRunsAggregateForgeAdvantageOn TwoRuns.aggregateCalls adversary

/-- Every execution of the game makes at most `q` message hashes and `qD` deposit hashes. -/
def TwoRunsAggregateHashCallBound (adversary : TwoRunsAggregateAdversary preset n)
    (q qD : ℕ) : Prop :=
  ∀ z ∈ support (twoRunsAggregateExperiment adversary), z.2.msg.calls ≤ q ∧ z.2.dep.calls ≤ qD

/-- The forger read as a multi-key deposit byte forger. -/
noncomputable def TwoRunsAggregateAdversary.toMultiDeposit
    (adversary : TwoRunsAggregateAdversary preset n) :
    Deposit.MultiByteAdversary n DepositPayload where
  main pks := TwoRunsAggregateForgery.toDepositAggregate <$> adversary.main pks

/-! ## Bridge from EthLib's BLS aggregate check to the winning condition -/

/-- The hash to `G2` of a deposit message's signing root under `DOMAIN_DEPOSIT`, or 0 on error. -/
noncomputable def depositHashPoint (config : Config) (key : BLSPubkey) (wc : Bytes32)
    (amount : Gwei) : G2Sub :=
  -- The 0 is junk: no accepted deposit signature reaches the error branch.
  match do
      let domain ← computeDomain config DOMAIN_DEPOSIT
      computeSigningRoot ({ pubkey := key, withdrawalCredentials := wc, amount } : DepositMessage)
          domain with
  | .ok root => hashPoint (bytesOfVector root)
  | .error _ => 0

/-- The concrete deposit hash point of each key of the call, from its extracted deposit. -/
noncomputable def TwoRunsAggregateForgery.depositHashPoints (f : TwoRunsAggregateForgery preset) :
    List G2Sub :=
  f.call.1.toList.map fun k =>
    let t := f.depositOf k
    depositHashPoint f.config k t.2.1.2.1 t.2.1.2.2

/-- An accepted BLS deposit signature passes the byte check on its deposit hash point. -/
private theorem byteVerify_depositHashPoint_of_isValid {config : Config} {key : BLSPubkey}
    {wc : Bytes32} {amount : Gwei} {sig : BLSSignature}
    (hval : isValidDepositSignature config SignatureChecks.bls key wc amount sig = .ok true) :
    byteVerify (bytesOfVector key.bytes) (bytesOfVector sig)
      (depositHashPoint config key wc amount) = true := by
  unfold isValidDepositSignature isValidDepositMessageSignature at hval
  cases hd : computeDomain config DOMAIN_DEPOSIT with
  | error e => simp [hd, liftSsz, Except.mapError, bind, Except.bind] at hval
  | ok domain =>
    cases hr : computeSigningRoot (⟨key, wc, amount⟩ : DepositMessage) domain with
    | error e => simp [hd, hr, liftSsz, Except.mapError, bind, Except.bind] at hval
    | ok root =>
      have horacle := isValidDepositSignature_bls_oracle (config := config) key wc amount sig hd hr
      have hval' : isValidDepositSignature config SignatureChecks.bls key wc amount sig =
          .ok true := by
        simpa only [isValidDepositSignature, isValidDepositMessageSignature, hd, hr] using hval
      rw [horacle, Except.ok.injEq] at hval'
      simpa only [depositHashPoint, hd, hr, bind, Except.bind] using hval'

/-- With the BLS checks, the deposit of a key with an accepted deposit passes the byte check.

The check reads the deposit hash point of the key's deposit. -/
theorem TwoRunsAggregateForgery.byteVerify_depositOf {f : TwoRunsAggregateForgery preset}
    (hbls : f.checks = SignatureChecks.bls) {k : BLSPubkey} (hex : ∃ data, f.HasDeposit k data) :
    byteVerify (f.depositOf k).1 (f.depositOf k).2.2
      (depositHashPoint f.config k (f.depositOf k).2.1.2.1 (f.depositOf k).2.1.2.2) = true := by
  have hspec := Classical.choose_spec hex
  have hpk : (Classical.choose hex).pubkey = k := hspec.2.1
  have hval : isValidDepositSignature f.config SignatureChecks.bls k
      (Classical.choose hex).withdrawalCredentials (Classical.choose hex).amount
      (Classical.choose hex).signature = .ok true := by
    have h := hspec.2.2
    rw [hpk] at h
    exact (congrArg
      (fun c => isValidDepositSignature f.config c k
        (Classical.choose hex).withdrawalCredentials
        (Classical.choose hex).amount (Classical.choose hex).signature)
      hbls).symm.trans h
  have hdep : f.depositOf k =
      (bytesOfVector k.bytes,
        (f.config.GENESIS_FORK_VERSION, (Classical.choose hex).withdrawalCredentials,
          (Classical.choose hex).amount),
        bytesOfVector (Classical.choose hex).signature) := by
    unfold TwoRunsAggregateForgery.depositOf
    rw [dite_eq_left hex]
  rw [hdep]
  exact byteVerify_depositHashPoint_of_isValid hval

/-- When EthLib's aggregate check accepts a forgery on calls `P`, a call wins among calls `S`. -/
theorem exists_winsOn_of_not_bls_aggregateSoundOn (f : TwoRunsAggregateForgery preset)
    -- Assume that the runs check signatures with BLS.
    (hbls : f.checks = SignatureChecks.bls)
    -- The bytes of the `n` honest keys, the messages each signed, and the calls `S` of the runs.
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    {P : Array BLSPubkey × ByteArray × BLSSignature → Prop}
    -- Assume that each call of `P` is among the calls `S` of the runs.
    (inS : ∀ call, P call → call ∈ S f.toTwoRuns)
    -- Assume that each key of a call of `P` has an accepted deposit in the runs.
    (deposited : ∀ call, P call → ∀ key ∈ call.1, ∃ data, f.HasDeposit key data)
    -- Assume that a call of `P` is accepted, and an honest key in it never signed its message.
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn P (HonestSigned pks signed)) :
    -- Some call wins among `S` in place of the call of the forger.
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).WinsOn S pks signed
      -- The message hash is the hash of its message to `G2`.
      (hashPoint call.2.1)
      -- Each key's deposit hash is its deposit hash point.
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints := by
  -- Unpack the failing aggregate call and the unsigned honest key inside it.
  simp only [SignatureChecks.AggregateSoundOn, not_forall] at hfail
  obtain ⟨keys, message, signature, hcall, haccept, key, hkey, hunsigned⟩ := hfail
  simp only [HonestSigned, not_or, not_forall, not_not, not_exists, not_and] at hunsigned
  obtain ⟨⟨j, hj⟩, hfresh⟩ := hunsigned
  let f' : TwoRunsAggregateForgery preset := { f with call := (keys, message, signature) }
  refine ⟨(keys, message, signature), inS _ hcall, ⟨key, hkey, ⟨j, hj⟩, hfresh⟩,
    by simp [TwoRunsAggregateForgery.depositHashPoints], ?_, ?_⟩
  · -- Verify every extracted deposit signature against its concrete deposit hash point.
    have hall : ∀ l : List BLSPubkey, (∀ k ∈ l, k ∈ keys) →
        ((l.map f'.depositOf).zip (l.map fun k =>
          let t := f'.depositOf k
          depositHashPoint f.config k t.2.1.2.1 t.2.1.2.2)).all
          (fun (k, h') => byteVerify k.1 k.2.2 h') = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons k rest ih =>
        simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
        refine ⟨?_, ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')⟩
        exact f'.byteVerify_depositOf hbls
          (deposited _ hcall k (hl k (List.mem_cons_self ..)))
    exact hall keys.toList fun k hk => Array.mem_toList_iff.mp hk
  · -- Translate EthLib's aggregate check to the byte check at the message hash point.
    simpa only [SignatureChecks.bls, byteFastAggregateVerify_hashPoint] using haccept

/-- If EthLib's aggregate check accepts a forgery on two runs, some call wins at concrete hashes. -/
theorem exists_wins_of_not_bls_aggregateSoundOn
    -- The output of an aggregate forger.
    (f : TwoRunsAggregateForgery preset)
    -- Its runs check signatures with BLS.
    (hbls : f.checks = SignatureChecks.bls)
    -- The bytes of the `n` honest keys, and the messages that each of them signed.
    (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    -- An aggregate call of the runs accepts, and an honest key in it never signed its message.
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn
      (· ∈ aggregateCalls (f.shared.append f.left) ∪ aggregateCalls (f.shared.append f.right))
      (HonestSigned pks signed)) :
    -- Some call wins in place of the call of the forger.
    ∃ call, ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks signed
      -- The message hash is the hash of its message to `G2`.
      (hashPoint call.2.1)
      -- Each key's deposit hash is its deposit hash point.
      ({ f with call := call } : TwoRunsAggregateForgery preset).depositHashPoints :=
  exists_winsOn_of_not_bls_aggregateSoundOn f hbls pks signed TwoRuns.aggregateCalls
    (fun _ member => member) (fun call member _ hkey =>
      ({ f with call := call } : TwoRunsAggregateForgery preset).exists_hasDeposit member hkey)
    hfail

/-! ## The co-CDH bound -/

/-- A winning forgery among calls `S` decodes to a winning multi-key deposit byte forgery. -/
theorem multiByteWins_of_winsOn
    {S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature)}
    {pks : Fin n → G1Sub} {signed : List (Fin n × ByteArray)}
    {f : TwoRunsAggregateForgery preset} {h : G2Sub} {hs : List G2Sub}
    (hw : decide (f.WinsOn S (fun j => G1Sub.encode (pks j)) signed h hs) = true) :
    Deposit.multiByteWins pks signed f.toDepositAggregate h hs = true := by
  obtain ⟨-, ⟨key, hkey, ⟨j, hj⟩, hfresh⟩, hlen, hdeps, hagg⟩ := of_decide_eq_true hw
  -- Every extracted deposit triple starts with the bytes of its key.
  have hmap_fst : (f.call.1.toList.map f.depositOf).map (·.1) =
      f.call.1.toList.map (bytesOfVector ·.bytes) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    exact f.depositOf_fst k
  have hkeys_arr : ((f.call.1.toList.map f.depositOf).map (·.1)).toArray =
      f.call.1.map (bytesOfVector ·.bytes) := by
    rw [hmap_fst, ← Array.toList_map, Array.toArray_toList]
  simp only [Deposit.multiByteWins, TwoRunsAggregateForgery.toDepositAggregate, hkeys_arr,
    List.length_map, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  refine ⟨⟨⟨⟨j, decide_eq_true ?_, decide_eq_true (hfresh j hj)⟩, by simpa using hlen⟩, hdeps⟩,
    hagg⟩
  rw [hmap_fst]
  exact List.mem_map.mpr ⟨key, Array.mem_toList_iff.mpr hkey, hj.symm⟩

/-- A winning two-run aggregate forgery decodes to a winning multi-key deposit byte forgery. -/
theorem multiByteWins_of_wins {pks : Fin n → G1Sub} {signed : List (Fin n × ByteArray)}
    {f : TwoRunsAggregateForgery preset} {h : G2Sub} {hs : List G2Sub}
    (hw : decide (f.Wins (fun j => G1Sub.encode (pks j)) signed h hs) = true) :
    Deposit.multiByteWins pks signed f.toDepositAggregate h hs = true :=
  multiByteWins_of_winsOn hw

/-- A forger that wins among calls `S` wins at most as often as its deposit byte-forger reading. -/
theorem twoRunsAggregateForgeAdvantageOn_le
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateAdversary preset n) :
    twoRunsAggregateForgeAdvantageOn S adversary ≤
      Deposit.multiByteForgeAdvantage adversary.toMultiDeposit :=
  Deposit.prEvent_multiRunAt_le adversary.main TwoRunsAggregateForgery.toDepositAggregate
    (fun pks signed f h hs => decide (f.WinsOn S (fun j => G1Sub.encode (pks j)) signed h hs))
    multiByteWins_of_winsOn

/-- A two-run aggregate forger wins at most as often as its deposit byte-forger reading. -/
theorem twoRunsAggregateForgeAdvantage_le (adversary : TwoRunsAggregateAdversary preset n) :
    twoRunsAggregateForgeAdvantage adversary ≤
      Deposit.multiByteForgeAdvantage adversary.toMultiDeposit :=
  twoRunsAggregateForgeAdvantageOn_le TwoRuns.aggregateCalls adversary

/-- The game for calls `S` ends in the same states as its deposit byte-forger reading. -/
theorem snd_map_twoRunsAggregateExperimentOn
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    (adversary : TwoRunsAggregateAdversary preset n) :
    Prod.snd <$> twoRunsAggregateExperimentOn S adversary =
      Prod.snd <$> Deposit.multiByteExperiment adversary.toMultiDeposit :=
  Deposit.snd_map_multiRunAt adversary.main TwoRunsAggregateForgery.toDepositAggregate
    (fun pks signed f h hs => decide (f.WinsOn S (fun j => G1Sub.encode (pks j)) signed h hs))

/-- The two-run aggregate game ends in the same states as its deposit byte-forger reading. -/
theorem snd_map_twoRunsAggregateExperiment (adversary : TwoRunsAggregateAdversary preset n) :
    Prod.snd <$> twoRunsAggregateExperiment adversary =
      Prod.snd <$> Deposit.multiByteExperiment adversary.toMultiDeposit :=
  snd_map_twoRunsAggregateExperimentOn TwoRuns.aggregateCalls adversary

/-- **A forged call among calls `S` of two runs reduces to co-CDH, losing a factor `n * q`.** -/
theorem twoRunsAggregateForgeAdvantageOn_le_coCdhAdvantage [NeZero n]
    -- The calls `S`; the runs' checks are not tied to the oracle, so they only restrict the win.
    (S : TwoRuns preset → Set (Array BLSPubkey × ByteArray × BLSSignature))
    -- A forger whose honest signer signs deposit pairs only for its own key.
    (adversary : TwoRunsAggregateAdversary preset n) {q qD : ℕ}
    -- Assume that the bound `q` on message hashes is positive.
    (hq0 : 0 < q)
    -- Assume that `2 * qD + 1` is at most the scalar field order `r`.
    (hchar : 2 * qD + 1 ≤ Fr.modulus)
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    (hq : TwoRunsAggregateHashCallBound adversary q qD) :
    -- With honest scalars drawn uniformly, zero included, the forger wins at most this often.
    twoRunsAggregateForgeAdvantageOn S adversary ≤
      -- The bound is `n * (q * coCdh + (q + 4 * qD + 1) / r)`.
      n * (q * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          ((adversary.toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar) q) +
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  (twoRunsAggregateForgeAdvantageOn_le S adversary).trans
    (Deposit.multiByteForgeAdvantage_le_coCdhAdvantage adversary.toMultiDeposit hq0 hchar
      ((forall_mem_support_snd_iff (snd_map_twoRunsAggregateExperiment adversary)
        fun s => s.msg.calls ≤ q ∧ s.dep.calls ≤ qD).mp hq))

/-- **A forged aggregate call of two runs reduces to co-CDH, losing a factor `n * q`.** -/
theorem twoRunsAggregateForgeAdvantage_le_coCdhAdvantage [NeZero n]
    -- The forger; the runs' checks are not tied to the oracle, so they only restrict its win.
    (adversary : TwoRunsAggregateAdversary preset n) {q qD : ℕ}
    -- Assume that the bound `q` on message hashes is positive.
    (hq0 : 0 < q)
    -- Assume that `2 * qD + 1` is at most the scalar field order `r`.
    (hchar : 2 * qD + 1 ≤ Fr.modulus)
    -- The forger makes at most `q` message hashes and `qD` tagged key and extra-data pair hashes.
    (hq : TwoRunsAggregateHashCallBound adversary q qD) :
    -- With honest scalars drawn uniformly, zero included, the forger wins at most this often.
    twoRunsAggregateForgeAdvantage adversary ≤
      -- The bound is `n * (q * coCdh + (q + 4 * qD + 1) / r)`.
      n * (q * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          ((adversary.toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar) q) +
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  twoRunsAggregateForgeAdvantageOn_le_coCdhAdvantage TwoRuns.aggregateCalls adversary hq0 hchar hq

end EthLib.Consensus.DirectSafety
