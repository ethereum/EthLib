module

public import EthLib.Consensus.Proofs.DirectSafety.DepositProofOfPossession
public import EthLib.Consensus.Proofs.DirectSafety.SignedForgery
public import EthLib.Cryptography.Proofs.Bls.Security.MultiDepositBytes

/-!
# Proofs: a forged aggregate call of two runs reduces to co-CDH

A forger against `n` honest keys picks two runs from a deposit genesis and one aggregate call.

It wins when the call includes an unsigned honest key and the aggregate and deposits verify.

Each key's deposit comes from the genesis or blocks, verified on the tagged deposit-pair oracle.

That oracle hashes tagged messages and deposit pairs, not Ethereum's deposit signing root.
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
structure TwoRunsAggregateForgery (preset : Preset) where
  /-- The configuration of the chain. -/
  config : Config
  /-- The signature checks used by the runs. -/
  checks : SignatureChecks
  /-- The Eth1 block hash of the genesis. -/
  eth1BlockHash : Hash32
  /-- The Eth1 timestamp of the genesis. -/
  eth1Timestamp : UInt64
  /-- The deposits that built the genesis. -/
  deposits : Array Deposit
  /-- The genesis state of the shared run. -/
  genesis : ForkedBeaconState preset
  /-- The genesis state is in Phase 0. -/
  phase0 : genesis.fork = .phase0
  /-- The genesis state was built from `deposits`. -/
  initialized :
    initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
      .ok genesis.state
  /-- The state where the runs split. -/
  split : ForkedBeaconState preset
  /-- The end of the left run. -/
  leftEnd : ForkedBeaconState preset
  /-- The end of the right run. -/
  rightEnd : ForkedBeaconState preset
  /-- The shared run, from the genesis state to the split. -/
  shared : Run config checks genesis split
  /-- The left run, from the split. -/
  left : Run config checks split leftEnd
  /-- The right run, from the split. -/
  right : Run config checks split rightEnd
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

/-- Every key in an aggregate call of either run from genesis has an accepted deposit in the runs.
-/
theorem TwoRunsAggregateForgery.exists_hasDeposit (f : TwoRunsAggregateForgery preset)
    (hcall : f.call ∈ aggregateCalls (f.shared.append f.left) ∪
      aggregateCalls (f.shared.append f.right))
    {key : BLSPubkey} (hkey : key ∈ f.call.1) :
    ∃ data, f.HasDeposit key data := by
  rcases hcall with hleft | hright
  · obtain ⟨data, hin, hpk, hval⟩ := aggregateCalls_deposited f.initialized hleft hkey
    exact ⟨data, hin.imp_right Or.inl, hpk, hval⟩
  · obtain ⟨data, hin, hpk, hval⟩ := aggregateCalls_deposited f.initialized hright hkey
    exact ⟨data, hin.imp_right Or.inr, hpk, hval⟩

/-- Extract a deposit triple `(pubkey, payload, signature)` for `key` from the genesis or runs.

When no accepted deposit exists for `key`, a fallback triple is returned with empty signature. -/
noncomputable def TwoRunsAggregateForgery.depositOf (f : TwoRunsAggregateForgery preset)
    (key : BLSPubkey) : ByteArray × DepositPayload × ByteArray :=
  if h : ∃ data, f.HasDeposit key data then
    let data := Classical.choose h
    (packBytes key.bytes,
      (f.config.GENESIS_FORK_VERSION, data.withdrawalCredentials, data.amount),
      packBytes data.signature)
  else
    (packBytes key.bytes,
      (f.config.GENESIS_FORK_VERSION, Vector.replicate 32 0, 0),
      .empty)

/-- The first component of a deposit triple is always the packed bytes of the key. -/
theorem TwoRunsAggregateForgery.depositOf_fst (f : TwoRunsAggregateForgery preset)
    (key : BLSPubkey) :
    (f.depositOf key).1 = packBytes key.bytes := by
  unfold depositOf
  split <;> rfl

/-- Read a two-run aggregate forgery as a byte deposit-signature aggregate forgery. -/
noncomputable def TwoRunsAggregateForgery.toDepositAggregate
    (f : TwoRunsAggregateForgery preset) :
    List (ByteArray × DepositPayload × ByteArray) × ByteArray × ByteArray :=
  (f.call.1.toList.map f.depositOf, f.call.2.1, packBytes f.call.2.2)

/-- Whether a two-run aggregate forgery wins against `pks`, given the oracle hashes `h` and `hs`.

The call belongs to one of the two runs and names an honest key that never signed its message.

Every extracted deposit signature passes byte verification on its hash, and the aggregate verifies.
-/
def TwoRunsAggregateForgery.Wins (f : TwoRunsAggregateForgery preset) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray)) (h : G2Sub) (hs : List G2Sub) : Prop :=
  f.call ∈ aggregateCalls (f.shared.append f.left) ∪ aggregateCalls (f.shared.append f.right) ∧
  (∃ key ∈ f.call.1,
    (∃ j, pks j = packBytes key.bytes) ∧
    (∀ j, pks j = packBytes key.bytes → (j, f.call.2.1) ∉ signed)) ∧
  hs.length = f.call.1.size ∧
  ((f.call.1.toList.map f.depositOf).zip hs).all (fun (k, h') => byteVerify k.1 k.2.2 h') = true ∧
  byteFastAggregateVerify (f.call.1.map (packBytes ·.bytes)) (packBytes f.call.2.2) h = true

/-- The game for secret scalars `a`, running through the multi-key deposit byte game. -/
noncomputable def twoRunsAggregateExperimentAt (adversary : TwoRunsAggregateAdversary preset n)
    (a : Fin n → Scalar) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) :=
  (fun z =>
    (decide (z.1.1.Wins (fun j => G1Sub.encode (a j • g1)) z.2.msg.signed z.1.2.1 z.1.2.2),
      z.2)) <$>
    Deposit.multiRunAt adversary.main TwoRunsAggregateForgery.toDepositAggregate a

/-- The game draws all `n` secret scalars uniformly, zero included. -/
noncomputable def twoRunsAggregateExperiment (adversary : TwoRunsAggregateAdversary preset n) :
    ProbComp (Bool × Deposit.MultiState n Scalar G1Sub DepositPayload ByteArray) := do
  let a ← $ᵗ (Fin n → Scalar)
  twoRunsAggregateExperimentAt adversary a

/-- The probability that the forger produces a winning aggregate call of two runs. -/
noncomputable def twoRunsAggregateForgeAdvantage
    (adversary : TwoRunsAggregateAdversary preset n) : ℝ≥0∞ :=
  Pr{let z ← twoRunsAggregateExperiment adversary}[z.1 = true]

/-- Every run makes at most `q` non-deposit hashes and `qD` deposit hashes. -/
def TwoRunsAggregateHashCallBound (adversary : TwoRunsAggregateAdversary preset n)
    (q qD : ℕ) : Prop :=
  ∀ z ∈ support (twoRunsAggregateExperiment adversary), z.2.msg.calls ≤ q ∧ z.2.depCalls ≤ qD

/-- The forger read as a multi-key deposit byte forger. -/
noncomputable def TwoRunsAggregateAdversary.toMultiDeposit
    (adversary : TwoRunsAggregateAdversary preset n) :
    Deposit.MultiByteAdversary n DepositPayload where
  main pks := TwoRunsAggregateForgery.toDepositAggregate <$> adversary.main pks

/-! ## Bridge from EthLib's BLS aggregate check to the winning condition -/

/-- The hash to `G2` of a deposit message's signing root under `DOMAIN_DEPOSIT`, or 0 on error. -/
noncomputable def depositHashPoint (config : Config) (key : BLSPubkey) (wc : Bytes32)
    (amount : Gwei) : G2Sub :=
  match do
      let domain ← computeDomain config DOMAIN_DEPOSIT
      computeSigningRoot (⟨key, wc, amount⟩ : DepositMessage) domain with
  | .ok root => hashPoint (packBytes root)
  | .error _ => 0

/-- An accepted BLS deposit signature passes the byte check on its deposit hash point. -/
private theorem byteVerify_depositHashPoint_of_isValid {config : Config} {key : BLSPubkey}
    {wc : Bytes32} {amount : Gwei} {sig : BLSSignature}
    (hval : isValidDepositSignature config SignatureChecks.bls key wc amount sig = .ok true) :
    byteVerify (packBytes key.bytes) (packBytes sig)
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

/-- When EthLib's aggregate check accepts a forgery on two runs from genesis, some call wins.

Each key's deposit comes from the genesis or blocks, verified on its deposit hash point. -/
theorem exists_wins_of_not_bls_aggregateSoundOn (f : TwoRunsAggregateForgery preset)
    (hbls : f.checks = SignatureChecks.bls) (pks : Fin n → ByteArray)
    (signed : List (Fin n × ByteArray))
    (hfail : ¬SignatureChecks.bls.AggregateSoundOn
      (· ∈ aggregateCalls (f.shared.append f.left) ∪ aggregateCalls (f.shared.append f.right))
      (HonestSigned pks signed)) :
    ∃ call, ∃ hs : List G2Sub,
      ({ f with call := call } : TwoRunsAggregateForgery preset).Wins pks signed
        (hashPoint call.2.1) hs := by
  -- Unpack the failing aggregate call and the unsigned honest key inside it.
  simp only [SignatureChecks.AggregateSoundOn, not_forall] at hfail
  obtain ⟨keys, message, signature, hcall, haccept, key, hkey, hunsigned⟩ := hfail
  simp only [HonestSigned, not_or, not_forall, not_not, not_exists, not_and] at hunsigned
  obtain ⟨⟨j, hj⟩, hfresh⟩ := hunsigned
  let f' : TwoRunsAggregateForgery preset := { f with call := (keys, message, signature) }
  have hcall' : f'.call ∈ aggregateCalls (f'.shared.append f'.left) ∪
      aggregateCalls (f'.shared.append f'.right) := hcall
  -- Compute each key's concrete deposit hash point from its extracted deposit payload.
  let hs : List G2Sub := keys.toList.map fun k =>
    let t := f'.depositOf k
    depositHashPoint f.config k t.2.1.2.1 t.2.1.2.2
  refine ⟨(keys, message, signature), hs, hcall', ⟨key, hkey, ⟨j, hj⟩, hfresh⟩,
    by simp [hs], ?_, ?_⟩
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
        have hk_mem : k ∈ f'.call.1 := hl k (List.mem_cons_self ..)
        have hex : ∃ data, f'.HasDeposit k data := f'.exists_hasDeposit hcall' hk_mem
        have hspec := Classical.choose_spec hex
        have hpk : (Classical.choose hex).pubkey = k := hspec.2.1
        have hval : isValidDepositSignature f.config SignatureChecks.bls k
            (Classical.choose hex).withdrawalCredentials (Classical.choose hex).amount
            (Classical.choose hex).signature = .ok true := by
          have h := hspec.2.2
          dsimp only [f'] at h
          rw [hpk] at h
          exact (congrArg
            (fun c => isValidDepositSignature f.config c k
              (Classical.choose hex).withdrawalCredentials
              (Classical.choose hex).amount (Classical.choose hex).signature)
            hbls).symm.trans h
        have hdep : f'.depositOf k =
            (packBytes k.bytes,
              (f.config.GENESIS_FORK_VERSION, (Classical.choose hex).withdrawalCredentials,
                (Classical.choose hex).amount),
              packBytes (Classical.choose hex).signature) := by
          unfold TwoRunsAggregateForgery.depositOf
          rw [dite_eq_left hex]
        rw [hdep]
        exact byteVerify_depositHashPoint_of_isValid hval
    exact hall keys.toList fun k hk => Array.mem_toList_iff.mp hk
  · -- Translate EthLib's aggregate check to the byte check at the message hash point.
    simpa only [SignatureChecks.bls, byteFastAggregateVerify_hashPoint] using haccept

/-! ## The co-CDH bound -/

/-- A winning two-run aggregate forgery decodes to a winning multi-key deposit byte forgery. -/
theorem multiByteWins_of_wins {pks : Fin n → G1Sub} {signed : List (Fin n × ByteArray)}
    {f : TwoRunsAggregateForgery preset} {h : G2Sub} {hs : List G2Sub}
    (hw : decide (f.Wins (fun j => G1Sub.encode (pks j)) signed h hs) = true) :
    Deposit.multiByteWins pks signed f.toDepositAggregate h hs = true := by
  obtain ⟨-, ⟨key, hkey, ⟨j, hj⟩, hfresh⟩, hlen, hdeps, hagg⟩ := of_decide_eq_true hw
  -- Every extracted deposit triple starts with the packed bytes of its key.
  have hmap_fst : (f.call.1.toList.map f.depositOf).map (·.1) =
      f.call.1.toList.map (packBytes ·.bytes) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    exact f.depositOf_fst k
  have hkeys_arr : ((f.call.1.toList.map f.depositOf).map (·.1)).toArray =
      f.call.1.map (packBytes ·.bytes) := by
    rw [hmap_fst, ← Array.toList_map, Array.toArray_toList]
  simp only [Deposit.multiByteWins, TwoRunsAggregateForgery.toDepositAggregate, hkeys_arr,
    List.length_map, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  refine ⟨⟨⟨⟨j, decide_eq_true ?_, decide_eq_true (hfresh j hj)⟩, by simpa using hlen⟩, hdeps⟩,
    hagg⟩
  rw [hmap_fst]
  exact List.mem_map.mpr ⟨key, Array.mem_toList_iff.mpr hkey, hj.symm⟩

/-- A two-run aggregate forger wins at most as often as its deposit byte-forger reading. -/
theorem twoRunsAggregateForgeAdvantage_le (adversary : TwoRunsAggregateAdversary preset n) :
    twoRunsAggregateForgeAdvantage adversary ≤
      Deposit.multiByteForgeAdvantage adversary.toMultiDeposit :=
  Deposit.prEvent_multiRunAt_le adversary.main TwoRunsAggregateForgery.toDepositAggregate
    (fun pks signed f h hs => decide (f.Wins (fun j => G1Sub.encode (pks j)) signed h hs))
    multiByteWins_of_wins

/-- The two-run aggregate game ends in the same states as its deposit byte-forger reading. -/
theorem snd_map_twoRunsAggregateExperiment (adversary : TwoRunsAggregateAdversary preset n) :
    Prod.snd <$> twoRunsAggregateExperiment adversary =
      Prod.snd <$> Deposit.multiByteExperiment adversary.toMultiDeposit :=
  Deposit.snd_map_multiRunAt adversary.main TwoRunsAggregateForgery.toDepositAggregate
    (fun pks signed f h hs => decide (f.Wins (fun j => G1Sub.encode (pks j)) signed h hs))

/-- **An accepted aggregate call of two runs rarely forges one of `n` honest keys.**

Within `q >= 1` message hashes and `qD` deposit hashes, with `2 * qD + 1 <= r`, it is linear.

Honest scalars are uniform including 0, and each honest key signs deposits only for itself.

The deposit oracle hashes tagged pairs of key bytes and extra data, not deposit signing roots. -/
theorem twoRunsAggregateForgeAdvantage_le_coCdhAdvantage [NeZero n]
    (adversary : TwoRunsAggregateAdversary preset n) {q qD : ℕ} (hq0 : 0 < q)
    (hchar : 2 * qD + 1 ≤ Fr.modulus) (hq : TwoRunsAggregateHashCallBound adversary q qD) :
    twoRunsAggregateForgeAdvantage adversary ≤
      n * (q * coCdhAdvantage Scalar g1 g2
        (Pop.reduction (F := Scalar) g2
          ((adversary.toMultiDeposit.toGroup.guess Scalar g1).toPop Scalar) q) +
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Fr.modulus : ℝ≥0∞)⁻¹) :=
  (twoRunsAggregateForgeAdvantage_le adversary).trans
    (Deposit.multiByteForgeAdvantage_le_coCdhAdvantage adversary.toMultiDeposit hq0 hchar
      ((forall_mem_support_snd_iff (snd_map_twoRunsAggregateExperiment adversary)
        fun s => s.msg.calls ≤ q ∧ s.depCalls ≤ qD).mp hq))

end EthLib.Consensus.DirectSafety
