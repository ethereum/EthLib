module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.ReqResp.Validity
import EthLib.Consensus.Proofs.DataAvailability.Sampling
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.ForkChoice.Sampling
import EthLib.Consensus.Proofs.HonestProposer
import EthLib.Consensus.Proofs.ReqResp.Validity

/-!
# Serving Fulu custody columns from retained samples

After custody advertisements at strictly increasing slots, retained samples serve the final window.

Each returned entry comes from a retained sidecar that passed inclusion, shape, and KZG checks.

When sampling already covers the final custody count, older accepted blocks qualify as well.
-/

@[expose] public section

namespace EthLib.Consensus.ReqResp

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.DataAvailability
open EthLib.Serialization.Ssz EthLib.Consensus.Proofs.ReqResp.Validity

variable {cfg : Config} {p : Preset}

/-- While a slot stays inside the latest earliest-available window, custody count did not grow. -/
private theorem custodyGroupCount_eq_of_earliestAvailableSlot_le
    -- Metadata and status across the custody advertisement history.
    (md : Nat → MetaData cfg .fusaka) (st : Nat → Status .fusaka)
    -- Advertisement timestamps, requested custody counts, and the Fulu fork witness.
    (atTime : Nat → Slot) (need : Nat → UInt64) (fulu : Fork.fusaka ≤ .fusaka)
    {n i : Nat}
    -- Advertisement timestamps strictly increase.
    (clock : ∀ k < n, atTime k < atTime (k + 1))
    -- Each step succeeds in advertising the requested custody count.
    (updates : ∀ k < n, advertiseCustody (md k) (st k) fulu (need k) (atTime (k + 1)) =
      .ok (md (k + 1), st (k + 1)))
    -- The target index precedes or equals the final advertisement step.
    (le : i ≤ n)
    -- The final earliest-available slot does not exceed the timestamp at index `i`.
    (inWindow : (st n).earliestAvailableSlot fulu ≤ atTime i) :
    -- The custody group count at step `n` matches step `i`.
    (md n).custodyGroupCount fulu = (md i).custodyGroupCount fulu := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    by_cases same : i = n + 1
    · rw [same]
    have earlier : atTime i < atTime (n + 1) := by
      have h : i < n + 1 := by omega
      have mono : ∀ k, i < k → k ≤ n + 1 → atTime i < atTime k := by
        intro k
        induction k with
        | zero => omega
        | succ k prev =>
          intro lt hi
          have step := clock k (by omega)
          by_cases eq : i = k
          · rw [eq]; exact step
          exact UInt64.lt_trans (prev (by omega) (by omega)) step
      exact mono _ h (Nat.le_refl _)
    have upd := updates n (by omega)
    rw [advertiseCustody_earliestAvailableSlot upd] at inWindow
    by_cases grow : (md n).custodyGroupCount fulu < need n
    · rw [ite_eq_left grow] at inWindow
      exact False.elim (UInt64.not_lt.mpr inWindow earlier)
    rw [ite_eq_right grow] at inWindow
    have prev := ih (fun k hk => clock k (by omega)) (fun k hk => updates k (by omega))
      (by omega) inWindow
    rw [advertiseCustody_custodyGroupCount upd, UInt64.max_def, ← prev]
    by_cases leq : (md n).custodyGroupCount fulu ≤ need n
    · rw [ite_eq_left leq]
      exact UInt64.le_antisymm (UInt64.not_lt.mp grow) leq
    rw [ite_eq_right leq]

/-- Assemble a valid by-root column response in exact request order from per-column witnesses. -/
private theorem assemble_response (req : DataColumnSidecarsByRootRequest p cfg)
    (P : ResponseSidecar → Prop)
    -- Every requested root and column index has a witness satisfying `P`.
    (fetch : ∀ r ∈ req.data, ∀ j ∈ r.columns.data,
      ∃ x : ResponseSidecar, x.blockRoot = r.blockRoot ∧ x.index = j ∧ P x) :
    -- There is a valid response matching the request order with every entry satisfying `P`.
    ∃ reply : List ResponseSidecar,
      isValidDataColumnSidecarsByRootResponse req reply = true ∧
      reply.map (fun x => (x.blockRoot, x.index)) =
        req.data.toList.flatMap (fun r => r.columns.data.toList.map (r.blockRoot, ·)) ∧
      ∀ x ∈ reply, P x := by
  let keys := req.data.toList.flatMap (fun r => r.columns.data.toList.map (r.blockRoot, ·))
  have locate : ∀ k ∈ keys, ∃ r ∈ req.data, r.blockRoot = k.1 ∧ k.2 ∈ r.columns.data := by
    intro k hk
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact ⟨r, by simpa using hr, rfl, by simpa using hj⟩
  have build : ∀ ks : List (Root × UInt64), ks ⊆ keys →
      ∃ xs : List ResponseSidecar, xs.map (fun x => (x.blockRoot, x.index)) = ks ∧
        ∀ x ∈ xs, P x := by
    intro ks
    induction ks with
    | nil => exact fun _ => ⟨[], rfl, by simp⟩
    | cons k ks ih =>
      intro sub
      obtain ⟨r, hr, root, member⟩ := locate k (sub (List.mem_cons_self ..))
      obtain ⟨x, rx, ix, good⟩ := fetch r hr _ member
      obtain ⟨xs, eq, all⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      refine ⟨x :: xs, ?_, ?_⟩
      · simp only [List.map_cons, rx, root, ix, Prod.mk.eta, eq]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact good
      exact all y h
  obtain ⟨xs, eq, ok⟩ := build keys (fun _ h => h)
  refine ⟨xs, (isValidDataColumnSidecarsByRootResponse_iff req xs).mpr ⟨?_, ?_⟩, eq, ok⟩
  · have len := congrArg List.length eq
    simp only [keys, List.length_map, List.length_flatMap, Array.length_toList] at len
    exact Nat.le_of_eq len
  intro x hx
  apply locate (x.blockRoot, x.index)
  rw [← eq]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- Retained samples serve every requested custody column in a Fulu node's window. -/
theorem exists_valid_dataColumnSidecarsByRootResponse_of_advertiseCustody
    -- The node identifier, history length, timestamps, and requested custody counts.
    (node : NodeID) (n : Nat) (atTime : Nat → Slot) (need : Nat → UInt64)
    -- Metadata and status across the custody advertisement history.
    (md : Nat → MetaData cfg .fusaka) (st : Nat → Status .fusaka)
    -- Fork proofs witnessing Fulu before Glamsterdam.
    (fulu : Fork.fusaka ≤ .fusaka) (pre : Fork.fusaka < .glamsterdam)
    -- Advertisement timestamps strictly increase.
    (clock : ∀ i < n, atTime i < atTime (i + 1))
    -- Each custody advertisement update succeeds.
    (updates : ∀ i < n, advertiseCustody (md i) (st i) fulu (need i) (atTime (i + 1)) =
      .ok (md (i + 1), st (i + 1)))
    -- Sampling slots fit strictly below the total custody group count.
    (fewer : cfg.SAMPLES_PER_SLOT < cfg.NUMBER_OF_CUSTODY_GROUPS)
    -- Final sampling search fuel and adjusted block sources.
    (fuel : Nat) (latest : BlockSources p .fusaka → BlockSources p .fusaka)
    -- The final sampling search succeeds for the final advertised custody count.
    (ready : BlockSources.withSampling cfg p node ((md n).custodyGroupCount fulu) fuel =
      .ok latest) :
    -- The final custody column list is computed and serves every eligible by-root request.
    ∃ cols, getCustodyColumns cfg p node ((md n).custodyGroupCount fulu) fuel = .ok cols ∧
      ∀ (req : DataColumnSidecarsByRootRequest p cfg)
        (blocks : Root → SignedBeaconBlock p .fusaka)
        (src : Root → BlockSources p .fusaka)
        (checks : SignatureChecks),
        -- Every requested column lies in the final custody column set.
        (∀ r ∈ req.data, ∀ j ∈ r.columns.data, j ∈ cols) →
        -- Every requested block is a fresh blob-bearing block accepted from retained samples.
        (∀ r ∈ req.data,
          let b := blocks r.blockRoot
          ∃ (i budget : Nat) (s t : Store p .fusaka)
            (adj : BlockSources p .fusaka → BlockSources p .fusaka),
            i ≤ n ∧ b.message.slot ≤ atTime i ∧
            ((st n).earliestAvailableSlot fulu ≤ b.message.slot ∨
              (md n).custodyGroupCount fulu ≤ cfg.SAMPLES_PER_SLOT) ∧
            BlockSources.withSampling cfg p node ((md i).custodyGroupCount fulu) budget =
              .ok adj ∧
            SszType.hashTreeRoot b.message = .ok r.blockRoot ∧
            (¬ s.blocks.contains r.blockRoot) ∧
            (b.message.body.blobKzgCommitments ⟨by decide, pre⟩).data.size ≠ 0 ∧
            s.onBlock cfg checks (adj (src r.blockRoot)) b = .ok t) →
        -- There is a valid response in exact request order backed by verified retained sidecars.
        ∃ reply : List ResponseSidecar,
          isValidDataColumnSidecarsByRootResponse req reply = true ∧
          reply.map (fun x => (x.blockRoot, x.index)) =
            req.data.toList.flatMap (fun r => r.columns.data.toList.map (r.blockRoot, ·)) ∧
          ∀ x ∈ reply, ∃ sidecars, (src x.blockRoot).columns x.blockRoot = some sidecars ∧
            ∃ sc ∈ sidecars, ResponseSidecar.ofColumn sc = .ok x ∧
              verifyDataColumnSidecarInclusionProof p pre sc = true ∧
              verifyDataColumnSidecar p cfg sc
                (fun _ => (blocks x.blockRoot).message.body.blobKzgCommitments
                  ⟨by decide, pre⟩) = true ∧
              verifyDataColumnSidecarKzgProofs (src x.blockRoot).setup sc
                (fun _ => (blocks x.blockRoot).message.body.blobKzgCommitments
                  ⟨by decide, pre⟩) = true := by
  obtain ⟨last, sampled, _⟩ := BlockSources.withSampling_eq_ok_iff.mp ready
  obtain ⟨cols, custody⟩ :=
    exists_getCustodyColumns_eq_ok_of_getSamplingColumns fewer sampled
  refine ⟨cols, custody, ?_⟩
  intro req blocks src checks wanted accepted
  apply assemble_response
  intro r hr j hj
  obtain ⟨i, budget, s, t, adj, hi, atBlock, scope, selected, root, fresh, blobs, added⟩ :=
    accepted r hr
  obtain ⟨sample, search, _⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  have le : (md n).custodyGroupCount fulu ≤
      samplingSize cfg ((md i).custodyGroupCount fulu) := by
    rcases scope with window | floor
    · rw [custodyGroupCount_eq_of_earliestAvailableSlot_le md st atTime need fulu clock updates
        hi (UInt64.le_trans window atBlock)]
      exact le_samplingSize _
    exact UInt64.le_trans floor (samplesPerSlot_le_samplingSize _)
  have mem := getCustodyColumns_mono le custody search j (wanted r hr j hj)
  obtain ⟨sidecars, returned, all⟩ :=
    Store.onBlock_sampling_of_withSampling selected search fulu pre root fresh blobs added
  obtain ⟨sc, hsc, index, belongs, shape, proofs⟩ := all j mem
  obtain ⟨header, inclusion⟩ :=
    (Store.isDataColumnSidecarOfBlock_eq_true_iff_of_lt pre).mp belongs
  let entry : ResponseSidecar := {
    slot := (sc.signedBlockHeader pre).message.slot
    blockRoot := r.blockRoot
    index := j
  }
  refine ⟨entry, rfl, rfl, sidecars, returned, sc, hsc, ?_, inclusion, shape, proofs⟩
  unfold ResponseSidecar.ofColumn
  have old : ¬ Fork.glamsterdam ≤ Fork.fusaka := by decide
  rw [dite_eq_right old]
  dsimp only
  rw [header, index]
  rfl

end EthLib.Consensus.ReqResp
