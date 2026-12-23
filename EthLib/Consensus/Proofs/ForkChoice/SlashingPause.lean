module

public import EthLib.Consensus.ForkChoice.SlashingPause
public import EthLib.Consensus.ForkSchedule
import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# The two epochs of the attester slashing pause

A block and every slashing it carries use its slot, even in a store at another epoch.

Standalone evidence uses the epoch of the store.
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {policy : SlashingPause} {config : Config}
  {izar epoch : Epoch} {enabled : Bool} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {store : Store preset}
  {block : BeaconBlock preset fork} {signed : SignedBeaconBlock preset fork}
  {slashing : AttesterSlashing preset fork}

/-- The default configuration enforces the pause and the switch turns it off. -/
theorem configure_eq :
    configure izar = .untilIzar izar ∧ configure izar false = .disabled := ⟨rfl, rfl⟩

/-- Exactly the epochs from Gloas up to but excluding Izar are affected when enabled. -/
theorem active_iff :
    (configure izar enabled).active config epoch = true ↔
      enabled = true ∧ config.GLOAS_FORK_EPOCH ≤ epoch ∧ epoch < izar := by
  cases enabled <;> simp [configure, active]

/-- The pause includes the first Gloas epoch and excludes Izar itself. -/
theorem active_boundaries (ordered : config.GLOAS_FORK_EPOCH < izar) :
    (configure izar).active config config.GLOAS_FORK_EPOCH = true ∧
      (configure izar).active config izar = false := by
  simp [configure, active, ordered]

/-- Neither earlier epochs nor those at or after Izar are subject to the pause. -/
theorem active_eq_false_of_outside (outside : epoch < config.GLOAS_FORK_EPOCH ∨ izar ≤ epoch) :
    (configure izar enabled).active config epoch = false := by
  rw [← Bool.not_eq_true, active_iff]
  rintro ⟨_, lo, hi⟩
  exact outside.elim (UInt64.not_lt.mpr lo) (UInt64.not_le.mpr hi)

/-- Heze can be the active fork while the pause still applies. -/
theorem active_at_heze
    -- Heze follows Gloas.
    (gloas : config.GLOAS_FORK_EPOCH < config.HEZE_FORK_EPOCH)
    -- PQ has not started at Heze.
    (pq : config.HEZE_FORK_EPOCH < config.PQ_FORK_EPOCH)
    -- Izar has not started either.
    (before : config.HEZE_FORK_EPOCH < izar) :
    -- The schedule selects Heze.
    config.consensusForkAtEpoch config.HEZE_FORK_EPOCH = .hegota ∧
    -- The pause continues.
    (configure izar).active config config.HEZE_FORK_EPOCH = true := by
  constructor
  · simp [Config.consensusForkAtEpoch, UInt64.not_le.mpr pq]
  · exact active_iff.mpr ⟨rfl, UInt64.le_of_lt gloas, before⟩

/-- The complete exclusion criterion for production, import and gossip of a block. -/
theorem allowsBlock_eq_false_iff :
    (configure izar enabled).allowsBlock config block = false ↔
      enabled = true ∧ config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        computeEpochAtSlot preset block.slot < izar ∧ block.body.attesterSlashings.data ≠ #[] := by
  simp only [allowsBlock, Bool.or_eq_false_iff, Bool.not_eq_false', active_iff,
    ← Bool.not_eq_true (b := block.body.attesterSlashings.data.isEmpty), Array.isEmpty_iff,
    and_assoc]

/-- A block with no attester slashing passes this check, whatever other operations it has. -/
theorem allowsBlock_of_empty (empty : block.body.attesterSlashings.data = #[]) :
    policy.allowsBlock config block = true := by
  simp [allowsBlock, empty]

/-- An inactive pause permits the ordinary checks of every block. -/
theorem allowsBlock_of_inactive
    (off : policy.active config (computeEpochAtSlot preset block.slot) = false) :
    policy.allowsBlock config block = true := by
  simp [allowsBlock, off]

/-- Disabling the pause skips even a failing store clock read. -/
theorem allowsStandalone_disabled : allowsStandalone .disabled config store = .ok true := rfl

/-- The store epoch determines whether to dispatch or broadcast standalone evidence. -/
theorem allowsStandalone_of_epoch (clock : store.getCurrentStoreEpoch config = .ok epoch) :
    policy.allowsStandalone config store = .ok (!policy.active config epoch) := by
  cases policy <;> simp [allowsStandalone, clock, bind, Except.bind, pure, Except.pure, active]

/-- Standalone handling is barred exactly for a readable store epoch inside the enabled pause. -/
theorem allowsStandalone_eq_ok_false_iff :
    (configure izar enabled).allowsStandalone config store = .ok false ↔
      enabled = true ∧ ∃ e, store.getCurrentStoreEpoch config = .ok e ∧
        config.GLOAS_FORK_EPOCH ≤ e ∧ e < izar := by
  cases enabled <;> cases clock : store.getCurrentStoreEpoch config <;>
    simp [configure, allowsStandalone, clock, bind, Except.bind, pure, Except.pure, active]

/-! ## Admission and dispatch -/

/-- A barred block fails import without dispatching any carried operation. -/
theorem importBlock_rejected (barred : policy.allowsBlock config signed.message = false) :
    policy.onBlock config checks sources store signed = .error .attesterSlashingsDisabled ∧
    policy.importBlock config checks sources store signed =
      (.error .attesterSlashingsDisabled, #[]) := by
  simp [importBlock, onBlock, barred]

/-- The pause takes precedence over the ordinary success for a known root. -/
theorem onBlock_rejected_of_known {root : Root}
    -- The pause bars this block.
    (barred : policy.allowsBlock config signed.message = false)
    -- The block has this root.
    (hashed : SszType.hashTreeRoot signed.message = .ok root)
    -- The store holds the root.
    (known : store.blocks.contains root) :
    -- Ordinary import keeps the store.
    store.onBlock config checks sources signed = .ok store ∧
    -- The pause rejects the block.
    policy.onBlock config checks sources store signed = .error .attesterSlashingsDisabled :=
  ⟨Store.onBlock_known hashed known, (importBlock_rejected barred).1⟩

/-- Storing a trusted anchor and importing that block have different requirements. -/
theorem onBlock_rejected_at_anchor {state : BeaconState preset fork}
    -- A store was initialized with this block as its anchor.
    (anchor : getForkchoiceStore config state signed.message = .ok store)
    -- Its slot and slashings bar import.
    (barred : policy.allowsBlock config signed.message = false) :
    -- The anchor is present at its root.
    (∃ root, SszType.hashTreeRoot signed.message = .ok root ∧ store.blocks.contains root) ∧
    -- Import through the handler still fails.
    policy.onBlock config checks sources store signed = .error .attesterSlashingsDisabled := by
  obtain ⟨root, hashed, blocks, _⟩ := getForkchoiceStore_maps anchor
  exact ⟨⟨root, hashed, by simp [blocks]⟩, (importBlock_rejected barred).1⟩

/-- An import succeeds exactly when the pause permits it and ordinary import succeeds. -/
theorem onBlock_ok_iff {after : Store preset} :
    policy.onBlock config checks sources store signed = .ok after ↔
      policy.allowsBlock config signed.message = true ∧
      store.onBlock config checks sources signed = .ok after := by
  cases h : policy.allowsBlock config signed.message <;> simp [onBlock, h]

/-- An allowed block gets the ordinary import result, including any validation error. -/
theorem onBlock_eq (allowed : policy.allowsBlock config signed.message = true) :
    policy.onBlock config checks sources store signed =
      store.onBlock config checks sources signed := by
  simp [onBlock, allowed]

/-- An allowed block has the same import and carried outcomes as with the pause off. -/
theorem importBlock_eq (allowed : policy.allowsBlock config signed.message = true) :
    policy.importBlock config checks sources store signed =
      importBlock .disabled config checks sources store signed := by
  unfold importBlock
  rw [onBlock_eq allowed]
  rfl

/-- A retry after disabling enforcement starts with the ordinary import of the same block. -/
theorem onBlock_retry (barred : policy.allowsBlock config signed.message = false) :
    policy.importBlock config checks sources store signed =
      (.error .attesterSlashingsDisabled, #[]) ∧
    onBlock .disabled config checks sources store signed =
      store.onBlock config checks sources signed :=
  ⟨(importBlock_rejected barred).2, rfl⟩

/-- Even an arbitrary handler is bypassed for standalone evidence during the pause. -/
theorem dispatchStandalone_paused
    (paused : policy.allowsStandalone config store = .ok false)
    (handle : AttesterSlashing preset fork → Except ForkChoiceError (Store preset)) :
    policy.dispatchStandalone config store slashing handle = .ok store := by
  simp [dispatchStandalone, paused, bind, Except.bind, pure, Except.pure]

/-- Ignoring a slashing preserves the entire store, in particular the equivocators. -/
theorem onStandalone_paused (paused : policy.allowsStandalone config store = .ok false) :
    policy.onStandalone config checks store slashing = .ok store :=
  dispatchStandalone_paused paused _

/-- Ordinary handling, including rejection of invalid evidence, resumes outside the pause. -/
theorem onStandalone_eq (allowed : policy.allowsStandalone config store = .ok true) :
    policy.onStandalone config checks store slashing =
      store.onAttesterSlashing config checks slashing := by
  simp [onStandalone, dispatchStandalone, allowed, bind, Except.bind]

/-! ## Carried operations -/

/-- Each operation commits its own success and appends one outcome even on failure. -/
theorem record_eq {run : Dispatch preset} {result : Except ForkChoiceError (Store preset)} :
    record run result =
      (match result with | .ok next => next | .error _ => run.1,
        run.2.push (result.map fun _ => ())) := by
  cases result <;> rfl

private theorem fold_record_size {α : Type} (items : List α)
    (handle : Store preset → α → Except ForkChoiceError (Store preset)) (run : Dispatch preset) :
    (items.foldl (fun r item => record r (handle r.1 item)) run).2.size =
      run.2.size + items.length := by
  induction items generalizing run with
  | nil => simp
  | cons item items ih =>
    rw [List.foldl_cons, ih, record_eq, Array.size_push, List.length_cons]
    omega

/-- Every attestation and every slashing carried by the admitted block gets an outcome. -/
theorem dispatchCarried_size {root : Root} :
    (dispatchCarried config checks store block root).2.size =
      block.body.attestations.data.size + block.body.attesterSlashings.data.size := by
  unfold dispatchCarried
  simp only [← Array.foldl_toList]
  rw [fold_record_size _ (fun s a => s.onAttesterSlashing config checks a),
    fold_record_size _ (fun s a => s.onAttestation config checks a (.block fun _ => root))]
  simp

/-- Successful admission dispatches all carried operations under the ordinary rules. -/
theorem importBlock_of_admitted {admitted : Store preset}
    -- The pause permits production and import.
    (allowed : policy.allowsBlock config signed.message = true)
    -- Ordinary import admitted the block.
    (added : store.onBlock config checks sources signed = .ok admitted) :
    -- Admission computed the block root.
    ∃ root, SszType.hashTreeRoot signed.message = .ok root ∧
    -- The resulting store and outcomes come from the ordinary handlers in order.
    policy.importBlock config checks sources store signed =
      (dispatchCarried config checks admitted signed.message root).map Except.ok id := by
  cases hash : SszType.hashTreeRoot signed.message with
  | error e => simp [Store.onBlock, hash, bind, Except.bind, Except.mapError] at added
  | ok root =>
    refine ⟨root, rfl, ?_⟩
    unfold importBlock
    rw [onBlock_eq allowed, added, hash]
    rfl

/-- The only slashing in a block without votes goes straight to the ordinary handler. -/
theorem dispatchCarried_single_slashing {root : Root}
    (votes : block.body.attestations.data = #[])
    (one : block.body.attesterSlashings.data = #[slashing]) :
    dispatchCarried config checks store block root =
      record (store, #[]) (store.onAttesterSlashing config checks slashing) := by
  simp [dispatchCarried, votes, one]

/-- A delayed pre-Gloas block still dispatches its slashings while standalone handling is off. -/
theorem importBlock_delayed {admitted : Store preset}
    -- The store clock gives this epoch.
    (clock : store.getCurrentStoreEpoch config = .ok epoch)
    -- Gloas has started.
    (started : config.GLOAS_FORK_EPOCH ≤ epoch)
    -- Izar has yet to start.
    (before : epoch < izar)
    -- The block predates the pause.
    (early : computeEpochAtSlot preset signed.message.slot < config.GLOAS_FORK_EPOCH)
    -- Ordinary import admitted it.
    (added : store.onBlock config checks sources signed = .ok admitted) :
    -- A standalone slashing is ignored.
    (configure izar).onStandalone config checks store slashing = .ok store ∧
    -- Operations carried by the block still run.
    ∃ root, SszType.hashTreeRoot signed.message = .ok root ∧
      (configure izar).importBlock config checks sources store signed =
        (dispatchCarried config checks admitted signed.message root).map Except.ok id := by
  constructor
  · apply onStandalone_paused
    exact allowsStandalone_eq_ok_false_iff.mpr ⟨rfl, epoch, clock, started, before⟩
  · exact importBlock_of_admitted
      (allowsBlock_of_inactive (active_eq_false_of_outside (.inl early))) added

end EthLib.Consensus.SlashingPause
